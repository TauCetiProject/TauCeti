/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.Algebra.Module.Lattice
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Gluing
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport

/-!
# Degree change under a rational isomorphism of vector bundles

On a proper integral scheme of dimension at most one, the degree of the determinant
divisor of a generic isomorphism from `E` to `F` is the degree of `F` minus that of `E`.
At a single modification point this gives the signed length index multiplied by the
residue degree.

For a regular map we compute the Euler characteristic of its cokernel from the stalk
lengths. For a rational isomorphism we clear denominators at the finitely many points
where the source lattice does not map into the target lattice. Gluing these smaller
free lattices gives a bundle mapping to both `E` and `F`. Subtraction of the two regular
formulas gives the result even at singular points of the curve.
-/

public section
open CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)

open Scheme.Modules
variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
variable [NoetherianSpace X]

private theorem relativeDegree_determinantDivisor_of_map
    (hd : topologicalKrullDim X ≤ 1) (φ : E ⟶ F) [IsIso ((genericFiber X).map φ)] :
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k))
      (determinantDivisor (asIso ((genericFiber X).map φ))) = degree k F - degree k E := by
  classical
  have hr : E.rank (genericPoint X) = F.rank (genericPoint X) := by
    rw [← finrank_genericFiber, ← finrank_genericFiber]
    let g := asIso ((genericFiber X).map φ)
    exact ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv.finrank_eq
  generalize he : E.rank (genericPoint X) = r at hr
  obtain ⟨A, rfl⟩ : ∃ A : FixedRank X r, A.obj = E := ⟨_, E.toFixedRank_obj he⟩
  obtain ⟨B, rfl⟩ : ∃ B : FixedRank X r, B.obj = F := ⟨_, F.toFixedRank_obj hr.symm⟩
  let g := asIso ((genericFiber X).map φ)
  have hg : g.hom = (genericFiber X).map φ := rfl
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : Mono φ.hom := by
    rw [← genericFiber_map_injective_iff, ← hg]
    exact Function.LeftInverse.injective (g := g.inv.hom) (Iso.hom_inv_id_apply g)
  have hf := finite_setOf_nontrivial_stalk_cokernel hd φ
    (fun x _ ↦ (A.rank_apply x).trans (B.rank_apply x).symm)
  have h :=
    FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one
      k hd (E₁ := A) (E₂ := B) (TauCeti.cokernelSequence_shortExact φ.hom)
  rw [← degree_obj, ← degree_obj] at h
  have : (cokernel φ.hom).IsQuasicoherent := isQuasicoherent_cokernel _
  have : (cokernel φ.hom).IsFiniteType := isFiniteType_of_epi (cokernel.π φ.hom)
  rw [h, add_sub_cancel_left, eulerCharBelow_eq_finsum_of_finite_support k _ hf 1,
    ← SchemeWeilDivisor.degree_toAlgebraicCycle, AlgebraicCycle.degree_apply,
    ← Nat.coe_castAddMonoidHom,
    (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective]
  refine finsum_congr fun x ↦ ?_
  rw [Nat.coe_castAddMonoidHom, Nat.cast_mul, nsmul_eq_mul]
  by_cases hx : Order.coheight x = 1
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨x, hx⟩]
    exact congrArg (_ * ·) (coeff_determinantDivisor_eq_length_stalk_cokernel g φ hg ⟨x, hx⟩)
  rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ x hx]
  have hsurj : Function.Surjective ((genericFiber X).map φ).hom := by
    rw [← hg]
    exact Function.RightInverse.surjective (g := g.inv.hom) (Iso.inv_hom_id_apply g)
  rw [Scheme.coheight_eq_one_iff_ne_genericPoint hd, not_ne_iff] at hx
  rw [hx, Module.length_eq_zero_iff.mpr (subsingleton_generic_stalk_cokernel φ hsurj)]
  simp

/-- The degree of the determinant divisor of a rational bundle isomorphism on a proper
integral curve is the change in bundle degree. The curve need not be normal. -/
theorem relativeDegree_determinantDivisor (hd : topologicalKrullDim X ≤ 1) :
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) (determinantDivisor g) =
      degree k F - degree k E := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  classical
  choose L hf hl he hg heq using fun x ↦
    Submodule.IsFullLattice.exists_common_free_lattice X.functionField (E.localLattice x)
      (modifiedLattice g x) Submodule.IsFullLattice.span_eq_top
  let e := ((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv
  obtain ⟨H, f, h⟩ := exists_forall_modelLattice_eq_of_eventually_eq L E
    (LinearEquiv.refl _ _) hd (by
      filter_upwards [E.eventually_modelLattice_eq (LinearEquiv.refl _ _) F e hd] with x hx
      rw [modelLattice_refl] at hx ⊢
      apply heq
      rw [modifiedLattice_eq_modelLattice]
      exact hx.le)
  let i := (finiteProjectiveModules _).isoMk f.toModuleIso
  have hi (x : X) : modifiedLattice i.symm x = L x := by
    rw [modifiedLattice_symm]
    unfold i
    rw [ModuleCat.fullSubcategory_isoMk_restrictScalars, ← modelLattice_def, h]
  obtain ⟨u, hu, -⟩ := (existsUnique_genericFiber_map_eq_iff_forall_point i.hom).mpr
    fun x ↦ (modifiedLattice_symm_le_iff i x).mp ((hi x).le.trans (he x))
  obtain ⟨v, hv, -⟩ := (existsUnique_genericFiber_map_eq_iff_forall_point (i ≪≫ g).hom).mpr (by
    intro x w hw
    rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, ModuleCat.comp_apply,
      ← mem_modifiedLattice_iff]
    have hh := (hi x).le.trans (hg x)
    rw [modifiedLattice_symm, Submodule.map_le_iff_le_comap] at hh
    simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply] using hh hw)
  have : IsIso ((genericFiber X).map u) := hu.symm ▸ i.isIso_hom
  have : IsIso ((genericFiber X).map v) := hv.symm ▸ (i ≪≫ g).isIso_hom
  have hu' := relativeDegree_determinantDivisor_of_map k hd u
  have hv' := relativeDegree_determinantDivisor_of_map k hd v
  rw [show asIso ((genericFiber X).map u) = i from Iso.ext hu] at hu'
  rw [show asIso ((genericFiber X).map v) = i ≪≫ g from Iso.ext hv,
    determinantDivisor_trans, map_add, hu'] at hv'
  omega

open WeilDivisor

omit [NoetherianSpace X] in
/-- If the length index vanishes away from `p`, the degree changes by its signed length index
times the residue degree of `p`. The index is positive for an enlargement. -/
theorem degree_sub_degree_eq_lengthIndex_mul_residueDegree (hd : topologicalKrullDim X ≤ 1)
    (p : CodimensionOnePoint X) (hoff : ∀ x : CodimensionOnePoint X, x ≠ p →
      (modifiedLattice g x).lengthIndex (E.localLattice x) = 0) :
    degree k F - degree k E =
      (modifiedLattice g p).lengthIndex (E.localLattice p) *
        (X ↘ Spec (.of k)).residueDegree p := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have h : determinantDivisor g =
      (modifiedLattice g p).lengthIndex (E.localLattice p) • ofPoint p := by
    apply WeilDivisor.ext
    intro x
    rw [coeff_determinantDivisor_eq_lengthIndex, coeff_zsmul]
    by_cases hx : x = p
    · rw [hx, coeff_ofPoint_self, mul_one]
    rw [hoff x hx, coeff_ofPoint_of_ne hx, mul_zero]
  rw [← relativeDegree_determinantDivisor g k hd, h, map_zsmul,
    SchemeWeilDivisor.relativeDegree_ofPoint, zsmul_eq_mul, Int.cast_id]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
