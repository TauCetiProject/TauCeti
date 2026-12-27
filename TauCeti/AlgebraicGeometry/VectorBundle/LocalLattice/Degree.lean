/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Gluing
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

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
open scoped AlgebraicGeometry Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)

-- At each point clear denominators by one scalar, leaving the source unchanged wherever
-- the generic isomorphism already carries the source lattice into the target lattice.
private theorem exists_common_lattice (x : X) :
    ∃ L : Submodule (X.stalkSubring x) ((genericFiber X).obj E).obj,
      Module.Free (X.stalkSubring x) L ∧ L.IsFullLattice X.functionField ∧
      L ≤ E.localLattice x ∧ L ≤ modifiedLattice g x ∧
      (E.localLattice x ≤ modifiedLattice g x → L = E.localLattice x) := by
  by_cases h : E.localLattice x ≤ modifiedLattice g x
  · exact ⟨_, inferInstance, inferInstance, le_rfl, h, fun _ ↦ rfl⟩
  obtain ⟨r, hr, hrM⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem
    X.functionField (modifiedLattice g x) Submodule.IsFullLattice.span_eq_top
    (Submodule.IsLattice.fg X.functionField (E.localLattice x))
  let a := Units.mk0 (r : X.functionField) (mt ZeroMemClass.coe_eq_zero.mp hr)
  let e := (LinearEquiv.smulOfUnit (M := ((genericFiber X).obj E).obj) a).restrictScalars
    (X.stalkSubring x)
  refine ⟨a • E.localLattice x, ?_, inferInstance, ?_, ?_, fun h' ↦ (h h').elim⟩
  · exact Module.Free.of_equiv ((E.localLattice x).equivMapOfInjective e.toLinearMap e.injective)
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hv
    exact (E.localLattice x).smul_mem r hw
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hv
    exact hrM w hw

private theorem subsingleton_generic_stalk_cokernel (φ : E ⟶ F)
    (hg : g.hom = (genericFiber X).map φ) :
    Subsingleton ((cokernel φ.hom).presheaf.stalk (genericPoint X)) := by
  apply φ.hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ
  intro v
  obtain ⟨m, hm⟩ := E.genericStalkEquiv.surjective (g.inv.hom (F.genericStalkEquiv v))
  refine ⟨m, F.genericStalkEquiv.injective ?_⟩
  rw [genericStalkEquiv_apply, stalkToGenericFiber_naturality, ← hg,
    ← genericStalkEquiv_apply, hm]
  exact Iso.inv_hom_id_apply g _

open Scheme.Modules
variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
variable [NoetherianSpace X]

private theorem relativeDegree_determinantDivisor_of_map
    (hd : topologicalKrullDim X ≤ 1) (φ : E ⟶ F) [IsIso ((genericFiber X).map φ)] :
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k))
      (determinantDivisor (asIso ((genericFiber X).map φ))) = degree k F - degree k E := by
  classical
  let g := asIso ((genericFiber X).map φ)
  have hg : g.hom = (genericFiber X).map φ := rfl
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : Mono φ.hom := by
    rw [← genericFiber_map_injective_iff, ← hg]
    exact Function.LeftInverse.injective (g := g.inv.hom) (Iso.hom_inv_id_apply g)
  have hr (x : X) : E.rank x = F.rank x := by
    rw [E.rank.apply_eq_of_preconnectedSpace x (genericPoint X),
      F.rank.apply_eq_of_preconnectedSpace x (genericPoint X),
      ← finrank_genericFiber, ← finrank_genericFiber]
    exact ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv.finrank_eq
  have hf := finite_setOf_nontrivial_stalk_cokernel hd φ (fun x _ ↦ hr x)
  let A : FixedRank X (E.rank (genericPoint X)) :=
    ⟨E, (isConstantRank_iff E _).mpr fun y ↦ E.rank.apply_eq_of_preconnectedSpace y _⟩
  let B : FixedRank X (E.rank (genericPoint X)) :=
    ⟨F, (isConstantRank_iff F _).mpr fun y ↦ (hr y).symm.trans
      (E.rank.apply_eq_of_preconnectedSpace y _)⟩
  have h :=
    FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one
      k hd (E₁ := A) (E₂ := B) (TauCeti.cokernelSequence_shortExact φ.hom)
  rw [← degree_obj, ← degree_obj] at h
  change degree k F = degree k E + _ at h
  have : (cokernel φ.hom).IsQuasicoherent := isQuasicoherent_cokernel _
  have : (cokernel φ.hom).IsFiniteType := isFiniteType_of_epi (cokernel.π φ.hom)
  rw [h, add_sub_cancel_left, eulerCharBelow_eq_finsum_of_finite_support k _ hf 1,
      SchemeWeilDivisor.relativeDegree_apply, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := (determinantDivisor g).support.image Subtype.val)]
  · rw [Finset.sum_image Subtype.val_injective.injOn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_mul, mul_comm]
    apply congrArg
    exact (coeff_determinantDivisor_eq_length_stalk_cokernel g φ hg p)
  · intro x hx
    have hlen := right_ne_zero_of_mul (show _ * _ ≠ 0 from hx)
    have hne : x ≠ genericPoint X := by
      rintro rfl
      apply hlen
      rw [Module.length_eq_zero_iff.mpr (subsingleton_generic_stalk_cokernel g φ hg)]
      rfl
    let p : CodimensionOnePoint X := ⟨x, (Scheme.coheight_eq_one_iff_ne_genericPoint hd).mpr hne⟩
    refine Finset.mem_image.mpr ⟨p, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    change WeilDivisor.coeff _ p ≠ 0
    rw [coeff_determinantDivisor_eq_length_stalk_cokernel g φ hg, Nat.cast_ne_zero]
    exact hlen

/-- The degree of the determinant divisor of a rational bundle isomorphism on a proper
integral curve is the change in bundle degree. The curve need not be normal. -/
theorem relativeDegree_determinantDivisor (hd : topologicalKrullDim X ≤ 1) :
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) (determinantDivisor g) =
      degree k F - degree k E := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  classical
  choose L hf hl he hg heq using exists_common_lattice g
  let e := ((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv
  let b := Module.Free.chooseBasis X.functionField ((genericFiber X).obj E).obj
  have hb := Set.finite_range b
  obtain ⟨H, f, h⟩ := exists_forall_modelLattice_eq_of_eventually_eq L E
    (LinearEquiv.refl _ _) hd (by
      filter_upwards [E.eventually_modelLattice_eq_span (LinearEquiv.refl _ _) hd hb b.span_eq,
        F.eventually_modelLattice_eq_span e hd hb b.span_eq] with x hx hy
      rw [modelLattice_refl] at hx ⊢
      apply heq
      rw [modifiedLattice_eq_modelLattice]
      exact (hx.trans hy.symm).le)
  let i := (finiteProjectiveModules _).isoMk f.toModuleIso
  have hi (x : X) : modifiedLattice i.symm x = L x := by
    rw [modifiedLattice_eq_modelLattice]
    exact h x
  obtain ⟨u, hu, -⟩ := (existsUnique_genericFiber_map_eq_iff_forall_point i.hom).mpr
    fun x ↦ (modifiedLattice_symm_le_iff i x).mp ((hi x).le.trans (he x))
  have hm (x : X) : Set.MapsTo i.hom.hom (H.localLattice x) (modifiedLattice g x) := by
    have hh := (hi x).le.trans (hg x)
    rw [modifiedLattice_symm] at hh
    exact fun _ hv ↦ hh (Submodule.mem_map_of_mem hv)
  obtain ⟨v, hv, -⟩ := (existsUnique_genericFiber_map_eq_iff_forall_point (i ≪≫ g).hom).mpr
    fun x w hw ↦ (mem_modifiedLattice_iff g x _).mp (hm x hw)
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
    rw [← neg_inj, ← coeff_neg, ← determinantDivisor_symm, coeff_determinantDivisor,
      Iso.symm_symm_eq, ← Submodule.neg_lengthIndex, neg_inj, coeff_zsmul]
    by_cases hx : x = p
    · rw [hx, coeff_ofPoint_self, mul_one]
    rw [hoff x hx, coeff_ofPoint_of_ne hx, mul_zero]
  rw [← relativeDegree_determinantDivisor g k hd, h, map_zsmul,
    SchemeWeilDivisor.relativeDegree_ofPoint, zsmul_eq_mul, Int.cast_id]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
