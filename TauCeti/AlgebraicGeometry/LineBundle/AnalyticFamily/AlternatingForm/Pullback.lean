/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Sections
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Sections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Coefficient
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Analysis.Complex.LatticeFactor.Comap

/-!
# The alternating form of a pulled-back line bundle

Let `g : A ⟶ B` be a homomorphism of group schemes with uniformisations `e : V → A(ℂ)` and
`e' : V' → B(ℂ)`, with kernels `L` and `L'`. It lifts to a linear map `F : V → V'`
(`TauCeti.SchemePointTopology.IsUniformization.linearLift`), which restricts to a map `f : L → L'`.
For a line bundle `N` on `B` with form `E` on `L'`, the form of `g^* N` on `L` is
`(l, m) ↦ E (f l) (f m)`. In particular the inversion of a commutative `A`, which lifts to `-1`,
does not change the form of a line bundle: the form is quadratic in the lattice.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_pullback`: the form of a pull-back
  along a homomorphism.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_pullback_inv`: the pull-back along
  the inversion has the same form.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing MonObj Multiplicative
open TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology.IsUniformization

variable {k : Type} [CommRing k] [Algebra k ℂ] {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {e' : V' →+ Additive (Points (R := ℂ) B.hom)}
  {L : Submodule ℤ V} {L' : Submodule ℤ V'}

/-- **The form of the pull-back of a line bundle** along a homomorphism `g` of uniformised group
schemes is the pull-back of its form along the map `f` of lattices induced by `g`. -/
theorem lineBundleForm_pullback (h : IsUniformization e) (h' : IsUniformization e')
    (hL : e.ker = L.toAddSubgroup) (hL' : e'.ker = L'.toAddSubgroup) (g : A ⟶ B) [IsMonHom g]
    (N : B.left.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B.left N]
    {f : L →ₗ[ℤ] L'} (hf : ∀ l : L, (f l : V') = h.linearLift h' g l) :
    h.lineBundleForm hL ((Scheme.Modules.pullback g.left).obj N) =
      (h'.lineBundleForm hL' N).compl₁₂ f f := by
  let F : V →L[ℂ] V' := LinearMap.toContinuousLinearMap (h.linearLift h' g)
  -- `F` covers `g`.
  have hF (z : V) : (e' (F z)).toMul.val = (e z).toMul.val ≫ g.left := by
    change (e' (h.linearLift h' g z)).toMul.val = _
    rw [apply_linearLift, toMul_ofMul, map_val]
  have hmem (z : V) (U : B.left.Opens) : (e' (F z)).toMul.val (closedPoint ℂ) ∈ U ↔
      (e z).toMul.val (closedPoint ℂ) ∈ g.left ⁻¹ᵁ U := by
    rw [hF]
    exact Iff.rfl
  have hFf (l : L) (z : V) : F (z + l) = F z + f.toAddMonoidHom l := by
    rw [map_add]
    exact congrArg (F z + ·) (hf l).symm
  obtain ⟨T', J, hJ, hT', hE⟩ := h'.exists_lineBundleForm_eq_alternatingForm hL' N
  obtain ⟨T⟩ := nonempty_analyticTrivialization ((Scheme.Modules.pullback g.left).obj N)
    h.isAnalyticFamilyAt_toMul
  have hKJ (l : L) (z : V) : J.comapTranslation f.toAddMonoidHom F hFf (ofAdd l) z =
      J (ofAdd (f l)) (F z) := AutomorphyFactor.comapTranslation_apply_ofAdd _ _ _ _ l z
  have hK (a : Multiplicative L) :
      Differentiable ℂ fun z ↦ (J.comapTranslation f.toAddMonoidHom F hFf a z : ℂ) := by
    have ha : (fun z ↦ (J.comapTranslation f.toAddMonoidHom F hFf a z : ℂ)) =
        fun z ↦ (J (ofAdd (f (toAdd a))) (F z) : ℂ) :=
      funext fun z ↦ congrArg Units.val (hKJ (toAdd a) z)
    rw [ha]
    exact (hJ _).comp F.differentiable
  rw [hE, ← AutomorphyFactor.alternatingForm_comapTranslation (fun a ↦ (hJ a).continuous)
    F.continuous hFf fun a ↦ (hK a).continuous]
  -- Compute on the pull-backs of all sections of `N`.
  refine h.lineBundleForm_eq_alternatingForm_of_family hL T
    (U := fun p : Σ U : B.left.Opens, Γ(N, U) ↦ g.left ⁻¹ᵁ p.1)
    (fun p ↦ g.left.pullbackSections N p.1 p.2) (w := fun p z ↦ T'.value p.2 (F z))
    (fun p z hz ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) hK fun l p z _ ↦ ?_
  · exact (T'.analyticAt_value p.2 ((hmem z p.1).2 hz)).comp (F.analyticAt z)
  · obtain ⟨O, t, hO⟩ :=
      Scheme.Modules.exists_mem_trivialization N ((e' (F z)).toMul.val (closedPoint ℂ))
    refine ⟨⟨O, Scheme.Modules.trivializationGenerator N t⟩, ?_⟩
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact (hmem z O).1 hO
  · obtain ⟨O, t, hO⟩ :=
      Scheme.Modules.exists_mem_trivialization N ((e' (F z)).toMul.val (closedPoint ℂ))
    let σ := Scheme.Modules.trivializationGenerator N t
    have hσ : N.nonvanishingLocus σ = O :=
      Scheme.Modules.nonvanishingLocus_trivializationGenerator t
    have hσ₀ : T'.value σ (F z) ≠ 0 :=
      T'.value_ne_zero_of_mem_nonvanishingLocus σ (by rw [hσ]; exact hO)
    refine ⟨T.value (g.left.pullbackSections N O σ) z / T'.value σ (F z), fun p hp ↦ ?_⟩
    obtain ⟨U, s⟩ := p
    let i : U ⊓ O ⟶ U := homOfLE inf_le_left
    let j : U ⊓ O ⟶ O := homOfLE inf_le_right
    have hW : (e' (F z)).toMul.val (closedPoint ℂ) ∈ U ⊓ O := ⟨(hmem z U).2 hp, hO⟩
    have hW' : (e z).toMul.val (closedPoint ℂ) ∈ g.left ⁻¹ᵁ (U ⊓ O) := (hmem z _).1 hW
    -- Near the point, `s` is a multiple of `σ`, and so are their pull-backs.
    obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
      (s := σ) (inf_le_right.trans hσ.ge) j (N.presheaf.map i.op s)
    have e₁ : T'.value s (F z) = (e' (F z)).toMul.val.sectionValue r * T'.value σ (F z) := by
      rw [← T'.value_res i s hW, ← hr, T'.value_smul, T'.value_res j σ hW]
    have e₂ : T.value (g.left.pullbackSections N U s) z =
        (e' (F z)).toMul.val.sectionValue r * T.value (g.left.pullbackSections N O σ) z := by
      rw [← T.value_res ((TopologicalSpace.Opens.map g.left.base).map i) _ hW',
        ← g.left.pullbackSections_smul_eq_map N U i hr, T.value_smul,
        ← g.left.pullbackSections_restrict N O j σ,
        T.value_res ((TopologicalSpace.Opens.map g.left.base).map j) _ hW',
        ← Scheme.Hom.sectionValue_comp, hF]
    change T.value (g.left.pullbackSections N U s) z =
      T.value (g.left.pullbackSections N O σ) z / T'.value σ (F z) * T'.value s (F z)
    rw [e₁, e₂, div_mul_eq_mul_div, eq_div_iff hσ₀]
    ring
  · change T'.value p.2 (F (z + l)) =
      (J.comapTranslation f.toAddMonoidHom F hFf (ofAdd l) z : ℂ) * T'.value p.2 (F z)
    rw [hKJ, hFf]
    exact hT' (f l) p.2 (F z)

omit [FiniteDimensional ℂ V] in
/-- The linear lift of the inversion of a commutative group scheme is multiplication by `-1`. -/
@[simp]
theorem linearLift_inv [IsCommMonObj A] (h : IsUniformization e) :
    h.linearLift h ι[A] = -LinearMap.id :=
  (h.eq_linearLift h ι[A] fun v ↦ by
    rw [LinearMap.neg_apply, LinearMap.id_apply, map_neg, ← inv_eq_map_inv, ofMul_inv,
      ofMul_toMul]).symm

/-- **The pull-back of a line bundle along the inversion has the same form.** -/
@[simp]
theorem lineBundleForm_pullback_inv [IsCommMonObj A] (h : IsUniformization e)
    (hL : e.ker = L.toAddSubgroup) (N : A.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left N] :
    h.lineBundleForm hL ((Scheme.Modules.pullback ι[A].left).obj N) = h.lineBundleForm hL N := by
  rw [h.lineBundleForm_pullback h hL hL ι[A] N (f := -LinearMap.id) fun l ↦ by simp]
  ext l m
  simp

end TauCeti.SchemePointTopology.IsUniformization
