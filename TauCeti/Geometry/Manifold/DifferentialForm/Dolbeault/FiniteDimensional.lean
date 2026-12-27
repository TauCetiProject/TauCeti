/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.Pullback

/-!
# Dolbeault cohomology of a compact complex manifold is finite dimensional

Let `M` be a compact manifold without boundary and `J` an almost complex structure on `M` with
vanishing Nijenhuis tensor. The operator `∂bar` on all smooth complex-valued forms is then an
elliptic complex, so its cohomology `ker ∂bar ⧸ range ∂bar` is finite dimensional in every degree
(`TauCeti.SmoothAlmostComplexStructure.finiteDimensional_ker_delBar_quotient_range`, and
`TauCeti.SmoothAlmostComplexStructure.finiteDimensional_ker_delBar_zero` in degree `0`).

If `M` is a compact complex manifold, a `∂bar`-closed form of type `(p,q)` which is `∂bar` of some
form `ψ` of degree `p + q - 1` is `∂bar` of the type-`(p,q-1)` component of `ψ`. So `H^{p,q}(M)`
embeds in the `∂bar`-cohomology of degree `p + q`, and **every Dolbeault cohomology space
`H^{p,q}(M)` is finite dimensional** (`TauCeti.finiteDimensional_dolbeaultCohomology`).

The elliptic theory is stated for manifolds with charts in `ℝⁿ`. The manifold is read in such
charts by composing its own charts with a real-linear isomorphism of the model space with `ℝⁿ`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (7.2).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.2 and Appendix A.
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification TauCeti.ComplexManifold

namespace TauCeti

/-- Let `f` be a linear map carrying `K` into `K'`, and let `π : K → Q` be a surjection killing the
`v ∈ K` with `f v ∈ S`. Then `Q` is a quotient of a subspace of `K' ⧸ (S ∩ K')`, so it is finite
dimensional when `K' ⧸ (S ∩ K')` is. -/
private theorem finiteDimensional_of_surjective_of_restrict {V V' Q : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup Q] [Module ℂ Q]
    {K : Submodule ℂ V} {K' : Submodule ℂ V'} (S : Submodule ℂ V')
    [FiniteDimensional ℂ (K' ⧸ S.comap K'.subtype)] (f : V →ₗ[ℂ] V') (hK : ∀ v ∈ K, f v ∈ K')
    {π : K →ₗ[ℂ] Q} (hπ : Function.Surjective π) (h : ∀ v : K, f v ∈ S → π v = 0) :
    FiniteDimensional ℂ Q := by
  let g : K →ₗ[ℂ] K' ⧸ S.comap K'.subtype := (S.comap K'.subtype).mkQ ∘ₗ f.restrict hK
  have hg : LinearMap.ker g ≤ LinearMap.ker π := fun v hv ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    exact h v hv
  have : FiniteDimensional ℂ (K ⧸ LinearMap.ker g) := g.quotKerEquivRange.symm.finiteDimensional
  refine Module.Finite.of_surjective ((LinearMap.ker g).liftQ π hg) fun q ↦ ?_
  obtain ⟨a, rfl⟩ := hπ q
  exact ⟨Submodule.Quotient.mk a, Submodule.liftQ_apply _ _ _⟩

namespace SmoothAlmostComplexStructure

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M)

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] (Φ : N ≃ₘ⟮I', I⟯ M) (l : ℕ)

/-- Pullback of complex-valued forms along a diffeomorphism `Φ`. -/
private def mpullbackEquiv : SmoothForm I M ℂ l ≃ₗ[ℂ] SmoothForm I' N ℂ l where
  toFun := SmoothForm.mpullback Φ Φ.contMDiff
  map_add' := map_add _
  map_smul' := SmoothForm.mpullback_smul Φ Φ.contMDiff
  invFun := SmoothForm.mpullback Φ.symm Φ.symm.contMDiff
  left_inv := SmoothForm.mpullback_symm_mpullback Φ
  right_inv := SmoothForm.mpullback_mpullback_symm Φ

/-- Pull complex-valued forms back along a diffeomorphism `Φ`, and read the result as sections of
the complexified form bundle. -/
private def pullbackSectionEquiv :
    SmoothForm I M ℂ l ≃ₗ[ℂ] Cₛ^∞⟮I'; Complexification (E' [⋀^Fin l]→L[ℝ] ℝ),
      fun x : N ↦ ℂ ⊗[ℝ] (TangentSpace I' x [⋀^Fin l]→L[ℝ] Bundle.Trivial N ℝ x)⟯ :=
  mpullbackEquiv Φ l ≪≫ₗ (complexifiedFormSectionEquiv I' N l).symm

/-- `TauCeti.SmoothAlmostComplexStructure.pullbackSectionEquiv` intertwines `∂bar` for `J` with
`∂bar` for `Φ^* J`. -/
private theorem delBarSection_pullbackSectionEquiv (φ : SmoothForm I M ℂ l) :
    (pullback Φ J).delBarSection l (pullbackSectionEquiv Φ l φ) =
      pullbackSectionEquiv Φ (l + 1) (J.delBar φ) := by
  apply (complexifiedFormSectionEquiv I' N (l + 1)).injective
  rw [complexifiedFormSectionEquiv_delBarSection, pullbackSectionEquiv, pullbackSectionEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact (mpullback_delBar _ Φ.contMDiff (isPseudoholomorphic_pullback Φ J) φ).symm

end Pullback

variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

variable (M I) in
/-- A compact manifold `M` without boundary is diffeomorphic to a compact manifold with charts in
`ℝⁿ`. -/
private theorem exists_diffeomorph_coordinateSpace :
    ∃ (n : ℕ) (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (CoordinateSpace n) N),
      T2Space N ∧ CompactSpace N ∧ IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N ∧
        Nonempty (N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), I⟯ M) := by
  let e : E ≃L[ℝ] CoordinateSpace (finrank ℝ E) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let _ := BoundarylessModel.interiorChartedSpace (I.transContinuousLinearEquiv e) (M := M)
  exact ⟨finrank ℝ E, BoundarylessModel (I.transContinuousLinearEquiv e) M, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv I e ∞).symm⟩⟩

-- Fix the scalar ring before searching for the group structure on the kernel; otherwise synthesis
-- for the quotient exceeds the default instance budget.
/-- The additive group of `∂bar`-closed forms, with complex coefficients fixed. -/
local instance kerDelBarAddCommGroup (k : ℕ) :
    AddCommGroup (LinearMap.ker (J.delBar (F := ℂ) (k := k))) :=
  Submodule.addCommGroup _

/-- **The cohomology of `∂bar` on smooth forms is finite dimensional.** Let `J` be an almost
complex structure with vanishing Nijenhuis tensor on a compact manifold `M` without boundary. Then
the quotient `ker ∂bar ⧸ range ∂bar` of smooth complex-valued `(k + 1)`-forms, of all types
together, is finite dimensional. -/
theorem finiteDimensional_ker_delBar_quotient_range (hJ : J.nijenhuis = 0) (k : ℕ) :
    FiniteDimensional ℂ (LinearMap.ker (J.delBar (F := ℂ) (k := k + 1)) ⧸
      (LinearMap.range (J.delBar (F := ℂ) (k := k))).comap
        (LinearMap.ker (J.delBar (F := ℂ) (k := k + 1))).subtype) := by
  obtain ⟨n, N, _, _, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_coordinateSpace M I
  have := (pullback Φ J).finiteDimensional_ker_delBarSection_quotient_range k
    ((nijenhuis_pullback_eq_zero_iff Φ J).2 hJ)
  refine finiteDimensional_of_surjective_of_restrict
    (K' := LinearMap.ker ((pullback Φ J).delBarSection (k + 1)))
    (LinearMap.range ((pullback Φ J).delBarSection k))
    (pullbackSectionEquiv Φ (k + 1)).toLinearMap (fun φ hφ ↦ ?_) (Submodule.mkQ_surjective _)
    fun φ hφ ↦ ?_
  · rw [LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, delBarSection_pullbackSectionEquiv,
      LinearMap.mem_ker.1 hφ, map_zero]
  · obtain ⟨σ, hσ⟩ := hφ
    obtain ⟨ψ, rfl⟩ := (pullbackSectionEquiv Φ k).surjective σ
    rw [delBarSection_pullbackSectionEquiv] at hσ
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨ψ, (pullbackSectionEquiv Φ (k + 1)).injective hσ⟩

/-- On a compact manifold without boundary, the smooth functions killed by the operator `∂bar` of
an almost complex structure form a finite-dimensional space. No integrability is needed. -/
theorem finiteDimensional_ker_delBar_zero :
    FiniteDimensional ℂ (LinearMap.ker (J.delBar (F := ℂ) (k := 0))) := by
  obtain ⟨n, N, _, _, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_coordinateSpace M I
  have := (pullback Φ J).finiteDimensional_ker_delBarSection_zero
  refine FiniteDimensional.of_injective ((pullbackSectionEquiv Φ 0).toLinearMap.restrict
    (q := LinearMap.ker ((pullback Φ J).delBarSection 0)) fun φ hφ ↦ ?_) fun φ ψ h ↦
      Subtype.ext ((pullbackSectionEquiv Φ 0).injective (congrArg Subtype.val h))
  rw [LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, delBarSection_pullbackSectionEquiv,
    LinearMap.mem_ker.1 hφ, map_zero]

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Dolbeault cohomology of a compact complex manifold is finite dimensional**: every
`H^{p,q}_∂bar(M)` of a compact complex manifold `M` is a finite-dimensional complex vector space. -/
theorem finiteDimensional_dolbeaultCohomology (p q : ℕ) :
    FiniteDimensional ℂ (dolbeaultCohomology E M ℂ p q) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  set J := ofComplexManifold E M
  have hJ : J.nijenhuis = 0 := nijenhuis_ofComplexManifold
  -- Forget the type of a closed form.
  have hK : ∀ φ ∈ Dolbeault.closedForms E M ℂ p q,
      (J.typeForms p q).subtype φ ∈ LinearMap.ker (J.delBar (F := ℂ) (k := p + q)) :=
    fun φ hφ ↦ (Dolbeault.mem_closedForms p q φ).1 hφ
  cases q with
  | succ q =>
    have := J.finiteDimensional_ker_delBar_quotient_range hJ (p + q)
    refine finiteDimensional_of_surjective_of_restrict
      (LinearMap.range (J.delBar (F := ℂ) (k := p + q))) _ hK
      (dolbeaultCohomology.mk_surjective p (q + 1)) fun φ hφ ↦ ?_
    obtain ⟨ψ, hψ⟩ := hφ
    -- If `φ = ∂bar ψ`, then `φ` is `∂bar` of the type-`(p,q)` component of `ψ`.
    refine (dolbeaultCohomology.mk_eq_zero_iff p (q + 1) φ).2
      ((Dolbeault.mem_exactForms_succ p q φ.val).2 ⟨⟨J.typeProjection p q ψ,
        (J.mem_typeForms p q _).2 (J.isOfType_typeProjection rfl ψ)⟩, ?_⟩)
    rw [← J.typeProjection_delBar, hψ]
    exact ((J.mem_typeForms p (q + 1) _).1 φ.val.property).typeProjection_self
  | zero =>
    cases p with
    | zero =>
      have := J.finiteDimensional_ker_delBar_zero
      refine finiteDimensional_of_surjective_of_restrict ⊥ _ hK
        (dolbeaultCohomology.mk_surjective 0 0) fun φ hφ ↦ ?_
      have hφ₀ : φ = 0 := Subtype.ext (Subtype.ext ((Submodule.mem_bot ℂ).1 hφ))
      rw [hφ₀, map_zero]
    | succ p =>
      have := J.finiteDimensional_ker_delBar_quotient_range hJ p
      refine finiteDimensional_of_surjective_of_restrict
        (LinearMap.range (J.delBar (F := ℂ) (k := p))) _ hK
        (dolbeaultCohomology.mk_surjective (p + 1) 0) fun φ hφ ↦ ?_
      obtain ⟨ψ, hψ⟩ := hφ
      -- `∂bar ψ` has no component of type `(p + 1, 0)`, so `φ = 0`.
      rw [dolbeaultCohomology.mk_eq_zero_iff, Dolbeault.exactForms_zero,
        Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero,
        ← ((J.mem_typeForms (p + 1) 0 _).1 φ.val.property).typeProjection_self]
      exact (congrArg _ hψ.symm).trans (J.typeProjection_zero_right_delBar_eq_zero (p + 1) ψ)

end TauCeti
