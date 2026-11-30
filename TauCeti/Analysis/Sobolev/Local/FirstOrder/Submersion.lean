/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.LinearSurjection
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

/-!
# Pullback of first-order local Sobolev classes by submersions

Let `E₀` and `E` be finite-dimensional real normed spaces with additive Haar measures, `Ω ⊆ E` and
`Ω₀ ⊆ E₀` open, and `θ : E₀ → E` a `C¹` map on `Ω₀` with surjective derivative at every point of
`Ω₀` and `θ(Ω₀) ⊆ Ω`. Precomposition with `θ` maps `L^p_loc(Ω; F)` into `L^p_loc(Ω₀; F)`
(`TauCeti.MemLpLoc.comp_contDiffOn_of_surjective`) and `W^{1,p}_loc(Ω; F)` into
`W^{1,p}_loc(Ω₀; F)` (`TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective`), and the weak derivative is
`x ↦ Du(θ x) ∘ Dθ(x)` (by uniqueness of weak derivatives it agrees almost everywhere with every
other one). A submersion need not be injective or proper, and `E₀` and `E` may have different
dimensions.

The proof first treats linear maps. For the projection `Prod.fst : E₁ × E₂ → E₁`, the local `Lᵖ`
condition on a compact subset of `V × E₂` follows from the product of its two compact projections
and `MeasureTheory.MemLp.comp_fst` (`TauCeti.MemLpLoc.comp_fst`), and the weak derivative is
`TauCeti.HasWeakFDerivOn.comp_fst` (`TauCeti.MemW1pLoc.comp_fst`). A surjective linear map `A` is
the first coordinate of the linear equivalence `ContinuousLinearMap.linearCoord`
(`TauCeti.MemW1pLoc.comp_surjective`). For a submersion, with `A = Dθ(x₀)` and a linear section
`s` of `A`, the map `Ψ x = x + s (θ x - A x)` satisfies `A ∘ Ψ = θ` and `DΨ(x₀) = id`, so near `x₀`
it is a change of variables with invertible derivative and `u ∘ θ = (u ∘ A) ∘ Ψ`
(`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`). Membership is local
(`TauCeti.memW1pLoc_iff_locally`).

## Main results

* `TauCeti.MemLpLoc.comp_fst`, `TauCeti.MemW1pLoc.comp_fst`: pullback along the first projection.
* `TauCeti.MemLpLoc.comp_surjective`, `TauCeti.MemW1pLoc.comp_surjective`: pullback along a
  surjective linear map.
* `TauCeti.MemLpLoc.comp_contDiffOn_of_surjective`,
  `TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective`: pullback along a `C¹` submersion.
-/

public section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

/-! ### The first projection -/

section Fst

variable {X Y G : Type*} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [NormedAddCommGroup G]
  {μ : Measure X} {ν : Measure Y} [SFinite ν] [IsFiniteMeasureOnCompacts ν] {p : ℝ≥0∞}

/-- Local `Lᵖ` membership on `V` pulls back along the first projection to `V × Y`. -/
theorem MemLpLoc.comp_fst [SFinite μ] {f : X → G} {V : Set X} (hf : MemLpLoc p V f μ) :
    MemLpLoc p (Prod.fst ⁻¹' V) (fun x : X × Y ↦ f x.1) (μ.prod ν) := by
  refine memLpLoc_iff.2 fun k hkV hk ↦ ?_
  have hk₁ : IsCompact (Prod.fst '' k) := hk.image continuous_fst
  have hk₂ : IsCompact (Prod.snd '' k) := hk.image continuous_snd
  have : IsFiniteMeasure (ν.restrict (Prod.snd '' k)) :=
    isFiniteMeasure_restrict.2 hk₂.measure_lt_top.ne
  have h := (memLpLoc_iff.1 hf (Prod.fst '' k) (by rintro _ ⟨x, hx, rfl⟩; exact hkV hx)
    hk₁).comp_fst (ν.restrict (Prod.snd '' k))
  rw [Measure.prod_restrict] at h
  have hsub : k ⊆ (Prod.fst '' k) ×ˢ (Prod.snd '' k) := fun x hx ↦
    ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  exact h.mono_measure (Measure.restrict_mono hsub le_rfl)

end Fst

section Linear

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : E₁ → F}

/-- **Pullback along the first projection.** If `u` belongs to `W^{1,p}_loc(V; F)`, then
`(x₁, x₂) ↦ u x₁` belongs to `W^{1,p}_loc(V × E₂; F)`, with weak derivative
`(x₁, x₂) ↦ Du x₁ ∘ fst`. -/
theorem MemW1pLoc.comp_fst {μ₁ : Measure E₁} [μ₁.IsAddHaarMeasure] {μ₂ : Measure E₂}
    [μ₂.IsAddHaarMeasure] {V : Opens E₁} (hu : MemW1pLoc p V u μ₁) :
    MemW1pLoc p (Opens.comap (ContinuousMap.fst : C(E₁ × E₂, E₁)) V) (fun x ↦ u x.1)
      (μ₁.prod μ₂) := by
  obtain ⟨Du, hDu, hDup⟩ := hu.exists_hasWeakFDerivOn
  have hV : (Opens.comap (ContinuousMap.fst : C(E₁ × E₂, E₁)) V : Set (E₁ × E₂)) =
      Prod.fst ⁻¹' (V : Set E₁) := Opens.coe_comap _ _
  refine memW1pLoc_iff.2 ⟨hV ▸ hu.memLpLoc.comp_fst, _, hDu.comp_fst, ?_⟩
  rw [hV]
  exact (hDup.comp_fst (ν := μ₂)).clm_comp
    ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ F).flip (ContinuousLinearMap.fst ℝ E₁ E₂))

/-- **Pullback along a surjective linear map.** If `u` belongs to `W^{1,p}_loc(Ω; F)` and
`A : E₂ → E₁` is a surjective linear map, then `u ∘ A` belongs to `W^{1,p}_loc(A⁻¹ Ω; F)`, with
weak derivative `x ↦ Du(A x) ∘ A`. -/
theorem MemW1pLoc.comp_surjective {μ : Measure E₁} [μ.IsAddHaarMeasure] {ν : Measure E₂}
    [ν.IsAddHaarMeasure] {Ω : Opens E₁} (hu : MemW1pLoc p Ω u μ) {A : E₂ →L[ℝ] E₁}
    (hA : Function.Surjective A) :
    MemW1pLoc p (Opens.comap (A : C(E₂, E₁)) Ω) (u ∘ A) ν := by
  have hp := hu.comp_fst (μ₂ := (Measure.addHaar : Measure (A : E₂ →ₗ[ℝ] E₁).ker))
  have h := hp.comp_continuousLinearEquiv (μ := ν) (A.linearCoord hA)
    (U := Opens.comap (A : C(E₂, E₁)) Ω) fun x hx ↦ by simpa using hx
  convert h using 1
  ext x
  simp

omit [NormedSpace ℝ F] in
/-- **Local `Lᵖ` pullback along a surjective linear map.** If `u` is locally `Lᵖ` on `Ω` and
`A : E₂ → E₁` is a surjective linear map, then `u ∘ A` is locally `Lᵖ` on `A⁻¹ Ω`. -/
theorem MemLpLoc.comp_surjective {μ : Measure E₁} [μ.IsAddHaarMeasure] {ν : Measure E₂}
    [ν.IsAddHaarMeasure] {Ω : Set E₁} (hu : MemLpLoc p Ω u μ) {A : E₂ →L[ℝ] E₁}
    (hA : Function.Surjective A) : MemLpLoc p (A ⁻¹' Ω) (u ∘ A) ν := by
  have hp := hu.comp_fst (ν := (Measure.addHaar : Measure (A : E₂ →ₗ[ℝ] E₁).ker))
  have h := ((A.linearCoord hA).memLpLoc_comp_right_iff ν
    (μ.prod (Measure.addHaar : Measure (A : E₂ →ₗ[ℝ] E₁).ker))).2 hp
  convert h using 1
  · ext x
    simp
  · ext x
    simp

end Linear

/-! ### Submersions -/

section Submersion

variable {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {μ₀ : Measure E₀} [μ₀.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : E → F}

omit [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace E] [BorelSpace E] in
/-- **Straightening a submersion.** Near a point `x₀` of an open set on which `θ` is `C¹` with
surjective derivative, `θ = A ∘ Ψ` for the surjective linear map `A = Dθ(x₀)` and a `C¹` map `Ψ`
with invertible derivative, namely `Ψ x = x + s (θ x - A x)` for a linear section `s` of `A`. -/
private theorem exists_straightening {Ω₀ : Opens E₀} {θ : E₀ → E} (hθ : ContDiffOn ℝ 1 θ Ω₀)
    {x₀ : E₀} (hx₀ : x₀ ∈ Ω₀) (hA : Function.Surjective (fderiv ℝ θ x₀)) :
    ∃ Ω₁ : Opens E₀, x₀ ∈ Ω₁ ∧ Ω₁ ≤ Ω₀ ∧ ∃ Ψ : E₀ → E₀, ContDiffOn ℝ 1 Ψ Ω₁ ∧
      (∀ x ∈ (Ω₁ : Set E₀), (fderiv ℝ Ψ x).det ≠ 0) ∧ ∀ x, fderiv ℝ θ x₀ (Ψ x) = θ x := by
  set A := fderiv ℝ θ x₀
  set s := A.linearSection hA
  set Ψ : E₀ → E₀ := fun x ↦ x + s (θ x - A x)
  have hAΨ (x : E₀) : A (Ψ x) = θ x := by
    have h := A.apply_linearSection hA (θ x - A x)
    simp only [Ψ, map_add, s, h]
    abel
  have hΨ : ContDiffOn ℝ 1 Ψ Ω₀ :=
    contDiffOn_id.add (s.contDiff.comp_contDiffOn (hθ.sub A.contDiff.contDiffOn))
  have hdΨ : ∀ x ∈ (Ω₀ : Set E₀), fderiv ℝ Ψ x =
      ContinuousLinearMap.id ℝ E₀ + s.comp (fderiv ℝ θ x - A) := fun x hx ↦ by
    have hθx : DifferentiableAt ℝ θ x :=
      (hθ.differentiableOn one_ne_zero x hx).differentiableAt (Ω₀.isOpen.mem_nhds hx)
    exact ((hasFDerivAt_id x).add
      (s.hasFDerivAt.comp x (hθx.hasFDerivAt.sub A.hasFDerivAt))).fderiv
  have hcont : ContinuousOn (fun x ↦ (fderiv ℝ Ψ x).det) Ω₀ :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΨ.continuousOn_fderiv_of_isOpen Ω₀.isOpen le_rfl)
  refine ⟨⟨Ω₀ ∩ (fun x ↦ (fderiv ℝ Ψ x).det) ⁻¹' {0}ᶜ,
    hcont.isOpen_inter_preimage Ω₀.isOpen isOpen_compl_singleton⟩, ⟨hx₀, ?_⟩,
    fun x hx ↦ hx.1, Ψ, hΨ.mono inter_subset_left, fun x hx ↦ hx.2, hAΨ⟩
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, hdΨ x₀ hx₀, A, sub_self,
    ContinuousLinearMap.comp_zero, add_zero]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact one_ne_zero

omit [NormedSpace ℝ F] in
/-- **Local `Lᵖ` pullback by a `C¹` submersion.** If `u` is locally `Lᵖ` on `Ω` and `θ` is `C¹` on
an open set `Ω₀`, with surjective derivative at every point of `Ω₀`, and maps `Ω₀` into `Ω`, then
`u ∘ θ` is locally `Lᵖ` on `Ω₀`. -/
theorem MemLpLoc.comp_contDiffOn_of_surjective {Ω : Set E} {Ω₀ : Opens E₀} {θ : E₀ → E}
    (hu : MemLpLoc p Ω u μ) (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    MemLpLoc p (Ω₀ : Set E₀) (fun x ↦ u (θ x)) μ₀ := by
  refine memLpLoc_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ := exists_straightening hθ hx₀ (hsurj x₀ hx₀)
  refine ⟨Ω₁, mem_nhdsWithin_of_mem_nhds (Ω₁.isOpen.mem_nhds hx₀₁), ?_⟩
  have hv := (hu.comp_surjective (ν := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo Ω₁.isOpen hΨ
    hdet subset_rfl fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  simpa only [Function.comp_apply, hAΨ] using hv

/-- **Pullback by a `C¹` submersion.** If `u` belongs to `W^{1,p}_loc(Ω; F)` and `θ` is `C¹` on an
open set `Ω₀`, with surjective derivative at every point of `Ω₀`, and maps `Ω₀` into `Ω`, then
`u ∘ θ` belongs to `W^{1,p}_loc(Ω₀; F)`. The map `θ` need not be injective or proper, and the
dimensions of source and target may differ. -/
theorem MemW1pLoc.comp_contDiffOn_of_surjective {Ω : Opens E} {Ω₀ : Opens E₀} {θ : E₀ → E}
    (hu : MemW1pLoc p Ω u μ) (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    MemW1pLoc p Ω₀ (fun x ↦ u (θ x)) μ₀ := by
  have : CompleteSpace F := hu.completeSpace
  refine memW1pLoc_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ := exists_straightening hθ hx₀ (hsurj x₀ hx₀)
  refine ⟨Ω₁, hx₀₁, hΩ₁, ?_⟩
  have hv := (hu.comp_surjective (ν := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo
    (Ω' := Ω₁) hΨ hdet fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  simpa only [Function.comp_apply, hAΨ] using hv

end Submersion

end TauCeti
