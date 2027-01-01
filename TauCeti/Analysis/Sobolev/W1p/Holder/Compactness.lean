/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.BoundedContinuous
public import TauCeti.Analysis.Sobolev.W1p.Holder.Embedding
import TauCeti.Analysis.Holder.Inclusion

/-!
# Hölder compactness and continuous representatives on extension domains

Let `Ω` be an open set in a finite-dimensional real inner product space `F` of dimension `n`, with
an additive Haar measure, and let `X : W^{1,p}(Ω) → W^{1,p}(F)` be a bounded linear extension
operator, a right inverse of restriction to `Ω`. For `n < p < ∞` Morrey's embedding
`TauCeti.W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id` gives a bounded linear map
`W^{1,p}(Ω) → C^{0,1-n/p}(closure Ω)`, and at `p = ∞`
`TauCeti.W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id` gives one into
`C^{0,1}(closure Ω)`. This file draws the two consequences that hold uniformly in `n < p ≤ ∞`.

* When `closure Ω` is compact, composing with the compact inclusion of Hölder spaces gives a
  compact operator `W^{1,p}(Ω) → C^{0,β}(closure Ω)` for every `β < 1 - n/p`, that is, every
  `β < 1` at `p = ∞`.
* Every `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function continuous on
  `closure Ω`.

Bounded Lipschitz domains carry such extension operators; the results there are in
`TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey`.

## Main declarations

* `TauCeti.W1p.exists_isCompactOperator_holder_of_restrictL_comp_eq_id`: the compact embedding
  into `C^{0,β}(closure Ω)` for `β < 1 - n/p`, when `closure Ω` is compact.
* `TauCeti.W1p.exists_continuousOn_closure_ae_eq_of_restrictL_comp_eq_id`: a representative
  continuous on `closure Ω`, for `n < p ≤ ∞`.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorems 4.12, Part II, and 6.3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

section Representative

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]
  {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : ℝ≥0}

/-- A bounded linear map into `C^{0,γ}(closure Ω)` whose values agree almost everywhere on `Ω`
with those of `W1p.value` gives a compact operator into `C^{0,β}(closure Ω)` for every `β < γ`,
when `closure Ω` is compact. -/
private theorem W1p.exists_isCompactOperator_holder_of_ae_eq
    (hc : IsCompact (closure (Ω : Set F)))
    {T : W1p mu Ω p →L[ℝ] HolderSpace γ (closure (Ω : Set F)) ℝ}
    (hT : ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x)
    {β : ℝ≥0} (hβ : β < γ) :
    ∃ T : W1p mu Ω p →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  have : CompactSpace (closure (Ω : Set F)) := isCompact_iff_compactSpace.1 hc
  refine ⟨(HolderSpace.inclusionL hβ.le).comp T,
    (HolderSpace.isCompactOperator_inclusionL hβ).comp_clm T, fun u => ?_⟩
  filter_upwards [hT u] with x hx hxΩ
  rw [ContinuousLinearMap.comp_apply, HolderSpace.inclusionL_apply, hx hxΩ]

/-- A bounded linear map into `C^{0,γ}(closure Ω)` whose values agree almost everywhere on `Ω`
with those of `W1p.value` gives every `u ∈ W^{1,p}(Ω)` a representative continuous on
`closure Ω`. -/
private theorem W1p.exists_continuousOn_closure_ae_eq_of_ae_eq
    {T : W1p mu Ω p →L[ℝ] HolderSpace γ (closure (Ω : Set F)) ℝ}
    (hT : ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x)
    (u : W1p mu Ω p) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  classical
  refine ⟨fun x => if hx : x ∈ closure (Ω : Set F) then T u ⟨x, hx⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert (T u).continuous using 1
    ext x
    exact dite_eq_left x.property
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [hT u] with x hx hxΩ
    rw [dite_eq_left (subset_closure hxΩ)]
    exact (hx hxΩ).symm

variable [FiniteDimensional ℝ F] {X : W1p mu Ω p →L[ℝ] W1p mu (⊤ : Opens F) p}

/-- **Hölder compactness on an extension domain.** If `closure Ω` is compact and
`X : W^{1,p}(Ω) → W^{1,p}(F)` is a bounded linear extension operator, then for every `β < 1 - n/p`
the Hölder representative gives a compact operator `W^{1,p}(Ω) → C^{0,β}(closure Ω)`. At `p = ∞`
the bound on `β` reads `β < 1`. -/
theorem W1p.exists_isCompactOperator_holder_of_restrictL_comp_eq_id
    (hc : IsCompact (closure (Ω : Set F)))
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω p))
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < 1 - finrank ℝ F / p) :
    ∃ T : W1p mu Ω p →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨S, -, hS⟩ := W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id hX
    exact W1p.exists_isCompactOperator_holder_of_ae_eq hc hS (by simpa using hβ)
  · lift p to ℝ≥0 using hp_top
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact absurd (Fact.out : (1 : ℝ≥0∞) ≤ (0 : ℝ≥0)) (by simp)
    have hβ' : β < 1 - finrank ℝ F / p := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_div hp0] at hβ
      exact_mod_cast hβ
    have hp : (finrank ℝ F : ℝ≥0) < p :=
      (div_lt_one (pos_of_ne_zero hp0)).1 (tsub_pos_iff_lt.1 (zero_le.trans_lt hβ'))
    obtain ⟨S, -, hS⟩ := W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id hp hX
    exact W1p.exists_isCompactOperator_holder_of_ae_eq hc hS hβ'

/-- **Continuous representatives on an extension domain.** If `n < p ≤ ∞` and
`X : W^{1,p}(Ω) → W^{1,p}(F)` is a bounded linear extension operator, then every `u ∈ W^{1,p}(Ω)`
has a representative continuous on `closure Ω`. -/
theorem W1p.exists_continuousOn_closure_ae_eq_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω p))
    (hp : (finrank ℝ F : ℝ≥0∞) < p) (u : W1p mu Ω p) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨S, -, hS⟩ := W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id hX
    exact W1p.exists_continuousOn_closure_ae_eq_of_ae_eq hS u
  · lift p to ℝ≥0 using hp_top
    obtain ⟨S, -, hS⟩ :=
      W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id (by exact_mod_cast hp) hX
    exact W1p.exists_continuousOn_closure_ae_eq_of_ae_eq hS u

end Representative

end TauCeti

end
