/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.MeasureTheory.Integral.Bochner.MeasurePreserving

/-!
# Conditional expectation as an average over symmetries

Let `σ i` be finitely many measure-preserving maps that keep a random variable `η`, such that the
images of two points of the same fibre of `η` agree up to a permutation of the indices. The elements
of a finite group that acts by measure-preserving maps are an example, if the fibres of `η` are the
orbits. Suppose also that a measurable map `r` picks a point of each fibre, `η (r (η x)) = η x`.
Then, for integrable `ξ`, the conditional expectation of `ξ` given `η` is the average of the
functions `ξ ∘ σ i`.

The average is constant on the fibres of `η`, but it need not be a measurable function of `η`,
because `ξ` is only integrable. With `r`, the average of a strongly measurable representative of `ξ`
is a measurable function of `η`: at `x` it is its value at `r (η x)`. It agrees almost everywhere
with the average of `ξ`.

## Main results

Both results are for a measurable `η` with such an `r`, a measure that is σ-finite on `σ(η)`, and an
integrable `ξ` with values in a Banach space.

* `MeasureTheory.condExp_comap_ae_eq_average`: for a nonempty finite family of measure-preserving
  maps `σ i` that keep `η`, such that points with the same value of `η` have the same images up to a
  permutation, `E[ξ | η]` is the average of the functions `ξ ∘ σ i`.
* `MeasureTheory.condExp_comap_ae_eq_half_smul_add`: the case of one measure-preserving map `τ`,
  when the fibres of `η` are the sets `{x, τ x}`; then `E[ξ | η] = (ξ + ξ ∘ τ) / 2`.
-/

public section

open Set

namespace MeasureTheory

variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} {η : Ω → S}
  {r : S → Ω} {ξ : Ω → E}

/-- **Conditional expectation as an average over symmetries.** Let `σ i` be a nonempty finite family
of measure-preserving maps with `η ∘ σ i = η`, such that the images of two points with the same
value of `η` agree up to a permutation of the indices. Let `r` be a measurable map with
`η (r (η x)) = η x`. Then `E[ξ | η]` is the average of the functions `ξ ∘ σ i`, for every integrable
`ξ`. -/
theorem condExp_comap_ae_eq_average {ι : Type*} [Fintype ι] [Nonempty ι] {σ : ι → Ω → Ω}
    (hη : Measurable η) [SigmaFinite (μ.trim hη.comap_le)]
    (hr : Measurable r) (hηr : ∀ x, η (r (η x)) = η x)
    (hσ : ∀ i, MeasurePreserving (σ i) μ μ) (hησ : ∀ i x, η (σ i x) = η x)
    (hfib : ∀ x y, η x = η y → ∃ e : Equiv.Perm ι, ∀ i, σ i x = σ (e i) y)
    (hξ : Integrable ξ μ) :
    μ[ξ | MeasurableSpace.comap η inferInstance] =ᵐ[μ]
      fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ (σ i x) := by
  -- pass to a strongly measurable version of `ξ`
  let ξ' := hξ.aestronglyMeasurable.mk ξ
  have hξ'm : StronglyMeasurable ξ' := hξ.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : ξ =ᵐ[μ] ξ' := hξ.aestronglyMeasurable.ae_eq_mk
  have hξ'i (i : ι) : Integrable (fun x ↦ ξ' (σ i x)) μ :=
    (hσ i).integrable_comp_of_integrable (hξ.congr hae)
  have hsum : Integrable (fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ' (σ i x)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hξ'i i).smul _
  have hm : StronglyMeasurable[MeasurableSpace.comap η inferInstance]
      fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ' (σ i x) := by
    -- the average at `x` is its value at the point `r (η x)` of the same fibre
    have hA : StronglyMeasurable fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, ξ' (σ i x) :=
      (Finset.stronglyMeasurable_fun_sum _
        fun i _ ↦ hξ'm.comp_measurable (hσ i).measurable).const_smul _
    convert (hA.comp_measurable hr).comp_measurable (comap_measurable η) using 2 with x
    obtain ⟨e, he⟩ := hfib x (r (η x)) (hηr x).symm
    simp only [he, Function.comp_apply, Equiv.sum_comp e fun i ↦ ξ' (σ i (r (η x)))]
  have key := ae_eq_condExp_of_forall_setIntegral_eq hη.comap_le (hξ.congr hae)
    (fun _ _ _ ↦ hsum.integrableOn) (fun A hA _ ↦ ?_) hm.aestronglyMeasurable
  · refine (condExp_congr_ae hae).trans (key.symm.trans ?_)
    filter_upwards [ae_all_iff.2 fun i ↦ (hσ i).quasiMeasurePreserving.ae hae] with x hx
    simp only [hx]
  -- each symmetry preserves the integral over an event of `σ(η)`
  obtain ⟨B, hB, rfl⟩ := hA
  have hint (i : ι) : ∫ x in η ⁻¹' B, ξ' (σ i x) ∂μ = ∫ x in η ⁻¹' B, ξ' x ∂μ := by
    simpa only [preimage_preimage, hησ] using
      (hσ i).setIntegral_preimage (hη hB) hξ'm.aestronglyMeasurable
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ (hξ'i i).integrableOn]
  simp only [hint, ← finsum_eq_sum_of_fintype, ← Nat.card_eq_fintype_card,
    TauCeti.inv_natCard_smul_finsum_const]

/-- If `τ` is a measure-preserving map, the fibres of `η` are the sets `{x, τ x}` and `r` is a
measurable map with `η (r (η x)) = η x`, then `E[ξ | η] = (ξ + ξ ∘ τ) / 2`. Such a `τ` is an
involution. -/
theorem condExp_comap_ae_eq_half_smul_add {τ : Ω → Ω} (hη : Measurable η)
    [SigmaFinite (μ.trim hη.comap_le)] (hr : Measurable r) (hηr : ∀ x, η (r (η x)) = η x)
    (hτ : MeasurePreserving τ μ μ)
    (hfib : ∀ x y, η x = η y ↔ x = y ∨ x = τ y) (hξ : Integrable ξ μ) :
    μ[ξ | MeasurableSpace.comap η inferInstance] =ᵐ[μ] fun x ↦ (2 : ℝ)⁻¹ • (ξ x + ξ (τ x)) := by
  have hinv (y : Ω) : τ (τ y) = y := by
    obtain h | h := (hfib y (τ y)).1 ((hfib _ _).2 (.inr rfl)).symm
    · rw [← h, ← h]
    · exact h.symm
  have h := condExp_comap_ae_eq_average (σ := fun b : Bool ↦ cond b τ id) hη hr hηr
    (by rintro (_ | _); exacts [.id μ, hτ])
    (by rintro (_ | _) x; exacts [rfl, (hfib _ _).2 (.inr rfl)]) (fun x y hxy ↦ ?_) hξ
  · refine h.trans (.of_forall fun x ↦ ?_)
    simp [add_comm]
  obtain rfl | rfl := (hfib x y).1 hxy
  · exact ⟨.refl _, fun _ ↦ rfl⟩
  · exact ⟨Equiv.swap true false, by rintro (_ | _); exacts [rfl, hinv y]⟩

end MeasureTheory
