/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Function.StronglyMeasurable.MonotoneClass

/-!
# Borel functions as iterated pointwise limits of continuous functions

Let `α` be a space whose closed sets are approximated from outside by continuous functions, for
instance a pseudometrizable space, with its Borel σ-algebra, and let `E` be a real normed space.
Suppose that `α` or `E` is second countable, so that continuous functions `α → E` are strongly
measurable. Then the strongly measurable functions `α → E` are the smallest class of functions which
contains the continuous functions and is stable under pointwise limits of sequences: this is the
theorem of Lebesgue and Hausdorff that every strongly measurable function belongs to some Baire
class.

It is stated as an induction principle
(`MeasureTheory.StronglyMeasurable.induction_continuous_tendsto`): a property of functions which
holds for the continuous functions and is stable under pointwise limits of sequences of strongly
measurable functions holds for every strongly measurable function. Unlike
`MeasureTheory.StronglyMeasurable.induction_of_norm_le_of_isPiSystem`, the property is not asked to
be stable under sums, so the principle applies to identities which are not linear in the function,
such as formulas for `𝔼 exp(∫ f dN)`. The version
`MeasureTheory.StronglyMeasurable.induction_continuous_tendsto_of_eqOn_zero` keeps all the functions
involved zero on a closed set, when the given function vanishes there.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 11.6.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.StronglyMeasurable

variable {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]

/-- The smallest class of functions containing the continuous ones and stable under pointwise
limits of sequences. -/
private inductive IsIteratedLimit : (α → E) → Prop
  | continuous (f : α → E) : Continuous f → IsIteratedLimit f
  | tendsto (f : ℕ → α → E) (g : α → E) : (∀ n, IsIteratedLimit (f n)) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → IsIteratedLimit g

private theorem IsIteratedLimit.add {f g : α → E} (hf : IsIteratedLimit f)
    (hg : IsIteratedLimit g) : IsIteratedLimit (f + g) := by
  induction hg with
  | continuous g hg =>
    induction hf with
    | continuous f hf => exact .continuous _ (hf.add hg)
    | tendsto f f' _ hlim ih => exact .tendsto _ _ ih fun x ↦ (hlim x).add_const _
  | tendsto g g' _ hlim ih => exact .tendsto _ _ ih fun x ↦ (hlim x).const_add _

variable [HasOuterApproxClosed α] [NormedSpace ℝ E]

private theorem isIteratedLimit_indicator_of_isClosed {s : Set α} (hs : IsClosed s) (c : E) :
    IsIteratedLimit (s.indicator fun _ ↦ c) := by
  refine .tendsto (fun n x ↦ (hs.apprSeq n x : ℝ) • c) _
    (fun n ↦ .continuous _ (by fun_prop)) fun x ↦ ?_
  have h := (NNReal.tendsto_coe.2
    (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hs) x)).smul_const c
  by_cases hx : x ∈ s <;> simpa [hx] using h

variable [MeasurableSpace α] [BorelSpace α]

private theorem isIteratedLimit {f : α → E} (hf : StronglyMeasurable f) : IsIteratedLimit f := by
  refine .tendsto (fun n ↦ hf.approx n) f (fun n ↦ ?_) hf.tendsto_approx
  obtain ⟨C, hC⟩ := (hf.approx n).exists_forall_norm_le
  refine induction_of_norm_le_of_isPiSystem (𝒞 := {s : Set α | IsClosed s})
    (‹BorelSpace α›.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (fun c ↦ .continuous _ continuous_const)
    (fun s hs c ↦ isIteratedLimit_indicator_of_isClosed hs c)
    (fun _ _ _ _ _ _ hf hg ↦ hf.add hg) (fun f g _ _ _ hlim hf ↦ .tendsto f g hf hlim)
    (hf.approx n).stronglyMeasurable hC

/-- **Induction principle for Borel functions.** A property of functions `α → E` which holds for
the continuous functions, and which passes to the pointwise limit of every sequence of strongly
measurable functions, holds for every strongly measurable function. -/
theorem induction_continuous_tendsto [SecondCountableTopologyEither α E]
    {motive : (α → E) → Prop} (continuous : ∀ f : α → E, Continuous f → motive f)
    (tendsto : ∀ (f : ℕ → α → E) (g : α → E), (∀ n, StronglyMeasurable (f n)) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) → motive g)
    {f : α → E} (hf : StronglyMeasurable f) : motive f := by
  suffices h : ∀ f : α → E, IsIteratedLimit f → StronglyMeasurable f ∧ motive f from
    (h f (isIteratedLimit hf)).2
  intro f hf
  induction hf with
  | continuous f hf => exact ⟨hf.stronglyMeasurable, continuous f hf⟩
  | tendsto f g _ hlim ih =>
    exact ⟨stronglyMeasurable_of_tendsto atTop (fun n ↦ (ih n).1) (tendsto_pi_nhds.2 hlim),
      tendsto f g (fun n ↦ (ih n).1) hlim fun n ↦ (ih n).2⟩

/-- **Induction principle for Borel functions which vanish on a closed set.** Let `G : α → E` be
strongly measurable and vanish on a closed set `K`. A property which holds for the continuous
functions vanishing on `K`, and which passes to the pointwise limit of every sequence of strongly
measurable functions vanishing on `K`, holds for `G`. -/
theorem induction_continuous_tendsto_of_eqOn_zero [SecondCountableTopologyEither α E]
    {motive : (α → E) → Prop} {K : Set α} (hK : IsClosed K)
    (continuous : ∀ f : α → E, Continuous f → EqOn f 0 K → motive f)
    (tendsto : ∀ (f : ℕ → α → E) (g : α → E), (∀ n, StronglyMeasurable (f n)) →
      (∀ n, EqOn (f n) 0 K) → (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) →
      motive g)
    {G : α → E} (hG : StronglyMeasurable G) (hG0 : EqOn G 0 K) : motive G := by
  -- Apply the principle to `f ↦ 1_{Kᶜ} f`.
  have hvan (f : α → E) : EqOn (Kᶜ.indicator f) 0 K := fun x hx ↦ by simp [hx]
  have h : motive (Kᶜ.indicator G) := by
    refine induction_continuous_tendsto (motive := fun f ↦ motive (Kᶜ.indicator f))
      (fun f hf ↦ ?_) (fun f g hf hlim ih ↦ tendsto _ _
        (fun n ↦ (hf n).indicator hK.measurableSet.compl) (fun n ↦ hvan (f n)) (fun x ↦ ?_) ih) hG
    · -- For a continuous `f`, `1_{Kᶜ} f` is the limit of the continuous functions `(1 - χ n) f`,
      -- where `χ n` is continuous, equal to `1` on `K`, and tends to `1_K`.
      have hc (n : ℕ) : Continuous fun x ↦ (1 - (hK.apprSeq n x : ℝ)) • f x := by fun_prop
      have h0 (n : ℕ) : EqOn (fun x ↦ (1 - (hK.apprSeq n x : ℝ)) • f x) 0 K := fun x hx ↦ by
        simp [HasOuterApproxClosed.apprSeq_apply_eq_one hK n hx]
      refine tendsto _ _ (fun n ↦ (hc n).stronglyMeasurable) h0 (fun x ↦ ?_)
        fun n ↦ continuous _ (hc n) (h0 n)
      have h := ((NNReal.tendsto_coe.2 (tendsto_pi_nhds.1
        (HasOuterApproxClosed.tendsto_apprSeq hK) x)).const_sub 1).smul_const (f x)
      by_cases hx : x ∈ K <;> simpa [hx] using h
    · by_cases hx : x ∈ K
      · simp [hx]
      · simpa [hx] using hlim x
  have hsupp : Function.support G ⊆ Kᶜ := fun x hx hxK ↦ hx (hG0 hxK)
  rwa [indicator_eq_self.2 hsupp] at h

end MeasureTheory.StronglyMeasurable
