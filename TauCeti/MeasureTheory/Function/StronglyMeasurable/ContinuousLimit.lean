/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.StronglyMeasurable.MonotoneClass

/-!
# Borel functions as iterated pointwise limits of continuous functions

Let `α` be a space whose closed sets are approximated from outside by continuous functions, for
instance a pseudometrizable space, with its Borel σ-algebra, and let `E` be a real normed space.
The strongly measurable functions `α → E` are the smallest class of functions which contains the
continuous functions and is stable under pointwise limits of sequences: this is the theorem of
Lebesgue and Hausdorff that every Borel function belongs to some Baire class.

It is stated as an induction principle
(`MeasureTheory.StronglyMeasurable.induction_continuous_tendsto`): a property of functions which
holds for the continuous functions and is stable under pointwise limits of sequences of strongly
measurable functions holds for every strongly measurable function. Unlike
`MeasureTheory.StronglyMeasurable.induction_of_norm_le_of_isPiSystem`, the property is not asked to
be stable under sums, so the principle applies to identities which are not linear in the function,
such as formulas for `𝔼 exp(∫ f dN)`. The version
`MeasureTheory.StronglyMeasurable.induction_continuous_tendsto_of_eqOn_zero` keeps all the functions
involved zero on a closed set, when the given function vanishes on an open set around it.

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

/-- **Induction principle for Borel functions which vanish on an open set.** Let `G : α → E` be
strongly measurable and vanish on an open set `U`, and let `K ⊆ U` be closed. A property which
holds for the continuous functions vanishing on `K`, and which passes to the pointwise limit of
every sequence of strongly measurable functions vanishing on `K`, holds for `G`. -/
theorem induction_continuous_tendsto_of_eqOn_zero [NormalSpace α]
    [SecondCountableTopologyEither α E] {motive : (α → E) → Prop} {K U : Set α} (hK : IsClosed K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (continuous : ∀ f : α → E, Continuous f → EqOn f 0 K → motive f)
    (tendsto : ∀ (f : ℕ → α → E) (g : α → E), (∀ n, StronglyMeasurable (f n)) →
      (∀ n, EqOn (f n) 0 K) → (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) →
      motive g)
    {G : α → E} (hG : StronglyMeasurable G) (hG0 : EqOn G 0 U) : motive G := by
  -- Apply the principle to `f ↦ χ f`, where the continuous `χ` is `0` on `K` and `1` off `U`.
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKU)
  have hvan (f : α → E) : EqOn (fun x ↦ χ x • f x) 0 K := fun x hx ↦ by simp [hχ0 hx]
  have h : motive fun x ↦ χ x • G x :=
    induction_continuous_tendsto (motive := fun f ↦ motive fun x ↦ χ x • f x)
      (fun f hf ↦ continuous _ (χ.continuous.smul hf) (hvan f))
      (fun f g hf hlim ih ↦ tendsto _ _
        (fun n ↦ χ.continuous.stronglyMeasurable.smul (hf n)) (fun n ↦ hvan (f n))
        (fun x ↦ (hlim x).const_smul _) ih) hG
  convert h using 2 with x
  by_cases hx : x ∈ U
  · simp [hG0 hx]
  · simp [hχ1 hx]

end MeasureTheory.StronglyMeasurable
