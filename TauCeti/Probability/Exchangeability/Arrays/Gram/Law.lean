/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Exchangeability.Arrays.Basic

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.ProductMeasure

/-!
# The Gram array of a random measure

Let `G` be a random probability measure on a real inner product space `H`, given as a kernel from a
probability space `(Ω, P)` to `H`. Draw `ω` from `P` and then, given `ω`, an i.i.d. sequence
`x 0, x 1, …` from `G ω`. This file studies the law of the infinite array `⟪x i, x j⟫` of inner
products, `TauCeti.Probability.gramLaw P G`, as a measure on `ℕ × ℕ → ℝ`.

In spin glass theory `G` is the Gibbs measure of the model, the `x i` are replicas, and the array is
the array of their overlaps. By the Dovbysh–Sudakov theorem
(`TauCeti.Probability.exists_isMarkovKernel_eq_bind_map_gram`) the law of every jointly exchangeable
positive semidefinite array is of this form, up to an addition on the diagonal.

## Main definitions

* `TauCeti.Probability.gramLaw P G`: the law of the array `⟪x i, x j⟫`.

## Main results

* `TauCeti.Probability.fullyExchangeable_infinitePi_comp`: the sequence `x 0, x 1, …` is
  exchangeable.
* `TauCeti.Probability.jointlyExchangeable_gramLaw` and
  `TauCeti.Probability.ae_posSemidef_gramLaw`: the array is jointly exchangeable and almost surely
  positive semidefinite, hence symmetric.
* `TauCeti.Probability.ae_abs_le_gramLaw`: if `G ω` is carried by the ball of radius `C` for almost
  every `ω`, then the entries are almost surely at most `C ^ 2` in absolute value.
* `TauCeti.Probability.gramLaw_map`: the law for the image of a random measure under a map into `H`.
* `TauCeti.Probability.gramLaw_map_linearIsometry`: the law does not change when `G` is replaced by
  its image under a linear isometry.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 1.3, (1.74).
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace TauCeti.MeasureTheory.Measure
open scoped InnerProductSpace

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sequence which is i.i.d. given `ω`, with law `G ω`, is exchangeable. The measure `P` of `ω`
is arbitrary. -/
theorem fullyExchangeable_infinitePi_comp {α : Type*} [MeasurableSpace α] (P : Measure Ω)
    (G : Kernel Ω α) :
    FullyExchangeable (Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P) fun n x ↦ x n := by
  intro σ
  rw [pathLaw_def, Measure.map_id', Measure.map_comp _ _ (by fun_prop)]
  congr 2
  ext1 ω
  rw [Kernel.map_apply _ (by fun_prop), Kernel.infinitePi_apply]
  by_cases h : IsProbabilityMeasure (G ω)
  · exact (measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ G ω) σ.injective).map_eq
  · rw [infinitePi_of_not_isProbabilityMeasure fun h' ↦ h (h' 0), Measure.map_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- **The Gram law of a random measure.** Let `G` be a kernel whose values are probability measures
on a real inner product space `H`. Draw `ω` from `P` and, given `ω`, an i.i.d. sequence
`x 0, x 1, …` from `G ω`; then `gramLaw P G` is the law of the array `⟪x i, x j⟫`. -/
noncomputable def gramLaw (P : Measure Ω) (G : Kernel Ω H) : Measure (ℕ × ℕ → ℝ) :=
  (Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P).map fun x p ↦ ⟪x p.1, x p.2⟫_ℝ

theorem gramLaw_def (P : Measure Ω) (G : Kernel Ω H) :
    gramLaw P G = (Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P).map fun x p ↦ ⟪x p.1, x p.2⟫_ℝ :=
  (rfl)

instance isProbabilityMeasure_gramLaw (P : Measure Ω) [IsProbabilityMeasure P] (G : Kernel Ω H)
    [IsMarkovKernel G] : IsProbabilityMeasure (gramLaw P G) := by
  rw [gramLaw_def]
  infer_instance

variable [OpensMeasurableSpace H] [SecondCountableTopology H]

/-- The Gram law is the mixture over `ω` of the laws of the Gram arrays of i.i.d. samples of
`G ω`. -/
theorem gramLaw_eq_bind_map (P : Measure Ω) (G : Kernel Ω H) :
    gramLaw P G = P.bind fun ω ↦
      (Measure.infinitePi fun _ : ℕ ↦ G ω).map fun x p ↦ ⟪x p.1, x p.2⟫_ℝ := by
  have h : Measurable fun (x : ℕ → H) (p : ℕ × ℕ) ↦ ⟪x p.1, x p.2⟫_ℝ := by fun_prop
  rw [gramLaw_def, Measure.map_comp _ _ h]
  congr 1 with ω : 1
  rw [Kernel.map_apply _ h, Kernel.infinitePi_apply]

/-- **The Gram array of a random measure is jointly exchangeable.** -/
theorem jointlyExchangeable_gramLaw (P : Measure Ω) (G : Kernel Ω H) :
    JointlyExchangeable (gramLaw P G) fun p r ↦ r p := by
  rw [gramLaw_def, jointlyExchangeable_map_iff (fun p ↦ by fun_prop)]
  exact (fullyExchangeable_infinitePi_comp P G).jointlyExchangeable_pair
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (c := fun z ↦ ⟪z.1, z.2⟫_ℝ) (by fun_prop)

/-- **The Gram array of a random measure is almost surely positive semidefinite.** -/
theorem ae_posSemidef_gramLaw (P : Measure Ω) (G : Kernel Ω H) :
    ∀ᵐ r ∂gramLaw P G, (Matrix.of fun i j ↦ r (i, j)).PosSemidef :=
  (ae_map_iff (by fun_prop)
    (isClosed_setOfPred_posSemidef.preimage (by fun_prop)).measurableSet).2
    (.of_forall fun x ↦ Matrix.posSemidef_gram ℝ x)

/-- If almost every `G ω` is carried by the ball of radius `C`, then the entries of the Gram array
are almost surely at most `C ^ 2` in absolute value. -/
theorem ae_abs_le_gramLaw {P : Measure Ω} {G : Kernel Ω H} {C : ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, ‖x‖ ≤ C) : ∀ᵐ r ∂gramLaw P G, ∀ p, |r p| ≤ C ^ 2 := by
  have h : ∀ᵐ x ∂Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P, ∀ i, ‖x i‖ ≤ C := by
    refine Measure.ae_comp_of_ae_ae (by measurability) (hG.mono fun ω hω ↦ ?_)
    rw [Kernel.infinitePi_apply]
    by_cases hp : IsProbabilityMeasure (G ω)
    · exact ae_all_iff.2 fun i ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G ω) i).quasiMeasurePreserving.ae hω
    · rw [infinitePi_of_not_isProbabilityMeasure fun h' ↦ hp (h' 0), ae_zero]
      trivial
  refine (ae_map_iff (by fun_prop) (by measurability)).2 (h.mono fun x hx p ↦ ?_)
  rw [sq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hx _) (hx _) (norm_nonneg _) ((norm_nonneg _).trans (hx 0)))

/-- The Gram law of the image of a random measure `G` on any measurable space under a measurable map
`f` into `H`: the array has the entries `⟪f (x i), f (x j)⟫`, where `x` is the sample of `G`. -/
theorem gramLaw_map {α : Type*} [MeasurableSpace α] (P : Measure Ω) (G : Kernel Ω α) {f : α → H}
    (hf : Measurable f) : gramLaw P (G.map f) =
      (Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P).map fun x p ↦ ⟪f (x p.1), f (x p.2)⟫_ℝ := by
  have hf' : Measurable fun (x : ℕ → α) i ↦ f (x i) := by fun_prop
  rw [gramLaw_def, Kernel.infinitePi_map (fun _ ↦ G) fun _ ↦ f, ← Measure.map_comp _ _ hf',
    Measure.map_map (by fun_prop) hf']
  rfl

/-- **The Gram law is invariant under linear isometries.** If `U : H → H'` is a linear isometry,
then the image of the random measure `G` under `U` has the same Gram law as `G`. The space `H'`
need not be separable. -/
theorem gramLaw_map_linearIsometry {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [MeasurableSpace H'] [BorelSpace H'] (P : Measure Ω) (G : Kernel Ω H)
    (U : H →ₗᵢ[ℝ] H') : gramLaw P (G.map U) = gramLaw P G := by
  have hU : Measurable U := U.continuous.measurable
  have hU' : Measurable fun (x : ℕ → H) i ↦ U (x i) := by fun_prop
  have hmap : Kernel.infinitePi (fun _ : ℕ ↦ G.map U) ∘ₘ P =
      (Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P).map fun x i ↦ U (x i) := by
    rw [Kernel.infinitePi_map (fun _ ↦ G) fun _ ↦ U, Measure.map_comp _ _ hU']
  -- The samples lie in the closure of the range of `U`, which is separable.
  have hsep (i : ℕ) : AEStronglyMeasurable (fun x : ℕ → H' ↦ x i)
      (Kernel.infinitePi (fun _ : ℕ ↦ G.map U) ∘ₘ P) := by
    refine aestronglyMeasurable_iff_aemeasurable_separable.2
      ⟨(measurable_pi_apply i).aemeasurable, closure (range U),
        (isSeparable_range U.continuous).closure, ?_⟩
    rw [hmap, ae_map_iff hU'.aemeasurable (measurable_pi_apply i isClosed_closure.measurableSet)]
    exact .of_forall fun x ↦ subset_closure (mem_range_self _)
  have hgram : AEMeasurable (fun (x : ℕ → H') (p : ℕ × ℕ) ↦ ⟪x p.1, x p.2⟫_ℝ)
      ((Kernel.infinitePi (fun _ : ℕ ↦ G) ∘ₘ P).map fun x i ↦ U (x i)) := by
    rw [← hmap]
    exact AEMeasurable.of_eval fun p ↦ ((hsep p.1).inner (hsep p.2)).aemeasurable
  rw [gramLaw_def, gramLaw_def, hmap, hgram.map_map_of_aemeasurable hU'.aemeasurable]
  simp only [Function.comp_def, LinearIsometry.inner_map_map]

end TauCeti.Probability
