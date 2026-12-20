/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Marking

/-!
# The Boolean model by independent marking

Let `X n`, `n < κ`, be an enumeration of a Poisson process with intensity `Λ`, and let `G n` be
independent marks with common law `Q`, independent of the enumeration `(κ, X)`. Then the pairs
`(X n, G n)`, `n < κ`, form a Poisson process with intensity `Λ ⊗ Q`. For stationary germs in `ℝ^d`
and nonempty compact grains with finite mean parallel volumes this process is a Boolean model.

The proof conditions on the enumeration: given `(κ, X)`, the law of the germ-grain measure is the
independent marking of the occurrences `X n`, `n < κ`, to which the Poisson marking theorem
`TauCeti.Probability.IsPoissonRandomMeasure.bind_optionalTupleMarking` applies.

## Main results

* `TauCeti.measurable_germGrainMeasure`: the germ-grain measure of a measurable enumeration is
  measurable.
* `TauCeti.measurable_count_of_measurable_sum_dirac`: the count of an enumerated random measure is
  measurable, so this is not a hypothesis of the theorems below.
* `TauCeti.isPoissonRandomMeasure_germGrainMeasure`: independent marking of an enumerated Poisson
  process, for germs and marks in arbitrary measurable spaces.
* `TauCeti.isBooleanModel_of_iIndep`: stationary Poisson germs and independent identically
  distributed grains, independent of the germs, form a Boolean model. Independence is stated as a
  product form of the joint law.
* `TauCeti.isBooleanModel_of_indepFun`: the same with independence stated by `IndepFun` and
  `iIndepFun`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  (9.3)–(9.4), p. 379.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 5.6 and Definition 17.1.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal Pointwise

namespace TauCeti

section Marking

variable {Ω E M : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace M]
  {P : Measure Ω} {κ : Ω → ℕ∞} {X : Ω → ℕ → E} {G : Ω → ℕ → M}

/-- The germ-grain measure is a random measure when the count, the germs and the grains are
measurable. -/
@[fun_prop]
theorem measurable_germGrainMeasure (hκ : Measurable κ) (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n) : Measurable (germGrainMeasure κ X G) := by
  simp only [funext (germGrainMeasure_def κ X G)]
  refine Measure.measurable_sum.comp (Measurable.of_eval fun n ↦ ?_)
  exact Measurable.ite (hκ (MeasurableSet.of_discrete (s := Ioi (n : ℕ∞))))
    (Measure.measurable_dirac.comp ((hX n).prodMk (hG n))) measurable_const

/-- The count of an enumeration is measurable when the sum of the Dirac measures at the enumerated
points is a random measure, since the count is the total mass of that sum. -/
theorem measurable_count_of_measurable_sum_dirac (h : Measurable fun ω ↦
    Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0) :
    Measurable κ := by
  have hcard (k : ℕ∞) : {n : ℕ | (n : ℕ∞) < k}.encard = k := by
    induction k with
    | top => simp
    | coe k => simpa [Iio_def] using Set.encard_coe_eq_coe_finsetCard (Finset.range k)
  have hmass (ω : Ω) : (Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n)
      else 0) univ = (κ ω : ℝ≥0∞) := by
    rw [Measure.sum_apply _ .univ, ← hcard (κ ω), ← ENNReal.tsum_set_one,
      tsum_subtype _ fun _ ↦ (1 : ℝ≥0∞), hcard]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : (n : ℕ∞) < κ ω <;> simp [hn]
  have hκ : Measurable fun ω ↦ (κ ω : ℝ≥0∞) := by
    simpa only [Function.comp_def, hmass] using (Measure.measurable_coe .univ).comp h
  refine measurable_to_countable' fun k ↦ ?_
  simpa [preimage, ENat.toENNReal_inj] using hκ (measurableSet_singleton (k : ℝ≥0∞))

/-- For a fixed enumeration of germs, independent marks with law `Q` give the germ-grain measure
the law of the independent marking of the germs that are present. -/
private theorem map_infinitePi_germGrainMeasure (Q : Measure M) [IsProbabilityMeasure Q] (k : ℕ∞)
    (x : ℕ → E) :
    (Measure.infinitePi fun _ : ℕ ↦ Q).map (germGrainMeasure (fun _ ↦ k) (fun _ ↦ x) id) =
      (Kernel.const E Q).optionalTupleMarking ℕ
        fun n ↦ if (n : ℕ∞) < k then some (x n) else none := by
  -- the marked occurrence with index `n`, as a function of its mark
  let f (n : ℕ) (m : M) : Measure (E × M) := if (n : ℕ∞) < k then Measure.dirac (x n, m) else 0
  have hf (n : ℕ) : Measurable (f n) :=
    Measurable.ite (MeasurableSet.const _) (Measure.measurable_dirac.comp measurable_prodMk_left)
      measurable_const
  have hmark (n : ℕ) : (Kernel.const E Q).optionalMark
      (if (n : ℕ∞) < k then some (x n) else none) = Q.map (f n) := by
    by_cases hn : (n : ℕ∞) < k
    · simp only [f, hn, ite_true, Kernel.optionalMark_some, Kernel.prod_apply, Kernel.id_apply,
        Kernel.const_apply, Measure.dirac_prod]
      exact Measure.map_map Measure.measurable_dirac measurable_prodMk_left
    · simp [f, hn]
  rw [Kernel.optionalTupleMarking_apply]
  simp only [hmark]
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ Q) hf,
    Measure.map_map Measure.measurable_sum (by fun_prop)]
  congr 1
  funext g
  simp [germGrainMeasure_def, f]

/-- **Independent marking of an enumerated Poisson process.** If the germs `X n`, `n < κ`, form a
Poisson random measure with intensity `Λ`, and the sequence `G` of marks is independent of
`(κ, X)` and has independent entries with law `Q`, then the germ-grain measure is a Poisson
random measure with intensity `Λ ⊗ Q`. No finiteness of `Λ` is assumed: the intensity of an
enumerated point process is s-finite. -/
theorem isPoissonRandomMeasure_germGrainMeasure {Λ : Measure E} {Q : Measure M}
    [IsProbabilityMeasure Q] (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n)
    (hN : IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0) Λ)
    (hind : P.map (fun ω ↦ ((κ ω, X ω), G ω)) =
      (P.map fun ω ↦ (κ ω, X ω)).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) :
    IsPoissonRandomMeasure P (germGrainMeasure κ X G) (Λ.prod Q) := by
  have hκ : Measurable κ := measurable_count_of_measurable_sum_dirac hN.measurable
  -- the intensity of an enumerated point process is s-finite
  have : SFinite Λ := by
    have := hN.isProbabilityMeasure
    rw [← hN.intensity_eq, Measure.intensity_sum_ite_dirac hκ hX]
    infer_instance
  let e (ω : Ω) (n : ℕ) : Option E := if (n : ℕ∞) < κ ω then some (X ω n) else none
  have he : Measurable e := Measurable.of_eval fun n ↦
    Measurable.ite (hκ (MeasurableSet.of_discrete (s := Ioi (n : ℕ∞))))
      (Option.measurable_some.comp (hX n)) measurable_const
  have hmarked := hN.bind_optionalTupleMarking (Kernel.const E Q) (e := e) he.aemeasurable
    (ae_of_all _ fun ω ↦ congrArg Measure.sum (funext fun n ↦ by dsimp only [e]; split_ifs <;> rfl))
  rw [Measure.compProd_const] at hmarked
  have hgerm : Measurable fun ω ↦ (κ ω, X ω) := hκ.prodMk (Measurable.of_eval hX)
  -- the germ-grain measure as a function of the enumeration and the marks
  let F (p : (ℕ∞ × (ℕ → E)) × (ℕ → M)) : Measure (E × M) :=
    germGrainMeasure (fun q : (ℕ∞ × (ℕ → E)) × (ℕ → M) ↦ q.1.1) (fun q ↦ q.1.2) Prod.snd p
  have hF : Measurable F := by
    refine measurable_germGrainMeasure ?_ ?_ ?_ <;> fun_prop
  have hmeas := measurable_germGrainMeasure hκ hX hG
  refine hmarked.of_identDistrib hmeas ⟨measurable_id.aemeasurable, hmeas.aemeasurable, ?_⟩
  have hFG : germGrainMeasure κ X G = F ∘ fun ω ↦ ((κ ω, X ω), G ω) := by
    funext ω
    simp [F, germGrainMeasure_def]
  have hmark : Measurable fun ω ↦ (Kernel.const E Q).optionalTupleMarking ℕ (e ω) :=
    ((Kernel.const E Q).optionalTupleMarking ℕ).measurable.comp he
  rw [Measure.map_id, hFG, ← Measure.map_map hF (hgerm.prodMk (Measurable.of_eval hG)), hind]
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs),
    lintegral_map (measurable_measure_prodMk_left (hF hs)) hgerm,
    Measure.bind_apply hs hmark.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [← map_infinitePi_germGrainMeasure Q (κ ω) (X ω), Measure.map_apply ?_ hs]
  · congr 1
    ext g
    simp [F, germGrainMeasure_def]
  · refine measurable_germGrainMeasure ?_ ?_ ?_ <;> fun_prop

end Marking

section Model

attribute [local instance] TauCeti.compactsMeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- **The Boolean model by independent marking.** Stationary Poisson germs with intensity `γ` and
independent grains with common law `Q`, independent of the germs, form a Boolean model when the
mean parallel volumes of the grains are finite. Independence is the product form of the joint law
of the enumerated germs and the sequence of grains. -/
theorem isBooleanModel_of_iIndep [IsProbabilityMeasure Q] (hγ : 0 < γ)
    (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n)
    (hN : IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0)
      (ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hind : P.map (fun ω ↦ ((κ ω, X ω), G ω)) =
      (P.map fun ω ↦ (κ ω, X ω)).prod (Measure.infinitePi fun _ : ℕ ↦ Q))
    (hQ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q < ∞) :
    IsBooleanModel P κ X G γ Q where
  intensity_pos := hγ
  isProbabilityMeasure_grain := inferInstance
  measurable_count := measurable_count_of_measurable_sum_dirac hN.measurable
  measurable_germ := hX
  measurable_grain := hG
  poisson := isPoissonRandomMeasure_germGrainMeasure hX hG hN hind
  meanVolume_lt_top := hQ

/-- The Boolean model by independent marking, with independence of random variables: the grains
are mutually independent with common law `Q`, and their sequence is independent of the enumerated
germs `(κ, X)`. -/
theorem isBooleanModel_of_indepFun (hγ : 0 < γ)
    (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n)
    (hN : IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0)
      (ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hind : IndepFun (fun ω ↦ (κ ω, X ω)) G P) (hiind : iIndepFun (fun n ω ↦ G ω n) P)
    (hlaw : ∀ n, P.map (fun ω ↦ G ω n) = Q)
    (hQ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + C) ∂Q < ∞) :
    IsBooleanModel P κ X G γ Q := by
  have : IsProbabilityMeasure Q := by
    rw [← hlaw 0, Measure.isProbabilityMeasure_map_iff (hG 0).aemeasurable]
    infer_instance
  refine isBooleanModel_of_iIndep hγ hX hG hN ?_ hQ
  have hgerm : Measurable fun ω ↦ (κ ω, X ω) :=
    (measurable_count_of_measurable_sum_dirac hN.measurable).prodMk (Measurable.of_eval hX)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hgerm.aemeasurable
    (Measurable.of_eval hG).aemeasurable).1 hind]
  congr 1
  simpa only [hlaw] using (iIndepFun_iff_map_fun_eq_infinitePi_map hG).1 hiind

end Model

end TauCeti
