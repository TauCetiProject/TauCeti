/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.MartingaleMeasure
public import TauCeti.Geometry.Convex.Cone.Alternative
public import TauCeti.MeasureTheory.Integral.Bochner.Dirac
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The first fundamental theorem of asset pricing in discrete time

For a market of finitely many assets with discounted prices `X` on a finite sample space,
trading at the dates `0, 1, …, T`, this file proves the **first fundamental theorem of asset
pricing** (`TauCeti.Finance.noArbitrage_iff_nonempty_equivMartingaleMeasures`): if each price
`X t` is `ℱ t`-measurable for `t ≤ T`, the market has no arbitrage under a probability measure
`P` if and only if there is an equivalent martingale measure. The direction from a measure to no
arbitrage is `TauCeti.Finance.noArbitrage_of_mem_equivMartingaleMeasures`; this file proves the
existence of the measure (`TauCeti.Finance.nonempty_equivMartingaleMeasures_of_noArbitrage`),
which needs only `P ≠ 0`.

The measure is built without a separating hyperplane. On the finitely many points of positive
`P`-mass, the terminal gains of adapted holdings form a subspace of `ℝ^n`
(`TauCeti.Finance.chargedGains`); absence of arbitrage says exactly that this subspace meets
the nonnegative orthant only at `0` (`TauCeti.Finance.eq_zero_of_mem_chargedGains_of_nonneg`).
Stiemke's theorem (`Submodule.exists_pos_dotProduct_eq_zero_iff`) then gives strictly positive
weights orthogonal to every gain. Normalised, they define a measure `Q` charging exactly the
points of positive `P`-mass, so `Q` and `P` have the same null sets. Testing orthogonality against
the holding of one unit of one asset over one period on one event of `ℱ t` gives
`∫_A X (t + 1) dQ = ∫_A X t dQ`, the martingale property. This step holds for any nonnegative
weights at finitely many points that are orthogonal to the gains
(`TauCeti.Finance.martingale_sum_smul_dirac_of_dotProduct_eq_zero`).

No point needs positive mass, singletons need not be measurable, and the filtration is
arbitrary.

## References

* C. Cuchiero, *Mathematical Finance in Discrete Time*, lecture notes, University of Vienna,
  §2.2 (Theorem 2.2.16, with Theorem 2.2.9 and Lemma 2.2.15).
* M. R. Grasselli, *Lectures on the Foundations of Mathematical Finance*, Fields Institute,
  winter 2010, notes by E. Ha and W. Mnif,
  https://av.fields.utoronto.ca/programs/scientific/09-10/finance/courses/foundations1.pdf,
  §1.2 (Theorem 1.2.7).
* J. M. Harrison, S. R. Pliska, *Martingales and stochastic integrals in the theory of continuous
  trading*, Stochastic Process. Appl. 11 (1981), 215–260.
* E. Stiemke, *Über positive Lösungen homogener linearer Gleichungen*, Math. Ann. 76 (1915),
  340–342.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ} {T : ℕ}

/-- The restrictions to the points of positive `P`-mass of the terminal gains of adapted
holdings, as a subspace of the functions on those points. -/
def chargedGains (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ) (T : ℕ) :
    Submodule ℝ ({ω // P {ω} ≠ 0} → ℝ) where
  carrier := {v | ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
    v = fun c : {ω // P {ω} ≠ 0} ↦ gains X H T c}
  add_mem' := by
    rintro _ _ ⟨H₁, hH₁, rfl⟩ ⟨H₂, hH₂, rfl⟩
    exact ⟨H₁ + H₂, hH₁.add hH₂, by ext; simp [gains_add]⟩
  zero_mem' := ⟨0, stronglyAdapted_zero _ ℱ, by ext; simp⟩
  smul_mem' := by
    rintro c _ ⟨H, hH, rfl⟩
    exact ⟨c • H, hH.smul c, by ext; simp [gains_smul]⟩

/-- Unfolding lemma for `TauCeti.Finance.chargedGains`. -/
theorem mem_chargedGains_iff {v : {ω // P {ω} ≠ 0} → ℝ} :
    v ∈ chargedGains P ℱ X T ↔
      ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧ v = fun c : {ω // P {ω} ≠ 0} ↦ gains X H T c :=
  Iff.rfl

/-- Without arbitrage, the only gains that are nonnegative at every point of positive mass vanish
at all of them. -/
theorem eq_zero_of_mem_chargedGains_of_nonneg [Finite Ω] (hNA : NoArbitrage P ℱ X T)
    {v : {ω // P {ω} ≠ 0} → ℝ} (hv : v ∈ chargedGains P ℱ X T) (hv0 : 0 ≤ v) : v = 0 := by
  obtain ⟨H, hH, rfl⟩ := mem_chargedGains_iff.1 hv
  by_contra hne
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  refine noArbitrage_def.1 hNA H hH (isArbitrage_iff.2
    ⟨Filter.EventuallyEq.rfl, ae_iff_of_countable.2 fun ω hω ↦ hv0 ⟨ω, hω⟩, ?_⟩)
  exact (pos_iff_ne_zero.2 c.property).trans_le
    (measure_mono (Set.singleton_subset_iff.2 ((hv0 c).lt_of_ne' hc)))

/-- Gains of one unit of the asset `i` held over the period `(t, t + 1]` on an event `A`. -/
private theorem gains_ite_indicator_single {t : ℕ} (ht : t < T) (A : Set Ω)
    (i : Fin d) (ω : Ω) :
    gains X (fun k ↦ if k = t then A.indicator fun _ ↦ Pi.single i 1 else 0) T ω =
      A.indicator (fun ω ↦ X (t + 1) ω i - X t ω i) ω := by
  rw [gains_eq_sum_dotProduct, sum_eq_single_of_mem t (mem_range.2 ht) fun k _ hk ↦ by simp [hk]]
  by_cases hω : ω ∈ A <;> simp [hω, single_dotProduct]

/-- **Martingale measures from orthogonal weights.** On a finite sample space, let each price
`X t` be `ℱ t`-measurable for `t ≤ T`. If weights `q ≥ 0` at finitely many points `x i` are
orthogonal to the terminal gains at those points of all adapted holdings, then the prices stopped
at `T` form a martingale under `∑ i, q i • δ_{x i}`. -/
theorem martingale_sum_smul_dirac_of_dotProduct_eq_zero [Finite Ω] {ι : Type*} [Fintype ι]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) (x : ι → Ω) {q : ι → ℝ≥0}
    (hq : ∀ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H →
      (fun i ↦ (q i : ℝ)) ⬝ᵥ (fun i ↦ gains X H T (x i)) = 0) :
    Martingale (fun t ↦ X (min t T)) ℱ (∑ i, q i • Measure.dirac (x i)) := by
  classical
  refine martingale_of_setIntegral_eq_succ
    (fun t ↦ (hX _ (min_le_right t T)).mono (ℱ.mono (min_le_left t T)))
    (fun t ↦ ((hX _ (min_le_right t T)).mono (ℱ.le _)).aestronglyMeasurable.integrable_of_finite)
    fun t A hA ↦ ?_
  rcases le_or_gt T t with ht | ht
  · simp only [min_eq_right ht, min_eq_right (ht.trans (Nat.le_succ t))]
  simp only [min_eq_left ht.le, min_eq_left (Nat.add_one_le_of_lt ht)]
  have hA' := ℱ.le t A hA
  rw [← integral_indicator hA', ← integral_indicator hA',
    (((hX t ht.le).mono (ℱ.le t)).indicator hA').integral_finsetSum_smul_dirac,
    (((hX (t + 1) ht).mono (ℱ.le _)).indicator hA').integral_finsetSum_smul_dirac]
  ext i
  -- Orthogonality to the gains of one unit of asset `i` held over `(t, t + 1]` on `A`.
  have hH : StronglyAdapted ℱ fun k ↦
      if k = t then A.indicator fun _ ↦ (Pi.single i 1 : Fin d → ℝ) else 0 := fun k ↦ by
    dsimp only
    split_ifs with hk
    · subst hk
      exact stronglyMeasurable_const.indicator hA
    · exact stronglyMeasurable_zero
  have horth := hq _ hH
  simp only [dotProduct, gains_ite_indicator_single ht] at horth
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- `horth` says that the weighted sums of `X (t + 1)` and `X t` over `A` differ by zero.
  have hsub : ∀ j, A.indicator (fun ω ↦ X (t + 1) ω i - X t ω i) (x j) =
      A.indicator (X (t + 1)) (x j) i - A.indicator (X t) (x j) i := fun j ↦ by
    by_cases hj : x j ∈ A <;> simp [hj]
  simp only [hsub, mul_sub, sum_sub_distrib] at horth
  linarith

/-- **Existence of an equivalent martingale measure.** On a finite sample space, if each price
`X t` is `ℱ t`-measurable for `t ≤ T` and the market has no arbitrage under a nonzero measure
`P`, then there is an equivalent martingale measure. -/
theorem nonempty_equivMartingaleMeasures_of_noArbitrage [Finite Ω] [NeZero P]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) (hNA : NoArbitrage P ℱ X T) :
    (equivMartingaleMeasures P ℱ X T).Nonempty := by
  classical
  have := Fintype.ofFinite Ω
  -- Stiemke's theorem gives positive weights orthogonal to all gains.
  obtain ⟨w, hw, hwK⟩ := (chargedGains P ℱ X T).exists_pos_dotProduct_eq_zero_iff.2
    fun v hv hv0 ↦ eq_zero_of_mem_chargedGains_of_nonneg hNA hv hv0
  -- Some point has positive mass.
  have hne : Nonempty {ω // P {ω} ≠ 0} := by
    by_contra h
    have hP : P Set.univ = 0 := (measure_null_iff_singleton Set.univ.to_countable).2
      fun ω _ ↦ not_not.1 fun hω ↦ h ⟨⟨ω, hω⟩⟩
    exact NeZero.ne P (Measure.measure_univ_eq_zero.1 hP)
  have hW : 0 < ∑ c, w c := sum_pos (fun c _ ↦ hw c) univ_nonempty
  -- The normalised weights.
  let q : {ω // P {ω} ≠ 0} → ℝ≥0 := fun c ↦ ⟨(∑ c, w c)⁻¹ * w c, (mul_pos (inv_pos.2 hW) (hw c)).le⟩
  have hq_coe : ∀ c, (q c : ℝ) = (∑ c, w c)⁻¹ * w c := fun c ↦ NNReal.coe_mk _ _
  have hq : ∀ c, 0 < q c := fun c ↦ NNReal.coe_pos.1 (mul_pos (inv_pos.2 hW) (hw c))
  have hq1 : ∑ c, q c = 1 :=
    NNReal.coe_inj.1 (by simp [hq_coe, ← mul_sum, inv_mul_cancel₀ hW.ne'])
  have hprob := TauCeti.isProbabilityMeasure_sum_smul_dirac hq1 fun c ↦ (c : Ω)
  refine ⟨∑ c, q c • Measure.dirac (c : Ω), mem_equivMartingaleMeasures_iff.2
    ⟨mem_martingaleMeasures_iff.2 ⟨hprob,
      TauCeti.finsetSum_smul_dirac_absolutelyContinuous _ fun c _ ↦ c.property,
      martingale_sum_smul_dirac_of_dotProduct_eq_zero hX _ fun H hH ↦ ?_⟩, ?_⟩⟩
  · have hqw : (fun c ↦ (q c : ℝ)) = (∑ c, w c)⁻¹ • w := by
      ext c
      rw [hq_coe, Pi.smul_apply, smul_eq_mul]
    rw [hqw, smul_dotProduct, hwK _ (mem_chargedGains_iff.2 ⟨H, hH, rfl⟩), smul_zero]
  · -- The measure charges every point of positive `P`-mass.
    refine Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_
    refine (measure_null_iff_singleton s.to_countable).2 fun ω hω ↦ not_not.1 fun h ↦ ?_
    exact TauCeti.sum_smul_dirac_apply_ne_zero_of_mem (mem_univ ⟨ω, h⟩) (hq _).ne' hω hQs

/-- **The first fundamental theorem of asset pricing.** On a finite sample space, for a
probability measure `P` and prices with `X t` `ℱ t`-measurable for `t ≤ T`, the market has no
arbitrage up to `T` if and only if there is an equivalent martingale measure. -/
theorem noArbitrage_iff_nonempty_equivMartingaleMeasures [Finite Ω] [IsProbabilityMeasure P]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) :
    NoArbitrage P ℱ X T ↔ (equivMartingaleMeasures P ℱ X T).Nonempty :=
  ⟨nonempty_equivMartingaleMeasures_of_noArbitrage hX,
    fun ⟨_, hQ⟩ ↦ noArbitrage_of_mem_equivMartingaleMeasures hQ⟩

end TauCeti.Finance
