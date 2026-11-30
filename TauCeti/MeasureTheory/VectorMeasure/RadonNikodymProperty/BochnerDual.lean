/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Measure.Decomposition.Exhaustion
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SeparableDual
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Duality of Bochner spaces and the Radon–Nikodým property of the dual

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ`, let `μ` be a σ-finite measure and let `p, q` be
Hölder conjugate exponents. The integral pairing

`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X⋆) →L[𝕜] (Lᵖ(μ; X))⋆`, `g ↦ (f ↦ ∫ g s (f s) dμ)`,

is an isometry, so it identifies `L^q(μ; X⋆)` with a closed subspace of the dual of `Lᵖ(μ; X)`.
This file proves that for `1 ≤ p < ∞` it is onto exactly when the dual `X⋆` has the Radon–Nikodým
property with respect to `μ` (`TauCeti.bochnerDualMap_surjective_iff`); `X` need not be complete.
In that case the pairing is a linear isometric equivalence `L^q(μ; X⋆) ≃ (Lᵖ(μ; X))⋆`
(`TauCeti.bochnerDualEquivOfHasRNPWith`). The implication from surjectivity to the Radon–Nikodým
property also holds at `p = ∞`.

*Surjectivity gives the Radon–Nikodým property.* The proof turns a vector measure into a
functional. Let `m` be an `X⋆`-valued vector measure of finite variation `|m| ≪ μ`. Since `|m|`
and `μ` are σ-finite, the space is exhausted by measurable sets `U n` of finite measure on which
`|m| ≤ n • μ` (`MeasureTheory.Measure.exists_monotone_restrict_le_smul_restrict`). On such a set
`s`, with `|m| ≤ C • μ` there, the set function `t ↦ m (t ∩ s)` is dominated by `C • μ`, so
`MeasureTheory.L1.setToL1'` extends `𝟙_t x ↦ m (t ∩ s) x` to a bounded functional on
`L¹(μ|_s; X)`. Composing with the restriction `Lᵖ(μ; X) → Lᵖ(μ|_s; X)` and the inclusion
`Lᵖ(μ|_s; X) ⊆ L¹(μ|_s; X)`, valid because `μ s < ∞`, gives a functional `Φ` on `Lᵖ(μ; X)`. If
`Φ = bochnerDualMap g`, then `m (t ∩ s) x = ∫_{t ∩ s} g(·) x dμ` for all `t` and `x`, so `g` is a
density of `m` on `s`. The densities on the sets `U n` glue to a single integrable density
(`MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict`).

*The Radon–Nikodým property gives surjectivity.* The proof turns a functional into vector
measures. Let `Φ` be a functional on `Lᵖ(μ; X)` with `p < ∞`, and let `E` be a measurable set of
finite measure. The set function `A ↦ (x ↦ Φ (𝟙_{A ∩ E} x))` is an `X⋆`-valued vector measure,
countably additive because indicator classes are countably additive in `Lᵖ`. Testing its values
on disjoint sets against suitable vectors of norm at most one bounds its variation by
`‖Φ‖ μ(E) ^ (1 / p)`, and it vanishes on `μ`-null sets. By the Radon–Nikodým property it has an
integrable density. The densities on the disjoint pieces of the spanning sets of `μ` glue to a
strongly measurable `g` with `∫_A g(·) x dμ = Φ (𝟙_A x)` whenever `g` is integrable on `A`.
Where `‖g‖ ≤ k` on the `k`-th spanning set, the cut-off of `g` represents `Φ` composed with
multiplication by the indicator of that set, so its `L^q` norm is at most `‖Φ‖`, by the isometry
of the pairing (`TauCeti.norm_bochnerDualMap`). Letting `k → ∞` gives `‖g‖_q ≤ ‖Φ‖`, and `g`
represents `Φ` because both sides agree on the indicator classes `𝟙_A x`.

The σ-finiteness of `μ` cannot be dropped for `p < ∞`: if `μ` gives a single point infinite mass,
then `Lᵖ(μ; X) = 0` and the pairing is onto, but a vector measure on that point with a nonzero
value has no integrable density.

## Main results

* `MeasureTheory.VectorMeasure.exists_strongDual_apply_indicatorConstLp_eq`: an `X⋆`-valued
  vector measure dominated by `C • μ` on a set `s` of finite measure defines a functional on
  `Lᵖ(μ; X)` sending `𝟙_t x` to `m (t ∩ s) x`.
* `TauCeti.hasRNPWith_strongDual_of_bochnerDualMap_surjective`: for a σ-finite measure `μ`,
  surjectivity of the integral pairing `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` implies that `X⋆` has the
  Radon–Nikodým property with respect to `μ`.
* `TauCeti.bochnerDualMap_surjective_of_hasRNPWith`: conversely, for `1 ≤ p < ∞` the Radon–Nikodým
  property of `X⋆` with respect to a σ-finite `μ` makes the integral pairing onto;
  `TauCeti.bochnerDualMap_surjective_iff` states the equivalence.
* `TauCeti.bochnerDualEquivOfHasRNPWith`: the resulting linear isometric equivalence
  `L^q(μ; X⋆) ≃ₗᵢ (Lᵖ(μ; X))⋆`, with its integral formulas
  `TauCeti.bochnerDualEquivOfHasRNPWith_apply` and
  `TauCeti.integral_bochnerDualEquivOfHasRNPWith_symm_apply`.
* `TauCeti.bochnerDualMap_surjective_of_separable`: the pairing is onto when the dual of a real
  normed space is separable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.10 and Corollary 1.3.13.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter IV, §1.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace MeasureTheory.VectorMeasure

/-- An `X⋆`-valued vector measure `m` with `‖m (t ∩ s)‖ ≤ C μ (t ∩ s)` for every measurable `t`,
on a measurable set `s` of finite measure, defines a functional `Φ` on `Lᵖ(μ; X)` with
`Φ (𝟙_t x) = m (t ∩ s) x` for every measurable set `t` of finite measure and every `x`. -/
theorem exists_strongDual_apply_indicatorConstLp_eq
    (m : VectorMeasure S (StrongDual 𝕜 X)) {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {C : ℝ≥0} (hC : ∀ t, MeasurableSet t → ‖m (t ∩ s)‖ₑ ≤ C * μ (t ∩ s)) :
    ∃ Φ : StrongDual 𝕜 (Lp X p μ), ∀ (t : Set S) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : X),
      Φ (indicatorConstLp p ht hμt x) = m (t ∩ s) x := by
  -- `MeasureTheory.L1.setToL1'` extends real-linear set functions, so view `X` as a real space.
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  -- The set function `t ↦ m (t ∩ s)`, as real-linear maps `X → 𝕜`, is dominated by `C • μ|_s`.
  set T : Set S → X →L[ℝ] 𝕜 := fun t ↦ (m.restrict s t).restrictScalars ℝ with hT_def
  have hT : DominatedFinMeasAdditive (μ.restrict s) T C := by
    refine ⟨fun t u ht hu _ _ htu ↦ ?_, fun t ht _ ↦ ?_⟩
    · simp [hT_def, (m.restrict s).of_union htu ht hu]
    · have hle : ‖m.restrict s t‖ₑ ≤ C * μ.restrict s t := by
        rw [VectorMeasure.restrict_apply _ hs ht, Measure.restrict_apply ht]
        exact hC t ht
      rw [ContinuousLinearMap.norm_restrictScalars, ← toReal_eNorm, measureReal_def,
        ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hle
  have h_smul : ∀ (c : 𝕜) (t : Set S) (x : X), T t (c • x) = c • T t x := fun c t x ↦ by
    simp [hT_def]
  -- Restrict to `s`, lower the exponent to `1`, and apply the extension of `T`.
  refine ⟨(L1.setToL1' 𝕜 hT h_smul).comp ((Lp.ofExponentLEL 𝕜 X (Fact.out : 1 ≤ p)).comp
    (LpToLpRestrictCLM S X 𝕜 μ p s)), fun t ht hμt x ↦ ?_⟩
  have hμt' : μ.restrict s t ≠ ∞ := measure_ne_top _ _
  have hind : Lp.ofExponentLEL 𝕜 X (Fact.out : 1 ≤ p)
      (LpToLpRestrictCLM S X 𝕜 μ p s (indicatorConstLp p ht hμt x)) =
      indicatorConstLp 1 ht hμt' x := by
    refine Lp.ext ?_
    rw [Lp.coeFn_ofExponentLEL]
    exact ((LpToLpRestrictCLM_coeFn 𝕜 s _).trans (ae_restrict_of_ae indicatorConstLp_coeFn)).trans
      indicatorConstLp_coeFn.symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hind,
    ← L1.setToL1_eq_setToL1' hT h_smul, L1.setToL1_indicatorConstLp hT ht hμt' x]
  simp [hT_def, VectorMeasure.restrict_apply _ hs ht]

end MeasureTheory.VectorMeasure

namespace TauCeti

variable [q.HolderConjugate p]

/-- If the integral pairing with `g ∈ L^q(μ; X⋆)` takes `𝟙_t x` to `m (t ∩ s) x` for every
measurable set `t` of finite measure and every `x`, for a measurable set `s` of finite measure, then
`g` is a density of the restriction of `m` to `s`. -/
private theorem restrict_eq_withDensityᵥ_of_bochnerDualMap_apply_indicatorConstLp
    (m : VectorMeasure S (StrongDual 𝕜 X)) {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (g : Lp (StrongDual 𝕜 X) q μ)
    (hg : ∀ (t : Set S) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : X),
      bochnerDualMap 𝕜 X μ p q g (indicatorConstLp p ht hμt x) = m (t ∩ s) x) :
    m.restrict s = (μ.restrict s).withDensityᵥ g := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  have hgi : IntegrableOn g s μ := ((Lp.memLp g).restrict s).integrable Fact.out
  refine VectorMeasure.ext fun t ht ↦ ?_
  have hts : MeasurableSet (t ∩ s) := ht.inter hs
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hgi ht, Measure.restrict_restrict ht]
  ext x
  have hμts : μ (t ∩ s) ≠ ∞ := measure_inter_ne_top_of_right_ne_top hμs
  have hgx := hg (t ∩ s) hts hμts x
  rw [inter_assoc, inter_self,
    bochnerDualMap_apply_of_ae_eq (Filter.EventuallyEq.refl _ _) indicatorConstLp_coeFn] at hgx
  rw [ContinuousLinearMap.integral_apply (hgi.mono_set inter_subset_right) x, ← hgx,
    ← integral_indicator hts]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ t ∩ s <;> simp [hy]

/-- **Duality of Bochner spaces gives the Radon–Nikodým property of the dual.** If, for a σ-finite
measure `μ` and Hölder conjugate exponents `p, q`, every functional on `Lᵖ(μ; X)` is the integral
pairing with some `g ∈ L^q(μ; X⋆)`, then `X⋆` has the Radon–Nikodým property with respect to
`μ`. -/
theorem hasRNPWith_strongDual_of_bochnerDualMap_surjective [SigmaFinite μ]
    (hJ : Function.Surjective (bochnerDualMap 𝕜 X μ p q)) :
    HasRNPWith (StrongDual 𝕜 X) μ := by
  rw [hasRNPWith_def]
  intro m _ hac
  -- Exhaust the space by sets `U n` of finite measure on which `|m| ≤ n • μ`.
  obtain ⟨U, -, hU, hcover, hμU, -, hle⟩ :=
    Measure.exists_monotone_restrict_le_smul_restrict (μ := μ) (ν := m.variation) hac
  have hbound (n : ℕ) (t : Set S) (ht : MeasurableSet t) :
      ‖m (t ∩ U n)‖ₑ ≤ (n : ℝ≥0) * μ (t ∩ U n) := by
    calc ‖m (t ∩ U n)‖ₑ ≤ m.variation (t ∩ U n) := m.eNorm_measure_le_variation _
      _ = m.variation.restrict (U n) t := (Measure.restrict_apply ht).symm
      _ ≤ ((n : ℝ≥0∞) • μ.restrict (U n)) t := hle n t
      _ = (n : ℝ≥0) * μ (t ∩ U n) := by simp [Measure.restrict_apply ht]
  -- On each `U n`, the vector measure gives a functional, represented by some `g n`.
  choose Φ hΦ using fun n ↦ m.exists_strongDual_apply_indicatorConstLp_eq (p := p) (hU n)
    (hμU n).ne (hbound n)
  choose g hg using fun n ↦ hJ (Φ n)
  -- Each `g n` is a density of `m` on `U n`, and these densities glue.
  exact VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict hU hcover fun n ↦
    restrict_eq_withDensityᵥ_of_bochnerDualMap_apply_indicatorConstLp m (hU n) (hμU n).ne (g n)
      fun t ht hμt x ↦ by rw [hg n, hΦ n]

end TauCeti

namespace TauCeti

variable [q.HolderConjugate p]

/-! ### The Radon–Nikodým property of the dual gives duality of Bochner spaces -/

variable (p) in
/-- For a functional `Φ` on `Lᵖ(μ; X)`, the operator `φ ↦ (x ↦ Φ (φ • x))` from scalar `Lᵖ(μ)` to
`X⋆`. -/
private noncomputable def dualOperator (Φ : StrongDual 𝕜 (Lp X p μ)) :
    Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 X :=
  ContinuousLinearMap.compL 𝕜 X (Lp X p μ) 𝕜 Φ ∘L
    (ContinuousLinearMap.compLpL₂ p μ (ContinuousLinearMap.lsmul 𝕜 𝕜).flip).flip

private theorem dualOperator_indicatorConstLp (Φ : StrongDual 𝕜 (Lp X p μ)) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X) :
    dualOperator p Φ (indicatorConstLp p hA hμA (1 : 𝕜)) x = Φ (indicatorConstLp p hA hμA x) := by
  simp [dualOperator]

open Classical in
/-- For a functional `Φ` on `Lᵖ(μ; X)`, `p < ∞`, and a measurable set `E` of finite measure, the
`X⋆`-valued vector measure `A ↦ (x ↦ Φ (𝟙_{A ∩ E} x))`. -/
private noncomputable def dualVectorMeasure (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {E : Set S} (hE : MeasurableSet E) (hμE : μ E ≠ ∞) : VectorMeasure S (StrongDual 𝕜 X) where
  measureOf' A := if hA : MeasurableSet A then
    dualOperator p Φ (indicatorConstLp p (hA.inter hE) (measure_inter_ne_top_of_right_ne_top hμE)
      (1 : 𝕜)) else 0
  empty' := by
    simp only [MeasurableSet.empty, dite_true]
    rw [indicatorConstLp_eq_zero_iff.2 (.inl (by simp)), map_zero]
  not_measurable' _ hA := by simp [hA]
  m_iUnion' A hA hd := by
    simp only [hA, MeasurableSet.iUnion hA, dite_true]
    have hμ : μ (⋃ i, A i ∩ E) ≠ ∞ :=
      measure_ne_top_of_subset (Set.iUnion_subset fun _ ↦ Set.inter_subset_right) hμE
    have := (hasSum_indicatorConstLp hp (s := fun i ↦ A i ∩ E) (fun i ↦ (hA i).inter hE)
      (fun i j hij ↦ (hd hij).mono Set.inter_subset_left Set.inter_subset_left) hμ
      (1 : 𝕜)).mapL (dualOperator p Φ)
    convert this using 3
    exact Set.iUnion_inter E A

private theorem dualVectorMeasure_apply (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ)) {E : Set S}
    (hE : MeasurableSet E) (hμE : μ E ≠ ∞) {A : Set S} (hA : MeasurableSet A) (x : X) :
    dualVectorMeasure hp Φ hE hμE A x =
      Φ (indicatorConstLp p (hA.inter hE) (measure_inter_ne_top_of_right_ne_top hμE) x) := by
  rw [← dualOperator_indicatorConstLp]
  simp [dualVectorMeasure, hA]

/-- Testing the vector measure of `Φ` on finitely many disjoint sets against suitable vectors of
norm at most one bounds the sum of the norms of its values by `‖Φ‖ μ(E) ^ (1 / p)`. -/
private theorem sum_norm_dualVectorMeasure_le (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {E : Set S} (hE : MeasurableSet E) (hμE : μ E ≠ ∞) {P : Finset (Set S)}
    (hPm : ∀ t ∈ P, MeasurableSet t) (hPd : (P : Set (Set S)).PairwiseDisjoint id) :
    ∑ t ∈ P, ‖dualVectorMeasure hp Φ hE hμE t‖ ≤ ‖Φ‖ * μ.real E ^ (1 / p.toReal) := by
  set m := dualVectorMeasure hp Φ hE hμE
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := ε / (P.card + 1)
  have hδ : 0 < δ := by positivity
  -- Choose vectors `x t` of norm at most one at which `m t` almost attains its norm, with
  -- nonnegative real value.
  have hx (t : Set S) : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖m t‖ - δ < ‖m t x‖ ∧ m t x = (‖m t x‖ : 𝕜) := by
    obtain ⟨y, hy1, hy⟩ := (m t).exists_lt_apply_of_lt_opNorm (sub_lt_self _ hδ)
    obtain ⟨c, hc, hcy⟩ := RCLike.exists_norm_eq_mul_self (m t y)
    have hcy' : m t (c • y) = (‖m t y‖ : 𝕜) := by rw [map_smul, smul_eq_mul, hcy]
    refine ⟨c • y, by rw [norm_smul, hc, one_mul]; exact hy1.le, ?_, ?_⟩ <;>
      rw [hcy', RCLike.norm_ofReal, abs_norm]
    exact hy
  choose x hx1 hxlt hxeq using hx
  have hsum : ∑ t ∈ P, ‖m t (x t)‖ ≤ ‖Φ‖ * μ.real E ^ (1 / p.toReal) := by
    have hΦ : ((∑ t ∈ P, ‖m t (x t)‖ : ℝ) : 𝕜) = Φ (∑ t : P, indicatorConstLp p
        ((hPm t t.property).inter hE) (measure_inter_ne_top_of_right_ne_top hμE) (x t)) := by
      rw [RCLike.ofReal_sum, map_sum, ← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← hxeq, dualVectorMeasure_apply hp Φ hE hμE (hPm t t.property)]
    calc ∑ t ∈ P, ‖m t (x t)‖ = ‖((∑ t ∈ P, ‖m t (x t)‖ : ℝ) : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ ‖Φ‖ * μ.real E ^ (1 / p.toReal) := by
          rw [hΦ]
          refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Φ))
          refine (norm_sum_indicatorConstLp_le (ι := P) _ _ (fun i j hij ↦ ?_) hE hμE
            (fun _ ↦ Set.inter_subset_right) zero_le_one fun t ↦ hx1 t).trans_eq (one_mul _)
          exact (hPd i.property j.property (Subtype.coe_injective.ne hij)).mono
            Set.inter_subset_left Set.inter_subset_left
  have hcard : (P.card : ℝ) * δ < ε := by
    have : (P.card : ℝ) * δ = P.card / (P.card + 1) * ε := by simp only [δ]; ring
    rw [this]
    exact mul_lt_of_lt_one_left hε ((div_lt_one (Nat.cast_add_one_pos P.card)).2 (lt_add_one _))
  calc ∑ t ∈ P, ‖m t‖ ≤ ∑ t ∈ P, (‖m t (x t)‖ + δ) :=
        Finset.sum_le_sum fun t _ ↦ by linarith [hxlt t]
    _ = ∑ t ∈ P, ‖m t (x t)‖ + P.card * δ := by rw [Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
    _ < ‖Φ‖ * μ.real E ^ (1 / p.toReal) + ε := by linarith

/-- The vector measure of `Φ` has finite variation. -/
private theorem isFiniteMeasure_variation_dualVectorMeasure (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {E : Set S} (hE : MeasurableSet E) (hμE : μ E ≠ ∞) :
    IsFiniteMeasure
      (VectorMeasure.variation (V := StrongDual 𝕜 X) (dualVectorMeasure hp Φ hE hμE)) := by
  refine ⟨lt_of_le_of_lt (b := ENNReal.ofReal (‖Φ‖ * μ.real E ^ (1 / p.toReal))) ?_
    ENNReal.ofReal_lt_top⟩
  by_contra! h
  obtain ⟨P, -, hPd, hPm, hlt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation _ MeasurableSet.univ h
  refine (not_lt.2 ?_) hlt
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal (sum_norm_dualVectorMeasure_le hp Φ hE hμE hPm hPd)

/-- The variation of the vector measure of `Φ` is absolutely continuous with respect to `μ`. -/
private theorem variation_dualVectorMeasure_absolutelyContinuous (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {E : Set S} (hE : MeasurableSet E) (hμE : μ E ≠ ∞) :
    VectorMeasure.variation (V := StrongDual 𝕜 X) (dualVectorMeasure hp Φ hE hμE) ≪ μ := by
  refine VectorMeasure.variation_absolutelyContinuous_iff.2
    (VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_)
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
  ext x
  rw [dualVectorMeasure_apply hp Φ hE hμE hA, zero_apply,
    indicatorConstLp_eq_zero_iff.2 (.inl (measure_mono_null Set.inter_subset_left hμA)), map_zero]

/-- If `X⋆` has the Radon–Nikodým property with respect to `μ`, a functional `Φ` on `Lᵖ(μ; X)`,
`p < ∞`, has an integrable density on each measurable set `E` of finite measure: a function `h`
with `∫_A h(·) x dμ = Φ (𝟙_A x)` for every measurable `A ⊆ E` and every `x`. -/
private theorem exists_integrable_setIntegral_apply_eq (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (Φ : StrongDual 𝕜 (Lp X p μ)) {E : Set S}
    (hE : MeasurableSet E) (hμE : μ E ≠ ∞) :
    ∃ h : S → StrongDual 𝕜 X, Integrable h μ ∧ ∀ (A : Set S) (hA : MeasurableSet A), A ⊆ E →
      ∀ (hμA : μ A ≠ ∞) (x : X), ∫ s in A, h s x ∂μ = Φ (indicatorConstLp p hA hμA x) := by
  have := isFiniteMeasure_variation_dualVectorMeasure hp Φ hE hμE
  obtain ⟨h, hint, hm⟩ := hX.exists_density _
    (variation_dualVectorMeasure_absolutelyContinuous hp Φ hE hμE)
  refine ⟨h, hint, fun A hA hAE hμA x ↦ ?_⟩
  rw [← ContinuousLinearMap.integral_apply hint.integrableOn x, ← withDensityᵥ_apply hint hA,
    ← hm, dualVectorMeasure_apply hp Φ hE hμE hA]
  congr 2
  exact Set.inter_eq_left.2 hAE

/-- If `X⋆` has the Radon–Nikodým property with respect to a σ-finite measure `μ`, a functional `Φ`
on `Lᵖ(μ; X)`, `p < ∞`, has a strongly measurable density `g`: `∫_A g(·) x dμ = Φ (𝟙_A x)` for every
measurable set `A` of finite measure on which `g` is integrable and every `x`. The density is glued
from the local densities on the disjoint pieces of the spanning sets of `μ`. -/
private theorem exists_stronglyMeasurable_setIntegral_apply_eq [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ g : S → StrongDual 𝕜 X, StronglyMeasurable g ∧ ∀ (A : Set S) (hA : MeasurableSet A)
      (hμA : μ A ≠ ∞), IntegrableOn g A μ → ∀ x : X,
        ∫ s in A, g s x ∂μ = Φ (indicatorConstLp p hA hμA x) := by
  set D := disjointed (spanningSets μ)
  have hD (n : ℕ) : MeasurableSet (D n) := .disjointed (measurableSet_spanningSets μ) n
  have hμD (n : ℕ) : μ (D n) ≠ ∞ :=
    measure_ne_top_of_subset (disjointed_subset _ n) (measure_spanningSets_lt_top μ n).ne
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  have hDcover : ⋃ n, D n = Set.univ := iUnion_disjointed.trans (iUnion_spanningSets μ)
  choose h hint hh using fun n ↦ exists_integrable_setIntegral_apply_eq hp hX Φ (hD n) (hμD n)
  set g : S → StrongDual 𝕜 X := fun s ↦ ∑' n, (D n).indicator (h n) s
  have hg (n : ℕ) : Set.EqOn g (h n) (D n) := fun s hs ↦ by
    simp only [g]
    rw [tsum_eq_single n fun k hk ↦
        Set.indicator_of_notMem (fun hsk ↦ Set.disjoint_left.1 (hDd hk) hsk hs) _,
      Set.indicator_of_mem hs]
  have hgm : AEStronglyMeasurable g μ := by
    rw [← Measure.restrict_univ (μ := μ), ← hDcover, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hint n).aestronglyMeasurable.restrict.congr
      ((ae_restrict_mem (hD n)).mono fun s hs ↦ (hg n hs).symm)
  refine ⟨hgm.mk g, hgm.stronglyMeasurable_mk, fun A hA hμA hgA x ↦ ?_⟩
  have hAD (n : ℕ) : MeasurableSet (A ∩ D n) := hA.inter (hD n)
  have hAdisj : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ D n) := fun i j hij ↦
    (hDd hij).mono Set.inter_subset_right Set.inter_subset_right
  have hAcover : ⋃ n, A ∩ D n = A := by rw [← Set.inter_iUnion, hDcover, Set.inter_univ]
  -- Both sides are countably additive over the pieces `A ∩ D n`, on which `g` is the local
  -- density `h n`.
  have hint_A : IntegrableOn (fun s ↦ g s x) (⋃ n, A ∩ D n) μ := by
    rw [hAcover]
    exact (hgA.congr_fun_ae (ae_restrict_of_ae hgm.ae_eq_mk.symm)).apply_continuousLinearMap x
  have hL := hasSum_integral_iUnion hAD hAdisj hint_A
  have hR := (hasSum_indicatorConstLp hp hAD hAdisj (by rwa [hAcover]) x).mapL Φ
  have hpiece (n : ℕ) : ∫ s in A ∩ D n, g s x ∂μ =
      Φ (indicatorConstLp p (hAD n) (measure_inter_ne_top_of_right_ne_top (hμD n)) x) := by
    rw [setIntegral_congr_fun (hAD n) fun s hs ↦ by rw [hg n hs.2]]
    exact hh n _ (hAD n) Set.inter_subset_right _ x
  simp_rw [hpiece] at hL
  rw [integral_congr_ae (g := fun s ↦ g s x)
    (ae_restrict_of_ae (hgm.ae_eq_mk.mono fun s hs ↦ by simp only [hs]))]
  convert hL.unique hR using 2
  · rw [hAcover]
  · congr 1
    exact hAcover.symm

/-- Let `g` satisfy `∫_A g(·) x dμ = Φ (𝟙_A x)` for every measurable set `A` of finite measure on
which it is integrable and every `x`. If `g` is integrable on the measurable subsets of finite
measure of a measurable set `F` and its cut-off `𝟙_F g` lies in `L^q(μ; X⋆)`, then `𝟙_F g`
represents `Φ` composed with multiplication by `𝟙_F`. -/
private theorem bochnerDualMap_toLp_indicator_eq_comp (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {g : S → StrongDual 𝕜 X}
    (hΦ : ∀ (A : Set S) (hA : MeasurableSet A) (hμA : μ A ≠ ∞), IntegrableOn g A μ → ∀ x : X,
      ∫ s in A, g s x ∂μ = Φ (indicatorConstLp p hA hμA x))
    {F : Set S} (hF : MeasurableSet F)
    (hgF : ∀ A, MeasurableSet A → A ⊆ F → μ A ≠ ∞ → IntegrableOn g A μ)
    (hmem : MemLp (F.indicator g) q μ) :
    bochnerDualMap 𝕜 X μ p q (hmem.toLp _) = Φ.comp (Lp.indicatorMultiplication 𝕜 p hF) := by
  refine ContinuousLinearMap.ext_indicatorConstLp hp fun B hB hμB x ↦ ?_
  have hFB : MeasurableSet (F ∩ B) := hF.inter hB
  have hμFB : μ (F ∩ B) ≠ ∞ := measure_inter_ne_top_of_right_ne_top hμB
  rw [bochnerDualMap_apply_of_ae_eq hmem.coeFn_toLp indicatorConstLp_coeFn,
    ContinuousLinearMap.comp_apply, Lp.indicatorMultiplication_indicatorConstLp,
    ← hΦ _ hFB hμFB (hgF _ hFB Set.inter_subset_left hμFB) x, ← integral_indicator hFB]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hsF : s ∈ F <;> by_cases hsB : s ∈ B <;> simp [hsF, hsB]

/-- A strongly measurable function `g` with `∫_A g(·) x dμ = Φ (𝟙_A x)` for every measurable set `A`
of finite measure on which it is integrable and every `x` lies in `L^q(μ; X⋆)` with norm at most
`‖Φ‖`, on a σ-finite measure space. Cut off to the sets `F k` of the `k`-th spanning set on which
`‖g‖ ≤ k`, the function `g` represents `Φ` composed with multiplication by `𝟙_{F k}`, so its `L^q`
norm there is at most `‖Φ‖` by the isometry of the integral pairing. -/
private theorem eLpNorm_le_of_setIntegral_apply_eq [SigmaFinite μ] (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {g : S → StrongDual 𝕜 X} (hg : StronglyMeasurable g)
    (hΦ : ∀ (A : Set S) (hA : MeasurableSet A) (hμA : μ A ≠ ∞), IntegrableOn g A μ → ∀ x : X,
      ∫ s in A, g s x ∂μ = Φ (indicatorConstLp p hA hμA x)) :
    eLpNorm g q μ ≤ ‖Φ‖ₑ := by
  set F : ℕ → Set S := fun k ↦ spanningSets μ k ∩ {s | ‖g s‖ ≤ k}
  have hF (k : ℕ) : MeasurableSet (F k) :=
    (measurableSet_spanningSets μ k).inter (measurableSet_le hg.norm.measurable measurable_const)
  have hμF (k : ℕ) : μ (F k) ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (measure_spanningSets_lt_top μ k).ne
  have hmem (k : ℕ) : MemLp ((F k).indicator g) q μ := by
    have : IsFiniteMeasure (μ.restrict (F k)) := isFiniteMeasure_restrict.2 (hμF k)
    exact (memLp_indicator_iff_restrict (hF k).nullMeasurableSet).2
      (MemLp.of_bound hg.aestronglyMeasurable.restrict k
        (ae_restrict_of_forall_mem (hF k) fun s hs ↦ hs.2))
  -- On `F k`, the function `g` is bounded by `k`, so it represents `Φ ∘ 𝟙_{F k}`.
  have hle (k : ℕ) : eLpNorm ((F k).indicator g) q μ ≤ ‖Φ‖ₑ := by
    rw [← Lp.eNorm_toLp (hmem k), ← ofReal_norm, ← norm_bochnerDualMap (𝕜 := 𝕜) (X := X) (p := p),
      bochnerDualMap_toLp_indicator_eq_comp hp Φ hΦ (hF k) (fun A hAm hA hμA ↦
        Measure.integrableOn_of_bounded hμA hg.aestronglyMeasurable (M := k)
          (ae_restrict_of_forall_mem hAm fun s hs ↦ (hA hs).2)) (hmem k), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((Φ.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg Φ) (Lp.norm_indicatorMultiplication_le _)))
  -- Pass to the limit: every point eventually lies in the sets `F k`.
  have hlim (s : S) : Filter.Tendsto (fun k ↦ (F k).indicator g s) Filter.atTop
      (nhds (g s)) := by
    obtain ⟨k, hk⟩ := exists_nat_ge ‖g s‖
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2
      ⟨max (spanningSetsIndex μ s) k,
        fun n hn ↦ (Set.indicator_of_mem (Set.mem_inter ?_ ?_) g).symm⟩)
    · exact monotone_spanningSets μ ((le_max_left _ _).trans hn) (mem_spanningSetsIndex μ s)
    · exact hk.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  calc eLpNorm g q μ ≤ Filter.atTop.liminf fun k ↦ eLpNorm ((F k).indicator g) q μ :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (hmem k).aestronglyMeasurable) g
          hg.aestronglyMeasurable (ae_of_all _ hlim)
    _ ≤ ‖Φ‖ₑ := Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hle)

/-- **Duality of Bochner spaces under the Radon–Nikodým property.** If, for a σ-finite measure `μ`,
the dual `X⋆` has the Radon–Nikodým property with respect to `μ`, then for `1 ≤ p < ∞` and the
Hölder conjugate exponent `q` every functional on `Lᵖ(μ; X)` is the integral pairing with some
`g ∈ L^q(μ; X⋆)`. -/
theorem bochnerDualMap_surjective_of_hasRNPWith [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) : Function.Surjective (bochnerDualMap 𝕜 X μ p q) := by
  intro Φ
  obtain ⟨g, hg, hΦ⟩ := exists_stronglyMeasurable_setIntegral_apply_eq hp hX Φ
  have hmem : MemLp g q μ :=
    (eLpNorm_le_of_setIntegral_apply_eq hp Φ hg hΦ).trans_lt eNorm_lt_top
  refine ⟨hmem.toLp g, ContinuousLinearMap.ext_indicatorConstLp hp fun A hA hμA x ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  rw [bochnerDualMap_apply_of_ae_eq hmem.coeFn_toLp indicatorConstLp_coeFn,
    ← hΦ A hA hμA ((hmem.restrict A).integrable Fact.out) x, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ A <;> simp [hs]

/-- **Duality of Bochner spaces and the Radon–Nikodým property.** For a σ-finite measure `μ`,
`1 ≤ p < ∞` and the Hölder conjugate exponent `q`, the integral pairing
`L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` is onto if and only if `X⋆` has the Radon–Nikodým property with respect
to `μ`. -/
theorem bochnerDualMap_surjective_iff [SigmaFinite μ] (hp : p ≠ ∞) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) ↔ HasRNPWith (StrongDual 𝕜 X) μ :=
  ⟨hasRNPWith_strongDual_of_bochnerDualMap_surjective, bochnerDualMap_surjective_of_hasRNPWith hp⟩

variable (𝕜 X μ p q) in
/-- **Duality of Bochner spaces.** If `μ` is σ-finite, `1 ≤ p < ∞` and `X⋆` has the Radon–Nikodým
property with respect to `μ`, the integral pairing `g ↦ (f ↦ ∫ g s (f s) dμ)` identifies
`L^q(μ; X⋆)` linearly and isometrically with the dual of `Lᵖ(μ; X)`, where `q` is the Hölder
conjugate exponent of `p`. -/
noncomputable def bochnerDualEquivOfHasRNPWith [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) :
    Lp (StrongDual 𝕜 X) q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  LinearIsometryEquiv.ofSurjective ⟨(bochnerDualMap 𝕜 X μ p q).toLinearMap, norm_bochnerDualMap⟩
    (bochnerDualMap_surjective_of_hasRNPWith hp hX)

/-- The duality equivalence pairs `g ∈ L^q(μ; X⋆)` with `f ∈ Lᵖ(μ; X)` by integration. -/
@[simp]
theorem bochnerDualEquivOfHasRNPWith_apply [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualEquivOfHasRNPWith 𝕜 X μ p q hp hX g f = ∫ s, g s (f s) ∂μ := by
  rw [bochnerDualEquivOfHasRNPWith, LinearIsometryEquiv.coe_ofSurjective]
  exact bochnerDualMap_apply g f

/-- The density in `L^q(μ; X⋆)` representing a functional `Φ` on `Lᵖ(μ; X)` integrates to `Φ f`
against every `f ∈ Lᵖ(μ; X)`. -/
@[simp]
theorem integral_bochnerDualEquivOfHasRNPWith_symm_apply [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (Φ : StrongDual 𝕜 (Lp X p μ)) (f : Lp X p μ) :
    ∫ s, (bochnerDualEquivOfHasRNPWith 𝕜 X μ p q hp hX).symm Φ s (f s) ∂μ = Φ f := by
  rw [← bochnerDualEquivOfHasRNPWith_apply hp hX, LinearIsometryEquiv.apply_symm_apply]

end TauCeti

namespace TauCeti

variable {S X : Type*} [MeasurableSpace S] {μ : Measure S} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- **Duality of Bochner spaces with separable dual.** If the dual of a real normed space `X` is
separable, then for a σ-finite measure `μ` and `1 ≤ p < ∞` every functional on `Lᵖ(μ; X)` is the
integral pairing with some `g ∈ L^q(μ; X⋆)`, `q` the Hölder conjugate exponent of `p`. -/
theorem bochnerDualMap_surjective_of_separable [TopologicalSpace.SeparableSpace (StrongDual ℝ X)]
    [SigmaFinite μ]
    (hp : p ≠ ∞) : Function.Surjective (bochnerDualMap ℝ X μ p q) :=
  bochnerDualMap_surjective_of_hasRNPWith hp (Measure.hasRNPWith_strongDual_of_separable μ)

end TauCeti
