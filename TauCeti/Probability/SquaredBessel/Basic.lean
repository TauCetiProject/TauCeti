/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Measure.NullMeasurable
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# The squared Bessel law and its uniqueness

A squared Bessel process of dimension `δ` started at `x` is a nonnegative continuous process
whose conditional Laplace transforms, given its own past, are
`E[e^{-λ Z_b} | Z_c, c ≤ a] = (1 + 2λ(b - a))^{-δ/2} exp(-λ Z_a / (1 + 2λ(b - a)))`.
For an integer `d`, the squared norm of a `d`-dimensional Brownian motion started at `x` is one,
of dimension `d` from `|x|²`; the Ray–Knight theorems identify Brownian local times, read as
functions of the level, with squared Bessel processes of dimensions `0` and `2`.

This file states the squared Bessel law at the level of laws, with no stochastic differential
equation: `TauCeti.Probability.IsBESQLaw P δ x T Z` says that `Z`, on the levels `h ≤ T` of a
horizon `T ∈ [0, ∞]`, is a.e. measurable, a.s. continuous, a.s. nonnegative, starts at `x` and
satisfies the Laplace identity above against every measurable functional `G ≥ 0` of its path on
`[0, a]`.

## Main results

* `TauCeti.Probability.IsBESQLaw.lintegral_exp_neg_mul`: the one-level Laplace transform
  `E e^{-λ Z_h} = (1 + 2λh)^{-δ/2} exp(-λx / (1 + 2λh))`.
* `TauCeti.Probability.IsBESQLaw.identDistrib` and `TauCeti.Probability.IsBESQLaw.map_eq`:
  **uniqueness in law**. Two processes with the squared Bessel law of the same dimension, start
  and horizon, possibly on different probability spaces, have the same finite-dimensional laws
  at levels in `[0, T]`.
* `TauCeti.Probability.isBESQLaw_zero` and `TauCeti.Probability.not_isBESQLaw_zero`: the zero
  process has the law of dimension `0` from `0`, and of no positive dimension from `0` on a
  horizon `T > 0`.
* `TauCeti.Probability.not_isBESQLaw_const_add_mul`: for `x > 0` and `δ ≥ 0` the deterministic
  process `x + δ h` does not have the law of dimension `δ` from `x` on a horizon `T > 0`.

The uniqueness proof computes the multi-level Laplace transforms `E exp(-∑ᵢ cᵢ Z_{tᵢ})`, for
sorted levels and coefficients `cᵢ ≥ 0`, by peeling off the last level with the Laplace identity;
this reduces them to the same explicit number for every process with the law. Laplace
determinacy for nonnegative real vectors
(`TauCeti.Probability.identDistrib_iff_forall_lintegral_exp_neg_sum_eq_of_nonneg`) then
identifies the laws.

## References

* Peter Mörters and Yuval Peres, *Brownian Motion*, Cambridge University Press, 2010:
  Theorem 6.28 (the first Ray–Knight theorem) and Lemmas 6.35 and 12.16 (the squared Bessel
  transition in dimension `2`).
* Tokuzo Shiga and Shinzo Watanabe, *Bessel diffusions as a one-parameter family of diffusion
  processes*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 27 (1973), 37–46.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `Z` has the law of a **squared Bessel process** of dimension `δ` started at `x`, on the
levels `h ≤ T` of a horizon `T ∈ [0, ∞]`: each `Z h` is a.e. measurable, almost every path is
continuous on `[0, T]`, `Z h ≥ 0` almost surely, `Z 0 = x` almost surely, and for `a ≤ b ≤ T`,
`λ > 0` and every measurable functional `G ≥ 0` of the path on `[0, a]`,
`E[G e^{-λ Z_b}] = (1 + 2λ(b - a))^{-δ/2} E[G exp(-λ Z_a / (1 + 2λ(b - a)))]`.

The expectations are lower Lebesgue integrals, so the identity needs no integrability and is
shared by all processes indistinguishable from `Z` on `[0, T]`. -/
structure IsBESQLaw (P : Measure Ω) (δ x : ℝ) (T : ℝ≥0∞) (Z : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Each level up to the horizon is almost everywhere measurable. -/
  aemeasurable : ∀ h : ℝ≥0, (h : ℝ≥0∞) ≤ T → AEMeasurable (Z h) P
  /-- Almost every path is continuous on the levels up to the horizon. -/
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun h ↦ Z h ω) {h : ℝ≥0 | (h : ℝ≥0∞) ≤ T}
  /-- Each level up to the horizon is almost surely nonnegative. -/
  ae_nonneg : ∀ h : ℝ≥0, (h : ℝ≥0∞) ≤ T → ∀ᵐ ω ∂P, 0 ≤ Z h ω
  /-- The process starts at `x` almost surely. -/
  ae_eq_start : ∀ᵐ ω ∂P, Z 0 ω = x
  /-- The squared Bessel Laplace transition, conditionally on the path up to level `a`. -/
  lintegral_mul_exp : ∀ a b : ℝ≥0, a ≤ b → (b : ℝ≥0∞) ≤ T → ∀ lam : ℝ, 0 < lam →
    ∀ G : (Set.Iic a → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω) * ENNReal.ofReal (Real.exp (-(lam * Z b ω))) ∂P =
        ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))) *
          ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω) *
            ENNReal.ofReal (Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) * Z a ω))) ∂P

/-- The zero process has the squared Bessel law of dimension `0` from `0`, on every horizon:
both sides of the Laplace identity are `E[G]`. -/
theorem isBESQLaw_zero (P : Measure Ω) (T : ℝ≥0∞) : IsBESQLaw P 0 0 T 0 where
  aemeasurable _ _ := aemeasurable_const
  ae_continuousOn := ae_of_all _ fun _ ↦ continuousOn_const
  ae_nonneg _ _ := ae_of_all _ fun _ ↦ le_rfl
  ae_eq_start := ae_of_all _ fun _ ↦ rfl
  lintegral_mul_exp _ _ _ _ _ _ _ _ := by simp

namespace IsBESQLaw

variable {P : Measure Ω} {P' : Measure Ω'} {δ x : ℝ} {T : ℝ≥0∞} {Z : ℝ≥0 → Ω → ℝ}
  {Z' : ℝ≥0 → Ω' → ℝ}

/-- The squared Bessel law is shared by processes that are indistinguishable on the levels up to
the horizon. -/
theorem congr (hZ : IsBESQLaw P δ x T Z) {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ᵐ ω ∂P, ∀ h : ℝ≥0, (h : ℝ≥0∞) ≤ T → Z h ω = Y h ω) : IsBESQLaw P δ x T Y where
  aemeasurable h hh := (hZ.aemeasurable h hh).congr (hY.mono fun _ hω ↦ hω h hh)
  ae_continuousOn := (hZ.ae_continuousOn.and hY).mono fun _ hω ↦
    hω.1.congr fun h hh ↦ (hω.2 h hh).symm
  ae_nonneg h hh := (hZ.ae_nonneg h hh).mp (hY.mono fun _ hω h0 ↦ hω h hh ▸ h0)
  ae_eq_start := hZ.ae_eq_start.mp (hY.mono fun _ hω h0 ↦ hω 0 bot_le ▸ h0)
  lintegral_mul_exp a b hab hbT lam hlam G hG := by
    have hpath : ∀ᵐ ω ∂P, ∀ c : Set.Iic a, Z c ω = Y c ω :=
      hY.mono fun ω hω c ↦ hω c ((ENNReal.coe_le_coe.2 (c.property.trans hab)).trans hbT)
    have hb : ∀ᵐ ω ∂P, Z b ω = Y b ω := hY.mono fun ω hω ↦ hω b hbT
    have ha : ∀ᵐ ω ∂P, Z a ω = Y a ω :=
      hY.mono fun ω hω ↦ hω a ((ENNReal.coe_le_coe.2 hab).trans hbT)
    calc _ = ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω) * ENNReal.ofReal (Real.exp (-(lam * Z b ω))) ∂P :=
          lintegral_congr_ae ((hpath.and hb).mono fun ω hω ↦ by simp only [hω.1, hω.2])
      _ = _ := hZ.lintegral_mul_exp a b hab hbT lam hlam G hG
      _ = _ := by
          congr 1
          exact lintegral_congr_ae ((hpath.and ha).mono fun ω hω ↦ by simp only [hω.1, hω.2])

/-- The squared Bessel law on a horizon restricts to every smaller horizon. -/
theorem mono (hZ : IsBESQLaw P δ x T Z) {T' : ℝ≥0∞} (hT : T' ≤ T) : IsBESQLaw P δ x T' Z where
  aemeasurable h hh := hZ.aemeasurable h (hh.trans hT)
  ae_continuousOn := hZ.ae_continuousOn.mono fun _ hω ↦ hω.mono fun _ hh ↦ le_trans hh hT
  ae_nonneg h hh := hZ.ae_nonneg h (hh.trans hT)
  ae_eq_start := hZ.ae_eq_start
  lintegral_mul_exp a b hab hbT := hZ.lintegral_mul_exp a b hab (hbT.trans hT)

/-- The path of a squared Bessel process up to its horizon is null-measurable. -/
theorem nullMeasurable_path (hZ : IsBESQLaw P δ x T Z) :
    NullMeasurable (fun ω (h : {h : ℝ≥0 // (h : ℝ≥0∞) ≤ T}) ↦ Z h ω) P :=
  nullMeasurable_pi_iff.2 fun h ↦ (hZ.aemeasurable h h.property).nullMeasurable

/-- **The one-level Laplace transform** of the squared Bessel law:
`E e^{-λ Z_h} = (1 + 2λh)^{-δ/2} exp(-λx / (1 + 2λh))` for `λ ≥ 0` and `h ≤ T`. -/
theorem lintegral_exp_neg_mul [IsProbabilityMeasure P] (hZ : IsBESQLaw P δ x T Z) {h : ℝ≥0}
    (hh : (h : ℝ≥0∞) ≤ T) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * Z h ω))) ∂P =
      ENNReal.ofReal ((1 + 2 * lam * h) ^ (-(δ / 2)) *
        Real.exp (-(lam / (1 + 2 * lam * h) * x))) := by
  rcases hlam.eq_or_lt with rfl | hlam
  · simp
  have key := hZ.lintegral_mul_exp 0 h bot_le hh lam hlam (fun _ ↦ 1) measurable_const
  simp only [one_mul, NNReal.coe_zero, sub_zero] at key
  rw [key, lintegral_congr_ae (hZ.ae_eq_start.mono fun ω hω ↦ by rw [hω]), lintegral_const,
    measure_univ, mul_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]

/-- One step of the multi-level Laplace computation: the Laplace identity at the levels
`a ≤ b`, with the exponential functional `exp(-(∑ᵢ cᵢ z(tᵢ) + d z(a)))` of the past. -/
private theorem lintegral_exp_neg_sum_add (hZ : IsBESQLaw P δ x T Z) {ι : Type*} [Fintype ι]
    {a b : ℝ≥0} (t : ι → ℝ≥0) (hta : ∀ i, t i ≤ a) (hab : a ≤ b) (hbT : (b : ℝ≥0∞) ≤ T)
    (c : ι → ℝ) (d : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, c i * Z (t i) ω + d * Z a ω + lam * Z b ω))) ∂P =
      ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, c i * Z (t i) ω +
          (d + lam / (1 + 2 * lam * ((b : ℝ) - a))) * Z a ω))) ∂P := by
  let G : (Set.Iic a → ℝ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.exp (-(∑ i, c i * z ⟨t i, hta i⟩ + d * z ⟨a, le_rfl⟩)))
  have hG : Measurable G := by fun_prop
  have key := hZ.lintegral_mul_exp a b hab hbT lam hlam G hG
  simp only [G, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add] at key
  convert key using 1
  · exact lintegral_congr fun ω ↦ by congr 2; ring
  · congr 1
    exact lintegral_congr fun ω ↦ by congr 2; ring

/-- The multi-level Laplace transforms at sorted levels are the same for any two processes
with the same squared Bessel law. The extra level `a` is at or above all the others. -/
private theorem lintegral_exp_neg_sum_eq_of_monotone [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hZ : IsBESQLaw P δ x T Z) (hZ' : IsBESQLaw P' δ x T Z') :
    ∀ (n : ℕ) (t : Fin n → ℝ≥0), Monotone t → ∀ a : ℝ≥0, (∀ i, t i ≤ a) → (a : ℝ≥0∞) ≤ T →
      ∀ c : Fin n → ℝ, (∀ i, 0 ≤ c i) → ∀ μ : ℝ, 0 ≤ μ →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, c i * Z (t i) ω + μ * Z a ω))) ∂P =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, c i * Z' (t i) ω + μ * Z' a ω))) ∂P' := by
  intro n
  induction n with
  | zero =>
    intro t _ a _ haT c _ μ hμ
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [hZ.lintegral_exp_neg_mul haT hμ, hZ'.lintegral_exp_neg_mul haT hμ]
  | succ n ih =>
    intro t ht a hta haT c hc μ hμ
    -- Split off the last level `a' = t (Fin.last n)`, which is the largest of the `t i`.
    set a' := t (Fin.last n)
    have hta' : ∀ i : Fin n, t i.castSucc ≤ a' := fun i ↦ ht (Fin.castSucc_lt_last i).le
    have ha'T : (a' : ℝ≥0∞) ≤ T := (ENNReal.coe_le_coe.2 (hta _)).trans haT
    have hrec := ih (fun i ↦ t i.castSucc) (fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.2 hij))
      a' hta' ha'T (fun i ↦ c i.castSucc) (fun i ↦ hc _)
    simp only [Fin.sum_univ_castSucc]
    rcases hμ.eq_or_lt with rfl | hμ
    · simpa only [zero_mul, add_zero] using hrec (c (Fin.last n)) (hc _)
    -- Otherwise the Laplace identity at `a' ≤ a` moves the weight `μ` onto the level `a'`.
    have hφ : 0 ≤ μ / (1 + 2 * μ * ((a : ℝ) - a')) :=
      div_nonneg hμ.le (by nlinarith [NNReal.coe_le_coe.2 (hta (Fin.last n))])
    rw [hZ.lintegral_exp_neg_sum_add _ hta' (hta _) haT _ _ hμ,
      hZ'.lintegral_exp_neg_sum_add _ hta' (hta _) haT _ _ hμ, hrec _ (add_nonneg (hc _) hφ)]

/-- The multi-level Laplace transforms `E exp(-∑ᵢ cᵢ Z_{tᵢ})`, for levels `tᵢ ≤ T` in any
order and coefficients `cᵢ ≥ 0`, are the same for any two processes with the same squared
Bessel law. -/
private theorem lintegral_exp_neg_sum_eq [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hZ : IsBESQLaw P δ x T Z) (hZ' : IsBESQLaw P' δ x T Z') {ι : Type*} [Fintype ι]
    (t : ι → ℝ≥0) (ht : ∀ i, (t i : ℝ≥0∞) ≤ T) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ i, c i * Z (t i) ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ i, c i * Z' (t i) ω)) ∂P' := by
  -- Enumerate the levels in increasing order.
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (t ∘ e)).trans e
  have hf : Monotone (t ∘ f) := Tuple.monotone_sort (t ∘ e)
  have hsup : ((Finset.univ.sup t : ℝ≥0) : ℝ≥0∞) ≤ T := by
    rw [ENNReal.coe_finset_sup]
    exact Finset.sup_le fun i _ ↦ ht i
  have key := lintegral_exp_neg_sum_eq_of_monotone hZ hZ' _ (t ∘ f) hf (Finset.univ.sup t)
    (fun j ↦ Finset.le_sup (f := t) (Finset.mem_univ (f j))) hsup (c ∘ f) (fun j ↦ hc _) 0 le_rfl
  simp only [Function.comp_apply, zero_mul, add_zero] at key
  have hre (ω : Ω) : ∑ j, c (f j) * Z (t (f j)) ω = ∑ i, c i * Z (t i) ω :=
    Equiv.sum_comp f fun i ↦ c i * Z (t i) ω
  have hre' (ω : Ω') : ∑ j, c (f j) * Z' (t (f j)) ω = ∑ i, c i * Z' (t i) ω :=
    Equiv.sum_comp f fun i ↦ c i * Z' (t i) ω
  simpa only [hre, hre'] using key

/-- **Uniqueness of the squared Bessel law.** Two processes with the squared Bessel law of the
same dimension, start and horizon, on possibly different probability spaces, have the same
finite-dimensional laws at levels up to the horizon. -/
theorem identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hZ : IsBESQLaw P δ x T Z) (hZ' : IsBESQLaw P' δ x T Z') {ι : Type*} [Finite ι]
    (t : ι → ℝ≥0) (ht : ∀ i, (t i : ℝ≥0∞) ≤ T) :
    IdentDistrib (fun ω i ↦ Z (t i) ω) (fun ω i ↦ Z' (t i) ω) P P' := by
  have := Fintype.ofFinite ι
  exact (identDistrib_iff_forall_lintegral_exp_neg_sum_eq_of_nonneg
    (aemeasurable_pi_iff.2 fun i ↦ hZ.aemeasurable _ (ht i))
    (aemeasurable_pi_iff.2 fun i ↦ hZ'.aemeasurable _ (ht i))
    (ae_all_iff.2 fun i ↦ hZ.ae_nonneg _ (ht i))
    (ae_all_iff.2 fun i ↦ hZ'.ae_nonneg _ (ht i))).2
    fun n ↦ lintegral_exp_neg_sum_eq hZ hZ' t ht _ fun i ↦ Nat.cast_nonneg _

/-- **Uniqueness of the squared Bessel law**, as equality of finite-dimensional laws: the
vectors `(Z_{tᵢ})ᵢ` and `(Z'_{tᵢ})ᵢ` have the same law for levels `tᵢ ≤ T`. -/
theorem map_eq [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hZ : IsBESQLaw P δ x T Z)
    (hZ' : IsBESQLaw P' δ x T Z') {ι : Type*} [Finite ι] (t : ι → ℝ≥0)
    (ht : ∀ i, (t i : ℝ≥0∞) ≤ T) :
    P.map (fun ω i ↦ Z (t i) ω) = P'.map (fun ω i ↦ Z' (t i) ω) :=
  (hZ.identDistrib hZ' t ht).map_eq

end IsBESQLaw

/-- The zero process has the squared Bessel law from `0` of no positive dimension on a
nondegenerate horizon: its Laplace transform at a level `h > 0` is `1`, while the law requires
`(1 + 2λh)^{-δ/2} < 1`. -/
theorem not_isBESQLaw_zero {P : Measure Ω} [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ)
    {T : ℝ≥0∞} (hT : 0 < T) : ¬ IsBESQLaw P δ 0 T 0 := by
  intro hZ
  obtain ⟨h, h0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have key := hZ.lintegral_exp_neg_mul hT.le zero_le_one
  have hlt : (1 + 2 * (h : ℝ)) ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by simpa using ENNReal.coe_pos.1 h0) (by linarith)
  simp only [Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
    lintegral_const, measure_univ, mul_one] at key
  exact (ENNReal.ofReal_lt_one.2 hlt).ne key.symm

/-- For `x > 0` and `δ ≥ 0`, the deterministic process `x + δ h` does not have the squared Bessel
law of dimension `δ` from `x` on a nondegenerate horizon. It is nonnegative and continuous and
has the drift of the squared Bessel law, so a characterization of this law by a martingale problem
also needs a condition on the square of the process. -/
theorem not_isBESQLaw_const_add_mul {P : Measure Ω} [IsProbabilityMeasure P] {δ x : ℝ} (hδ : 0 ≤ δ)
    (hx : 0 < x) {T : ℝ≥0∞} (hT : 0 < T) : ¬ IsBESQLaw P δ x T fun h _ ↦ x + δ * h := by
  intro hZ
  obtain ⟨h, h0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have hh : (0 : ℝ) < h := by exact_mod_cast h0
  have key := hZ.lintegral_exp_neg_mul hT.le zero_le_one
  have h1 : 0 < 1 + 2 * 1 * (h : ℝ) := by positivity
  rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _)
    (by positivity), Real.rpow_def_of_pos h1, ← Real.exp_add, Real.exp_eq_exp] at key
  have h2 : 1 / (1 + 2 * 1 * (h : ℝ)) * x < x :=
    mul_lt_of_lt_one_left hx ((div_lt_one h1).2 (by linarith))
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 := mul_le_mul_of_nonneg_right h3 (div_nonneg hδ zero_le_two)
  linarith

end TauCeti.Probability
