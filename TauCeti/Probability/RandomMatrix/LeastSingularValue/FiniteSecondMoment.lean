/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Probability.RandomMatrix.LeastSingularValue.Polynomial
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.HasLaw

/-!
# The polynomial least singular value bound for entries of finite second moment

Let `X` be an `N × N` random matrix with independent rows, each with independent entries of a
fixed law `ν` on `ℂ` of finite second moment that is not a point mass, and let `M` be a
deterministic matrix with `‖M‖ ≤ N ^ C₁`. Tao and Vu's least singular value theorem says that for
every `A` there is `B` with `P(s_min(M + X) < N ^ (-B)) ≤ N ^ (-A)` for all large `N`.

The bounded case is
`TauCeti.Probability.exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le`, for entries
of `κ`-controlled second moment bounded by `N ^ C₂`. This file removes both restrictions, and
derives the forms at the scale `X / √N` of the circular law, in probability and almost surely.

* **Truncation.** Conditioning `ν` on the disc `|x| ≤ T` keeps a controlled second moment with
  constant `2 κ` (`TauCeti.Probability.HasControlledSecondMoment.cond_closedBall`), and by
  Chebyshev's inequality the `N²` entries all lie in the disc except with probability at most
  `N² κ / T²`. With `T = N ^ (A / 2 + 2)` this costs `κ N ^ (-A - 2)`.
* **Phase.** Every law of finite nonzero variance has controlled second moment after a rotation
  `x ↦ exp(i θ) x` (`TauCeti.Probability.exists_hasControlledSecondMoment_map_mul`), and
  multiplying `M + X` by a unimodular scalar does not change its least singular value.

## Main results

* `exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le_of_hasControlledSecondMoment`:
  for `κ`, `A` and `C₁` there is `B` such that for all large `N`, every matrix `X` with
  independent rows of independent entries of a law with `κ`-controlled second moment, and every
  `M` with `‖M‖ ≤ N ^ C₁`, the least singular value of `M + X` is below `N ^ (-B)` with
  probability at most `N ^ (-A)`.
* `exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le_of_memLp`: the same for a fixed
  entry law of finite second moment that is not a point mass, with `B` depending on the law.
* `exists_forall_measure_minimalStretch_toEuclideanLin_add_inv_sqrt_smul_lt_le_of_memLp`: the
  same bound for the least singular value of `D + X / √N` with `‖D‖ ≤ N ^ C₁`, such as
  `X / √N - z I`.
* `exists_ae_eventually_rpow_neg_le_minimalStretch_toEuclideanLin_add_inv_sqrt_smul`: for random
  matrices `X N` of every size on one probability space, almost surely the least singular value
  of `D N + X N / √N` is at least `N ^ (-B)` for all large `N`.

## Implementation notes

The truncation is carried out on the canonical space `n → n → ℂ` of matrix entries, where the
law of `X` is the product measure `(ν ^ n) ^ n`. Currying identifies it with the product of
`N²` copies of `ν`, for which `MeasureTheory.Measure.pi_le_pi_cond_add_card_mul` bounds the cost
of conditioning every entry on the disc. The bounded theorem then applies to the coordinate
matrix under the product of the conditioned laws, which needs no measurability of the event
`s_min < t`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Theorem 2.1 and Lemma 2.4, https://arxiv.org/abs/0708.2895.
-/

public section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Real Set
open scoped ENNReal Matrix.Norms.L2Operator

universe u v

namespace TauCeti.Probability

/-- The parameters of the truncation: with `A' = max A 0`, for all large `N`, `2 ≤ N`, the
truncation level `T = N ^ (A' / 2 + 2)` is at least `κ`, and the bound `N ^ (-(A' + 1))` on the
truncated matrix plus the Chebyshev bound `N² κ / T²` on the truncation event is at most
`N ^ (-A)`. -/
private theorem eventually_truncation_parameters (κ A : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ∧ κ ≤ (N : ℝ) ^ (max A 0 / 2 + 2) ∧
      (N : ℝ) ^ (-(max A 0 + 1)) + (N : ℝ) ^ 2 * (κ / ((N : ℝ) ^ (max A 0 / 2 + 2)) ^ 2) ≤
        (N : ℝ) ^ (-A) := by
  have hA' : A ≤ max A 0 := le_max_left A 0
  have hA0 : 0 ≤ max A 0 := le_max_right A 0
  set A' := max A 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max κ 2)] with N hN
  set x : ℝ := (N : ℝ)
  have hx2 : 2 ≤ x := le_of_max_le_right hN
  have hκx : κ ≤ x := le_of_max_le_left hN
  have hx0 : 0 < x := by linarith
  refine ⟨hx2, hκx.trans (self_le_rpow_of_one_le (by linarith) (by linarith)), ?_⟩
  set e := x ^ (-A')
  have he : 0 < e := rpow_pos_of_pos hx0 _
  -- `N ^ (-(A' + 1)) = e / N` and `T² = N ^ (A' + 4) = N⁴ / e`.
  have h1 : x ^ (-(A' + 1)) = e / x := by
    rw [neg_add, rpow_add hx0, rpow_neg_one, div_eq_mul_inv]
  have h2 : (x ^ (A' / 2 + 2)) ^ 2 = x ^ 4 / e := by
    have hxe : x ^ A' = e⁻¹ := by rw [show e = (x ^ A')⁻¹ from rpow_neg hx0.le A', inv_inv]
    rw [← rpow_natCast, ← rpow_mul hx0.le,
      show (A' / 2 + 2) * ((2 : ℕ) : ℝ) = A' + (4 : ℕ) by push_cast; ring, rpow_add hx0,
      rpow_natCast, hxe, div_eq_mul_inv, mul_comm]
  have hsum : 1 / x + κ / x ^ 2 ≤ 1 := by
    rw [div_add_div _ _ hx0.ne' (by positivity), div_le_one (by positivity)]
    nlinarith
  calc x ^ (-(A' + 1)) + x ^ 2 * (κ / (x ^ (A' / 2 + 2)) ^ 2)
      = e * (1 / x + κ / x ^ 2) := by
        rw [h1, h2]
        field_simp
    _ ≤ e * 1 := by gcongr
    _ = x ^ (-A') := mul_one e
    _ ≤ x ^ (-A) := rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hA')

/-- Replacing the law `ν` of each of the `N²` entries of an `N × N` array by its conditioning on
the disc `|x| ≤ T` lowers the probability of any event by at most `N² κ / T²`, by Chebyshev's
inequality `P(|x| > T) ≤ κ / T²` for each entry. -/
private theorem pi_pi_le_pi_pi_cond_closedBall_add {n : Type*} [Fintype n] {ν : Measure ℂ}
    [IsProbabilityMeasure ν] {κ : ℝ} (hκ : HasControlledSecondMoment ν κ) {T : ℝ} (hκT : κ ≤ T)
    (S : Set (n → n → ℂ)) :
    (Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ ν) S ≤
      (Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ ν[|closedBall 0 T]) S +
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ 2 * (κ / T ^ 2)) := by
  have := hκ.isProbabilityMeasure_cond_closedBall hκT
  -- Pass to the i.i.d. entries indexed by `n × n`, where the truncation bound is
  -- `MeasureTheory.Measure.pi_le_pi_cond_add_card_mul`.
  have hcurry (μ : Measure ℂ) [IsProbabilityMeasure μ] :
      (Measure.pi fun _ : n × n ↦ μ).map (MeasurableEquiv.curry n n ℂ) =
        Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ μ :=
    (measurePreserving_curry fun _ _ ↦ μ).map_eq
  rw [← hcurry ν, ← hcurry ν[|closedBall 0 T], MeasurableEquiv.map_apply,
    MeasurableEquiv.map_apply]
  refine (Measure.pi_le_pi_cond_add_card_mul ν (closedBall 0 T) _).trans ?_
  gcongr
  rw [Fintype.card_prod, Nat.cast_mul, ← sq, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  gcongr
  exact hκ.measure_compl_closedBall_le (hκ.pos.trans_le hκT)

/-- **Tao–Vu's least singular value bound for entries of controlled second moment** (Tao–Vu,
Theorem 2.1, without the bounded support). For all `κ`, `A` and `C₁` there is `B` such that for
all large `N` the following holds. Let `X` be a random `N × N` matrix with independent rows, each
with independent entries of a law `ν` on `ℂ` with `κ`-controlled second moment, and let `M` be a
deterministic matrix with `‖M‖ ≤ N ^ C₁`. Then the least singular value of `M + X` is below
`N ^ (-B)` with probability at most `N ^ (-A)`. -/
theorem exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le_of_hasControlledSecondMoment
    (κ A C₁ : ℝ) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n]
      [DecidableEq n] {P : Measure Ω} {X : Ω → Matrix n n ℂ} {ν : Measure ℂ},
      Fintype.card n = N → HasControlledSecondMoment ν κ →
      iIndepFun (fun i ω ↦ (X ω).row i) P →
      (∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) →
      ∀ M : Matrix n n ℂ, ‖M‖ ≤ (N : ℝ) ^ C₁ →
      P {ω | (toEuclideanLin (M + X ω)).minimalStretch < (N : ℝ) ^ (-B)} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
  set A' := max A 0
  -- Truncate at `T = N ^ (A' / 2 + 2)`, and ask the bounded theorem for the exponent `A' + 1`.
  obtain ⟨B, hB⟩ := exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le.{v, v}
    (2 * κ) (A' + 1) C₁ (A' / 2 + 2)
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_truncation_parameters κ A] with
    N hBN ⟨h2, hκT, hsum⟩
  intro Ω n _ _ _ P X ν hn hκ hind hX M hM
  set x : ℝ := (N : ℝ)
  set T : ℝ := x ^ (A' / 2 + 2)
  have := hind.isProbabilityMeasure
  have : Nonempty n :=
    Fintype.card_pos_iff.1 (by rw [hn]; exact Nat.cast_pos.1 (show (0 : ℝ) < x by linarith))
  have := hκ.isFiniteMeasure
  have : IsProbabilityMeasure ν := (hX (Classical.arbitrary n)).isProbabilityMeasure_of_pi
  have := hκ.isProbabilityMeasure_cond_closedBall hκT
  -- The entries have the product law `(ν ^ n) ^ n` on `n → n → ℂ`.
  set S : Set (n → n → ℂ) := {f | (toEuclideanLin (M + of f)).minimalStretch < x ^ (-B)}
  have hlaw : P {ω | (toEuclideanLin (M + X ω)).minimalStretch < x ^ (-B)} ≤
      (Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ ν) S := by
    have hpre : {ω | (toEuclideanLin (M + X ω)).minimalStretch < x ^ (-B)} =
        (fun ω i ↦ (X ω).row i) ⁻¹' S := by
      ext ω
      have hof : of (fun i ↦ (X ω).row i) = X ω := by
        ext i j
        rw [of_apply, row_apply]
      simp only [S, mem_preimage, mem_ofPred_eq, hof]
    have hrows := (hasLaw_pi_iff (X := fun ω i ↦ (X ω).row i)).2 ⟨hind, hX⟩
    rw [hpre, ← hrows.map_eq]
    exact Measure.le_map_apply hrows.aemeasurable S
  -- Under the conditioned laws, the coordinate matrix `of f` satisfies the bounded theorem.
  have hbounded : (Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ ν[|closedBall 0 T]) S ≤
      ENNReal.ofReal (x ^ (-(A' + 1))) := by
    set Q := Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ ν[|closedBall 0 T]
    obtain ⟨hind', hX'⟩ := (hasLaw_pi_iff (X := fun f : n → n → ℂ ↦ (of f).row)
      (μ := fun _ ↦ Measure.pi fun _ : n ↦ ν[|closedBall 0 T]) (P := Q)).1
      (by simp only [row_of]; exact HasLaw.id)
    exact hBN (X := fun f ↦ of f) hn (hκ.cond_closedBall hκT)
      ((ae_cond_mem measurableSet_closedBall).mono fun z hz ↦ mem_closedBall_zero_iff.1 hz)
      hind' hX' M hM
  have htrunc := pi_pi_le_pi_pi_cond_closedBall_add hκ hκT S
  rw [hn] at htrunc
  calc P {ω | (toEuclideanLin (M + X ω)).minimalStretch < x ^ (-B)}
      ≤ ENNReal.ofReal (x ^ (-(A' + 1))) + ENNReal.ofReal (x ^ 2 * (κ / T ^ 2)) :=
        (hlaw.trans htrunc).trans (add_le_add_left hbounded _)
    _ = ENNReal.ofReal (x ^ (-(A' + 1)) + x ^ 2 * (κ / T ^ 2)) :=
        (ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (div_nonneg hκ.pos.le (by positivity)))).symm
    _ ≤ ENNReal.ofReal (x ^ (-A)) := ENNReal.ofReal_le_ofReal hsum

/-- **Tao–Vu's least singular value bound for a law of finite second moment** (Tao–Vu,
Theorem 2.1). Let `ν` be a probability law on `ℂ` of finite second moment that is not a point
mass. For all `A` and `C₁` there is `B` such that for all large `N` the following holds. Let `X`
be a random `N × N` matrix with independent rows, each with independent entries of law `ν`, and
let `M` be a deterministic matrix with `‖M‖ ≤ N ^ C₁`. Then the least singular value of `M + X`
is below `N ^ (-B)` with probability at most `N ^ (-A)`. -/
theorem exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le_of_memLp {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν2 : MemLp id 2 ν) (hν : ∀ c, ν ≠ Measure.dirac c) (A C₁ : ℝ) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n]
      [DecidableEq n] {P : Measure Ω} {X : Ω → Matrix n n ℂ},
      Fintype.card n = N → iIndepFun (fun i ω ↦ (X ω).row i) P →
      (∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) →
      ∀ M : Matrix n n ℂ, ‖M‖ ≤ (N : ℝ) ^ C₁ →
      P {ω | (toEuclideanLin (M + X ω)).minimalStretch < (N : ℝ) ^ (-B)} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
  -- Rotate the entries by a phase `c` after which their law has controlled second moment.
  obtain ⟨θ, κ, hκ⟩ := exists_hasControlledSecondMoment_map_mul hν2 hν
  obtain ⟨B, hB⟩ :=
    exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le_of_hasControlledSecondMoment
      κ A C₁
  refine ⟨B, hB.mono fun N hN Ω n _ _ _ P X hn hind hX M hM ↦ ?_⟩
  set c := Complex.exp (θ * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hmul : Measurable fun r : n → ℂ ↦ c • r := measurable_const_smul c
  -- Multiplying by `c` does not change the least singular value.
  have hset : {ω | (toEuclideanLin (M + X ω)).minimalStretch < (N : ℝ) ^ (-B)} =
      {ω | (toEuclideanLin (c • M + c • X ω)).minimalStretch < (N : ℝ) ^ (-B)} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ← smul_add, map_smul, LinearMap.minimalStretch_smul, hc,
      one_mul]
  rw [hset]
  -- The rows of `c • X` are the rows of `X` multiplied by `c`, with law `(ν.map (c * ·)) ^ n`.
  have hlaw : HasLaw (fun r : n → ℂ ↦ c • r) (Measure.pi fun _ : n ↦ ν.map (c * ·))
      (Measure.pi fun _ : n ↦ ν) :=
    ⟨hmul.aemeasurable, by
      simp only [Pi.smul_def, smul_eq_mul]
      exact Measure.pi_map_pi fun _ ↦ (measurable_const_mul c).aemeasurable⟩
  refine hN (X := fun ω ↦ c • X ω) hn hκ ?_ (fun i ↦ ?_) (c • M)
    (by rwa [norm_smul, hc, one_mul])
  · simp only [row_smul, Pi.smul_apply]
    exact hind.comp (fun _ r ↦ c • r) fun _ ↦ hmul
  · simp only [row_smul, Pi.smul_apply]
    exact hlaw.comp (hX i)

/-- **Tao–Vu's least singular value bound at the scale of the circular law.** Let `ν` be a
probability law on `ℂ` of finite second moment that is not a point mass. For all `A` and `C₁`
there is `B` such that for all large `N` the following holds. Let `X` be a random `N × N` matrix
with independent rows, each with independent entries of law `ν`, and let `D` be a deterministic
matrix with `‖D‖ ≤ N ^ C₁`. Then the least singular value of `D + X / √N` is below `N ^ (-B)`
with probability at most `N ^ (-A)`. The shift `D = -z • 1` gives `X / √N - z I`. -/
theorem exists_forall_measure_minimalStretch_toEuclideanLin_add_inv_sqrt_smul_lt_le_of_memLp
    {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν2 : MemLp id 2 ν)
    (hν : ∀ c, ν ≠ Measure.dirac c) (A C₁ : ℝ) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n]
      [DecidableEq n] {P : Measure Ω} {X : Ω → Matrix n n ℂ},
      Fintype.card n = N → iIndepFun (fun i ω ↦ (X ω).row i) P →
      (∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) →
      ∀ D : Matrix n n ℂ, ‖D‖ ≤ (N : ℝ) ^ C₁ →
      P {ω | (toEuclideanLin (D + (√(N : ℝ))⁻¹ • X ω)).minimalStretch < (N : ℝ) ^ (-B)} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
  -- `D + X / √N = (√N D + X) / √N` with `‖√N D‖ ≤ N ^ (C₁ + 1 / 2)`.
  obtain ⟨B, hB⟩ :=
    exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le_of_memLp.{u, v} hν2 hν A
      (C₁ + 1 / 2)
  refine ⟨B + 1 / 2, ?_⟩
  filter_upwards [hB, eventually_gt_atTop 0] with N hN hN0
  intro Ω n _ _ _ P X hn hind hX D hD
  set x : ℝ := (N : ℝ)
  have hx0 : 0 < x := Nat.cast_pos.2 hN0
  set r : ℝ := √x
  have hr0 : 0 < r := sqrt_pos.2 hx0
  have hrx : r = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
  refine (measure_mono fun ω hω ↦ ?_).trans
    (hN hn hind hX (r • D) ?_)
  · have hsplit : D + r⁻¹ • X ω = ((r⁻¹ : ℝ) : ℂ) • (r • D + X ω) := by
      rw [Complex.coe_smul, smul_add, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    have hpow : r * x ^ (-(B + 1 / 2)) = x ^ (-B) := by
      rw [hrx, ← rpow_add hx0]
      ring_nf
    rwa [mem_ofPred_eq, hsplit, map_smul, LinearMap.minimalStretch_smul, Complex.norm_real,
      norm_inv, norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, hpow] at hω
  · rw [norm_smul, norm_of_nonneg hr0.le, hrx, add_comm C₁, rpow_add hx0]
    gcongr

/-- **Tao–Vu's least singular value bound, almost surely** (the form used for the circular law).
Let `ν` be a probability law on `ℂ` of finite second moment that is not a point mass. For every
`C₁` there is `B` such that the following holds. For each `N` let `X N` be a random `N × N`
matrix with independent rows, each with independent entries of law `ν`, and let `D N` be
deterministic matrices with `‖D N‖ ≤ N ^ C₁` for all large `N`. Then almost surely the least
singular value of `D N + X N / √N` is at least `N ^ (-B)` for all large `N`.

The matrices `X N` may live on one probability space in any way, for example as the top-left
corners of one infinite array: the probability bounds of
`exists_forall_measure_minimalStretch_toEuclideanLin_add_inv_sqrt_smul_lt_le_of_memLp`
with `A = 2` are summable, and the Borel–Cantelli lemma applies. -/
theorem exists_ae_eventually_rpow_neg_le_minimalStretch_toEuclideanLin_add_inv_sqrt_smul
    {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν2 : MemLp id 2 ν)
    (hν : ∀ c, ν ≠ Measure.dirac c) (C₁ : ℝ) :
    ∃ B : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℂ} {D : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ},
      (∀ N, iIndepFun (fun i ω ↦ (X N ω).row i) P) →
      (∀ N i, HasLaw (fun ω ↦ (X N ω).row i) (Measure.pi fun _ ↦ ν) P) →
      (∀ᶠ N : ℕ in atTop, ‖D N‖ ≤ (N : ℝ) ^ C₁) →
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (-B) ≤ (toEuclideanLin (D N + (√(N : ℝ))⁻¹ • X N ω)).minimalStretch := by
  obtain ⟨B, hB⟩ :=
    exists_forall_measure_minimalStretch_toEuclideanLin_add_inv_sqrt_smul_lt_le_of_memLp.{u, 0}
      hν2 hν 2 C₁
  refine ⟨B, fun {Ω} _ {P} {X} {D} hind hX hD ↦ ?_⟩
  have := (hind 1).isProbabilityMeasure
  set s : ℕ → Set Ω := fun N ↦
    {ω | (toEuclideanLin (D N + (√(N : ℝ))⁻¹ • X N ω)).minimalStretch < (N : ℝ) ^ (-B)}
  -- The probabilities of the bad events are eventually at most the summable `N ^ (-2)`.
  have hbound : ∀ᶠ N in atTop, P.real (s N) ≤ (N : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [hB, hD] with N hN hDN
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hN (Fintype.card_fin N) (hind N) (hX N) (D N) hDN)
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le
    (summable_nat_rpow.2 (by norm_num)) hbound] with ω hω
  exact hω.mono fun N hN ↦ not_lt.1 hN

end TauCeti.Probability
