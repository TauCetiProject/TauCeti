/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TauCeti.Analysis.Complex.Laurent.Basic
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Topology.MetricSpace.EBall

/-!
# Convergent Laurent series on concentric annuli

Let `E` be a complex normed space. This file defines convergent Laurent series on open concentric
annuli `Metric.eball c R \ Metric.closedBall c r` (`0 ≤ r`, `ENNReal.ofReal r < R`, including
punctured open disks when `r = 0`, exteriors of closed disks when `R = ⊤`, and the whole punctured
plane `ℂ \ {c}` when `r = 0` and `R = ⊤`) and establishes their analytic properties.

Any integer-indexed Laurent series that converges pointwise on an open annulus automatically has
summable norm bounds `∑_{n ∈ ℤ} ‖a n‖ * ρ ^ n < ∞` on every interior circle `ρ ∈ (r, R)` and
converges uniformly on every closed concentric subannulus. For complete `E`, it splits on the open
annulus as `f = laurentPosPart a c + laurentNegPart a c`, where `laurentPosPart a c` converges as a
formal power series on the entire outer disk `Metric.eball c R` and `laurentNegPart a c` is
complex-analytic on the entire exterior `(Metric.closedBall c r)ᶜ` and vanishes at infinity. When
all negative-degree coefficients vanish on a punctured disk (`r = 0`), updating `f` at `c` with
`a 0` extends `f` to a power-series-analytic function on all of `Metric.eball c R`.

Circle-integral coefficient extraction, uniqueness, Laurent's theorem for holomorphic functions on
annuli, removable-singularity characterization, and term-by-term differentiation are developed in
`TauCeti.Analysis.Complex.Laurent.Expansion`.

## Main definitions

* `TauCeti.HasLaurentSeriesOnAnnulus f a c r R`: `0 ≤ r`, `ENNReal.ofReal r < R`, and the
  integer-indexed series `∑_{n ∈ ℤ} (w - c) ^ n • a n` has sum `f w` at every point `w` of the open
  annulus `Metric.eball c R \ Metric.closedBall c r`.
* `TauCeti.laurentPosPowerSeries a`: the formal multilinear power series with `n`-th coefficient
  `a n` (`n : ℕ`), which equals `cauchyPowerSeries f c R` for `a = circleLaurentCoeff f c R`.
* `TauCeti.laurentPosPart a c`: the nonnegative sum `w ↦ ∑' n : ℕ, (w - c) ^ n • a n`.
* `TauCeti.laurentNegPart a c`: the principal sum
  `w ↦ ∑' n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))`.

## Main results

* `HasFPowerSeriesOnBall.hasLaurentSeriesOnAnnulus`: views a formal power series on
  `Metric.eball c R` as a Laurent series on `Metric.eball c R \ {c}` with vanishing negative
  coefficients.
* `TauCeti.HasLaurentSeriesOnAnnulus.summable_norm_mul_zpow` and
  `TauCeti.HasLaurentSeriesOnAnnulus.tendstoUniformlyOn_closedAnnulus`: automatic absolute
  summability on interior circles and uniform convergence on closed concentric subannuli.
* `TauCeti.HasLaurentSeriesOnAnnulus.hasFPowerSeriesOnBall_laurentPosPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.tendstoUniformlyOn_laurentNegPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.analyticOnNhd_laurentNegPart`, and
  `TauCeti.HasLaurentSeriesOnAnnulus.tendsto_laurentNegPart_cocompact`: convergence and analyticity
  of the positive part on `Metric.eball c R` and of the negative part on `(Metric.closedBall c r)ᶜ`
  (uniform on `(Metric.ball c r')ᶜ` for `r' > r`), with vanishing at infinity.
* `TauCeti.HasLaurentSeriesOnAnnulus.eq_laurentPosPart_add_laurentNegPart`,
  `TauCeti.HasLaurentSeriesOnAnnulus.eventuallyEq_laurentPosPart_add_laurentNegPart`, and
  `TauCeti.HasLaurentSeriesOnAnnulus.analyticOnNhd`: Laurent splitting on the open annulus (as a
  germ on `𝓝[≠] c` for punctured disks) and analyticity of the sum on the open annulus.
* `TauCeti.HasLaurentSeriesOnAnnulus.hasFPowerSeriesOnBall_update_of_neg_eq_zero`:
  removable-singularity extension across `c` when negative coefficients vanish.

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics 11,
  Springer, 2nd edition, 1978, Chapter V, §1.
* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.2.
-/

public section

open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `HasLaurentSeriesOnAnnulus f a c r R` states that `0 ≤ r`, `ENNReal.ofReal r < R`, and at every
point `w` of the open concentric annulus `Metric.eball c R \ Metric.closedBall c r` the
integer-indexed Laurent series `∑_{n ∈ ℤ} (w - c) ^ n • a n` has sum `f w`.

When `r = 0`, `Metric.closedBall c 0 = {c}`, so the domain is the punctured open disk
`Metric.eball c R \ {c}` (or the whole punctured plane `ℂ \ {c}` when `R = ⊤`). -/
structure HasLaurentSeriesOnAnnulus (f : ℂ → E) (a : ℤ → E) (c : ℂ) (r : ℝ) (R : ℝ≥0∞) : Prop where
  /-- The inner radius is nonnegative, excluding the center `c` from the open annulus. -/
  r_nonneg : 0 ≤ r
  /-- The open annulus is nonempty. -/
  r_lt : ENNReal.ofReal r < R
  /-- Pointwise convergence of the integer-indexed Laurent series on the open annulus. -/
  hasSum : ∀ {w : ℂ}, w ∈ eball c R \ closedBall c r →
    HasSum (fun n : ℤ => (w - c) ^ n • a n) (f w)

/-- Unbundled characterization of `HasLaurentSeriesOnAnnulus`. -/
theorem hasLaurentSeriesOnAnnulus_iff {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞} :
    HasLaurentSeriesOnAnnulus f a c r R ↔
      0 ≤ r ∧ ENNReal.ofReal r < R ∧
        ∀ ⦃w : ℂ⦄, w ∈ eball c R \ closedBall c r →
          HasSum (fun n : ℤ => (w - c) ^ n • a n) (f w) :=
  ⟨fun h => ⟨h.r_nonneg, h.r_lt, fun _ hw => h.hasSum hw⟩,
    fun ⟨hr, hlt, hs⟩ => ⟨hr, hlt, fun hw => hs hw⟩⟩

/-- A Laurent series centred at `c` that converges to `f w` at every `w ≠ c` is a Laurent series
of `f` on the whole punctured plane `ℂ \ {c}`. -/
theorem hasLaurentSeriesOnAnnulus_of_hasSum {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    (h : ∀ w ≠ c, HasSum (fun n : ℤ => (w - c) ^ n • a n) (f w)) :
    HasLaurentSeriesOnAnnulus f a c 0 ⊤ where
  r_nonneg := le_rfl
  r_lt := by simp
  hasSum {w} hw := h w (by simpa using hw.2)

/-- If the nonnegative-degree and the negative-degree halves of a Laurent series converge
separately at every point of an open annulus, with sums `g` and `h`, then the whole series
converges there to `g + h`. -/
theorem hasLaurentSeriesOnAnnulus_of_hasSum_of_hasSum {g h : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ}
    {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r < R)
    (hg : ∀ w ∈ eball c R \ closedBall c r, HasSum (fun n : ℕ => (w - c) ^ n • a n) (g w))
    (hh : ∀ w ∈ eball c R \ closedBall c r,
      HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))) (h w)) :
    HasLaurentSeriesOnAnnulus (g + h) a c r R :=
  hasLaurentSeriesOnAnnulus_iff.2 ⟨hr, hrR, fun w hw =>
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (w - c) ^ n • a n)
      (by simpa only [zpow_natCast] using hg w hw) (hh w hw)⟩

/-- If all Laurent coefficients vanish, then the function vanishes on the annulus. -/
theorem HasLaurentSeriesOnAnnulus.eqOn_zero {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (ha : ∀ n, a n = 0) :
    Set.EqOn f 0 (eball c R \ closedBall c r) := by
  intro z hz
  have hs : HasSum (fun _ : ℤ ↦ (0 : E)) (f z) := by
    simpa only [ha, smul_zero] using h.hasSum hz
  exact hs.unique hasSum_zero

/-- A polynomial has a Laurent expansion with zero coefficients outside its degree range. -/
lemma hasLaurentSeriesOnAnnulus_fin_sum_pow_smul {d : ℕ} (y : Fin d → E) :
    HasLaurentSeriesOnAnnulus (fun z : ℂ ↦ ∑ k : Fin d, z ^ (k : ℕ) • y k)
      (fun n : ℤ ↦ if h : 0 ≤ n ∧ n < (d : ℤ) then y ⟨n.toNat, by omega⟩ else 0) 0 0 ⊤ := by
  refine hasLaurentSeriesOnAnnulus_of_hasSum fun z _ ↦ ?_
  let f n := (z - 0) ^ n • (if h : 0 ≤ n ∧ n < (d : ℤ) then y ⟨n.toNat, by omega⟩ else 0)
  let e (k : Fin d) : ℤ := k
  have he : Function.Injective e := (Nat.cast_injective (R := ℤ)).comp Fin.val_injective
  refine (he.hasSum_iff (f := f) fun n hn ↦ ?_).mp ?_
  · by_cases h : 0 ≤ n ∧ n < (d : ℤ)
    · exact (hn ⟨⟨n.toNat, by omega⟩, Int.toNat_of_nonneg h.1⟩).elim
    · simp [f, h]
  · refine (hasSum_fintype fun k : Fin d ↦ z ^ (k : ℕ) • y k).congr_fun fun k ↦ ?_
    have hk : 0 ≤ (k : ℤ) ∧ (k : ℤ) < (d : ℤ) :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast k.isLt⟩
    simp [f, e, hk, zpow_natCast]

/-- A formal power series expansion on `Metric.eball c R` restricts to a Laurent series expansion on
the punctured disk `Metric.eball c R \ Metric.closedBall c 0` whose negative-degree coefficients
vanish and whose nonnegative-degree coefficients are `p.coeff n`. -/
theorem _root_.HasFPowerSeriesOnBall.hasLaurentSeriesOnAnnulus
    {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} {c : ℂ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p c R) :
    HasLaurentSeriesOnAnnulus f
      (fun n : ℤ => if 0 ≤ n then p.coeff n.toNat else 0) c 0 R where
  r_nonneg := le_rfl
  r_lt := by
    rw [ENNReal.ofReal_zero]
    exact hf.r_pos
  hasSum {w} hw := by
    let b : ℤ → E := fun n => if 0 ≤ n then p.coeff n.toNat else 0
    have hp : HasSum (fun n : ℕ => (w - c) ^ (n : ℤ) • b (n : ℤ)) (f w) := by
      refine (hf.hasSum_sub hw.1).congr_fun fun n => ?_
      have hb : b (n : ℤ) = p.coeff n := by
        dsimp only [b]
        rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
      rw [hb, zpow_natCast, p.apply_eq_pow_smul_coeff]
    have hn : HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • b (-((n : ℤ) + 1))) 0 := by
      have hzero : ∀ n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • b (-((n : ℤ) + 1)) = 0 := fun n => by
        have hnot : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
        dsimp only [b]
        rw [ite_eq_right hnot, smul_zero]
      simp_rw [hzero]
      exact hasSum_zero
    have htot := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (w - c) ^ n • b n) hp hn
    rwa [add_zero] at htot

/-- The formal multilinear power series whose `n`-th coefficient is `a n` (`n : ℕ`), representing
the nonnegative part of a Laurent series. -/
noncomputable def laurentPosPowerSeries (a : ℤ → E) : FormalMultilinearSeries ℂ ℂ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)

/-- Defining formula for the `n`-th term of `laurentPosPowerSeries`. -/
theorem laurentPosPowerSeries_def (a : ℤ → E) (n : ℕ) :
    laurentPosPowerSeries a n = ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n) := (rfl)

/-- The `n`-th scalar coefficient of `laurentPosPowerSeries a` is `a n`. -/
@[simp]
theorem coeff_laurentPosPowerSeries (a : ℤ → E) (n : ℕ) :
    (laurentPosPowerSeries a).coeff n = a n := by
  simp [laurentPosPowerSeries, FormalMultilinearSeries.coeff]

/-- The operator norm of `laurentPosPowerSeries a n` equals `‖a n‖`. -/
theorem norm_laurentPosPowerSeries (a : ℤ → E) (n : ℕ) :
    ‖laurentPosPowerSeries a n‖ = ‖a n‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (a n)

/-- Evaluating `laurentPosPowerSeries a n` on the constant tuple `fun _ => y` yields `y ^ n • a n`.
-/
theorem laurentPosPowerSeries_apply (a : ℤ → E) (n : ℕ) (y : ℂ) :
    laurentPosPowerSeries a n (fun _ => y) = y ^ n • a n := by
  simp [laurentPosPowerSeries]

/-- For circle Laurent coefficients, `laurentPosPowerSeries` is literally Mathlib's
`cauchyPowerSeries`. -/
@[simp]
theorem laurentPosPowerSeries_circleLaurentCoeff (f : ℂ → E) (c : ℂ) (R : ℝ) :
    laurentPosPowerSeries (circleLaurentCoeff f c R) = cauchyPowerSeries f c R := by
  ext1 n
  rw [laurentPosPowerSeries, circleLaurentCoeff_natCast]
  exact (cauchyPowerSeries f c R).mkPiRing_coeff_eq n

/-- The nonnegative-degree sum `∑' n : ℕ, (w - c) ^ n • a n` of a Laurent series. -/
noncomputable def laurentPosPart (a : ℤ → E) (c w : ℂ) : E :=
  ∑' n : ℕ, (w - c) ^ n • a n

/-- Defining series formula for `laurentPosPart`. -/
theorem laurentPosPart_def (a : ℤ → E) (c w : ℂ) :
    laurentPosPart a c w = ∑' n : ℕ, (w - c) ^ n • a n := (rfl)

/-- The negative-degree (principal) sum `∑' n : ℕ, (w - c) ^ (-(n + 1)) • a (-(n + 1))` of a
Laurent series. -/
noncomputable def laurentNegPart (a : ℤ → E) (c w : ℂ) : E :=
  ∑' n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))

/-- Defining series formula for `laurentNegPart`. -/
theorem laurentNegPart_def (a : ℤ → E) (c w : ℂ) :
    laurentNegPart a c w = ∑' n : ℕ, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)) := (rfl)

/-- At the center `c`, `laurentPosPart a c c` evaluates to the constant term `a 0`. -/
@[simp]
theorem laurentPosPart_at_center (a : ℤ → E) (c : ℂ) :
    laurentPosPart a c c = a 0 := by
  rw [laurentPosPart, sub_self, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_smul]

/-- When all negative-degree Laurent coefficients vanish, `laurentNegPart` is identically zero. -/
theorem laurentNegPart_eq_zero_of_neg_eq_zero {a : ℤ → E}
    (ha : ∀ k : ℕ, a (-((k : ℤ) + 1)) = 0) (c w : ℂ) :
    laurentNegPart a c w = 0 := by
  rw [laurentNegPart_def]
  simp_rw [ha, smul_zero, tsum_zero]

/-- When the Laurent coefficients of degree below `-m` vanish, `laurentNegPart` is the finite sum
of its terms of degrees `-1, …, -m`. -/
theorem laurentNegPart_eq_sum_range {a : ℤ → E} {m : ℕ} (ha : ∀ n < -(m : ℤ), a n = 0) (c w : ℂ) :
    laurentNegPart a c w =
      ∑ k ∈ Finset.range m, (w - c) ^ (-((k : ℤ) + 1)) • a (-((k : ℤ) + 1)) := by
  rw [laurentNegPart_def]
  refine tsum_eq_sum fun k hk => ?_
  rw [ha _ (by simp only [Finset.mem_range] at hk; omega), smul_zero]

namespace HasLaurentSeriesOnAnnulus

/-- The outer radius of a convergent Laurent series on an open annulus is strictly positive. -/
theorem outerRadius_pos {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) : 0 < R :=
  lt_of_le_of_lt zero_le h.r_lt

/-- Every convergent Laurent series on `Metric.eball c R \ Metric.closedBall c r` admits an
interior circle radius `ρ` with `r < ρ` and `ENNReal.ofReal ρ < R`. -/
theorem exists_radius {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    ∃ ρ : ℝ, r < ρ ∧ ENNReal.ofReal ρ < R :=
  let ⟨ρ, _, hrρ, hρR⟩ := ENNReal.lt_iff_exists_real_btwn.1 h.r_lt
  ⟨ρ, (ENNReal.ofReal_lt_ofReal_iff'.1 hrρ).1, hρR⟩

/-- Restriction of a Laurent series expansion to a concentric subannulus. -/
theorem mono {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r r' : ℝ} {R R' : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hr : r ≤ r') (hR : R' ≤ R)
    (hrR' : ENNReal.ofReal r' < R') :
    HasLaurentSeriesOnAnnulus f a c r' R' where
  r_nonneg := h.r_nonneg.trans hr
  r_lt := hrR'
  hasSum hw := h.hasSum ⟨eball_subset_eball hR hw.1,
    fun hmem => hw.2 (closedBall_subset_closedBall hr hmem)⟩

/-- Given `r' > r`, every convergent Laurent series on `Metric.eball c R \ Metric.closedBall c r`
admits an interior circle radius `ρ` with `r < ρ`, `ρ < r'`, and `ENNReal.ofReal ρ < R`. -/
theorem exists_radius_lt {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r r' : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrr' : r < r') :
    ∃ ρ : ℝ, r < ρ ∧ ρ < r' ∧ ENNReal.ofReal ρ < R := by
  have hr'_pos : 0 < r' := h.r_nonneg.trans_lt hrr'
  have hmin : ENNReal.ofReal r < min (ENNReal.ofReal r') R :=
    lt_min ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hrr') h.r_lt
  obtain ⟨ρ, hrρ, hρmin⟩ := (h.mono le_rfl (min_le_right _ _) hmin).exists_radius
  exact ⟨ρ, hrρ, (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mp (lt_min_iff.mp hρmin).1,
    (lt_min_iff.mp hρmin).2⟩

/-- Functions agreeing on the open annulus share the same Laurent series expansions. -/
theorem congr {f g : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hfg : EqOn f g (eball c R \ closedBall c r)) :
    HasLaurentSeriesOnAnnulus g a c r R where
  r_nonneg := h.r_nonneg
  r_lt := h.r_lt
  hasSum hw := hfg hw ▸ h.hasSum hw

/-- The zero function has the zero Laurent series on any nonempty open annulus. -/
theorem zero (c : ℂ) {r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r < R) :
    HasLaurentSeriesOnAnnulus (fun _ => (0 : E)) (fun _ => 0) c r R where
  r_nonneg := hr
  r_lt := hrR
  hasSum _ := by simp

/-- Termwise addition of Laurent series on the same open annulus. -/
theorem add {f g : ℂ → E} {a b : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hf : HasLaurentSeriesOnAnnulus f a c r R)
    (hg : HasLaurentSeriesOnAnnulus g b c r R) :
    HasLaurentSeriesOnAnnulus (fun w => f w + g w) (fun n => a n + b n) c r R where
  r_nonneg := hf.r_nonneg
  r_lt := hf.r_lt
  hasSum hw := by
    simpa only [smul_add] using (hf.hasSum hw).add (hg.hasSum hw)

/-- Termwise negation of a Laurent series on an open annulus. -/
theorem neg {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hf : HasLaurentSeriesOnAnnulus f a c r R) :
    HasLaurentSeriesOnAnnulus (fun w => -f w) (fun n => -a n) c r R where
  r_nonneg := hf.r_nonneg
  r_lt := hf.r_lt
  hasSum hw := by
    simpa only [smul_neg] using (hf.hasSum hw).neg

/-- Termwise subtraction of Laurent series on the same open annulus. -/
theorem sub {f g : ℂ → E} {a b : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hf : HasLaurentSeriesOnAnnulus f a c r R)
    (hg : HasLaurentSeriesOnAnnulus g b c r R) :
    HasLaurentSeriesOnAnnulus (fun w => f w - g w) (fun n => a n - b n) c r R where
  r_nonneg := hf.r_nonneg
  r_lt := hf.r_lt
  hasSum hw := by
    simpa only [smul_sub] using (hf.hasSum hw).sub (hg.hasSum hw)

/-- A continuous complex linear map acts termwise on a Laurent series. -/
theorem map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (L : E →L[ℂ] F) :
    HasLaurentSeriesOnAnnulus (fun z ↦ L (f z)) (fun k ↦ L (a k)) c r R where
  r_nonneg := h.r_nonneg
  r_lt := h.r_lt
  hasSum hz := by
    simpa only [Function.comp_def, map_smul] using (h.hasSum hz).map L L.continuous

/-- Scalar multiplication of a Laurent series by a complex constant. -/
theorem const_smul {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hf : HasLaurentSeriesOnAnnulus f a c r R) (b : ℂ) :
    HasLaurentSeriesOnAnnulus (fun w => b • f w) (fun n => b • a n) c r R where
  r_nonneg := hf.r_nonneg
  r_lt := hf.r_lt
  hasSum hw := by
    simpa only [smul_comm _ b] using (hf.hasSum hw).const_smul b

/-- A Laurent monomial `(w - c) ^ m • v` has the single-term Laurent expansion supported at `m`. -/
theorem sub_zpow_smul (v : E) (c : ℂ) (m : ℤ) {r : ℝ} {R : ℝ≥0∞}
    (hr : 0 ≤ r) (hrR : ENNReal.ofReal r < R) :
    HasLaurentSeriesOnAnnulus (fun w => (w - c) ^ m • v)
      (fun n => if n = m then v else 0) c r R where
  r_nonneg := hr
  r_lt := hrR
  hasSum {w} _ := by
    refine (hasSum_ite_eq m ((w - c) ^ m • v)).congr_fun fun n => ?_
    split_ifs with hnm
    · subst n; rfl
    · simp

/-- Multiplication by an integer power of `z - c` shifts the Laurent coefficients. -/
theorem sub_zpow_smul_series {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (d : ℤ) :
    HasLaurentSeriesOnAnnulus (fun z ↦ (z - c) ^ d • f z) (fun k ↦ a (k - d)) c r R where
  r_nonneg := h.r_nonneg
  r_lt := h.r_lt
  hasSum {z} hz := by
    have hz0 : z - c ≠ 0 := fun he ↦
      hz.2 ((sub_eq_zero.mp he).symm ▸ mem_closedBall_self h.r_nonneg)
    refine ((Equiv.subRight d).hasSum_iff.mpr
      ((h.hasSum hz).const_smul ((z - c) ^ d))).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, smul_smul]
    congr 2
    rw [← zpow_add₀ hz0, add_sub_cancel]

/-- Multiplication by a natural power of `z - c` shifts the Laurent coefficients. -/
theorem sub_pow_smul_series {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (d : ℕ) :
    HasLaurentSeriesOnAnnulus (fun z ↦ (z - c) ^ d • f z) (fun k ↦ a (k - d)) c r R := by
  simpa only [zpow_natCast] using h.sub_zpow_smul_series (d : ℤ)

/-- Precomposing with dilation about the center divides both radii by the dilation norm. -/
theorem rescale {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (q : ℂ) (hq : q ≠ 0) :
    HasLaurentSeriesOnAnnulus (fun z ↦ f (c + q * (z - c))) (fun k ↦ q ^ k • a k)
      c (r / ‖q‖) (R / ‖q‖ₑ) := by
  rw [← ofReal_norm]
  have hp := norm_pos_iff.mpr hq
  have hn := (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨div_nonneg h.r_nonneg hp.le, ?_, fun {z} hz ↦ ?_⟩
  · rw [ENNReal.ofReal_div_of_pos hp]
    exact ENNReal.div_lt_div_right hn ENNReal.ofReal_ne_top h.r_lt
  have hz' : c + q * (z - c) ∈ eball c R \ closedBall c r := by
    simp only [Set.mem_sdiff, mem_eball, edist_dist, mem_closedBall, not_le, dist_eq_norm,
      add_sub_cancel_left, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)] at hz ⊢
    constructor
    · simpa only [mul_comm (ENNReal.ofReal ‖q‖)] using
        (ENNReal.lt_div_iff_mul_lt (Or.inl hn) (Or.inl ENNReal.ofReal_ne_top)).mp hz.1
    · simpa only [mul_comm ‖q‖] using (div_lt_iff₀ hp).mp hz.2
  exact (h.hasSum hz').congr_fun fun k ↦ by
    simp only [add_sub_cancel_left, mul_zpow, smul_smul, mul_comm (q ^ k)]

/-- For `q ≠ 0`, if `f` has Laurent coefficients `a` on `ℂˣ`, then `z ↦ f (q * z)`
has Laurent coefficients `q ^ k • a k` on `ℂˣ`. -/
theorem rescale_mul_zero_top {f : ℂ → E} {a : ℤ → E}
    (h : HasLaurentSeriesOnAnnulus f a 0 0 ⊤) (q : ℂ) (hq : q ≠ 0) :
    HasLaurentSeriesOnAnnulus (fun z ↦ f (q * z)) (fun k ↦ q ^ k • a k) 0 0 ⊤ := by
  simpa only [sub_zero, zero_add, zero_div, ENNReal.top_div_of_ne_top eNorm_ne_top]
    using h.rescale q hq

/-- The radius of convergence of the nonnegative formal power series `laurentPosPowerSeries a` is
at least the outer radius `R`. -/
theorem le_radius_laurentPosPowerSeries {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    R ≤ (laurentPosPowerSeries a).radius := by
  refine le_of_forall_lt fun q hqR => ?_
  obtain ⟨q', hq'max, hq'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (max_lt h.r_lt hqR)
  have hrq' : r < (q' : ℝ) :=
    (ENNReal.ofReal_lt_coe_iff h.r_nonneg).mp ((le_max_left _ _).trans_lt hq'max)
  have hq'_pos : 0 < (q' : ℝ) := h.r_nonneg.trans_lt hrq'
  have hqq' : q < (q' : ℝ≥0∞) := (le_max_right _ _).trans_lt hq'max
  let w₁ : ℂ := c + (q' : ℝ)
  have hw₁ : w₁ ∈ eball c R \ closedBall c r :=
    sphere_subset_eball_sdiff_closedBall hrq' (by simpa using hq'R)
      (by simp [w₁, abs_of_pos hq'_pos])
  have htend₁ : Tendsto (fun n : ℕ => ‖laurentPosPowerSeries a n‖ * (q' : ℝ) ^ n) atTop (𝓝 0) := by
    have hcof := ((h.hasSum hw₁).summable.tendsto_cofinite_zero.comp
      Nat.cast_injective.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hcof
    refine hcof.congr fun n => ?_
    simp [w₁, zpow_natCast, norm_smul, abs_of_pos hq'_pos, mul_comm]
  exact hqq'.trans_le ((laurentPosPowerSeries a).le_radius_of_tendsto htend₁)

/-- Pointwise convergence of a Laurent series on an open annulus implies absolute norm-power
summability of its nonnegative-degree terms on every interior circle of radius `ρ ∈ (r, R)`. -/
theorem summable_norm_mul_pow {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    Summable (fun n : ℕ => ‖a n‖ * ρ ^ n) := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let ρnn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ := rfl
  have hlt : (ρnn : ℝ≥0∞) < (laurentPosPowerSeries a).radius := by
    rw [← ENNReal.ofReal_coe_nnreal, hcoe]
    exact hρR.trans_le h.le_radius_laurentPosPowerSeries
  simpa only [norm_laurentPosPowerSeries, hcoe] using
    (laurentPosPowerSeries a).summable_norm_mul_pow hlt

/-- Auxiliary formal power series in the inverted coordinate `(w - c)⁻¹`, with zero constant term
and `(n + 1)`-th coefficient `a (-(n + 1))`. -/
private noncomputable def negCoordPowerSeries (a : ℤ → E) : FormalMultilinearSeries ℂ ℂ E
  | 0 => 0
  | n + 1 => ContinuousMultilinearMap.mkPiRing ℂ (Fin (n + 1)) (a (-((n : ℤ) + 1)))

private theorem negCoordPowerSeries_apply_zero (a : ℤ → E) (u : ℂ) :
    negCoordPowerSeries a 0 (fun _ => u) = 0 := (rfl)

private theorem negCoordPowerSeries_apply_succ (a : ℤ → E) (n : ℕ) (u : ℂ) :
    negCoordPowerSeries a (n + 1) (fun _ => u) = u ^ (n + 1) • a (-((n : ℤ) + 1)) := by
  simp [negCoordPowerSeries]

private theorem norm_negCoordPowerSeries_succ (a : ℤ → E) (n : ℕ) :
    ‖negCoordPowerSeries a (n + 1)‖ = ‖a (-((n : ℤ) + 1))‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (a (-((n : ℤ) + 1)))

private theorem le_radius_negCoordPowerSeries {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    ENNReal.ofReal ρ⁻¹ ≤ (negCoordPowerSeries a).radius := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let w₂ : ℂ := c + ρ
  have hw₂ : w₂ ∈ eball c R \ closedBall c r :=
    sphere_subset_eball_sdiff_closedBall hrρ hρR (by simp [w₂, abs_of_pos hρ_pos])
  have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
    intro m n hmn; dsimp only at hmn; omega
  have htend_succ :
      Tendsto (fun n : ℕ => ‖negCoordPowerSeries a (n + 1)‖ * (ρ⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have hcof := ((h.hasSum hw₂).summable.tendsto_cofinite_zero.comp hinj.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hcof
    refine hcof.congr fun n => ?_
    simp only [Function.comp_def, norm_negCoordPowerSeries_succ, inv_pow, ← zpow_negSucc,
      Int.negSucc_eq]
    simp [w₂, norm_smul, abs_of_pos hρ_pos, mul_comm]
  let ρnn : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.2 hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ⁻¹ := rfl
  have hrad : (ρnn : ℝ≥0∞) ≤ (negCoordPowerSeries a).radius :=
    (negCoordPowerSeries a).le_radius_of_tendsto (r := ρnn)
      ((tendsto_add_atTop_iff_nat 1).mp htend_succ)
  rwa [← ENNReal.ofReal_coe_nnreal, hcoe] at hrad

/-- Pointwise convergence of a Laurent series on an open annulus implies absolute norm-power
summability of its negative-degree terms on every interior circle of radius `ρ ∈ (r, R)`. -/
theorem summable_norm_mul_zpow_neg_add_one {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    Summable (fun n : ℕ => ‖a (-((n : ℤ) + 1))‖ * ρ ^ (-((n : ℤ) + 1))) := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let r₁ : ℝ := (r + ρ) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [h.r_nonneg]
  have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁ρ : r₁ < ρ := by dsimp [r₁]; linarith
  have hr₁R : ENNReal.ofReal r₁ < R :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hr₁ρ).trans hρR
  let ρnn : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.2 hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ⁻¹ := rfl
  have hlt : (ρnn : ℝ≥0∞) < (negCoordPowerSeries a).radius := by
    refine lt_of_lt_of_le ?_ (h.le_radius_negCoordPowerSeries hrr₁ hr₁R)
    rw [← ENNReal.ofReal_coe_nnreal, hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hr₁_pos)).mpr (inv_strictAnti₀ hr₁_pos hr₁ρ)
  have hsum := (summable_nat_add_iff 1).mpr ((negCoordPowerSeries a).summable_norm_mul_pow hlt)
  refine hsum.congr fun n => ?_
  simp only [norm_negCoordPowerSeries_succ, hcoe, inv_pow, ← zpow_negSucc, Int.negSucc_eq]

/-- Pointwise convergence of a Laurent series on an open annulus automatically yields absolute
norm-power summability `∑_{n ∈ ℤ} ‖a n‖ * ρ ^ n < ∞` on every interior circle of radius
`ρ ∈ (r, R)`. -/
theorem summable_norm_mul_zpow {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    Summable (fun n : ℤ => ‖a n‖ * ρ ^ n) :=
  Summable.of_nat_of_neg_add_one
    (by simpa only [zpow_natCast] using h.summable_norm_mul_pow hrρ hρR)
    (h.summable_norm_mul_zpow_neg_add_one hrρ hρR)

/-- If the circles of radii `ρ'` and `ρ'⁻¹` lie inside the annulus and `ρ' ≥ 1`, both tails
are absolutely summable with exponential weight `ρ' ^ |n|`. -/
theorem summable_norm_mul_zpow_abs {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ' : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hρ' : 1 ≤ ρ')
    (hr : r < ρ'⁻¹) (hR : ENNReal.ofReal ρ' < R) :
    Summable fun n : ℤ ↦ ‖a n‖ * ρ' ^ |n| := by
  have hle : ρ'⁻¹ ≤ ρ' := (inv_le_one_of_one_le₀ hρ').trans hρ'
  have hpos := h.summable_norm_mul_pow (hr.trans_le hle) hR
  have hneg := h.summable_norm_mul_zpow_neg_add_one hr ((ENNReal.ofReal_le_ofReal hle).trans_lt hR)
  exact Summable.of_nat_of_neg_add_one
    (hpos.congr fun n ↦ by simp [abs_of_nonneg (Int.natCast_nonneg n)])
    (hneg.congr fun n ↦ by
      rw [abs_neg, abs_of_nonneg (by positivity), _root_.inv_zpow, _root_.zpow_neg, inv_inv])

/-- On any closed concentric subannulus `Metric.closedBall c R' \ Metric.ball c r'` inside the open
annulus, the Laurent terms admit a uniform summable norm majorant. -/
theorem exists_summable_norm_bound_on_closedAnnulus {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r' R' : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hrr' : r < r') (hr'R' : r' ≤ R') (hR'R : ENNReal.ofReal R' < R) :
    ∃ B : ℤ → ℝ, Summable B ∧
      ∀ n : ℤ, ∀ w ∈ closedBall c R' \ ball c r', ‖(w - c) ^ n • a n‖ ≤ B n := by
  have hr'_pos : 0 < r' := h.r_nonneg.trans_lt hrr'
  have hrR' : r < R' := hrr'.trans_le hr'R'
  have hr'R : ENNReal.ofReal r' < R :=
    (ENNReal.ofReal_le_ofReal hr'R').trans_lt hR'R
  refine ⟨fun n : ℤ => if 0 ≤ n then ‖a n‖ * R' ^ n else ‖a n‖ * r' ^ n, ?_, ?_⟩
  · apply Summable.of_nat_of_neg_add_one
    · simpa only [Nat.cast_nonneg, ↓reduceIte, zpow_natCast] using
        h.summable_norm_mul_pow hrR' hR'R
    · simpa only [← Int.negSucc_eq, Int.negSucc_not_nonneg, ↓reduceIte] using
        h.summable_norm_mul_zpow_neg_add_one hrr' hr'R
  · intro n w hw
    have hw_le : ‖w - c‖ ≤ R' := by simpa only [mem_closedBall, dist_eq_norm] using hw.1
    have hr'_le : r' ≤ ‖w - c‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hw.2
    dsimp only
    rw [norm_smul, norm_zpow, mul_comm]
    cases n with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, zpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le n) (norm_nonneg _)
    | negSucc k =>
      simp only [Int.negSucc_not_nonneg, ↓reduceIte, zpow_negSucc]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hr'_pos (k + 1)) (pow_le_pow_left₀ hr'_pos.le hr'_le (k + 1)))
        (norm_nonneg _)

/-- On any closed concentric subannulus inside the open annulus, the finite partial sums of the
Laurent series converge uniformly to `f`. -/
theorem tendstoUniformlyOn_closedAnnulus {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r' R' : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hrr' : r < r') (hr'R' : r' ≤ R') (hR'R : ENNReal.ofReal R' < R) :
    TendstoUniformlyOn (fun (t : Finset ℤ) w => ∑ n ∈ t, (w - c) ^ n • a n) f atTop
      (closedBall c R' \ ball c r') := by
  obtain ⟨B, hB, hbound⟩ := h.exists_summable_norm_bound_on_closedAnnulus hrr' hr'R' hR'R
  have hsub : closedBall c R' \ ball c r' ⊆ eball c R \ closedBall c r :=
    closedBall_sdiff_ball_subset_eball_sdiff_closedBall hrr' hR'R
  let e : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have he : TendstoUniformlyOn
      (fun (t : Finset ℤ) w => ∑ n ∈ t, e ((w - c) ^ n • a n)) (fun w => e (f w)) atTop
      (closedBall c R' \ ball c r') := by
    refine (tendstoUniformlyOn_tsum hB fun n w hw => ?_).congr_right fun w hw => ?_
    · rw [e.norm_map]
      exact hbound n w hw
    · exact ((h.hasSum (hsub hw)).map e e.continuous).tsum_eq
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro ε hε
  filter_upwards [he ε hε] with t ht w hw
  simpa only [← map_sum, e.isometry.dist_eq] using ht w hw

/-- Outside any open disk `Metric.ball c r'` of radius `r' > r`, the negative-degree Laurent terms
admit a uniform summable norm majorant on the entire unbounded exterior `(Metric.ball c r')ᶜ`. -/
theorem exists_summable_norm_bound_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r' : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R) (hrr' : r < r') :
    ∃ B : ℕ → ℝ, Summable B ∧
      ∀ n : ℕ, ∀ w ∈ (ball c r')ᶜ,
        ‖(w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))‖ ≤ B n := by
  obtain ⟨ρ, hrρ, hρr', hρR⟩ := h.exists_radius_lt hrr'
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  refine ⟨fun n : ℕ => ‖a (-((n : ℤ) + 1))‖ * ρ ^ (-((n : ℤ) + 1)),
    h.summable_norm_mul_zpow_neg_add_one hrρ hρR, fun n w hw => ?_⟩
  have hρw : ρ ≤ ‖w - c‖ :=
    hρr'.le.trans (by simpa only [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hw)
  dsimp only
  rw [norm_smul, norm_zpow, mul_comm, ← Int.negSucc_eq, zpow_negSucc, zpow_negSucc]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos hρ_pos (n + 1)) (pow_le_pow_left₀ hρ_pos.le hρw (n + 1))) (norm_nonneg _)

private theorem inv_sub_mem_eball_radius_negCoordPowerSeries
    {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    (w - c)⁻¹ ∈ eball (0 : ℂ) (negCoordPowerSeries a).radius := by
  have hrw : r < dist w c := not_le.mp (mt mem_closedBall.mpr hw)
  obtain ⟨ρ, hrρ, hρw, hρR⟩ := h.exists_radius_lt hrw
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  refine eball_subset_eball (h.le_radius_negCoordPowerSeries hrρ hρR) ?_
  rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
  have hnorm : ‖(w - c)⁻¹‖ < ρ⁻¹ := by
    rw [norm_inv]
    exact inv_strictAnti₀ hρ_pos (by simpa only [dist_eq_norm] using hρw)
  exact ENNReal.coe_lt_ofReal.mpr hnorm

private theorem radius_negCoordPowerSeries_pos
    {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    0 < (negCoordPowerSeries a).radius := by
  have hw : c + ((r + 1 : ℝ) : ℂ) ∉ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [h.r_nonneg])]
    linarith
  exact zero_le.trans_lt (mem_eball.mp (h.inv_sub_mem_eball_radius_negCoordPowerSeries hw))

section CompleteSpace

variable [CompleteSpace E]

/-- The positive-degree part of a Laurent series on `Metric.eball c R \ Metric.closedBall c r`
converges as a formal power series on the entire open disk `Metric.eball c R`, including at `c`. -/
theorem hasFPowerSeriesOnBall_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    HasFPowerSeriesOnBall (laurentPosPart a c) (laurentPosPowerSeries a) c R where
  r_le := h.le_radius_laurentPosPowerSeries
  r_pos := h.outerRadius_pos
  hasSum {y} hy := by
    have hp := (laurentPosPowerSeries a).hasSum
      (eball_subset_eball h.le_radius_laurentPosPowerSeries hy)
    rw [FormalMultilinearSeries.sum] at hp
    simpa only [laurentPosPowerSeries_apply, laurentPosPart, add_sub_cancel_left] using hp

/-- The nonnegative part `laurentPosPart a c` has convergent series throughout `Metric.eball c R`.
-/
theorem hasSum_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R) :
    HasSum (fun n : ℕ => (w - c) ^ n • a n) (laurentPosPart a c w) := by
  simpa only [laurentPosPowerSeries_apply] using
    h.hasFPowerSeriesOnBall_laurentPosPart.hasSum_sub hw

/-- The nonnegative part `laurentPosPart a c` is complex-analytic on the entire disk
`Metric.eball c R`. -/
theorem analyticOnNhd_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    AnalyticOnNhd ℂ (laurentPosPart a c) (eball c R) :=
  h.hasFPowerSeriesOnBall_laurentPosPart.analyticOnNhd

/-- The nonnegative part `laurentPosPart a c` is complex-differentiable on the entire disk
`Metric.eball c R`. -/
theorem differentiableOn_laurentPosPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    DifferentiableOn ℂ (laurentPosPart a c) (eball c R) :=
  h.analyticOnNhd_laurentPosPart.differentiableOn

private theorem hasSum_negCoordPowerSeries_sum
    {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)))
      ((negCoordPowerSeries a).sum (w - c)⁻¹) := by
  have hp := (negCoordPowerSeries a).hasSum (h.inv_sub_mem_eball_radius_negCoordPowerSeries hw)
  rw [← hasSum_nat_add_iff' 1] at hp
  simpa only [Finset.sum_range_one, negCoordPowerSeries_apply_zero, sub_zero,
    negCoordPowerSeries_apply_succ, inv_pow, ← zpow_negSucc, Int.negSucc_eq] using hp

private theorem laurentNegPart_eq_negCoordPowerSeries_sum
    {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    laurentNegPart a c w = (negCoordPowerSeries a).sum (w - c)⁻¹ := by
  rw [laurentNegPart]
  exact (h.hasSum_negCoordPowerSeries_sum hw).tsum_eq

/-- The negative part `laurentNegPart a c` converges at every point outside `Metric.closedBall c r`
(in particular on the whole punctured plane `ℂ \ {c}` when `r = 0`). -/
theorem hasSum_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∉ closedBall c r) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)))
      (laurentNegPart a c w) := by
  rw [h.laurentNegPart_eq_negCoordPowerSeries_sum hw]
  exact h.hasSum_negCoordPowerSeries_sum hw

/-- On the unbounded exterior `(Metric.ball c r')ᶜ` of any open disk of radius `r' > r`, the finite
partial sums of the negative-degree Laurent terms converge uniformly to `laurentNegPart a c`. -/
theorem tendstoUniformlyOn_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r' : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R) (hrr' : r < r') :
    TendstoUniformlyOn
      (fun (t : Finset ℕ) w => ∑ n ∈ t, (w - c) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)))
      (laurentNegPart a c) atTop (ball c r')ᶜ := by
  obtain ⟨B, hB, hbound⟩ := h.exists_summable_norm_bound_laurentNegPart hrr'
  refine (tendstoUniformlyOn_tsum hB hbound).congr_right fun w hw => ?_
  exact (h.hasSum_laurentNegPart fun hwc => hw (closedBall_subset_ball hrr' hwc)).tsum_eq

/-- The negative part `laurentNegPart a c` is complex-analytic on `(Metric.closedBall c r)ᶜ`
(the whole punctured plane `ℂ \ {c}` when `r = 0`). -/
theorem analyticOnNhd_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    AnalyticOnNhd ℂ (laurentNegPart a c) (closedBall c r)ᶜ := by
  intro w₀ hw₀
  have hfp := (negCoordPowerSeries a).hasFPowerSeriesOnBall h.radius_negCoordPowerSeries_pos
  have han_sum : AnalyticAt ℂ (negCoordPowerSeries a).sum (w₀ - c)⁻¹ :=
    hfp.analyticOnNhd _ (h.inv_sub_mem_eball_radius_negCoordPowerSeries hw₀)
  have hw₀_ne : w₀ - c ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp (h.r_nonneg.trans_lt (not_le.mp (mt mem_closedBall.mpr hw₀))))
  have hinv_an : AnalyticAt ℂ (fun z : ℂ => (z - c)⁻¹) w₀ :=
    ((analyticAt_id (𝕜 := ℂ)).fun_sub analyticAt_const).fun_inv hw₀_ne
  refine (AnalyticAt.comp (f := fun z : ℂ => (z - c)⁻¹) (x := w₀) han_sum hinv_an).congr ?_
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw₀] with z hz
  exact (h.laurentNegPart_eq_negCoordPowerSeries_sum hz).symm

/-- The negative part `laurentNegPart a c` is complex-differentiable on `(Metric.closedBall c r)ᶜ`.
-/
theorem differentiableOn_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    DifferentiableOn ℂ (laurentNegPart a c) (closedBall c r)ᶜ :=
  h.analyticOnNhd_laurentNegPart.differentiableOn

omit [CompleteSpace E] in
private theorem negCoordPowerSeries_sum_zero (a : ℤ → E) :
    (negCoordPowerSeries a).sum 0 = 0 := by
  rw [FormalMultilinearSeries.sum, tsum_eq_single 0]
  · exact negCoordPowerSeries_apply_zero a 0
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [negCoordPowerSeries_apply_succ]
    simp

/-- In the reciprocal coordinate at infinity, the negative Laurent part is holomorphic
on the open disk of reciprocal inner radius, including the origin. -/
theorem differentiableOn_laurentNegPart_inv
    {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    DifferentiableOn ℂ (fun w : ℂ ↦ laurentNegPart a c (c + w⁻¹))
      (eball 0 (ENNReal.ofReal r)⁻¹) := by
  have hout (w : ℂ) (hw : w ∈ eball (0 : ℂ) (ENNReal.ofReal r)⁻¹) (hne : w ≠ 0) :
      c + w⁻¹ ∉ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_inv, not_le]
    rcases h.r_nonneg.eq_or_lt with hr | hr
    · rw [← hr]
      exact inv_pos.mpr (norm_pos_iff.mpr hne)
    rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_inv_of_pos hr] at hw
    exact (lt_inv_comm₀ hr (norm_pos_iff.mpr hne)).mpr (ENNReal.coe_lt_ofReal.mp hw)
  have hfp := (negCoordPowerSeries a).hasFPowerSeriesOnBall h.radius_negCoordPowerSeries_pos
  refine (hfp.analyticOnNhd.differentiableOn.mono ?_).congr ?_
  · intro w hw
    by_cases hne : w = 0
    · exact hne ▸ mem_eball_self h.radius_negCoordPowerSeries_pos
    simpa only [add_sub_cancel_left, inv_inv] using
      h.inv_sub_mem_eball_radius_negCoordPowerSeries (hout w hw hne)
  · intro w hw
    by_cases hne : w = 0
    · simp only [hne, inv_zero, add_zero, negCoordPowerSeries_sum_zero, laurentNegPart, sub_self]
      trans ∑' _ : ℕ, (0 : E)
      · exact tsum_congr fun n ↦ by
          rw [zero_zpow _ (by omega : -((n : ℤ) + 1) ≠ 0), zero_smul]
      exact tsum_zero
    simpa only [add_sub_cancel_left, inv_inv] using
      h.laurentNegPart_eq_negCoordPowerSeries_sum (hout w hw hne)

/-- The negative part `laurentNegPart a c` vanishes at infinity (`Filter.cocompact ℂ`). -/
theorem tendsto_laurentNegPart_cocompact {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    Tendsto (laurentNegPart a c) (cocompact ℂ) (𝓝 0) := by
  have h0_mem : (0 : ℂ) ∈ eball (0 : ℂ) (negCoordPowerSeries a).radius :=
    mem_eball_self h.radius_negCoordPowerSeries_pos
  have hcont0 : ContinuousAt (negCoordPowerSeries a).sum 0 :=
    (negCoordPowerSeries a).continuousOn.continuousAt (isOpen_eball.mem_nhds h0_mem)
  have hsum0 := negCoordPowerSeries_sum_zero a
  have hinv : Tendsto (fun z : ℂ => (z - c)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)
  have hcomp : Tendsto (fun z : ℂ => (negCoordPowerSeries a).sum (z - c)⁻¹) (cocompact ℂ) (𝓝 0) :=
    hsum0 ▸ hcont0.tendsto.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [(isCompact_closedBall c r).compl_mem_cocompact] with z hz
  exact (h.laurentNegPart_eq_negCoordPowerSeries_sum hz).symm

/-- On the open annulus, `f` splits as the sum of its nonnegative and negative Laurent parts. -/
theorem eq_laurentPosPart_add_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R \ closedBall c r) :
    f w = laurentPosPart a c w + laurentNegPart a c w := by
  have hp : HasSum (fun n : ℕ => (w - c) ^ (n : ℤ) • a (n : ℤ)) (laurentPosPart a c w) := by
    simpa only [zpow_natCast] using h.hasSum_laurentPosPart hw.1
  have hn := h.hasSum_laurentNegPart hw.2
  exact (h.hasSum hw).unique (hp.of_nat_of_neg_add_one hn)

/-- On a punctured disk (`r = 0`), `f` agrees on `𝓝[≠] c` with the sum of its nonnegative and
negative Laurent parts. -/
theorem eventuallyEq_laurentPosPart_add_laurentNegPart {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c 0 R) :
    f =ᶠ[𝓝[≠] c] laurentPosPart a c + laurentNegPart a c := by
  filter_upwards [sdiff_mem_nhdsWithin_compl (eball_mem_nhds c h.outerRadius_pos) {c}] with w hw
  exact h.eq_laurentPosPart_add_laurentNegPart (by rwa [closedBall_zero])

/-- Any function admitting a convergent Laurent series on an open annulus is complex-analytic on
that annulus. -/
theorem analyticOnNhd {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    AnalyticOnNhd ℂ f (eball c R \ closedBall c r) := by
  have hopen : IsOpen (eball c R \ closedBall c r) := isOpen_eball.sdiff isClosed_closedBall
  intro w hw
  refine ((h.analyticOnNhd_laurentPosPart w hw.1).add
    (h.analyticOnNhd_laurentNegPart w hw.2)).congr ?_
  filter_upwards [hopen.mem_nhds hw] with z hz
  exact (h.eq_laurentPosPart_add_laurentNegPart hz).symm

/-- Any function admitting a convergent Laurent series on an open annulus is complex-differentiable
on that annulus. -/
theorem differentiableOn {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    DifferentiableOn ℂ f (eball c R \ closedBall c r) :=
  h.analyticOnNhd.differentiableOn

/-- Any function admitting a convergent Laurent series on an open annulus is continuous on that
annulus. -/
theorem continuousOn {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    ContinuousOn f (eball c R \ closedBall c r) :=
  h.differentiableOn.continuousOn

omit [CompleteSpace E] in
/-- A function with a Laurent series on an open annulus about `c` is integrable on the circles about
`c` in it. -/
theorem circleIntegrable {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    CircleIntegrable f c ρ := by
  have hρ : 0 < ρ := h.r_nonneg.trans_lt hrρ
  have hunif := h.tendstoUniformlyOn_closedAnnulus hrρ le_rfl hρR
  rw [closedBall_sdiff_ball] at hunif
  refine (hunif.continuousOn (Frequently.of_forall fun t => ?_)).circleIntegrable hρ.le
  refine continuousOn_finsetSum t fun n _ => ?_
  exact ((continuousOn_id.sub continuousOn_const).zpow₀ n fun w hw =>
    .inl (sub_ne_zero.2 (ne_of_mem_sphere hw hρ.ne'))).smul continuousOn_const

/-- If all negative-degree coefficients vanish, a function with a Laurent series on an open annulus
agrees on that annulus with its nonnegative-degree sum `laurentPosPart a c`. -/
theorem eqOn_laurentPosPart_of_neg_eq_zero {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (ha : ∀ k : ℕ, a (-((k : ℤ) + 1)) = 0) :
    EqOn f (laurentPosPart a c) (eball c R \ closedBall c r) := by
  intro w hw
  rw [h.eq_laurentPosPart_add_laurentNegPart hw, laurentNegPart_eq_zero_of_neg_eq_zero ha, add_zero]

/-- On a punctured disk (`r = 0`), if all negative-degree coefficients vanish, updating `f` at the
center `c` with `a 0` makes it agree with `laurentPosPart a c` on the whole disk `Metric.eball c R`.
-/
theorem eqOn_update_laurentPosPart_of_neg_eq_zero {f : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (ha : ∀ k : ℕ, a (-((k : ℤ) + 1)) = 0) :
    EqOn (Function.update f c (a 0)) (laurentPosPart a c) (eball c R) := by
  intro w hw
  rcases eq_or_ne w c with rfl | hwc
  · simp
  · rw [Function.update_of_ne hwc]
    exact h.eqOn_laurentPosPart_of_neg_eq_zero ha ⟨hw, by simpa using hwc⟩

/-- **Removable-singularity power series extension.** If a convergent Laurent series on the
punctured disk `Metric.eball c R \ {c}` has vanishing negative-degree coefficients, then
`Function.update f c (a 0)` has the formal power series `laurentPosPowerSeries a` on all of
`Metric.eball c R`. -/
theorem hasFPowerSeriesOnBall_update_of_neg_eq_zero {f : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (ha : ∀ k : ℕ, a (-((k : ℤ) + 1)) = 0) :
    HasFPowerSeriesOnBall (Function.update f c (a 0)) (laurentPosPowerSeries a) c R :=
  h.hasFPowerSeriesOnBall_laurentPosPart.congr
    (h.eqOn_update_laurentPosPart_of_neg_eq_zero ha).symm

/-- If a convergent Laurent series on `Metric.eball c R \ {c}` has vanishing negative-degree
coefficients, then `Function.update f c (a 0)` is complex-analytic on `Metric.eball c R`. -/
theorem analyticOnNhd_update_of_neg_eq_zero {f : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (ha : ∀ k : ℕ, a (-((k : ℤ) + 1)) = 0) :
    AnalyticOnNhd ℂ (Function.update f c (a 0)) (eball c R) :=
  (h.hasFPowerSeriesOnBall_update_of_neg_eq_zero ha).analyticOnNhd

end CompleteSpace

end HasLaurentSeriesOnAnnulus

end TauCeti
