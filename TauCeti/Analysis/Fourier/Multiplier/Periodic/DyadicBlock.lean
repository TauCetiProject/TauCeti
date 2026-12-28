/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.DyadicBlock
public import TauCeti.Analysis.Fourier.Multiplier.Periodic
public import TauCeti.Analysis.Fourier.Multiplier.TorusRestriction
import TauCeti.Analysis.Fourier.AddCircle.Rescaling
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.LatticeDilation

/-!
# Restriction of signed dyadic block multipliers to the circle

A bound for the Euclidean step multiplier `dyadicBlockSymbol T` gives the same bound on the
circle, with coefficient `T 0` at zero and `T (±(n + 1))` on the two signed blocks
`2 ^ n ≤ |k| < 2 ^ (n + 1)`. The input and output Banach spaces may differ.

At a jump the prescribed lattice value need not be a Lebesgue value. For each polynomial
one common dilation slightly larger than one moves all its nonzero frequencies into the
interiors of their assigned blocks. The zero frequency stays inside the low interval.
Thus affine lattice restriction applies with exactly the original coefficients.
The polynomial estimate extends uniquely to Bochner `Lᵖ` on every circle of positive period.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.7.10(1).
-/

public section

open MeasureTheory Filter Set AddCircle
open _root_.UnitAddTorus
open scoped ENNReal NNReal Topology

namespace TauCeti

private theorem eventually_dyadicBlockIndex_mul_intCast_of_pos {t : ℝ} {a : ℤ}
    (ht : 1 < t) (ha : 0 < a) (hta : (t - 1) * |(a : ℝ)| < 1) :
    ∀ᶠ x in 𝓝 (t * a), dyadicBlockIndex x = dyadicBlockIndex a := by
  let n := Nat.log 2 a.natAbs
  have he : dyadicBlockIndex a = (n : ℤ) + 1 := by
    rw [dyadicBlockIndex_intCast, Int.sign_eq_one_of_pos ha, one_mul]
  have hb := dyadicBlockIndex_eq_natCast_add_one_iff.mp he
  have hlo := hb.1.trans_lt (lt_mul_of_one_lt_left (Int.cast_pos.mpr ha) ht)
  have hhi : t * a < (2 : ℝ) ^ (n + 1) := by
    rw [← zpow_natCast, mul_intCast_lt_two_zpow_iff ht.le hta, zpow_natCast]
    exact hb.2
  filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
  exact (dyadicBlockIndex_eq_natCast_add_one_iff.mpr (Ioo_subset_Ico_self hx)).trans he.symm

/-- A small outward dilation gives a neighbourhood carrying the original signed block
index, even at a positive or negative power of two. The zero mode keeps index zero. -/
theorem eventually_dyadicBlockIndex_mul_intCast {t : ℝ} {a : ℤ}
    (ht : 1 < t) (hta : (t - 1) * |(a : ℝ)| < 1) :
    ∀ᶠ x in 𝓝 (t * a), dyadicBlockIndex x = dyadicBlockIndex a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h := eventually_dyadicBlockIndex_mul_intCast_of_pos ht (neg_pos.mpr ha)
      (by simpa using hta)
    simp only [Int.cast_neg, mul_neg, dyadicBlockIndex_neg] at h
    filter_upwards [continuousAt_neg.tendsto.eventually h] with x hx
    simpa only [dyadicBlockIndex_neg, neg_inj] using hx
  · simp only [Int.cast_zero, mul_zero, dyadicBlockIndex_of_abs_lt_one (by simp : |(0 : ℝ)| < 1)]
    filter_upwards [Ioo_mem_nhds neg_one_lt_zero zero_lt_one] with x hx
    exact dyadicBlockIndex_of_abs_lt_one (abs_lt.mpr hx)
  · exact eventually_dyadicBlockIndex_mul_intCast_of_pos ht ha hta

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : ℤ → X →L[ℂ] Y}

/-- Near the displaced sample the entire operator symbol agrees with its prescribed
lattice value. The neighbourhood works for all vectors. -/
theorem dyadicBlockSymbol_eventuallyEq_smul_latticePoint (T : ℤ → X →L[ℂ] Y)
    {t : ℝ} {k : Fin 1 → ℤ} (ht : 1 < t) (hk : (t - 1) * |(k 0 : ℝ)| < 1) :
    dyadicBlockSymbol T =ᶠ[𝓝 (t • latticePoint k)]
      fun _ ↦ dyadicBlockSymbol T (latticePoint k) := by
  have hc : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ 0) (t • latticePoint k) :=
    by fun_prop
  have he := hc.tendsto
  simp only [PiLp.smul_apply, smul_eq_mul, latticePoint_apply] at he
  filter_upwards [he.eventually (eventually_dyadicBlockIndex_mul_intCast ht hk)] with ξ hξ
  simp only [dyadicBlockSymbol_apply, latticePoint_apply, hξ]

variable [CompleteSpace X] [CompleteSpace Y] {p : ℝ≥0∞} {C : ℝ≥0}

/-- Restriction of a signed dyadic block multiplier to torus polynomials, with no loss
in the bound. The sign of each frequency selects the coefficient independently of the
opposite band, and the zero coefficient is retained. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_dyadicBlock_le
    (h : FourierMultiplierBound p (dyadicBlockSymbol T) C) (hp : 1 ≤ p) (htop : p ≠ ∞)
    (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → X) :
    eLpNorm (fun x ↦ ∑ k ∈ s, mFourier k x •
      T ((k 0).sign * (Nat.log 2 (k 0).natAbs + 1)) (c k)) p volume ≤
      C * eLpNorm (fun x ↦ ∑ k ∈ s, mFourier k x • c k) p volume := by
  obtain ⟨t, ht, hs⟩ := (eventually_mem_nhdsWithin.and
    (s.eventually_forall_sub_one_mul_abs_intCast_lt_one.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 1)))).exists
  have ht' : 1 < t := ht
  let A : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 t (zero_lt_one.trans ht').ne')
  have he (k) (hk : k ∈ s) : dyadicBlockSymbol T =ᶠ[𝓝 (A (latticePoint k) + 0)]
      fun _ ↦ dyadicBlockSymbol T (latticePoint k) := by
    simp only [A, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0,
      add_zero]
    exact dyadicBlockSymbol_eventuallyEq_smul_latticePoint T ht' (hs k hk 0)
  have hc (k) (hk : k ∈ s) : ContinuousAt (fun ξ ↦ dyadicBlockSymbol T ξ (c k))
      (A (latticePoint k) + 0) :=
    continuousAt_const.congr ((he k hk).fun_comp (fun L ↦ L (c k))).symm
  have hb := h.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le hp htop A 0 s c
    (fun k hk ↦ (hc k hk).tendsto_setAverage_ball_norm_sub volume)
  refine le_of_eq_of_le (congrArg (fun f ↦ eLpNorm f p volume) (funext fun x ↦ ?_)) hb
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(he k hk).eq_of_nhds, dyadicBlockSymbol_latticePoint]

/-- A Euclidean signed block multiplier induces a unique bounded operator on Bochner
`Lᵖ` of any circle of positive period, with the same admissible constant. Its action on
Fourier coefficients includes the mean and both signs of every dyadic endpoint. -/
theorem FourierMultiplierBound.exists_periodicMultiplier_dyadicBlock [Fact (1 ≤ p)]
    (h : FourierMultiplierBound p (dyadicBlockSymbol T) C) (htop : p ≠ ∞)
    (P : ℝ) [Fact (0 < P)] :
    ∃ A : Lp X p (haarAddCircle (T := P)) →L[ℂ] Lp Y p (haarAddCircle (T := P)),
      ‖A‖ ≤ C ∧
      (∀ f n, AddCircle.fourierCoeff (A f) n =
        T (n.sign * (Nat.log 2 n.natAbs + 1)) (AddCircle.fourierCoeff f n)) ∧
      ∀ B : Lp X p (haarAddCircle (T := P)) →L[ℂ] Lp Y p (haarAddCircle (T := P)),
        (∀ f n, AddCircle.fourierCoeff (B f) n =
          T (n.sign * (Nat.log 2 n.natAbs + 1)) (AddCircle.fourierCoeff f n)) → B = A := by
  refine exists_periodicMultiplier_extension htop
    (fun n ↦ T (n.sign * (Nat.log 2 n.natAbs + 1))) C
    ((periodicMultiplier_polynomial_bound_iff _ _).mpr ?_)
  intro s c
  have hb := h.eLpNorm_sum_mFourier_smul_dyadicBlock_le Fact.out htop
    (s.map (Equiv.funUnique (Fin 1) ℤ).symm.toEmbedding) (fun k ↦ c (k 0))
  rw [UnitAddTorus.eLpNorm_sum_mFourier_smul_unique,
    UnitAddTorus.eLpNorm_sum_mFourier_smul_unique] at hb
  simp only [Finset.map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
    Finset.map_refl, Equiv.funUnique_symm_apply, uniqueElim_const] at hb
  have he := measurePreserving_equivAddCircle (T := P) (T' := 1)
  rw [← eLpNorm_comp_measurePreserving (by fun_prop) he,
    ← eLpNorm_comp_measurePreserving (by fun_prop) he] at hb
  simpa only [Function.comp_def, fourier_equivAddCircle] using hb

end TauCeti
