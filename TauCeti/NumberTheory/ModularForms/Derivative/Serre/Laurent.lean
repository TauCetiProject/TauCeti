/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.LogarithmicCoefficients
public import TauCeti.NumberTheory.ModularForms.QExpansion.ShiftedLaurent
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shifted Laurent coefficients of the Serre derivative

The scalar shifted Laurent coefficient and its convergent expansion specialize the
logarithmic Serre coefficient rule to a one-dimensional diagonal block. The resulting
coefficient rule preserves a lower integer bound on the input support. With that bound,
only finitely many output exponents of negative real part have nonzero coefficients.
The constant-coefficient formula concerns actual exponent zero. At indices from the cutoff on,
the coefficient depends only on the input from the cutoff on, and lowering the cutoff past
vanishing input does not change it.

For the Serre derivative normalization, see Terry Gannon, *The theory of vector-valued
modular forms for the modular group*, arXiv:1310.4458v1, §2.4, p. 7, equation (15).
-/

public noncomputable section

open Complex Finset UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators

namespace TauCeti

open LogarithmicSerreCoefficients

/-- The scalar Serre coefficient is the single coordinate of the diagonal logarithmic rule. -/
def serreLaurentCoeff (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  serreCoefficient (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) k n₀ n (fun j _ ↦ a j) ()

/-- The explicit scalar coefficient rule with the canonical finite convolution index set. -/
theorem serreLaurentCoeff_def (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (n : ℤ) :
    serreLaurentCoeff h k r n₀ a n =
      ((((n : ℂ) + r) / ((h : ℝ) : ℂ)) - k / 12) * a n +
        2 * k * ∑ m ∈ convolutionIndices (h : ℕ) n₀ n,
          (ArithmeticFunction.sigma 1 m : ℂ) * a (n - ((h : ℕ) * m : ℕ)) := by
  simpa only [serreLaurentCoeff, Complex.ofReal_natCast] using
    serreCoefficient_diagonal_apply (h : ℕ) (fun _ : Unit ↦ r) k n₀ n (fun j _ ↦ a j) ()

/-- A Serre derivative creates no coefficient below the supplied Laurent lower bound. -/
theorem serreLaurentCoeff_eq_zero_of_lt (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (ha : ∀ n, n < n₀ → a n = 0) {n : ℤ} (hn : n < n₀) :
    serreLaurentCoeff h k r n₀ a n = 0 := by
  exact congrFun
    (serreCoefficient_eq_zero_of_lt (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r)
      k n₀ n (fun j _ ↦ a j) (fun j hj ↦ funext fun _ ↦ ha j hj) hn) ()

/-- If the input coefficients vanish at shifts of negative real part, the `E₂` convolution
vanishes at every output shift of nonpositive real part. -/
private theorem sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos (h : ℕ+) (r : ℝ) (n₀ : ℤ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ} (hn : (n : ℝ) + r ≤ 0) :
    ∑ m ∈ convolutionIndices (h : ℕ) n₀ n,
      (ArithmeticFunction.sigma 1 m : ℂ) * a (n - ((h : ℕ) * m : ℕ)) = 0 := by
  refine sum_eq_zero fun m hm ↦ ?_
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast ((mem_convolutionIndices _ _ _ _).mp hm).1
  have hhpos : 0 < (h : ℝ) := by positivity
  rw [ha (n - ((h : ℕ) * m : ℕ)) (by push_cast; nlinarith [mul_pos hhpos hmpos]), mul_zero]

/-- The output has no exponents of negative real part if the input has none. -/
theorem serreLaurentCoeff_eq_zero_of_intCast_add_re_neg (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r.re < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r.re < 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_def, ha n hn,
    sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos h r.re n₀ a ha hn.le]
  ring

/-- The output has no exponents of nonpositive real part if the input has none. -/
theorem serreLaurentCoeff_eq_zero_of_intCast_add_re_nonpos (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r.re ≤ 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r.re ≤ 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_def, ha n hn,
    sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos h r.re n₀ a (fun m hm ↦ ha m hm.le) hn]
  ring

/-- At complex exponent zero, if the input has no exponents of negative real part, the output
coefficient is exactly the constant `E₂` contribution. -/
theorem serreLaurentCoeff_of_intCast_add_eq_zero (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r.re < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℂ) + r = 0) :
    serreLaurentCoeff h k r n₀ a n = -k / 12 * a n := by
  have hre : (n : ℝ) + r.re = 0 := by
    simpa only [Complex.add_re, Complex.intCast_re, Complex.zero_re] using congrArg Complex.re hn
  rw [serreLaurentCoeff_def, sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos h r.re n₀ a ha hre.le,
    hn]
  ring

/-- If the input coefficients vanish below `n₀`, only finitely many output exponents
of negative real part have nonzero coefficients. -/
theorem finite_setOf_serreLaurentCoeff_ne_zero_and_add_re_neg (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n, n < n₀ → a n = 0) :
    Set.Finite {n : ℤ | serreLaurentCoeff h k r n₀ a n ≠ 0 ∧ (n : ℝ) + r.re < 0} := by
  refine (Set.finite_Ico n₀ ⌈-r.re⌉).subset ?_
  intro n hn
  rw [Set.mem_Ico]
  constructor
  · by_contra hlow
    exact hn.1 (serreLaurentCoeff_eq_zero_of_lt h k r n₀ a ha (lt_of_not_ge hlow))
  · rw [Int.lt_ceil]
    linarith [hn.2]

/-- At the sole coordinate, a diagonal logarithmic mode is the scalar shifted mode. -/
private theorem logarithmicMode_unit (h : ℕ+) (r : ℂ) (n : ℤ) (v : Unit → ℂ) (z : ℂ) :
    logarithmicMode (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) n v z () =
      shiftedLaurentMode (h : ℝ) r (fun _ ↦ v ()) n z := by
  rw [logarithmicMode_diagonal_apply, shiftedLaurentMode_apply, Function.Periodic.qParam, mul_comm]
  congr 2
  push_cast
  ring

/-- At an index `n ≥ n₀`, the Serre coefficient depends only on the input coefficients at
indices `≥ n₀`. -/
theorem serreLaurentCoeff_congr_above (h : ℕ+) (k r : ℂ) (n₀ n : ℤ)
    (a b : ℤ → ℂ) (hab : ∀ j, n₀ ≤ j → a j = b j) (hn : n₀ ≤ n) :
    serreLaurentCoeff h k r n₀ a n = serreLaurentCoeff h k r n₀ b n := by
  rw [serreLaurentCoeff_def, serreLaurentCoeff_def, hab n hn]
  congr 2
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hab _ ((mem_convolutionIndices _ _ _ _).mp hm).2.2]

/-- Lowering the cutoff below the support of the input does not change the Serre coefficient. -/
theorem serreLaurentCoeff_eq_of_cutoff_le (h : ℕ+) (k r : ℂ) {n₀' n₀ : ℤ} (a : ℤ → ℂ)
    (hn₀ : n₀' ≤ n₀) (ha : ∀ j < n₀, a j = 0) (n : ℤ) :
    serreLaurentCoeff h k r n₀' a n = serreLaurentCoeff h k r n₀ a n :=
  serreCoefficient_diagonal_apply_congr_of_cutoff_le (h : ℕ) (fun _ : Unit ↦ r) k
    (fun j _ ↦ a j) (fun j _ ↦ a j) () h.pos hn₀ (fun _ ↦ rfl) ha

private theorem logarithmicSeries_unit (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (a₀ : ℤ → Unit → ℂ) (ha₀ : ∀ n < n₀, a₀ n = 0)
    (ha : ∀ n, n₀ ≤ n → a₀ n () = a n) (z : ℂ) :
    logarithmicSeries (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) a₀ z () =
      shiftedLaurentSum (h : ℝ) r n₀ a z := by
  -- Evaluation at the sole coordinate is a continuous linear equivalence, so it commutes with
  -- `tsum` without a summability hypothesis.
  have heval : (∑' n, logarithmicMode (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) n (a₀ n) z) () =
      ∑' n, logarithmicMode (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) n (a₀ n) z () := by
    simpa only [ContinuousLinearEquiv.coe_funUnique, Function.eval, PUnit.default_eq_unit] using
      (ContinuousLinearEquiv.funUnique Unit ℂ ℂ).map_tsum
        (f := fun n ↦ logarithmicMode (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) n (a₀ n) z)
  rw [logarithmicSeries_apply, shiftedLaurentSum_apply, heval]
  refine tsum_eq_tsum_of_hasSum_iff_hasSum fun {s} ↦ ?_
  rw [hasSum_int_iff_natCast_sub (k := -n₀)
      (f := fun n ↦ logarithmicMode (h : ℕ) (Matrix.diagonal fun _ : Unit ↦ r) n (a₀ n) z ())
      fun j hj ↦ by rw [ha₀ j (by omega), logarithmicMode_zero, Pi.zero_apply]]
  refine Iff.of_eq (congrArg (HasSum · s) (funext fun j ↦ ?_))
  rw [show (j : ℤ) - -n₀ = n₀ + j by ring, logarithmicMode_unit, shiftedLaurentTerm_def,
    shiftedLaurentMode_apply, shiftedLaurentMode_apply, ha _ (by omega)]

/-- A uniform summable majorant for the input tail on a neighborhood of `τ` gives the
shifted Laurent expansion of the native Serre derivative at `τ`. -/
theorem hasSum_shiftedLaurentTerm_serreLaurentCoeff (h : ℕ+) (k r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hFmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm (h : ℝ) r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun t ↦ shiftedLaurentTerm (h : ℝ) r n₀ (serreLaurentCoeff h k r n₀ a) t τ)
      (Derivative.serreDerivative k (shiftedLaurentFunction (h : ℝ) r n₀ a) τ) := by
  let a₀ (n : ℤ) : Unit → ℂ := if n₀ ≤ n then fun _ ↦ a n else 0
  let u₀ (n : ℤ) : ℝ := if n₀ ≤ n then u (n - n₀).toNat else 0
  let A := Matrix.diagonal fun _ : Unit ↦ r
  have ha₀ (n : ℤ) (hn : n < n₀) : a₀ n = 0 := ite_eq_right (not_le_of_gt hn)
  have ha (n : ℤ) (hn : n₀ ≤ n) : a₀ n () = a n := by simp [a₀, hn]
  have hu₀ : Summable u₀ :=
    ((hasSum_int_iff_natCast_sub (k := -n₀) (f := u₀) fun j hj ↦ ite_eq_right (by omega)).mpr
      (hu.hasSum.congr_fun fun j ↦
        (ite_eq_left (by omega)).trans (congrArg u (by omega)))).summable
  have hbound (n : ℤ) (z : ℂ) (hz : z ∈ U) :
      ‖logarithmicMode (h : ℕ) A n (a₀ n) z‖ ≤ u₀ n := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = n₀ + j := ⟨(n - n₀).toNat, by omega⟩
      rw [show u₀ (n₀ + j) = u j from (ite_eq_left hn).trans (congrArg u (by omega))]
      have hm := hFmaj j z hz
      apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hm)).mpr
      intro i
      cases i
      rw [logarithmicMode_unit, shiftedLaurentMode_apply, ha _ hn]
      simpa [shiftedLaurentTerm_def, shiftedLaurentMode_apply] using hm
    · rw [ha₀ n (lt_of_not_ge hn), logarithmicMode_zero, norm_zero]
      exact (ite_eq_right hn).ge
  have hs := hasSum_serreCoefficient_logarithmicMode hU k (h : ℕ) A n₀ a₀ u₀ hu₀
    hbound ha₀ τ hτ h.pos
  have hfun : (fun t : ℍ ↦ logarithmicSeries (h : ℕ) A a₀ (t : ℂ) ()) =
      shiftedLaurentFunction (h : ℝ) r n₀ a := by
    funext t
    rw [shiftedLaurentFunction_apply]
    exact logarithmicSeries_unit h r n₀ a a₀ ha₀ ha t
  have hscalar := Pi.hasSum.mp hs ()
  rw [componentwiseSerreDerivative_apply, hfun] at hscalar
  have htail := (hasSum_int_iff_natCast_sub (k := -n₀) (f := fun n ↦
      logarithmicMode (h : ℕ) A n (serreCoefficient (h : ℕ) A k n₀ n a₀) (τ : ℂ) ())
      fun n hn ↦ by
        rw [serreCoefficient_eq_zero_of_lt _ _ _ _ _ _ ha₀ (by omega), logarithmicMode_zero,
          Pi.zero_apply]).mp hscalar
  refine htail.congr_fun fun j ↦ ?_
  have hn : n₀ ≤ n₀ + j := by omega
  have hc : serreLaurentCoeff h k r n₀ a (n₀ + j) =
      serreCoefficient (h : ℕ) A k n₀ (n₀ + j) a₀ () := by
    rw [← serreLaurentCoeff_congr_above h k r n₀ (n₀ + j) (fun n ↦ a₀ n ()) a ha hn]
    unfold serreLaurentCoeff
    congr 1
  rw [show (j : ℤ) - -n₀ = n₀ + j by ring, logarithmicMode_unit, shiftedLaurentTerm_def,
    shiftedLaurentMode_apply, shiftedLaurentMode_apply]
  exact congrArg (· * _) hc

/-- At a point of an open set with a summable uniform majorant for the input tail, the Serre
derivative evaluates to the shifted Laurent sum of the output coefficients. -/
theorem serreDerivative_shiftedLaurentFunction (h : ℕ+) (k r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm (h : ℝ) r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    Derivative.serreDerivative k (shiftedLaurentFunction (h : ℝ) r n₀ a) τ =
      shiftedLaurentSum (h : ℝ) r n₀ (serreLaurentCoeff h k r n₀ a) τ := by
  rw [shiftedLaurentSum_apply]
  exact (hasSum_shiftedLaurentTerm_serreLaurentCoeff h k r n₀ a hu hU hmaj τ hτ).tsum_eq.symm

end TauCeti
