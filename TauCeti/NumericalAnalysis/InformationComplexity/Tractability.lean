/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tractability and the curse of dimensionality

A multivariate problem has an information complexity `N d ε : ℕ∞`, the number of information
operations needed for an error `ε` in dimension `d`; the value `⊤` means that no number suffices.
Tractability describes how `N` grows as `d → ∞` and `ε → 0`. For all `d ≥ 1` and `ε ∈ (0, 1)`,

* polynomial tractability is `N d ε ≤ C d ^ q ε ^ (-p)` for some `C, p, q ≥ 0`;
* strong polynomial tractability is `N d ε ≤ C ε ^ (-p)` for some `C, p ≥ 0`;
* weak tractability is `log (N d ε) / (ε⁻¹ + d) → 0` as `ε⁻¹ + d → ∞`.

Weak tractability is stated without logarithms: for every `η > 0`, `N d ε ≤ exp (η (ε⁻¹ + d))` if
`ε⁻¹ + d` is large. In this form a complexity that takes the value `⊤` for arbitrarily large
`ε⁻¹ + d` is not weakly tractable. Strong polynomial tractability implies polynomial tractability,
which implies weak tractability.

A problem whose complexity grows exponentially in `d` at a fixed `ε` is not weakly tractable: this
is the curse of dimensionality. It occurs for tensor product problems with two eigenvalues at
least `1`. For a sequence `λ` of eigenvalues of the one-dimensional problem, `tensorComplexity`
counts the products of `d` eigenvalues that exceed `ε ^ 2`.

## Main definitions

* `TauCeti.IsPolynomiallyTractable`, `TauCeti.IsStronglyPolynomiallyTractable`,
  `TauCeti.IsWeaklyTractable`: the three notions of tractability.
* `TauCeti.tensorComplexity lam d ε`: the number of multi-indices `j : Fin d → ℕ` with
  `ε ^ 2 < ∏ k, lam (j k)`.

## Main results

* `TauCeti.IsStronglyPolynomiallyTractable.isPolynomiallyTractable`,
  `TauCeti.IsPolynomiallyTractable.isWeaklyTractable`: the implications between the notions.
* `TauCeti.not_isWeaklyTractable_of_frequently_pow_le`: the curse of dimensionality.
* `TauCeti.card_pow_le_tensorComplexity`: if `n` eigenvalues are at least `1`, then the tensor
  complexity is at least `n ^ d` for `|ε| < 1`.
* `TauCeti.two_pow_le_tensorComplexity`: if `lam 0` and `lam 1` are at least `1`, then the tensor
  complexity is at least `2 ^ d` for `ε ∈ (0, 1)`, and it is not weakly tractable.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, Definition 4.44,
  p. 149; (4.55), p. 151; §5.2 and Theorem 5.5, pp. 176–177.
-/

public section

open Filter Set
open scoped ENNReal

namespace TauCeti

variable {N N' : ℕ → ℝ → ℕ∞}

/-! ### Notions of tractability -/

/-- **Polynomial tractability** of a complexity function `N`: `N d ε ≤ C d ^ q ε ^ (-p)` for all
`d ≥ 1` and `ε ∈ (0, 1)`, with constants `C, p, q ≥ 0`. -/
def IsPolynomiallyTractable (N : ℕ → ℝ → ℕ∞) : Prop :=
  ∃ C p q : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * ε ^ (-p))

/-- **Strong polynomial tractability** of a complexity function `N`: `N d ε ≤ C ε ^ (-p)` for all
`d ≥ 1` and `ε ∈ (0, 1)`, with constants `C, p ≥ 0` that do not depend on the dimension. -/
def IsStronglyPolynomiallyTractable (N : ℕ → ℝ → ℕ∞) : Prop :=
  ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε ^ (-p))

/-- **Weak tractability** of a complexity function `N`: `log (N d ε) / (ε⁻¹ + d) → 0` as
`ε⁻¹ + d → ∞` with `d ≥ 1` and `ε ∈ (0, 1)`, stated as `N d ε ≤ exp (η (ε⁻¹ + d))` eventually, for
every `η > 0`. -/
def IsWeaklyTractable (N : ℕ → ℝ → ℕ∞) : Prop :=
  ∀ η > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, M ≤ ε⁻¹ + d →
    (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (η * (ε⁻¹ + d)))

/-- The defining property of polynomial tractability. -/
theorem isPolynomiallyTractable_iff :
    IsPolynomiallyTractable N ↔ ∃ C p q : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * ε ^ (-p)) := by
  rw [IsPolynomiallyTractable]

/-- The defining property of strong polynomial tractability. -/
theorem isStronglyPolynomiallyTractable_iff :
    IsStronglyPolynomiallyTractable N ↔ ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε ^ (-p)) := by
  rw [IsStronglyPolynomiallyTractable]

/-- The defining property of weak tractability. -/
theorem isWeaklyTractable_iff :
    IsWeaklyTractable N ↔ ∀ η > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, M ≤ ε⁻¹ + d →
      (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (η * (ε⁻¹ + d))) := by
  rw [IsWeaklyTractable]

/-- A complexity function below a polynomially tractable one is polynomially tractable. -/
theorem IsPolynomiallyTractable.mono (hN : IsPolynomiallyTractable N')
    (h : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, N d ε ≤ N' d ε) : IsPolynomiallyTractable N := by
  obtain ⟨C, p, q, hC, hp, hq, hb⟩ := hN
  exact ⟨C, p, q, hC, hp, hq, fun d hd ε hε ↦
    (ENat.toENNReal_le.2 (h d hd ε hε)).trans (hb d hd ε hε)⟩

/-- A complexity function below a strongly polynomially tractable one is strongly polynomially
tractable. -/
theorem IsStronglyPolynomiallyTractable.mono (hN : IsStronglyPolynomiallyTractable N')
    (h : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, N d ε ≤ N' d ε) :
    IsStronglyPolynomiallyTractable N := by
  obtain ⟨C, p, hC, hp, hb⟩ := hN
  exact ⟨C, p, hC, hp, fun d hd ε hε ↦
    (ENat.toENNReal_le.2 (h d hd ε hε)).trans (hb d hd ε hε)⟩

/-- A complexity function below a weakly tractable one is weakly tractable. -/
theorem IsWeaklyTractable.mono (hN : IsWeaklyTractable N')
    (h : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, N d ε ≤ N' d ε) : IsWeaklyTractable N := by
  intro η hη
  obtain ⟨M, hM⟩ := hN η hη
  exact ⟨M, fun d hd ε hε hMd ↦ (ENat.toENNReal_le.2 (h d hd ε hε)).trans (hM d hd ε hε hMd)⟩

/-- Strong polynomial tractability implies polynomial tractability. -/
theorem IsStronglyPolynomiallyTractable.isPolynomiallyTractable
    (hN : IsStronglyPolynomiallyTractable N) : IsPolynomiallyTractable N := by
  obtain ⟨C, p, hC, hp, hb⟩ := hN
  exact ⟨C, p, 0, hC, hp, le_rfl, by simpa only [Real.rpow_zero, mul_one] using hb⟩

/-- Polynomial tractability implies weak tractability. -/
theorem IsPolynomiallyTractable.isWeaklyTractable (hN : IsPolynomiallyTractable N) :
    IsWeaklyTractable N := by
  obtain ⟨C, p, q, hC, hp, hq, hb⟩ := hN
  intro η hη
  -- with `t = ε⁻¹ + d`, the bound is at most `C t ^ (q + p)`, which is eventually below `exp (η t)`
  have hlim := ((isLittleO_rpow_exp_pos_mul_atTop (q + p) hη).const_mul_left C).bound one_pos
  obtain ⟨M, hM⟩ := eventually_atTop.1 hlim
  refine ⟨M, fun d hd ε hε hMd ↦ (hb d hd ε hε).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε.1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    C * (d : ℝ) ^ q * ε ^ (-p) = C * ((d : ℝ) ^ q * ε⁻¹ ^ p) := by
      rw [Real.rpow_neg hε.1.le, Real.inv_rpow hε.1.le, mul_assoc]
    _ ≤ C * ((ε⁻¹ + d) ^ q * (ε⁻¹ + d) ^ p) := by
      gcongr
      · linarith
      · linarith
    _ = C * (ε⁻¹ + d) ^ (q + p) := by rw [Real.rpow_add (by positivity)]
    _ ≤ Real.exp (η * (ε⁻¹ + d)) := by
      simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using
        (le_abs_self _).trans (hM _ hMd)

/-- **The curse of dimensionality.** If, for a fixed `ε ∈ (0, 1)` and some `c > 1`, the complexity
is at least `c ^ d` for infinitely many dimensions `d`, then it is not weakly tractable. -/
theorem not_isWeaklyTractable_of_frequently_pow_le {c ε : ℝ} (hc : 1 < c) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (h : ∃ᶠ d : ℕ in atTop, ENNReal.ofReal (c ^ d) ≤ N d ε) : ¬ IsWeaklyTractable N := by
  intro hN
  have hlog : 0 < Real.log c := Real.log_pos hc
  obtain ⟨M, hM⟩ := hN (Real.log c / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (max M ε⁻¹)
  obtain ⟨d, hdN, hd⟩ := (h.and_eventually (eventually_ge_atTop (max n 1))).exists
  have hnd : (n : ℝ) ≤ d := by exact_mod_cast (le_max_left n 1).trans hd
  have hMd : M < d := ((le_max_left _ _).trans_lt hn).trans_le hnd
  have hεd : ε⁻¹ < d := ((le_max_right _ _).trans_lt hn).trans_le hnd
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε.1
  have hle := hdN.trans (hM d ((le_max_right n 1).trans hd) ε hε (by linarith))
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, ← Real.exp_log (zero_lt_one.trans hc),
    ← Real.exp_natCast_mul, Real.exp_le_exp, Real.log_exp] at hle
  nlinarith [mul_lt_mul_of_pos_left hεd hlog]

/-! ### Tensor product problems -/

/-- The complexity of a `d`-fold tensor product problem whose one-dimensional problem has the
eigenvalues `lam`: the number of multi-indices `j : Fin d → ℕ` with `ε ^ 2 < ∏ k, lam (j k)`. It is
`⊤` if there are infinitely many. -/
noncomputable def tensorComplexity (lam : ℕ → ℝ) (d : ℕ) (ε : ℝ) : ℕ∞ :=
  {j : Fin d → ℕ | ε ^ 2 < ∏ k, lam (j k)}.encard

/-- The defining formula of `tensorComplexity`. -/
theorem tensorComplexity_def (lam : ℕ → ℝ) (d : ℕ) (ε : ℝ) :
    tensorComplexity lam d ε = {j : Fin d → ℕ | ε ^ 2 < ∏ k, lam (j k)}.encard :=
  (rfl)

/-- In dimension `0` the only product is the empty one, equal to `1`. -/
@[simp]
theorem tensorComplexity_dim_zero (lam : ℕ → ℝ) (ε : ℝ) :
    tensorComplexity lam 0 ε = if ε ^ 2 < 1 then 1 else 0 := by
  split_ifs with h <;> simp [tensorComplexity_def, h]

/-- In dimension `1` the tensor complexity counts the eigenvalues above `ε ^ 2`. -/
theorem tensorComplexity_dim_one (lam : ℕ → ℝ) (ε : ℝ) :
    tensorComplexity lam 1 ε = {n : ℕ | ε ^ 2 < lam n}.encard := by
  rw [tensorComplexity_def, ← encard_preimage_of_bijective (Equiv.funUnique (Fin 1) ℕ).bijective]
  congr 1
  ext j
  simp

/-- The tensor complexity decreases as the tolerance `ε ≥ 0` grows. -/
theorem antitoneOn_tensorComplexity (lam : ℕ → ℝ) (d : ℕ) :
    AntitoneOn (tensorComplexity lam d) (Ici 0) := by
  intro ε hε ε' _ h
  rw [tensorComplexity_def, tensorComplexity_def]
  exact encard_le_encard fun j hj ↦ (pow_le_pow_left₀ hε h 2).trans_lt hj

/-- If the eigenvalues with indices in a finite set `s` are at least `1`, then the tensor complexity
in dimension `d` is at least `s.card ^ d` for `|ε| < 1`. -/
theorem card_pow_le_tensorComplexity {lam : ℕ → ℝ} {s : Finset ℕ} (hs : ∀ n ∈ s, 1 ≤ lam n)
    (d : ℕ) {ε : ℝ} (hε : |ε| < 1) : (s.card : ℕ∞) ^ d ≤ tensorComplexity lam d ε := by
  rw [tensorComplexity_def]
  calc
    (s.card : ℕ∞) ^ d = ((Fintype.piFinset fun _ : Fin d ↦ s : Finset (Fin d → ℕ)) :
        Set (Fin d → ℕ)).encard := by
      rw [encard_coe_eq_coe_finsetCard, Fintype.card_piFinset_const, Nat.cast_pow]
    _ ≤ _ := encard_le_encard fun j hj ↦ by
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hj
      exact (sq_lt_one_iff_abs_lt_one ε |>.2 hε).trans_le
        (Finset.one_le_prod₀ fun k _ ↦ hs _ (hj k))

/-- **The curse of dimensionality for tensor products.** If the eigenvalues `lam 0` and `lam 1` are
at least `1`, then the tensor complexity is at least `2 ^ d` for all `d` and `ε ∈ (0, 1)`, and it is
not weakly tractable. -/
theorem two_pow_le_tensorComplexity {lam : ℕ → ℝ} (h₀ : 1 ≤ lam 0) (h₁ : 1 ≤ lam 1) :
    (∀ d : ℕ, ∀ ε ∈ Ioo (0 : ℝ) 1, (2 ^ d : ℕ∞) ≤ tensorComplexity lam d ε) ∧
      ¬ IsWeaklyTractable (tensorComplexity lam) := by
  have h (d : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) : (2 ^ d : ℕ∞) ≤ tensorComplexity lam d ε := by
    simpa using card_pow_le_tensorComplexity (s := {0, 1}) (by simp [h₀, h₁]) d
      (by rw [abs_of_pos hε.1]; exact hε.2)
  have hhalf : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨h, not_isWeaklyTractable_of_frequently_pow_le one_lt_two hhalf
    (Frequently.of_forall fun d ↦ ?_)⟩
  have h2 := ENat.toENNReal_le.2 (h d _ hhalf)
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simpa using h2

end TauCeti
