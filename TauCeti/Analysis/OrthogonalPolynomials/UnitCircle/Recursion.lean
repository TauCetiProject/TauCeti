/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Basic
-- Proof-only: the degree of a difference of monic polynomials of equal degree,
-- `conj (a z) * (a w) = conj z * w` for `a` on the circle, and the values of the reversed
-- polynomial on the circle.
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Polynomial.Circle

/-!
# The Szegő recursion

For a polynomial `p` and `n : ℕ`, the reversed polynomial `reversedPoly n p` conjugates the
coefficients of `p` and reflects them at `n` (it is the conjugate reflection
`reflect n (p.map conj)`); on the unit circle it takes the value
`zⁿ conj (p z)` when `p.natDegree ≤ n`. Written
`Φₙ = monicOP μ n` and `Φₙ* = reversedPoly n Φₙ`, the monic orthogonal polynomials of a nontrivial
measure `μ` on the circle obey Szegő's recursion
`Φₙ₊₁ = z Φₙ - conj αₙ Φₙ*` and `Φₙ₊₁* = Φₙ* - αₙ z Φₙ`,
where the Verblunsky coefficients are `αₙ = -conj (Φₙ₊₁(0))`. Consequently
`‖Φₙ₊₁‖² = (1 - |αₙ|²) ‖Φₙ‖²` in `L²(μ)`, so `|αₙ| < 1` and
`‖Φₙ‖² = μ(circle) ∏_{j<n} (1 - |αⱼ|²)`.

The two facts behind the recursion are that multiplication by `z` and the reversal
`p ↦ reversedPoly n p` preserve the inner product of `L²(μ)` (the latter up to conjugation),
because `|z| = 1` on the circle.

## Main definitions

* `TauCeti.verblunsky μ n`: the Verblunsky coefficient `αₙ = -conj (Φₙ₊₁(0))`.
* `TauCeti.verblunskyProd μ n`: the product `∏_{j<n} (1 - |αⱼ|²)`.

## Main statements

* `TauCeti.polyInner_X_mul_X_mul` and `TauCeti.polyInner_X_pow_mul_X_pow_mul`:
  `⟨z p, z q⟩ = ⟨p, q⟩` and `⟨zᵏ p, zᵏ q⟩ = ⟨p, q⟩`.
* `TauCeti.polyInner_reversedPoly_reversedPoly`: `⟨p*, q*⟩ = ⟨q, p⟩` for polynomials of degree at
  most `n`.
* `TauCeti.polyInner_reversedPoly_monicOP_of_natDegree_le`: for a finite measure `μ` and a
  polynomial `p` of degree at most `n`, `⟨p, Φₙ*⟩ = conj p₀ ⟨Φₙ, Φₙ⟩` with `p₀ = p(0)`.
* `TauCeti.monicOP_succ` and `TauCeti.reversedPoly_monicOP_succ`: the Szegő recursion
  `Φₙ₊₁ = z Φₙ - conj αₙ Φₙ*` and its reversed form `Φₙ₊₁* = Φₙ* - αₙ z Φₙ`.
* `TauCeti.monicOP_succ_of_forall_degree_lt`: the Szegő recursion at the index `n`, for a measure
  that need only be nontrivial for the polynomials of degree less than `n`; the reversed recursion
  `TauCeti.reversedPoly_monicOP_succ_of_forall_degree_lt` and the norm recursion
  `TauCeti.polyInner_monicOP_succ_self_of_forall_degree_lt` hold under the same assumption.
* `TauCeti.polyInner_monicOP_succ_self`: `‖Φₙ₊₁‖² = (1 - |αₙ|²) ‖Φₙ‖²`.
* `TauCeti.norm_verblunsky_lt_one`: the Verblunsky coefficients lie in the open unit disc.
* `TauCeti.polyInner_monicOP_self`: `‖Φₙ‖² = μ(circle) ∏_{j<n} (1 - |αⱼ|²)`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1: the recursion (2.17) and (2.27) and Theorem 2.1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; (9.2.1)-(9.2.4), p. 202.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

/-- The Verblunsky coefficients `αₙ = -conj (Φₙ₊₁(0))` of a measure on the unit circle, with
`Φₙ = monicOP μ n`. -/
def verblunsky (μ : Measure Circle) (n : ℕ) : ℂ :=
  -conj ((monicOP μ (n + 1)).coeff 0)

/-- The products `∏_{j<n} (1 - |αⱼ|²)` of the Verblunsky coefficients. -/
def verblunskyProd (μ : Measure Circle) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - ‖verblunsky μ j‖ ^ 2)

/-! ## Isometries of `L²(μ)` -/

variable {μ : Measure Circle}

/-- Multiplication by `z` preserves the inner product of `L²(μ)`, since `|z| = 1` on the
circle. -/
@[simp]
theorem polyInner_X_mul_X_mul (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ (X * p) (X * q) = polyInner μ p q := by
  simp only [polyInner_def, eval_mul, eval_X, Circle.conj_coe_mul_mul_coe_mul]

/-- Multiplication by `zᵏ` preserves the inner product of `L²(μ)`. -/
@[simp]
theorem polyInner_X_pow_mul_X_pow_mul (μ : Measure Circle) (k : ℕ) (p q : ℂ[X]) :
    polyInner μ (X ^ k * p) (X ^ k * q) = polyInner μ p q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, mul_assoc, polyInner_X_mul_X_mul, ih]

/-- The reversal of degree `n` is antiunitary on the polynomials of degree at most `n`:
`⟨p*, q*⟩ = ⟨q, p⟩`. -/
theorem polyInner_reversedPoly_reversedPoly (μ : Measure Circle) {n : ℕ} {p q : ℂ[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    polyInner μ (reversedPoly n p) (reversedPoly n q) = polyInner μ q p := by
  simp only [polyInner_def, eval_reversedPoly hp, eval_reversedPoly hq]
  congr 1 with z
  rw [← Circle.coe_pow, Circle.conj_coe_mul_mul_coe_mul, Complex.conj_conj, mul_comm]

/-! ## The Verblunsky coefficients -/

theorem verblunsky_def (μ : Measure Circle) (n : ℕ) :
    verblunsky μ n = -conj ((monicOP μ (n + 1)).coeff 0) := (rfl)

/-- The constant coefficient of `Φₙ₊₁` is `-conj αₙ`. -/
theorem coeff_zero_monicOP_succ (μ : Measure Circle) (n : ℕ) :
    (monicOP μ (n + 1)).coeff 0 = -conj (verblunsky μ n) := by
  rw [verblunsky_def, map_neg, Complex.conj_conj, neg_neg]

/-- For a measure of infinite mass the Verblunsky coefficients vanish, since `Φₙ = Xⁿ`. -/
theorem verblunsky_eq_zero_of_not_isFiniteMeasure (h : ¬IsFiniteMeasure μ) (n : ℕ) :
    verblunsky μ n = 0 := by
  simp [verblunsky_def, monicOP_eq_X_pow_of_not_isFiniteMeasure h]

/-! ## The Szegő recursion -/

/-- The constant coefficient of `Φₙ*` is `1`, since `Φₙ` is monic of degree `n`. -/
theorem coeff_zero_reversedPoly_monicOP (μ : Measure Circle) (n : ℕ) :
    (reversedPoly n (monicOP μ n)).coeff 0 = 1 := by
  rw [coeff_zero_reversedPoly, coeff_monicOP_self, map_one]

/-- `Φₙ*` is orthogonal to `X, X², ..., Xⁿ`. -/
theorem polyInner_X_pow_reversedPoly_monicOP_eq_zero {n k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n) :
    polyInner μ (X ^ k) (reversedPoly n (monicOP μ n)) = 0 := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin, reversedPoly_X_pow le_rfl,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin]
  have hX : (X ^ k : ℂ[X]) = reversedPoly n (X ^ (n - k)) := by
    rw [reversedPoly_X_pow (Nat.sub_le n k), Nat.sub_sub_self hkn]
  rw [hX, polyInner_reversedPoly_reversedPoly μ ((natDegree_X_pow_le _).trans (Nat.sub_le n k))
      (natDegree_monicOP μ n).le,
    ← polyInner_conj_symm, (monicOP_monic_and_orthogonal μ n).2.2 _ (by omega), map_zero]

/-- For a finite measure and a polynomial `p` of degree at most `n`, the inner product `⟨p, Φₙ*⟩`
only depends on the constant coefficient of `p`: `⟨p, Φₙ*⟩ = conj p₀ ‖Φₙ‖²`. In particular `Φₙ*` is
orthogonal to the polynomials of degree at most `n` that vanish at `0`. -/
theorem polyInner_reversedPoly_monicOP_of_natDegree_le [IsFiniteMeasure μ] {p : ℂ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) :
    polyInner μ p (reversedPoly n (monicOP μ n)) =
      conj (p.coeff 0) * polyInner μ (monicOP μ n) (monicOP μ n) := by
  conv_lhs => rw [← reversedPoly_reversedPoly n p]
  rw [polyInner_reversedPoly_reversedPoly μ (natDegree_reversedPoly_le hp)
      (natDegree_monicOP μ n).le, ← polyInner_conj_symm,
    polyInner_monicOP_of_natDegree_le (natDegree_reversedPoly_le hp), map_mul, Complex.conj_conj,
    polyInner_conj_symm, coeff_reversedPoly, revAt_le le_rfl, Nat.sub_self]

/-- For a measure of infinite mass the Szegő recursion reads `Xⁿ⁺¹ = X Xⁿ`. -/
private theorem monicOP_succ_of_not_isFiniteMeasure (hfin : ¬IsFiniteMeasure μ) (n : ℕ) :
    monicOP μ (n + 1) =
      X * monicOP μ n - C (conj (verblunsky μ n)) * reversedPoly n (monicOP μ n) := by
  simp [verblunsky_eq_zero_of_not_isFiniteMeasure hfin,
    monicOP_eq_X_pow_of_not_isFiniteMeasure hfin, pow_succ']

/-- **The Szegő recursion at one index.** If no nonzero polynomial of degree less than `n` has
norm `0` in `L²(μ)`, then `Φₙ₊₁ = z Φₙ - conj αₙ Φₙ*`. This includes measures carried by finitely
many points, as long as `n` is at most the number of points. -/
theorem monicOP_succ_of_forall_degree_lt {n : ℕ}
    (hμ : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) :
    monicOP μ (n + 1) =
      X * monicOP μ n - C (conj (verblunsky μ n)) * reversedPoly n (monicOP μ n) := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · exact monicOP_succ_of_not_isFiniteMeasure hfin n
  rw [sub_eq_add_neg, ← neg_mul, ← C_neg, ← coeff_zero_monicOP_succ]
  set Φ := monicOP μ n with hΦ
  set Ψ := monicOP μ (n + 1)
  set R := Ψ - X * Φ - C (Ψ.coeff 0) * reversedPoly n Φ with hR
  -- `R` has degree at most `n` and vanishes at `0`, so `R = X * S` with `deg S < n`.
  obtain ⟨S, hS⟩ : X ∣ R := X_dvd_iff.2 (by simp [hR, hΦ])
  have hRdeg : R.natDegree ≤ n := by
    have hXΦ : IsMonicOfDegree (X * Φ) (n + 1) := by
      rw [add_comm]
      exact (isMonicOfDegree_X ℂ).mul ⟨natDegree_monicOP μ n, monicOP_monic μ n⟩
    have hΨΦ : (Ψ - X * Φ).natDegree < n + 1 :=
      IsMonicOfDegree.natDegree_sub_lt n.succ_ne_zero
        ⟨natDegree_monicOP μ _, monicOP_monic μ _⟩ hXΦ
    rw [hR]
    exact (natDegree_sub_le _ _).trans (max_le (Nat.lt_succ_iff.1 hΨΦ)
      ((natDegree_C_mul_le _ _).trans (natDegree_reversedPoly_le (natDegree_monicOP μ n).le)))
  have hSdeg : S.degree < n := by
    rcases eq_or_ne S 0 with rfl | hS0
    · simp
    rw [hS, natDegree_X_mul hS0] at hRdeg
    exact (natDegree_lt_iff_degree_lt hS0).1 (by omega)
  -- `S` is orthogonal to `1, X, ..., Xⁿ⁻¹`, hence to itself, so it vanishes.
  have horth : ∀ k < n, polyInner μ (X ^ k) S = 0 := by
    intro k hk
    have hΨ : polyInner μ (X ^ (k + 1)) Ψ = 0 :=
      (monicOP_monic_and_orthogonal μ (n + 1)).2.2 _ (by omega)
    have hXΦ : polyInner μ (X ^ (k + 1)) (X * Φ) = 0 := by
      rw [pow_succ', polyInner_X_mul_X_mul, (monicOP_monic_and_orthogonal μ n).2.2 _ hk]
    have hΦ' : polyInner μ (X ^ (k + 1)) (reversedPoly n Φ) = 0 :=
      polyInner_X_pow_reversedPoly_monicOP_eq_zero (Nat.succ_pos k) hk
    rw [← polyInner_X_mul_X_mul, ← pow_succ', ← hS]
    simp only [hR, polyInner_sub_right, polyInner_C_mul_right, hΨ, hXΦ, hΦ', mul_zero, sub_zero]
  have hS0 : S = 0 := hμ S hSdeg (polyInner_eq_zero_of_degree_lt horth hSdeg)
  rw [hS0, mul_zero, hR, sub_sub, sub_eq_zero] at hS
  exact hS

/-- **The Szegő recursion.** For a nontrivial measure on the unit circle,
`Φₙ₊₁ = z Φₙ - conj αₙ Φₙ*`. -/
theorem monicOP_succ (hμ : IsNontrivial μ) (n : ℕ) :
    monicOP μ (n + 1) =
      X * monicOP μ n - C (conj (verblunsky μ n)) * reversedPoly n (monicOP μ n) := by
  by_cases hfin : IsFiniteMeasure μ
  · exact monicOP_succ_of_forall_degree_lt fun _ _ ↦ hμ.polyInner_self_eq_zero_iff.1
  · exact monicOP_succ_of_not_isFiniteMeasure hfin n

/-- **The reversed Szegő recursion at one index.** If no nonzero polynomial of degree less than `n`
has norm `0` in `L²(μ)`, then `Φₙ₊₁* = Φₙ* - αₙ z Φₙ`. -/
theorem reversedPoly_monicOP_succ_of_forall_degree_lt {n : ℕ}
    (hμ : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) :
    reversedPoly (n + 1) (monicOP μ (n + 1)) =
      reversedPoly n (monicOP μ n) - C (verblunsky μ n) * X * monicOP μ n := by
  have hn := (natDegree_monicOP μ n).le
  rw [monicOP_succ_of_forall_degree_lt hμ, reversedPoly_sub, reversedPoly_succ_X_mul hn,
    reversedPoly_C_mul, Complex.conj_conj, reversedPoly_succ_reversedPoly hn, mul_assoc]

/-- **The reversed Szegő recursion.** For a nontrivial measure on the unit circle,
`Φₙ₊₁* = Φₙ* - αₙ z Φₙ`. -/
theorem reversedPoly_monicOP_succ (hμ : IsNontrivial μ) (n : ℕ) :
    reversedPoly (n + 1) (monicOP μ (n + 1)) =
      reversedPoly n (monicOP μ n) - C (verblunsky μ n) * X * monicOP μ n := by
  by_cases hfin : IsFiniteMeasure μ
  · exact reversedPoly_monicOP_succ_of_forall_degree_lt fun _ _ ↦
      hμ.polyInner_self_eq_zero_iff.1
  · simp [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
      verblunsky_eq_zero_of_not_isFiniteMeasure hfin, reversedPoly_X_pow le_rfl]

/-! ## Norms and the Verblunsky coefficients -/

/-- If no nonzero polynomial of degree less than `n` has norm `0` in `L²(μ)`, then
`‖Φₙ₊₁‖² = (1 - |αₙ|²) ‖Φₙ‖²`. -/
theorem polyInner_monicOP_succ_self_of_forall_degree_lt {n : ℕ}
    (hμ : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) :
    polyInner μ (monicOP μ (n + 1)) (monicOP μ (n + 1)) =
      ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) * polyInner μ (monicOP μ n) (monicOP μ n) := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · simp [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin]
  set Φ := monicOP μ n
  set Ψ := monicOP μ (n + 1) with hΨ
  have hn : Φ.natDegree ≤ n := (natDegree_monicOP μ n).le
  -- `z Φₙ = Φₙ₊₁ + conj αₙ Φₙ*`, where `Φₙ*` has degree at most `n`, so it is orthogonal to `Φₙ₊₁`.
  have hrec : X * Φ = Ψ + C (conj (verblunsky μ n)) * reversedPoly n Φ := by
    rw [hΨ, monicOP_succ_of_forall_degree_lt hμ, sub_add_cancel]
  have h₁ : polyInner μ (reversedPoly n Φ) Ψ = 0 :=
    polyInner_monicOP_eq_zero_of_degree_lt <| (degree_le_of_natDegree_le
      (natDegree_reversedPoly_le hn)).trans_lt (by exact_mod_cast n.lt_succ_self)
  have h₂ : polyInner μ Ψ (reversedPoly n Φ) = 0 := by rw [← polyInner_conj_symm, h₁, map_zero]
  have key := polyInner_X_mul_X_mul μ Φ Φ
  simp only [hrec, polyInner_add_left, polyInner_add_right, polyInner_C_mul_left,
    polyInner_C_mul_right, h₁, h₂, polyInner_reversedPoly_reversedPoly μ hn hn,
    Complex.conj_conj] at key
  have hα : verblunsky μ n * conj (verblunsky μ n) = ((‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  push_cast at hα ⊢
  linear_combination key - polyInner μ Φ Φ * hα

/-- For a nontrivial measure on the unit circle, `‖Φₙ₊₁‖² = (1 - |αₙ|²) ‖Φₙ‖²` in `L²(μ)`. -/
theorem polyInner_monicOP_succ_self (hμ : IsNontrivial μ) (n : ℕ) :
    polyInner μ (monicOP μ (n + 1)) (monicOP μ (n + 1)) =
      ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) * polyInner μ (monicOP μ n) (monicOP μ n) := by
  by_cases hfin : IsFiniteMeasure μ
  · exact polyInner_monicOP_succ_self_of_forall_degree_lt fun _ _ ↦
      hμ.polyInner_self_eq_zero_iff.1
  · simp [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin]

/-- **The Verblunsky coefficients lie in the open unit disc** for a nontrivial measure on the
unit circle. -/
theorem norm_verblunsky_lt_one (hμ : IsNontrivial μ) (n : ℕ) : ‖verblunsky μ n‖ < 1 := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · simp [verblunsky_eq_zero_of_not_isFiniteMeasure hfin]
  have h₁ := hμ.re_polyInner_self_pos (monicOP_monic μ (n + 1)).ne_zero
  have h₂ := hμ.re_polyInner_self_pos (monicOP_monic μ n).ne_zero
  rw [polyInner_monicOP_succ_self hμ, Complex.re_ofReal_mul] at h₁
  have h := pos_of_mul_pos_left h₁ h₂.le
  nlinarith [norm_nonneg (verblunsky μ n)]

theorem verblunskyProd_def (μ : Measure Circle) (n : ℕ) :
    verblunskyProd μ n = ∏ j ∈ Finset.range n, (1 - ‖verblunsky μ j‖ ^ 2) := (rfl)

@[simp]
theorem verblunskyProd_zero (μ : Measure Circle) : verblunskyProd μ 0 = 1 := by
  simp [verblunskyProd_def]

theorem verblunskyProd_succ (μ : Measure Circle) (n : ℕ) :
    verblunskyProd μ (n + 1) = verblunskyProd μ n * (1 - ‖verblunsky μ n‖ ^ 2) := by
  simp only [verblunskyProd_def, Finset.prod_range_succ]

theorem verblunskyProd_pos (hμ : IsNontrivial μ) (n : ℕ) : 0 < verblunskyProd μ n :=
  Finset.prod_pos fun j _ ↦
    sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ j) two_ne_zero)

/-- **The norms of the monic orthogonal polynomials.** For a nontrivial measure on the unit
circle, `‖Φₙ‖² = μ(circle) ∏_{j<n} (1 - |αⱼ|²)` in `L²(μ)`; for a probability measure this is
`∏_{j<n} (1 - |αⱼ|²)`. -/
theorem polyInner_monicOP_self (hμ : IsNontrivial μ) (n : ℕ) :
    polyInner μ (monicOP μ n) (monicOP μ n) = ((μ.real Set.univ * verblunskyProd μ n : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyInner_monicOP_succ_self hμ, ih, verblunskyProd_succ]
    push_cast
    ring

end TauCeti
