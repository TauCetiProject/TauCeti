/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Conditionally positive definite kernels and interpolation with polynomial augmentation

A finitely supported coefficient vector `c : ℝᵈ →₀ ℝ` *annihilates the polynomials of degree
`< m`* (`TauCeti.AnnihilatesPolynomials m c`) when `∑ₓ c(x) p(x) = 0` for every polynomial `p` of
total degree `< m`. A kernel `K` on `ℝᵈ` is *conditionally positive semidefinite*, respectively
*definite*, of order `m` (`TauCeti.IsCondPosSemidef`, `TauCeti.IsCondPosDef`) when the form
`∑ₓ ∑_y c(x) K(x, y) c(y)` is nonnegative, respectively positive for `c ≠ 0`, on every such `c`.
For a symmetric kernel, order `0` is positive semidefiniteness, respectively definiteness
(`TauCeti.isCondPosSemidef_zero_iff`, `TauCeti.isCondPosDef_zero_iff`), and order `m` implies
order `m + 1`, since there are fewer admissible coefficient vectors.

For a conditionally positive definite kernel of order `m` and distinct centres `x₁, …, x_N` on
which a polynomial of degree `< m` vanishing at every centre is zero, the interpolation problem
with polynomial augmentation has exactly one solution
(`TauCeti.existsUnique_augmentedInterpolant`): for every data vector `y` there is exactly one pair
`(α, p)` with `p = 0` when `m = 0` and `p` of degree `< m` otherwise, `α` annihilating the
polynomials of degree `< m`, and `∑ⱼ αⱼ K(xᵢ, xⱼ) + p(xᵢ) = yᵢ` for every `i`. The square linear map
`(α, p) ↦ (Aα + Pp, Pᵀα)` is injective, because a null vector has `αᵀAα = -(Pᵀα)(p) = 0`, so
`α = 0` and then `p = 0` by unisolvence; by dimension count it is bijective. In particular the
augmented interpolant reproduces the polynomials of degree `< m`
(`TauCeti.eq_zero_and_eq_of_augmentedInterpolant_eval`).

## Main definitions

* `TauCeti.AnnihilatesPolynomials m c`: `c` annihilates the polynomials of degree `< m`.
* `TauCeti.IsCondPosSemidef m K`, `TauCeti.IsCondPosDef m K`: conditional positive
  (semi)definiteness of order `m`.

## Main results

* `TauCeti.annihilatesPolynomials_iff`, `TauCeti.isCondPosSemidef_iff`,
  `TauCeti.isCondPosDef_iff`: the defining conditions.
* `TauCeti.isCondPosSemidef_zero_iff`, `TauCeti.isCondPosDef_zero_iff`: order `0` is
  `Matrix.PosSemidef`, respectively `Matrix.PosDef`, for a symmetric kernel.
* `TauCeti.IsCondPosSemidef.mono`, `TauCeti.IsCondPosDef.mono`: order `m` implies order `n ≥ m`.
* `TauCeti.annihilatesPolynomials_one_iff`: order `1` means `∑ₓ c(x) = 0`.
* `TauCeti.AnnihilatesPolynomials.sum_mul_eval_cons_sub_eq_zero`: a vector annihilating the
  polynomials of degree `< m` on `ℝᵈ`, put with opposite signs on two parallel copies of `ℝᵈ` in
  `ℝᵈ⁺¹`, annihilates the polynomials of degree `< m + 1` there.
* `TauCeti.AnnihilatesPolynomials.sum_sum_mul_eval_mul_eq_zero`,
  `TauCeti.AnnihilatesPolynomials.sum_sum_mul_norm_sub_sq_pow_mul_eq_zero`: a vector annihilating
  the polynomials of degree `< m` annihilates the kernels that are polynomials of total degree
  `< 2 m` in `(x, y)`, in particular the powers `(‖x - y‖²) ^ j`, `j < m`.
* `TauCeti.IsCondPosSemidef.sum_sum_nonneg`, `TauCeti.IsCondPosDef.sum_sum_pos`: the quadratic
  form at centres indexed by a finite type.
* `TauCeti.IsCondPosSemidef.neg_fwdDiff_sq_norm`: for a radial kernel `φ (‖x - y‖²)` and `h ≥ 0`,
  the differences `φ t - φ (t + h)` lower the order and the dimension by one.
* `TauCeti.existsUnique_augmentedInterpolant`: unique solvability of the augmented system.
* `TauCeti.eq_zero_and_eq_of_augmentedInterpolant_eval`: polynomial reproduction.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics 17, Cambridge University Press, 2004, Definition 8.1, p. 97, and Theorem 8.21,
  p. 117.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

variable {d : ℕ}

/-- The coefficient vector `c` *annihilates the polynomials of total degree `< m`*:
`∑ₓ c(x) p(x) = 0` for every polynomial `p` with `totalDegree p < m`. -/
def AnnihilatesPolynomials (m : ℕ) (c : EuclideanSpace ℝ (Fin d) →₀ ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
    (c.sum fun x a ↦ a * MvPolynomial.eval (⇑x) p) = 0

/-- *Conditional positive semidefiniteness* of order `m` of a real kernel on `ℝᵈ`: the form
`∑ₓ ∑_y c(x) K(x, y) c(y)` is nonnegative on coefficient vectors annihilating the polynomials of
degree `< m`. -/
def IsCondPosSemidef (m : ℕ) (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  ∀ c : EuclideanSpace ℝ (Fin d) →₀ ℝ, AnnihilatesPolynomials m c →
    0 ≤ c.sum fun x a ↦ c.sum fun y b ↦ a * K x y * b

/-- *Conditional positive definiteness* of order `m`: the form `∑ₓ ∑_y c(x) K(x, y) c(y)` is
positive on every nonzero coefficient vector annihilating the polynomials of degree `< m`. -/
def IsCondPosDef (m : ℕ) (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  ∀ c : EuclideanSpace ℝ (Fin d) →₀ ℝ, c ≠ 0 → AnnihilatesPolynomials m c →
    0 < c.sum fun x a ↦ c.sum fun y b ↦ a * K x y * b

/-- The defining condition of `AnnihilatesPolynomials`. -/
theorem annihilatesPolynomials_iff {m : ℕ} {c : EuclideanSpace ℝ (Fin d) →₀ ℝ} :
    AnnihilatesPolynomials m c ↔ ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      (c.sum fun x a ↦ a * MvPolynomial.eval (⇑x) p) = 0 :=
  Iff.rfl

/-- The defining condition of `IsCondPosSemidef`. -/
theorem isCondPosSemidef_iff {m : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCondPosSemidef m K ↔ ∀ c : EuclideanSpace ℝ (Fin d) →₀ ℝ, AnnihilatesPolynomials m c →
      0 ≤ c.sum fun x a ↦ c.sum fun y b ↦ a * K x y * b :=
  Iff.rfl

/-- The defining condition of `IsCondPosDef`. -/
theorem isCondPosDef_iff {m : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCondPosDef m K ↔ ∀ c : EuclideanSpace ℝ (Fin d) →₀ ℝ, c ≠ 0 →
      AnnihilatesPolynomials m c → 0 < c.sum fun x a ↦ c.sum fun y b ↦ a * K x y * b :=
  Iff.rfl

/-! ### Side conditions -/

section Annihilates

variable {m n : ℕ} {c : EuclideanSpace ℝ (Fin d) →₀ ℝ}

/-- Every coefficient vector annihilates the polynomials of degree `< 0`: there are none. -/
@[simp]
theorem _root_.Finsupp.annihilatesPolynomials_zero (c : EuclideanSpace ℝ (Fin d) →₀ ℝ) :
    AnnihilatesPolynomials 0 c :=
  fun _ hp ↦ absurd hp (Nat.not_lt_zero _)

/-- The zero coefficient vector annihilates the polynomials of every order. -/
@[simp]
theorem annihilatesPolynomials_zero_right :
    AnnihilatesPolynomials m (0 : EuclideanSpace ℝ (Fin d) →₀ ℝ) := by
  intro p _
  simp

/-- Adding coefficient vectors preserves annihilation of polynomials of degree `< m`. -/
theorem AnnihilatesPolynomials.add {c' : EuclideanSpace ℝ (Fin d) →₀ ℝ}
    (hc : AnnihilatesPolynomials m c) (hc' : AnnihilatesPolynomials m c') :
    AnnihilatesPolynomials m (c + c') := by
  intro p hp
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_mul _ _ _), hc p hp, hc' p hp,
    add_zero]

/-- Scaling a coefficient vector preserves annihilation of polynomials of degree `< m`. -/
theorem AnnihilatesPolynomials.smul (hc : AnnihilatesPolynomials m c) (a : ℝ) :
    AnnihilatesPolynomials m (a • c) := by
  intro p hp
  rw [Finsupp.sum_smul_index'
    (h := fun (x : EuclideanSpace ℝ (Fin d)) b ↦ b * eval (⇑x) p) (by simp)]
  simp [mul_assoc, ← Finsupp.mul_sum, hc p hp]

/-- Negating a coefficient vector preserves annihilation of polynomials of degree `< m`. -/
theorem AnnihilatesPolynomials.neg (hc : AnnihilatesPolynomials m c) :
    AnnihilatesPolynomials m (-c) := by
  simpa using hc.smul (-1)

/-- Subtracting coefficient vectors preserves annihilation of polynomials of degree `< m`. -/
theorem AnnihilatesPolynomials.sub {c' : EuclideanSpace ℝ (Fin d) →₀ ℝ}
    (hc : AnnihilatesPolynomials m c) (hc' : AnnihilatesPolynomials m c') :
    AnnihilatesPolynomials m (c - c') := by
  simpa [sub_eq_add_neg] using hc.add hc'.neg

/-- Annihilating the polynomials of degree `< n` implies annihilating those of degree `< m` for
`m ≤ n`. -/
theorem AnnihilatesPolynomials.mono (hmn : m ≤ n) (hc : AnnihilatesPolynomials n c) :
    AnnihilatesPolynomials m c :=
  fun p hp ↦ hc p (hp.trans_le hmn)

/-- A coefficient vector annihilates the polynomials of degree `< 1`, the constants, exactly when
its coefficients sum to `0`. -/
theorem annihilatesPolynomials_one_iff :
    AnnihilatesPolynomials 1 c ↔ (c.sum fun _ a ↦ a) = 0 := by
  refine ⟨fun h ↦ by simpa using h 1 (by simp), fun h p hp ↦ ?_⟩
  -- A polynomial of total degree `0` is a constant `C a`.
  obtain ⟨a, rfl⟩ : ∃ a, p = C a :=
    ⟨_, (totalDegree_eq_zero_iff_eq_C (p := p)).1 (Nat.lt_one_iff.1 hp)⟩
  simp only [eval_C]
  rw [← Finsupp.sum_mul, h, zero_mul]

/-- A coefficient vector annihilating the polynomials of degree `< m` annihilates the monomials of
degree `< m` in the coordinates. -/
theorem AnnihilatesPolynomials.sum_mul_prod_pow_eq_zero (hc : AnnihilatesPolynomials m c)
    {t : Fin d → ℕ} (ht : ∑ i, t i < m) : (c.sum fun x a ↦ a * ∏ i, x i ^ t i) = 0 := by
  have hdeg : (∏ i, (X i : MvPolynomial (Fin d) ℝ) ^ t i).totalDegree < m :=
    (totalDegree_finsetProd _ _).trans_lt (by simpa only [totalDegree_X_pow] using ht)
  simpa only [map_prod, map_pow, eval_X] using hc _ hdeg

/-- **Raising the order by one dimension.** If `c` annihilates the polynomials of degree `< m` on
`ℝᵈ`, then `c` on the copy `{a} × ℝᵈ` of `ℝᵈ` and `-c` on the copy `{b} × ℝᵈ` together annihilate
the polynomials of degree `< m + 1` on `ℝᵈ⁺¹`: the difference `p (a, x) - p (b, x)` has degree
`< m` in `x`. -/
theorem AnnihilatesPolynomials.sum_mul_eval_cons_sub_eq_zero (hc : AnnihilatesPolynomials m c)
    {p : MvPolynomial (Fin (d + 1)) ℝ} (hp : p.totalDegree < m + 1) (a b : ℝ) :
    (c.sum fun x r ↦ r * (eval (Fin.cons a ⇑x) p - eval (Fin.cons b ⇑x) p)) = 0 := by
  have hexpand (x : EuclideanSpace ℝ (Fin d)) :
      c x * (eval (Fin.cons a ⇑x) p - eval (Fin.cons b ⇑x) p) = ∑ s ∈ p.support,
        p.coeff s * (a ^ s 0 - b ^ s 0) * (c x * ∏ i : Fin d, x i ^ s i.succ) := by
    simp only [eval_eq', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [Finsupp.sum, hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos (s 0) with h0 | h0
  · simp [h0]
  -- a monomial involving the first coordinate has degree `< m` in the others
  have hdeg : s 0 + ∑ i : Fin d, s i.succ < m + 1 := by
    rw [← Fin.sum_univ_succ, ← Finsupp.degree_eq_sum]
    exact (le_totalDegree hs).trans_lt hp
  exact mul_eq_zero_of_right _ (hc.sum_mul_prod_pow_eq_zero (t := fun i ↦ s i.succ) (by omega))

/-- A coefficient vector `c` annihilating the polynomials of degree `< m` annihilates, in both
arguments together, the polynomial kernels of total degree `< 2 m`: if `P` is a polynomial in the
coordinates of `x` and `y` of total degree `< 2 m`, then `∑ₓ ∑_y c(x) P(x, y) c(y) = 0`. Indeed,
each monomial of `P` has degree `< m` in `x` or in `y`. -/
theorem AnnihilatesPolynomials.sum_sum_mul_eval_mul_eq_zero (hc : AnnihilatesPolynomials m c)
    {P : MvPolynomial (Fin d ⊕ Fin d) ℝ} (hP : P.totalDegree < 2 * m) :
    (c.sum fun x a ↦ c.sum fun y b ↦ a * eval (Sum.elim ⇑x ⇑y) P * b) = 0 := by
  -- a monomial in the coordinates of one argument, of degree `< m`, is annihilated
  have hmon (t : Fin d → ℕ) (ht : ∑ i, t i < m) :
      ∑ x ∈ c.support, c x * ∏ i, x i ^ t i = 0 :=
    hc.sum_mul_prod_pow_eq_zero ht
  have hexpand (x y : EuclideanSpace ℝ (Fin d)) : c x * eval (Sum.elim ⇑x ⇑y) P * c y =
      ∑ s ∈ P.support, P.coeff s *
        ((c x * ∏ i, x i ^ s (Sum.inl i)) * (c y * ∏ i, y i ^ s (Sum.inr i))) := by
    rw [eval_eq', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  simp only [Finsupp.sum, hexpand]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hdeg : ∑ i, s (Sum.inl i) + ∑ i, s (Sum.inr i) < 2 * m := by
    rw [← Fintype.sum_sum_type]
    refine lt_of_eq_of_lt ?_ ((le_totalDegree hs).trans_lt hP)
    exact (Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl).symm
  rcases lt_or_ge (∑ i, s (Sum.inl i)) m with h | h
  · rw [hmon _ h, zero_mul, mul_zero]
  · rw [hmon (fun i ↦ s (Sum.inr i)) (by omega), mul_zero, mul_zero]

/-- A coefficient vector annihilating the polynomials of degree `< m` annihilates the powers
`(‖x - y‖²) ^ j`, `j < m`: `∑ₓ ∑_y c(x) (‖x - y‖²) ^ j c(y) = 0`. -/
theorem AnnihilatesPolynomials.sum_sum_mul_norm_sub_sq_pow_mul_eq_zero
    (hc : AnnihilatesPolynomials m c) {j : ℕ} (hj : j < m) :
    (c.sum fun x a ↦ c.sum fun y b ↦ a * (‖x - y‖ ^ 2) ^ j * b) = 0 := by
  have hdeg1 (i : Fin d) :
      (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (Fin d ⊕ Fin d) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hdeg : ((∑ i : Fin d, (X (Sum.inl i) - X (Sum.inr i)) ^ 2 :
      MvPolynomial (Fin d ⊕ Fin d) ℝ) ^ j).totalDegree < 2 * m := by
    refine ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left j
      (totalDegree_finsetSum_le (d := 2) fun i _ ↦ ?_))).trans_lt (by omega)
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hdeg1 i))
  have hzero := hc.sum_sum_mul_eval_mul_eq_zero hdeg
  simpa only [map_pow, map_sum, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr,
    EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply] using hzero

end Annihilates

/-! ### Conditional positive (semi)definiteness -/

section Kernel

variable {m n : ℕ} {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Conditional positive semidefiniteness of order `m` implies that of every order `n ≥ m`. -/
theorem IsCondPosSemidef.mono (hmn : m ≤ n) (hK : IsCondPosSemidef m K) : IsCondPosSemidef n K :=
  fun c hc ↦ hK c (hc.mono hmn)

/-- Conditional positive definiteness of order `m` implies that of every order `n ≥ m`. -/
theorem IsCondPosDef.mono (hmn : m ≤ n) (hK : IsCondPosDef m K) : IsCondPosDef n K :=
  fun c hc0 hc ↦ hK c hc0 (hc.mono hmn)

/-- A conditionally positive definite kernel is conditionally positive semidefinite of the same
order. -/
theorem IsCondPosDef.isCondPosSemidef (hK : IsCondPosDef m K) : IsCondPosSemidef m K := by
  intro c hc
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · exact (hK c hc0 hc).le

/-- The push-forward along `x` of a family `α` on a finite type annihilates the polynomials of
degree `< m` when `∑ⱼ αⱼ p(xⱼ) = 0` for every such `p`. -/
private theorem annihilatesPolynomials_mapDomain {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) {α : ι → ℝ}
    (hann : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      ∑ j, α j * eval (⇑(x j)) p = 0) :
    AnnihilatesPolynomials m ((Finsupp.equivFunOnFinite.symm α).mapDomain x) := fun p hp ↦ by
  rw [Finsupp.sum_mapDomain_equivFunOnFinite_symm α x (g := fun z a ↦ a * eval (⇑z) p)
    (by simp) fun _ _ _ ↦ add_mul _ _ _]
  exact hann p hp

/-- At centres indexed by a finite type, a conditionally positive semidefinite kernel has a
nonnegative quadratic form on every coefficient family annihilating the polynomials of degree
`< m`. -/
theorem IsCondPosSemidef.sum_sum_nonneg (hK : IsCondPosSemidef m K) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) {α : ι → ℝ}
    (hann : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      ∑ j, α j * eval (⇑(x j)) p = 0) :
    0 ≤ ∑ i, ∑ j, α i * K (x i) (x j) * α j := by
  rw [← Finsupp.sum_sum_mapDomain_equivFunOnFinite_symm α x K]
  exact hK _ (annihilatesPolynomials_mapDomain x hann)

/-- If `φ (‖x - y‖²)` is conditionally positive semidefinite of order `m + 1` on `ℝᵈ⁺¹` and
`h ≥ 0`, then `φ (‖x - y‖²) - φ (‖x - y‖² + h)` is conditionally positive semidefinite of order `m`
on `ℝᵈ`: up to the factor `2` it is the kernel on `ℝᵈ⁺¹` at two parallel copies of `ℝᵈ` at distance
`√h`, with opposite signs. -/
theorem IsCondPosSemidef.neg_fwdDiff_sq_norm {φ : ℝ → ℝ}
    (hφ : IsCondPosSemidef (m + 1) fun x y : EuclideanSpace ℝ (Fin (d + 1)) ↦ φ (‖x - y‖ ^ 2))
    {h : ℝ} (hh : 0 ≤ h) :
    IsCondPosSemidef m fun x y : EuclideanSpace ℝ (Fin d) ↦ -fwdDiff h φ (‖x - y‖ ^ 2) := by
  refine isCondPosSemidef_iff.2 fun c hc ↦ ?_
  let e (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) := EuclideanSpace.consEquivL ℝ d (a, x)
  have he (a b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
      ‖e a x - e b y‖ ^ 2 = ‖x - y‖ ^ 2 + (a - b) ^ 2 := by
    rw [← dist_eq_norm, EuclideanSpace.dist_consEquivL_sq, Real.dist_eq, sq_abs, dist_eq_norm,
      add_comm]
  have key := hφ.sum_sum_nonneg (ι := c.support ⊕ c.support)
    (Sum.elim (fun x ↦ e 0 x) fun x ↦ e √h x) (α := Sum.elim (fun x ↦ c x) fun x ↦ -c x)
    fun p hp ↦ by
      have hsum := hc.sum_mul_eval_cons_sub_eq_zero hp 0 √h
      rw [Finsupp.sum, ← Finset.sum_coe_sort] at hsum
      simp only [mul_sub, Finset.sum_sub_distrib] at hsum
      simpa only [e, EuclideanSpace.consEquivL_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] using hsum
  have hsame (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ‖e a x - e a y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    simp [he]
  have hcross (x y : EuclideanSpace ℝ (Fin d)) : ‖e 0 x - e √h y‖ ^ 2 = ‖x - y‖ ^ 2 + h := by
    simp [he, Real.sq_sqrt hh]
  have hcross' (x y : EuclideanSpace ℝ (Fin d)) : ‖e √h x - e 0 y‖ ^ 2 = ‖x - y‖ ^ 2 + h := by
    simp [he, Real.sq_sqrt hh]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hsame, hcross, hcross',
    ← Finset.sum_add_distrib] at key
  refine nonneg_of_mul_nonneg_right (key.trans_eq ?_) two_pos
  simp only [Finsupp.sum, fwdDiff, Finset.mul_sum, ← Finset.sum_coe_sort c.support]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- At distinct centres indexed by a finite type, a conditionally positive definite kernel has
a positive quadratic form on every nonzero coefficient family annihilating the polynomials of
degree `< m`. -/
theorem IsCondPosDef.sum_sum_pos (hK : IsCondPosDef m K) {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) {α : ι → ℝ} (hα0 : α ≠ 0)
    (hann : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      ∑ j, α j * eval (⇑(x j)) p = 0) :
    0 < ∑ i, ∑ j, α i * K (x i) (x j) * α j := by
  have hc0 : (Finsupp.equivFunOnFinite.symm α).mapDomain x ≠ 0 := fun hc ↦ hα0 <| funext fun j ↦ by
    simpa using DFunLike.congr_fun
      (Finsupp.mapDomain_injective hx (hc.trans Finsupp.mapDomain_zero.symm)) j
  rw [← Finsupp.sum_sum_mapDomain_equivFunOnFinite_symm α x K]
  exact hK _ hc0 (annihilatesPolynomials_mapDomain x hann)

/-- **Order `0` is positive semidefiniteness.** A symmetric kernel is conditionally positive
semidefinite of order `0` exactly when it is positive semidefinite as a matrix indexed by `ℝᵈ`. -/
theorem isCondPosSemidef_zero_iff (hK : ∀ x y, K x y = K y x) :
    IsCondPosSemidef 0 K ↔ Matrix.PosSemidef K := by
  have hherm : Matrix.IsHermitian (K : Matrix _ _ ℝ) :=
    Matrix.IsHermitian.ext fun x y ↦ by simp [hK y x]
  exact ⟨fun h ↦ ⟨hherm, fun c ↦ by simpa using h c c.annihilatesPolynomials_zero⟩,
    fun h c _ ↦ by simpa using h.2 c⟩

/-- **Order `0` is positive definiteness.** A symmetric kernel is conditionally positive definite
of order `0` exactly when it is positive definite as a matrix indexed by `ℝᵈ`. -/
theorem isCondPosDef_zero_iff (hK : ∀ x y, K x y = K y x) :
    IsCondPosDef 0 K ↔ Matrix.PosDef K := by
  have hherm : Matrix.IsHermitian (K : Matrix _ _ ℝ) :=
    Matrix.IsHermitian.ext fun x y ↦ by simp [hK y x]
  exact ⟨fun h ↦ ⟨hherm, fun c hc ↦ by simpa using h c hc c.annihilatesPolynomials_zero⟩,
    fun h c hc _ ↦ by simpa using h.2 hc⟩

end Kernel

/-! ### Interpolation with polynomial augmentation -/

section Augmented

variable {m N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}

/-- The square linear map `(α, p) ↦ (Aα + Pp, Pᵀα)` of the augmented system, with values in
`(Fin N → ℝ) × Dual (totalDegreeLT (Fin d) ℝ m)`. -/
private def augmentedMap (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    (Fin N → ℝ) × totalDegreeLT (Fin d) ℝ m →ₗ[ℝ]
      (Fin N → ℝ) × Module.Dual ℝ (totalDegreeLT (Fin d) ℝ m) :=
  let e (i : Fin N) := (MvPolynomial.aeval (⇑(x i))).toLinearMap.comp
    (totalDegreeLT (Fin d) ℝ m).subtype
  let A := Fintype.linearCombination ℝ (fun j i ↦ K (x i) (x j))
  (A.coprod (LinearMap.pi e)).prod ((Fintype.linearCombination ℝ e).comp (LinearMap.fst ℝ _ _))

private theorem augmentedMap_apply_fst (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (αp : (Fin N → ℝ) × totalDegreeLT (Fin d) ℝ m) (i : Fin N) :
    (augmentedMap K x m αp).1 i =
      ∑ j, αp.1 j * K (x i) (x j) + eval (⇑(x i)) (αp.2 : MvPolynomial (Fin d) ℝ) := by
  simp [augmentedMap, Fintype.linearCombination_apply, Finset.sum_apply]

private theorem augmentedMap_apply_snd (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (αp : (Fin N → ℝ) × totalDegreeLT (Fin d) ℝ m) (q : totalDegreeLT (Fin d) ℝ m) :
    (augmentedMap K x m αp).2 q = ∑ j, αp.1 j * eval (⇑(x j)) (q : MvPolynomial (Fin d) ℝ) := by
  simp [augmentedMap, Fintype.linearCombination_apply, LinearMap.sum_apply]

/-- For a conditionally positive definite kernel and unisolvent distinct centres, the square
map of the augmented system is injective. -/
private theorem augmentedMap_injective
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsCondPosDef m K)
    (hx : Function.Injective x)
    (huni : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      (∀ i, MvPolynomial.eval (⇑(x i)) p = 0) → p = 0) :
    Function.Injective (augmentedMap K x m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨α, p⟩ h
  have h1 (i : Fin N) := congr_fun (congr_arg Prod.fst h) i
  have h2 (q : totalDegreeLT (Fin d) ℝ m) := LinearMap.congr_fun (congr_arg Prod.snd h) q
  simp only [augmentedMap_apply_fst, Prod.fst_zero, Pi.zero_apply] at h1
  simp only [augmentedMap_apply_snd, Prod.snd_zero, LinearMap.zero_apply] at h2
  -- `α` is `0`: otherwise conditional positive definiteness contradicts `αᵀAα = -(Pᵀα)(p) = 0`.
  have hα : α = 0 := by
    by_contra hα
    have hform := hK.sum_sum_pos hx hα fun q hq ↦ h2 ⟨q, mem_totalDegreeLT.2 (Or.inr hq)⟩
    have hzero : ∑ i, ∑ j, α i * K (x i) (x j) * α j =
        -∑ i, α i * eval (⇑(x i)) (p : MvPolynomial (Fin d) ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ j, α i * K (x i) (x j) * α j = α i * ∑ j, α j * K (x i) (x j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
            rw [eq_neg_of_add_eq_zero_left (h1 i)]
            ring
    rw [hzero, h2 p, neg_zero] at hform
    exact lt_irrefl _ hform
  subst hα
  -- Then `p` vanishes at every centre, so `p = 0` by unisolvence.
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h1
  refine Prod.ext rfl (Subtype.ext ?_)
  rcases mem_totalDegreeLT.1 p.property with hp | hp
  · exact hp
  · exact huni _ hp h1

/-- **Interpolation with polynomial augmentation** (Wendland, Theorem 8.21). Let `K` be
conditionally positive definite of order `m`, and let the distinct centres `x` be unisolvent for
the polynomials of degree `< m`: such a polynomial vanishing at every centre is `0`. Then for every
data vector `y` there is exactly one pair `(α, p)`, with `p = 0` when `m = 0` and `p` of degree
`< m` otherwise, and `α` annihilating the polynomials of degree `< m`, such that
`∑ⱼ αⱼ K(xᵢ, xⱼ) + p(xᵢ) = yᵢ` for every `i`. The symmetry of `K` is not needed. -/
theorem existsUnique_augmentedInterpolant (m : ℕ)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsCondPosDef m K)
    {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      (∀ i, MvPolynomial.eval (⇑(x i)) p = 0) → p = 0)
    (y : Fin N → ℝ) :
    ∃! αp : (Fin N → ℝ) × MvPolynomial.restrictTotalDegree (Fin d) ℝ (m - 1),
      (m = 0 → (αp.2 : MvPolynomial (Fin d) ℝ) = 0) ∧
      (∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
        ∑ j, αp.1 j * MvPolynomial.eval (⇑(x j)) p = 0) ∧
      ∀ i, ∑ j, αp.1 j * K (x i) (x j) +
        MvPolynomial.eval (⇑(x i)) (αp.2 : MvPolynomial (Fin d) ℝ) = y i := by
  have hinj := augmentedMap_injective hK hx huni
  -- The square map is injective between spaces of equal dimension, hence surjective.
  have hsurj : Function.Surjective (augmentedMap K x m) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Module.finrank_prod, Subspace.dual_finrank_eq])).1 hinj
  obtain ⟨⟨α, s⟩, hs⟩ := hsurj (y, 0)
  have hs1 (i : Fin N) := congr_fun (congr_arg Prod.fst hs) i
  have hs2 (q : totalDegreeLT (Fin d) ℝ m) := LinearMap.congr_fun (congr_arg Prod.snd hs) q
  simp only [augmentedMap_apply_fst] at hs1
  simp only [augmentedMap_apply_snd, LinearMap.zero_apply] at hs2
  have hsR := totalDegreeLT_le_restrictTotalDegree _ _ m s.property
  refine ⟨(α, ⟨s, hsR⟩), ⟨(mem_totalDegreeLT_iff_of_mem_restrictTotalDegree hsR).1 s.property,
    fun q hq ↦ hs2 ⟨q, mem_totalDegreeLT.2 (Or.inr hq)⟩, hs1⟩, ?_⟩
  -- Another solution has the same image under the injective square map.
  rintro ⟨β, ⟨r, hrR⟩⟩ ⟨hr0, hβ, hβy⟩
  have hr := (mem_totalDegreeLT_iff_of_mem_restrictTotalDegree hrR).2 hr0
  have himg : augmentedMap K x m (β, ⟨r, hr⟩) = augmentedMap K x m (α, s) := by
    rw [hs]
    refine Prod.ext (funext fun i ↦ ?_) (LinearMap.ext fun q ↦ ?_)
    · rw [augmentedMap_apply_fst]
      exact hβy i
    · rw [augmentedMap_apply_snd, LinearMap.zero_apply]
      rcases mem_totalDegreeLT.1 q.property with hq | hq
      · simp [hq]
      · exact hβ _ hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj himg)
  -- `s = ⟨r, hr⟩`, whose coercion to a polynomial is `r`.
  rfl

/-- **Polynomial reproduction.** Under the hypotheses of `existsUnique_augmentedInterpolant`, for
data `yᵢ = q(xᵢ)` given by a polynomial `q` of degree `< m`, the solution of the augmented system
is `(0, q)`: the augmented interpolant reproduces the polynomials of degree `< m`. -/
theorem eq_zero_and_eq_of_augmentedInterpolant_eval
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsCondPosDef m K)
    (hx : Function.Injective x)
    (huni : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      (∀ i, MvPolynomial.eval (⇑(x i)) p = 0) → p = 0)
    {q : MvPolynomial (Fin d) ℝ} (hq : q.totalDegree < m)
    {αp : (Fin N → ℝ) × MvPolynomial.restrictTotalDegree (Fin d) ℝ (m - 1)}
    (hα : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
      ∑ j, αp.1 j * MvPolynomial.eval (⇑(x j)) p = 0)
    (hαy : ∀ i, ∑ j, αp.1 j * K (x i) (x j) +
      MvPolynomial.eval (⇑(x i)) (αp.2 : MvPolynomial (Fin d) ℝ) = MvPolynomial.eval (⇑(x i)) q) :
    αp.1 = 0 ∧ (αp.2 : MvPolynomial (Fin d) ℝ) = q := by
  have hqR : q ∈ restrictTotalDegree (Fin d) ℝ (m - 1) := by
    rw [mem_restrictTotalDegree]
    omega
  have h0 : m = 0 → (αp.2 : MvPolynomial (Fin d) ℝ) = 0 := fun hm ↦ by omega
  -- `(0, q)` is a solution; by uniqueness it is `αp`.
  have := (existsUnique_augmentedInterpolant m hK hx huni fun i ↦ eval (⇑(x i)) q).unique
    (y₁ := αp) (y₂ := (0, ⟨q, hqR⟩)) ⟨h0, hα, hαy⟩
    ⟨fun hm ↦ by omega, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  exact ⟨congr_arg Prod.fst this, congr_arg (fun z ↦ (z.2 : MvPolynomial (Fin d) ℝ)) this⟩

end Augmented

end TauCeti
