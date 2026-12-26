/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Unbundled.RootBound
import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Polynomial bounds over ultrametric rings

Weighted coefficient bounds `‖p.coeff n‖ * c ^ n ≤ B` at a nonnegative radius `c` behave
predictably under polynomial operations:
* Over any seminormed ring, multiplication by a scalar `a` acting boundedly on the coefficients
  scales a single-degree bound by `‖a‖` (`Polynomial.norm_coeff_smul_mul_pow_le`), rescaling
  from `0 < ϱ ≤ B` on a polynomial of natural degree at most `d` multiplies a bound `C` by
  `(B / ϱ) ^ d` (`Polynomial.norm_coeff_mul_pow_le_of_natDegree_le`), and when `‖1‖ = 1` a
  linear factor `X - C a` with `‖a‖ ≤ c` has `c`-weighted coefficients bounded by `c`
  (`Polynomial.norm_coeff_X_sub_C_mul_pow_le`).
* Over an ultrametric seminormed ring, a common bound `B` is preserved under finite sums
  (`Polynomial.norm_coeff_sum_mul_pow_le`) and Taylor shifts `p(X + r)` by points `r` with
  `‖r‖ ≤ c` (`Polynomial.norm_coeff_taylor_mul_pow_le`), while bounds `Bp` and `Bq` multiply to
  `Bp * Bq` on `p * q` (`Polynomial.norm_coeff_mul_mul_pow_le`), give `B ^ m` on `p ^ m` when
  `‖1‖ = 1` (`Polynomial.norm_coeff_pow_mul_pow_le`,
  `Polynomial.norm_coeff_X_sub_C_pow_mul_pow_le`), and give `∏ i ∈ s, B i` on finite products when
  `R` is commutative with `‖1‖ = 1` (`Polynomial.norm_coeff_prod_mul_pow_le`).

Over an ultrametric seminormed commutative ring with `‖1‖ = 1`, let `p a` be polynomials of
degree at most one whose constant coefficients have norm at most one and whose linear
coefficients have norm at most `r a`. The `m`-th coefficient of `∏ a ∈ s, p a` is a sum of
products of `m` linear and `#s - m` constant coefficients, so the ultrametric inequality bounds
it by every common bound for the products `∏ a ∈ t, r a` over the `m`-element subsets `t` of `s`
(`TauCeti.norm_coeff_prod_le_of_natDegree_le_one`). Applied to the Leibniz expansion, this
bounds the coefficients of determinants such as `det (1 - X A)` and of the adjugate of
`1 - X A`.

On the closed unit ball of an ultrametric seminormed ring, a common bound for the coefficients
of a polynomial also bounds its value (`Polynomial.norm_eval_le_of_forall_norm_coeff_le`), and a
strict common bound gives a strict bound (`Polynomial.norm_eval_lt_of_forall_norm_coeff_lt`). An
integer polynomial has norm at most one on that ball when `‖1‖ = 1`
(`Polynomial.norm_aeval_le_one`).

For a distance-dependent estimate, let `P` be a polynomial over a seminormed commutative ring
whose coefficients satisfy `‖cₖ‖ Rᵏ ≤ R`, that is, whose Gauss norm at radius `R` is at most `R`.
If `P` vanishes below degree `m` and at `0`, then in an ultrametric seminormed algebra on which
the coefficients act boundedly it takes at `x` with `‖x‖ ≤ R` a value of norm at most
`R (‖x‖ / R) ^ m`
(`Polynomial.norm_aeval_le_mul_div_pow`): every term `cₖ xᵏ` has norm at most `R (‖x‖ / R) ^ k`
(`TauCeti.norm_smul_pow_le_mul_div_pow`). For a vanishing constant coefficient, the bound
`‖cₖ‖ Rᵏ ≤ R` is `‖cₖ‖ R ^ (k - 1) ≤ 1` (`TauCeti.norm_mul_pow_le_of_norm_mul_pow_sub_one_le`).

Over an ultrametric seminormed integral domain with `‖1‖ = 1`, let `P` be a split monic
polynomial of degree `n` all of whose roots lie within `r` of a point `α`. The value at `α` of the
`d`-th Hasse derivative of `P` is the coefficient of `Y ^ d` in `P(α + Y) = ∏ (Y - (αᵢ - α))`, so
it has norm at most `r ^ (n - d)` (`Polynomial.Monic.norm_eval_hasseDeriv_le`). If moreover the
norm is multiplicative, that Hasse derivative splits and its leading coefficient `n.choose d` is
nonzero, the product of the distances from `α` to its roots shows that one of them, `β`,
satisfies `‖n.choose d‖ * ‖α - β‖ ^ (n - d) ≤ r ^ (n - d)`
(`Polynomial.Monic.exists_isRoot_hasseDeriv_norm_sub_le`). These are the estimates in Ax's proof
of the Ax–Sen lemma.

Over an ultrametric seminormed integral domain, if `y` satisfies `1 ≤ ‖y ^ j - 1‖` for all
`1 ≤ j ≤ p.natDegree`, then pigeonhole over the roots of `p` produces `i ≤ p.natDegree` such that
`1 ≤ ‖1 - y ^ i * μ‖` for every `μ ∈ p.roots`
(`Polynomial.exists_le_natDegree_forall_mem_roots_one_le_norm_one_sub_pow_mul`); when `p ≠ 0`,
this covers every root of `p`.

For a nonzero polynomial `q` that splits over an ultrametric normed commutative ring with
multiplicative norm, and `r ≥ 0`, all roots have distance at least `r` from `t` if
and only if the Taylor coefficients `q_j` of `q` at `t` satisfy `‖q_j‖ * r ^ j ≤ ‖q(t)‖`
(`Polynomial.Splits.norm_coeff_taylor_mul_pow_le_norm_eval` and
`Polynomial.le_norm_sub_of_norm_coeff_taylor_mul_pow_le`). The second lemma, the `if` direction,
does not need the multiplicative norm.

## References

* J. Ax, *Zeros of polynomials over local fields — the Galois action*, J. Algebra 15 (1970),
  417–428.
* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §§4–5.
* `Polynomial.norm_eval_lt_of_forall_norm_coeff_lt` and
  `Polynomial.exists_le_natDegree_forall_mem_roots_one_le_norm_one_sub_pow_mul` are adapted from
  `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
  Anthropic, PBC), `grh/src/New/Congruences/FirstOrder/HeckeStrings.lean`
  (`norm_eval_one_lt_one`, `exists_one_le_nnnorm_one_sub_pow_mul_root`).
-/

public section

open Finset Polynomial

namespace Polynomial

/-- On the closed unit ball of an ultrametric ring, a common bound for the coefficients of a
polynomial is also a bound for its value. -/
theorem norm_eval_le_of_forall_norm_coeff_le {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] (p : R[X]) {x : R} {B : ℝ} (hx : ‖x‖ ≤ 1)
    (hp : ∀ n, ‖p.coeff n‖ ≤ B) : ‖p.eval x‖ ≤ B := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hp 0))
    fun n _ ↦ ?_
  exact (TauCeti.norm_mul_pow_le _ _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (hp n)

/-- On the closed unit ball of an ultrametric seminormed ring, a strict common bound for the
coefficients of a polynomial is also a strict bound for its value. -/
theorem norm_eval_lt_of_forall_norm_coeff_lt {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] (p : R[X]) {x : R} {B : ℝ} (hx : ‖x‖ ≤ 1)
    (hp : ∀ n, ‖p.coeff n‖ < B) : ‖p.eval x‖ < B := by
  rw [eval_eq_sum_range]
  obtain ⟨j, -, hj⟩ :=
    IsUltrametricDist.exists_norm_finsetSum_le (Finset.range (p.natDegree + 1)) fun i ↦
      p.coeff i * x ^ i
  exact hj.trans_lt <| (TauCeti.norm_mul_pow_le_of_norm_le_one _ hx j).trans_lt (hp j)

/-- An integral polynomial evaluated at a point of the closed unit ball of a non-archimedean
seminormed ring with `‖1‖ = 1` has norm at most one. -/
theorem norm_aeval_le_one {K : Type*} [SeminormedRing K] [NormOneClass K] [IsUltrametricDist K]
    (p : ℤ[X]) {x : K} (hx : ‖x‖ ≤ 1) : ‖aeval x p‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
  exact (IsUltrametricDist.norm_zsmul_le (x ^ i) (p.coeff i)).trans
    ((norm_pow_le x i).trans (pow_le_one₀ (norm_nonneg _) hx))

section WeightedCoeff

variable {R : Type*} [SeminormedRing R]

/-- Multiplying a polynomial by a scalar that acts boundedly on its coefficients, such as an
element of the coefficient ring acting on the left, multiplies a weighted coefficient bound at a
nonnegative radius `c` by the norm of the scalar. -/
theorem norm_coeff_smul_mul_pow_le {S : Type*} [SeminormedAddGroup S] [SMulZeroClass S R]
    [IsBoundedSMul S R] (a : S) {p : R[X]} {c B : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hp : ‖p.coeff n‖ * c ^ n ≤ B) :
    ‖(a • p).coeff n‖ * c ^ n ≤ ‖a‖ * B := by
  rw [AddMonoidAlgebra.coeff_smul_apply]
  calc ‖a • p.coeff n‖ * c ^ n ≤ ‖a‖ * ‖p.coeff n‖ * c ^ n :=
        mul_le_mul_of_nonneg_right (norm_smul_le _ _) (pow_nonneg hc n)
    _ = ‖a‖ * (‖p.coeff n‖ * c ^ n) := mul_assoc _ _ _
    _ ≤ ‖a‖ * B := mul_le_mul_of_nonneg_left hp (norm_nonneg a)

/-- The `c`-weighted coefficients of `X - C a` are bounded by `c` whenever `‖a‖ ≤ c`. -/
theorem norm_coeff_X_sub_C_mul_pow_le [NormOneClass R] {a : R} {c : ℝ} (ha : ‖a‖ ≤ c) (n : ℕ) :
    ‖(X - C a).coeff n‖ * c ^ n ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg a).trans ha
  rcases n with _ | _ | n
  · simpa [coeff_X] using ha
  · simp [coeff_X]
  · simp [coeff_X, hc]

/-- For a polynomial `p` of natural degree at most `d`, a `ϱ`-weighted bound `C` on `p.coeff n`
(`0 < ϱ ≤ B`) rescales to the `B`-weighted bound `C * (B / ϱ) ^ d`. -/
theorem norm_coeff_mul_pow_le_of_natDegree_le {p : R[X]} {ϱ B C : ℝ} (hϱ0 : 0 < ϱ)
    (hϱB : ϱ ≤ B) {d : ℕ} (hd : p.natDegree ≤ d) {n : ℕ} (hp : ‖p.coeff n‖ * ϱ ^ n ≤ C) :
    ‖p.coeff n‖ * B ^ n ≤ C * (B / ϱ) ^ d := by
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hϱ0.le n)).trans hp
  have hBϱ0 : 0 ≤ B / ϱ := div_nonneg (hϱ0.le.trans hϱB) hϱ0.le
  by_cases hn : n ≤ d
  · have hBϱ : B ^ n = ϱ ^ n * (B / ϱ) ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hϱ0.ne']
    rw [hBϱ, ← mul_assoc]
    exact mul_le_mul hp (pow_le_pow_right₀ ((one_le_div hϱ0).2 hϱB) hn) (pow_nonneg hBϱ0 n) hC0
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.1 hn)), norm_zero, zero_mul]
    exact mul_nonneg hC0 (pow_nonneg hBϱ0 d)

variable [IsUltrametricDist R]

/-- Over an ultrametric seminormed ring, a common nonnegative bound on the `n`-th `c`-weighted
coefficients of a finite family of polynomials bounds the `n`-th `c`-weighted coefficient of their
sum. -/
theorem norm_coeff_sum_mul_pow_le {ι : Type*} (s : Finset ι) (f : ι → R[X]) {c B : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) {n : ℕ} (hf : ∀ i ∈ s, ‖(f i).coeff n‖ * c ^ n ≤ B) :
    ‖(∑ i ∈ s, f i).coeff n‖ * c ^ n ≤ B := by
  rw [finsetSum_coeff]
  exact IsUltrametricDist.norm_sum_mul_le_of_forall_le (pow_nonneg hc n) hB hf

/-- Over an ultrametric seminormed ring, bounds `Bp` and `Bq` on the `c`-weighted coefficients of
`p` and `q` at `c ≥ 0` multiply to bound the `c`-weighted coefficients of `p * q`. -/
theorem norm_coeff_mul_mul_pow_le {p q : R[X]} {c Bp Bq : ℝ} (hc : 0 ≤ c)
    (hp : ∀ n, ‖p.coeff n‖ * c ^ n ≤ Bp) (hq : ∀ n, ‖q.coeff n‖ * c ^ n ≤ Bq) (n : ℕ) :
    ‖(p * q).coeff n‖ * c ^ n ≤ Bp * Bq := by
  have hBp : 0 ≤ Bp := (mul_nonneg (norm_nonneg _) (by positivity)).trans (hp 0)
  have hpf : (p : PowerSeries R).HasGaussNorm norm c :=
    ⟨Bp, Set.forall_mem_range.2 fun k ↦ by simpa using hp k⟩
  have hqf : (q : PowerSeries R).HasGaussNorm norm c :=
    ⟨Bq, Set.forall_mem_range.2 fun k ↦ by simpa using hq k⟩
  have hp_le : (p : PowerSeries R).gaussNorm norm c ≤ Bp :=
    (PowerSeries.gaussNorm_eq norm c _).trans_le (ciSup_le fun k ↦ by simpa using hp k)
  have hq_le : (q : PowerSeries R).gaussNorm norm c ≤ Bq :=
    (PowerSeries.gaussNorm_eq norm c _).trans_le (ciSup_le fun k ↦ by simpa using hq k)
  rw [← coeff_coe, Polynomial.coe_mul]
  exact (PowerSeries.le_gaussNorm norm c _
    (TauCeti.PowerSeries.hasGaussNorm_mul hc hpf hqf) n).trans
    ((TauCeti.PowerSeries.gaussNorm_mul_le hc hpf hqf).trans
      (mul_le_mul hp_le hq_le (PowerSeries.gaussNorm_nonneg norm c _ norm_nonneg) hBp))

/-- Over an ultrametric seminormed ring with `‖1‖ = 1`, a bound `B` on the `c`-weighted
coefficients of `p` at `c ≥ 0` gives the bound `B ^ m` on those of `p ^ m`. -/
theorem norm_coeff_pow_mul_pow_le [NormOneClass R] {p : R[X]} {c B : ℝ} (hc : 0 ≤ c)
    (hp : ∀ n, ‖p.coeff n‖ * c ^ n ≤ B) (m n : ℕ) :
    ‖(p ^ m).coeff n‖ * c ^ n ≤ B ^ m := by
  induction m generalizing n with
  | zero => rcases n with _ | n <;> simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_mul_pow_le hc ih hp n

/-- The `c`-weighted coefficients of `(X - C a) ^ m` are bounded by `c ^ m` whenever `‖a‖ ≤ c`. -/
theorem norm_coeff_X_sub_C_pow_mul_pow_le [NormOneClass R] {a : R} {c : ℝ} (ha : ‖a‖ ≤ c)
    (m n : ℕ) : ‖((X - C a) ^ m).coeff n‖ * c ^ n ≤ c ^ m :=
  norm_coeff_pow_mul_pow_le ((norm_nonneg a).trans ha) (norm_coeff_X_sub_C_mul_pow_le ha) m n

/-- **Taylor invariance of ultrametric Gauss bounds.** Over an ultrametric seminormed ring,
shifting `p` to `taylor r p = p(X + r)` by a point `r` with `‖r‖ ≤ c` preserves any bound on its
`c`-weighted coefficients: natural-number multiples do not increase the norm in an ultrametric
seminormed ring. -/
theorem norm_coeff_taylor_mul_pow_le {p : R[X]} {r : R} {c B : ℝ} (hr : ‖r‖ ≤ c)
    (hp : ∀ n, ‖p.coeff n‖ * c ^ n ≤ B) (n : ℕ) :
    ‖(taylor r p).coeff n‖ * c ^ n ≤ B := by
  have hc : 0 ≤ c := (norm_nonneg r).trans hr
  have hB : 0 ≤ B := (mul_nonneg (norm_nonneg _) (by positivity)).trans (hp 0)
  rw [coeff_taylor_eq_sum (Nat.lt_succ_self p.natDegree)]
  refine IsUltrametricDist.norm_sum_mul_le_of_forall_le (pow_nonneg hc n) hB fun k _ ↦ ?_
  calc ‖(k + n).choose n • (p.coeff (k + n) * r ^ k)‖ * c ^ n
      ≤ ‖p.coeff (k + n) * r ^ k‖ * c ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_nsmul_le _ _) (pow_nonneg hc n)
    _ ≤ ‖p.coeff (k + n)‖ * c ^ k * c ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc n)
        exact (TauCeti.norm_mul_pow_le _ _ _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg r) hr k) (norm_nonneg _))
    _ = ‖p.coeff (k + n)‖ * c ^ (k + n) := by rw [mul_assoc, ← pow_add]
    _ ≤ B := hp (k + n)

end WeightedCoeff

/-- Over an ultrametric seminormed commutative ring with `‖1‖ = 1`, bounds `B i` on the
`c`-weighted coefficients of a finite family `f i` at `c ≥ 0` multiply to bound the `c`-weighted
coefficients of `∏ i ∈ s, f i`. -/
theorem norm_coeff_prod_mul_pow_le {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] (s : Finset ι) (f : ι → R[X]) {c : ℝ} {B : ι → ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, ∀ n, ‖(f i).coeff n‖ * c ^ n ≤ B i) (n : ℕ) :
    ‖(∏ i ∈ s, f i).coeff n‖ * c ^ n ≤ ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => rcases n with _ | n <;> simp [coeff_one]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact norm_coeff_mul_mul_pow_le hc (hf i (mem_insert_self i s))
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj)) n

end Polynomial

namespace TauCeti

/-- The coefficient bound `‖c‖ R ^ (n - 1) ≤ 1` is the weighted bound `‖c‖ Rⁿ ≤ R` when `c`
vanishes in degree `n = 0`. -/
theorem norm_mul_pow_le_of_norm_mul_pow_sub_one_le {E : Type*} [SeminormedAddGroup E] {c : E}
    {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (hc0 : n = 0 → c = 0) (hc : ‖c‖ * R ^ (n - 1) ≤ 1) :
    ‖c‖ * R ^ n ≤ R := by
  rcases n with _ | m
  · simp [hc0 rfl, hR]
  rw [Nat.add_sub_cancel] at hc
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_left hR hc

/-- **A weighted monomial bound.** If `‖c‖ Rᵏ ≤ R` with `R > 0` and `k ≠ 0`, then
`‖c • xᵏ‖ ≤ R (‖x‖ / R) ^ k` for every scalar `c` acting boundedly on a seminormed ring. -/
theorem norm_smul_pow_le_mul_div_pow {K A : Type*} [SeminormedAddGroup K] [SeminormedRing A]
    [SMulZeroClass K A] [IsBoundedSMul K A] {c : K} {k : ℕ} {R : ℝ} (hR : 0 < R) (hk : k ≠ 0)
    (hc : ‖c‖ * R ^ k ≤ R) (x : A) : ‖c • x ^ k‖ ≤ R * (‖x‖ / R) ^ k :=
  calc ‖c • x ^ k‖ ≤ ‖c‖ * ‖x‖ ^ k :=
        (norm_smul_le _ _).trans (by gcongr; exact norm_pow_le' x (Nat.pos_of_ne_zero hk))
    _ = ‖c‖ * R ^ k * (‖x‖ / R) ^ k := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hR k).ne']
    _ ≤ R * (‖x‖ / R) ^ k := by gcongr

/-- **Coefficients of a product of linear polynomials.** Over an ultrametric seminormed
commutative ring with `‖1‖ = 1`, let `p a` be polynomials of degree at most one with
`‖(p a).coeff 0‖ ≤ 1` and `‖(p a).coeff 1‖ ≤ r a`. If `c ≥ 0` bounds `∏ a ∈ t, r a` for every
`m`-element subset `t` of `s`, then `c` bounds the `m`-th coefficient of `∏ a ∈ s, p a`. -/
theorem norm_coeff_prod_le_of_natDegree_le_one {α R : Type*}
    [SeminormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
    {s : Finset α} {p : α → R[X]} {r : α → ℝ}
    (hdeg : ∀ a ∈ s, (p a).natDegree ≤ 1) (h₀ : ∀ a ∈ s, ‖(p a).coeff 0‖ ≤ 1)
    (h₁ : ∀ a ∈ s, ‖(p a).coeff 1‖ ≤ r a) {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ t ⊆ s, t.card = m → ∏ a ∈ t, r a ≤ c) :
    ‖(∏ a ∈ s, p a).coeff m‖ ≤ c := by
  classical
  induction s using Finset.induction_on generalizing m c with
  | empty =>
    rcases m with _ | m
    · simpa using hs ∅ (empty_subset _) rfl
    · simpa [Polynomial.coeff_one] using hc
  | insert a s ha ih =>
    have hdeg' := fun b hb ↦ hdeg b (mem_insert_of_mem hb)
    have h₀' := fun b hb ↦ h₀ b (mem_insert_of_mem hb)
    have h₁' := fun b hb ↦ h₁ b (mem_insert_of_mem hb)
    have hra : ‖(p a).coeff 1‖ ≤ r a := h₁ a (mem_insert_self a s)
    -- Multiplying by `p a = p₁ X + p₀` mixes the coefficients of `∏ b ∈ s, p b` in degrees
    -- `m` and `m - 1`; the second one is weighted by `‖p₁‖ ≤ r a`.
    have hlow : ‖(p a).coeff 0 * (∏ b ∈ s, p b).coeff m‖ ≤ c :=
      (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _)
        (h₀ a (mem_insert_self a s))).trans <|
          ih hdeg' h₀' h₁' hc fun t ht htm ↦ hs t (ht.trans (subset_insert a s)) htm
    rw [prod_insert ha, eq_X_add_C_of_natDegree_le_one (hdeg a (mem_insert_self a s)), add_mul,
      coeff_add, coeff_C_mul, mul_comm (C _), mul_assoc]
    rcases m with _ | k
    · simpa using hlow
    refine IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le ?_ hlow)
    rw [coeff_X_mul, coeff_C_mul]
    refine (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right hra (norm_nonneg _)).trans ?_
    rcases (norm_nonneg _).trans hra |>.eq_or_lt with hr | hr
    · simpa [← hr] using hc
    rw [← le_div_iff₀' hr]
    refine ih hdeg' h₀' h₁' (div_nonneg hc hr.le) fun t ht htk ↦ ?_
    have hat : a ∉ t := fun h ↦ ha (ht h)
    rw [le_div_iff₀' hr, ← prod_insert hat]
    exact hs _ (insert_subset_insert a ht) (by rw [card_insert_of_notMem hat, htk])

end TauCeti

namespace Polynomial

/-- **Evaluating a polynomial with small coefficients.** In an ultrametric seminormed algebra over
a seminormed commutative ring acting boundedly on it, a polynomial with vanishing constant
coefficient, vanishing coefficients below degree `m` and coefficients bounded by `‖cₖ‖ Rᵏ ≤ R`
takes at `x` with `‖x‖ ≤ R` a value of norm at most `R (‖x‖ / R) ^ m`. -/
theorem norm_aeval_le_mul_div_pow {K A : Type*} [SeminormedCommRing K] [SeminormedRing A]
    [Algebra K A] [IsBoundedSMul K A] [IsUltrametricDist A] {P : K[X]} {R : ℝ} (hR : 0 < R)
    (hP0 : P.coeff 0 = 0) {m : ℕ} (hPm : ∀ k < m, P.coeff k = 0)
    (hP : ∀ k, ‖P.coeff k‖ * R ^ k ≤ R) {x : A} (hx : ‖x‖ ≤ R) :
    ‖aeval x P‖ ≤ R * (‖x‖ / R) ^ m := by
  have hS0 : 0 ≤ ‖x‖ / R := by positivity
  have hS1 : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr hx
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
  rcases lt_or_ge k m with hk | hk
  · simpa [hPm k hk] using by positivity
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [hP0] using by positivity
  exact (TauCeti.norm_smul_pow_le_mul_div_pow hR hk0 (hP k) x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hS0 hS1 hk) hR.le)

end Polynomial

namespace Polynomial.Monic

variable {E : Type*} [SeminormedCommRing E] [IsDomain E] [NormOneClass E] [IsUltrametricDist E]

/-- **Hasse derivatives near the roots.** If a monic polynomial `P` over an ultrametric seminormed
integral domain with `‖1‖ = 1` splits, and all its roots lie within `r` of a point `α`, then the
`d`-th Hasse derivative of `P` at `α` has norm at most `r ^ (natDegree P - d)`. It is the
coefficient of `Y ^ d` in `P(α + Y) = ∏ (Y - (αᵢ - α))`. -/
theorem norm_eval_hasseDeriv_le {P : E[X]} (hP : P.Monic) (hsplit : P.Splits) {α : E} {r : ℝ}
    (hr : ∀ β ∈ P.roots, ‖β - α‖ ≤ r) (d : ℕ) :
    ‖(hasseDeriv d P).eval α‖ ≤ r ^ (P.natDegree - d) := by
  have hT : (Polynomial.taylor α P).Monic := hP.taylor α
  -- The roots of `P(α + Y)` are the differences `β - α` for the roots `β` of `P`. The function
  -- underlying `normRingSeminorm E` is the norm itself.
  have hroots : ∀ γ ∈ (Polynomial.taylor α P).roots, normRingSeminorm E γ ≤ r := by
    intro γ hγ
    have h0 : P.IsRoot (γ + α) := by
      rw [IsRoot, ← taylor_eval]
      exact (mem_roots hT.ne_zero).mp hγ
    have h := hr _ ((mem_roots hP.ne_zero).mpr h0)
    rwa [add_sub_cancel_right] at h
  have h := hT.apply_coeff_le_pow_of_card_roots (f := normRingSeminorm E) (norm_one (α := E)).le
    IsUltrametricDist.isNonarchimedean_norm
    (splits_iff_card_roots.mp (hsplit.taylor α)) hroots d
  rwa [taylor_coeff, natDegree_taylor] at h

variable [NormMulClass E]

/-- **A root of a Hasse derivative near a point.** Let `P` be a split monic polynomial over an
ultrametric seminormed integral domain with a multiplicative norm and `‖1‖ = 1`, all of whose
roots lie within `r` of a point `α`, and let `d < n = natDegree P`. If the `d`-th Hasse
derivative of `P` splits and its leading coefficient `n.choose d` is nonzero, then it has a root
`β` with `‖n.choose d‖ * ‖α - β‖ ^ (n - d) ≤ r ^ (n - d)`. -/
theorem exists_isRoot_hasseDeriv_norm_sub_le {P : E[X]} (hP : P.Monic) (hsplit : P.Splits)
    {α : E} {r : ℝ} (hr : ∀ β ∈ P.roots, ‖β - α‖ ≤ r) {d : ℕ} (hd : d < P.natDegree)
    (hdsplit : (hasseDeriv d P).Splits) (hchoose : (P.natDegree.choose d : E) ≠ 0) :
    ∃ β, (hasseDeriv d P).IsRoot β ∧
      ‖(P.natDegree.choose d : E)‖ * ‖α - β‖ ^ (P.natDegree - d) ≤ r ^ (P.natDegree - d) := by
  classical
  set Q := hasseDeriv d P
  set n := P.natDegree
  have hcoeff : Q.coeff (n - d) = (n.choose d : E) := by
    rw [hasseDeriv_coeff, Nat.sub_add_cancel hd.le, hP.coeff_natDegree, mul_one]
  have hdeg : Q.natDegree = n - d :=
    (natDegree_hasseDeriv_le P d).antisymm (le_natDegree_of_ne_zero (hcoeff ▸ hchoose))
  have hlead : Q.leadingCoeff = (n.choose d : E) := by rw [Polynomial.leadingCoeff, hdeg, hcoeff]
  have hne : Q.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact hdsplit.roots_ne_zero (by omega)
  obtain ⟨β, hβ, hmin⟩ := Q.roots.toFinset.exists_min_image (fun γ ↦ ‖α - γ‖) hne
  rw [Multiset.mem_toFinset] at hβ
  refine ⟨β, (mem_roots (ne_zero_of_natDegree_gt (n := 0) (by omega))).mp hβ, ?_⟩
  have hcard : Multiset.card Q.roots = n - d := by
    rw [← hdeg, ← splits_iff_card_roots.mp hdsplit]
  calc ‖(n.choose d : E)‖ * ‖α - β‖ ^ (n - d)
      = ‖(n.choose d : E)‖ * (Q.roots.map fun _ ↦ ‖α - β‖).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    _ ≤ ‖(n.choose d : E)‖ * (Q.roots.map fun γ ↦ ‖α - γ‖).prod := by
        gcongr
        exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
          fun γ hγ ↦ hmin γ (Multiset.mem_toFinset.mpr hγ)
    _ = ‖Q.eval α‖ := by
        rw [hdsplit.eval_eq_prod_roots, norm_mul, hlead, Multiset.norm_prod, Multiset.map_map,
          Function.comp_def]
    _ ≤ r ^ (n - d) := hP.norm_eval_hasseDeriv_le hsplit hr d

end Polynomial.Monic

namespace Polynomial

/-- Over an ultrametric seminormed integral domain, if `y : E` satisfies `1 ≤ ‖y ^ j - 1‖` for all
`1 ≤ j ≤ p.natDegree`, then there exists `i ≤ p.natDegree` such that `1 ≤ ‖1 - y ^ i * μ‖` for
every `μ ∈ p.roots`; when `p ≠ 0`, this covers every root of `p`. -/
theorem exists_le_natDegree_forall_mem_roots_one_le_norm_one_sub_pow_mul {E : Type*}
    [SeminormedCommRing E] [IsDomain E] [IsUltrametricDist E]
    (p : E[X]) {y : E} (hy : ∀ j, 1 ≤ j → j ≤ p.natDegree → 1 ≤ ‖y ^ j - 1‖) :
    ∃ i ≤ p.natDegree, ∀ μ ∈ p.roots, 1 ≤ ‖1 - y ^ i * μ‖ := by
  classical
  have hcard : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans p.card_roots'
  obtain ⟨i, hi, hμ⟩ := Finset.exists_le_card_forall_mem_one_le_norm_one_sub_pow_mul
    p.roots.toFinset fun j hj1 hjs ↦ hy j hj1 (hjs.trans hcard)
  exact ⟨i, hi.trans hcard, fun μ hroot ↦ hμ μ (Multiset.mem_toFinset.mpr hroot)⟩

section Taylor

variable {M : Type*}

/-- The Taylor bound for a product of linear factors `X - C c` with `r ≤ ‖t - c‖`. -/
private theorem norm_coeff_taylor_multiset_prod_mul_pow_le [SeminormedCommRing M]
    [NormMulClass M] [IsUltrametricDist M] {t : M} {r : ℝ} (hr : 0 ≤ r)
    (s : Multiset M) (hs : ∀ c ∈ s, r ≤ ‖t - c‖) (j : ℕ) :
    ‖(taylor t (s.map (X - C ·)).prod).coeff j‖ * r ^ j ≤ ‖(s.map (X - C ·)).prod.eval t‖ := by
  induction s using Multiset.induction_on generalizing j with
  | empty => cases j <;> simp [taylor_one, coeff_one]
  | cons c s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul, eval_mul, norm_mul]
    refine norm_coeff_mul_mul_pow_le hr (fun n ↦ ?_)
      (ih fun d hd ↦ hs d (Multiset.mem_cons_of_mem hd)) j
    have hc := hs c (Multiset.mem_cons_self c s)
    rcases n with _ | _ | n
    · simp
    · -- Multiplicativity gives `‖1‖ = ‖1‖ * ‖1‖`, so `‖1‖ ≤ 1` also for the zero seminorm.
      have h1 : ‖(1 : M)‖ ≤ 1 := by
        have h := norm_mul (1 : M) 1
        rw [mul_one] at h
        nlinarith [norm_nonneg (1 : M)]
      simpa [coeff_X, coeff_C, coeff_one] using (mul_le_of_le_one_left hr h1).trans hc
    · simp [coeff_X]

/-- If a polynomial `q` over an ultrametric seminormed integral domain with multiplicative norm
splits, `0 ≤ r`, and every root `c` satisfies `r ≤ ‖t - c‖`, then the Taylor coefficients
`q_j` of `q` at `t` satisfy `‖q_j‖ * r ^ j ≤ ‖q(t)‖`. -/
theorem Splits.norm_coeff_taylor_mul_pow_le_norm_eval [SeminormedCommRing M] [IsDomain M]
    [NormMulClass M] [IsUltrametricDist M] {q : M[X]} (hs : q.Splits) {t : M}
    {r : ℝ}
    (hr : 0 ≤ r) (hq : ∀ c ∈ q.roots, r ≤ ‖t - c‖) (j : ℕ) :
    ‖(Polynomial.taylor t q).coeff j‖ * r ^ j ≤ ‖q.eval t‖ := by
  have hsplit := hs.eq_prod_roots
  have hcoeff : (Polynomial.taylor t q).coeff j =
      q.leadingCoeff * (Polynomial.taylor t (q.roots.map (X - C ·)).prod).coeff j := by
    conv_lhs => rw [hsplit, taylor_mul, taylor_C, coeff_C_mul]
  have heval : q.eval t = q.leadingCoeff * (q.roots.map (X - C ·)).prod.eval t := by
    conv_lhs => rw [hsplit, eval_mul, eval_C]
  rw [hcoeff, heval, norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_coeff_taylor_multiset_prod_mul_pow_le hr q.roots hq j) (norm_nonneg _)

/-- If the Taylor coefficients of a nonzero polynomial `q` at `t` satisfy
`‖q_j‖ * r ^ j ≤ ‖q(t)‖`, then every root of `q` has distance at least `r` from `t`. -/
theorem le_norm_sub_of_norm_coeff_taylor_mul_pow_le [NormedCommRing M]
    [IsUltrametricDist M] {q : M[X]} (hq0 : q ≠ 0) {t c : M} {r : ℝ}
    (hq : ∀ j, ‖(taylor t q).coeff j‖ * r ^ j ≤ ‖q.eval t‖) (hc : q.eval c = 0) :
    r ≤ ‖t - c‖ := by
  by_contra! hlt
  rw [norm_sub_rev] at hlt
  have hr : 0 < r := (norm_nonneg _).trans_lt hlt
  rw [← taylor_coeff_zero] at hq
  set Q := taylor t q
  have h0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hq0 <| taylor_injective t <| by
    rw [map_zero]
    ext j
    have := hq j
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left this (pow_pos hr j))
  have hQ : Q.eval (c - t) = 0 := by rw [taylor_eval, sub_add_cancel, hc]
  have key : ‖Q.eval (c - t)‖ = ‖Q.coeff 0 * (c - t) ^ 0‖ := by
    refine (IsUltrametricDist.isNonarchimedean_norm (R := M)).apply_eval_eq_coeff_mul_pow
      norm_neg fun i _ hi ↦ ?_
    rw [pow_zero, mul_one]
    rcases eq_or_ne (Q.coeff i) 0 with hi0 | hi0
    · simpa [hi0] using h0
    · refine (TauCeti.norm_mul_pow_le _ _ _).trans_lt ?_
      exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg _) hi)
        (norm_pos_iff.mpr hi0)).trans_le (hq i)
  rw [hQ, norm_zero, pow_zero, mul_one] at key
  exact h0 (norm_eq_zero.mp key.symm)

end Taylor

end Polynomial
