/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPowerSeries.Derivative
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import TauCeti.Data.Finsupp.DivMod
import TauCeti.Data.Finsupp.Pointwise
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Partial derivatives of multivariate polynomials: chain rule, degree and coefficients

Substituting polynomials `fᵢ ∈ R[Y_τ]` for the variables `Xᵢ` of `p ∈ R[X_σ]` and differentiating
with respect to `Y_j` obeys the chain rule

`∂/∂Y_j (p(f)) = ∑ᵢ (∂p/∂Xᵢ)(f) · ∂fᵢ/∂Y_j`,

where the sum runs over any finite set of indices containing the variables of `p`. The same rule
holds for a substitution of univariate polynomials, with the derivative `d/dY` in place of
`∂/∂Y_j`. Likewise a derivation `D` dual to a family `x` along the index `i`, that is, with
`D xⱼ = 1` for `j = i` and `D xⱼ = 0` otherwise, acts on `p(x)` as the partial derivative `∂/∂Xᵢ`.

Partial differentiation lowers the total degree, and the degree in the differentiated variable,
by at least one, so the `k`-th iterated partial derivative along `Xᵢ` of a polynomial of degree
less than `k` in `Xᵢ` vanishes; it also keeps the coefficients in any additive submonoid of the
coefficient ring, such as a subring. These are the facts needed to clear the denominators of
derivatives of polynomials evaluated at algebraic points.

Over a `ℚ≥0`-algebra every partial derivative is surjective (`MvPolynomial.pderiv_surjective`):
every polynomial has an antiderivative in each variable, as in the univariate case
`Polynomial.derivative_surjective`.

Over a commutative ring the gradient at a point `t` linearises a polynomial up to a divisibility
or ideal-product error: if `xᵢ - tᵢ ∈ I`, `x'ᵢ - tᵢ ∈ I` and `x'ᵢ - xᵢ ∈ J`, then
`p(x') - p(x) - ∑ⱼ ∂ⱼp(t) (x'ⱼ - xⱼ)` lies in `I * J` (and is divisible by `d * e` when `I = (d)`,
`J = (e)` with `d ∣ e`). Specialising `x = t` and `I = J` linearises `p(x') - p(t)` modulo `I ^ 2`
over any finite set `s` containing the variables of `p` at which `x'` and `t` differ. This is the
several-variable form of `Polynomial.mul_dvd_eval_sub_eval_sub_mul` and the estimate behind
Newton's method with an approximately invertible Jacobian. The divisibility estimate holds as well
at points of an algebra over the coefficient ring, such as the residues of an integer polynomial;
along a direction `d` with `d ^ 2 = 0` it becomes the exact expansion
`p(a + d b) = p(a) + d ∑ⱼ ∂ⱼp(a) bⱼ`.

Over a commutative ring with `HasUniqueDiv`, a polynomial is uniquely determined by its formal
partial derivatives and its constant coefficient (`MvPolynomial.pderiv.ext`, inherited from
`MvPowerSeries.pderiv.ext`); in particular, all partial derivatives vanish if and only if the
polynomial is constant, and two polynomials with equal partial derivatives differ by the constant
difference of their constant coefficients.

Over an infinite domain, a polynomial vanishing on the line through `a` in the direction of a
coordinate axis has vanishing partial derivative along that axis at `a`: its restriction to the
line is the zero polynomial, and the chain rule identifies the derivative of the restriction.
Hence a polynomial vanishing on a submodule containing the `i`-th standard basis vector has all
its iterated partial derivatives in `Xᵢ` vanishing there too.

## Main results

* `MvPolynomial.pderiv_X_mul_of_ne`: multiplication by `Xᵢ` commutes with `∂/∂Xⱼ` for `j ≠ i`.
* `MvPolynomial.pderiv_pderiv_pderiv_eq_zero`: a vanishing second derivative still vanishes after
  any further partial derivative.
* `MvPolynomial.pderiv_aeval`: the chain rule, summed over all variables of a finite type.
* `MvPolynomial.derivative_aeval`: the chain rule for a substitution of univariate polynomials.
* `MvPolynomial.pderiv_aeval_of_vars_subset`: the chain rule, summed over a finite set containing
  the variables of `p`.
* `Derivation.map_aeval_eq_aeval_pderiv`: a derivation dual to `x` along the index `i` acts on
  `p(x)` as the partial derivative `∂/∂Xᵢ`.
* `MvPolynomial.pderiv_rename_of_fiber`: renaming commutes with differentiation when the
  differentiated variable has a singleton fiber.
* `Derivation.map_aeval_eq_sum`: the chain rule `D (q(x)) = ∑ᵢ (∂q/∂Xᵢ)(x) • D xᵢ` for an
  arbitrary derivation `D`.
* `MvPolynomial.vars_pderiv_subset`: partial differentiation introduces no new variables.
* `MvPolynomial.hasFiniteSupport_pderiv`: only finitely many partial derivatives of a polynomial
  are nonzero.
* `MvPolynomial.exists_forall_pderiv_eq_zero`: partial derivatives vanish above a sufficiently
  large natural-valued level of the variables.
* `MvPolynomial.derivation_apply_eq_sum_vars`: every derivation `D` on `MvPolynomial σ R` satisfies
  `D p = ∑ i ∈ p.vars, pderiv i p • D (X i)`.
* `MvPolynomial.aeval_inl_add_inr_eq_sum_vars` and `MvPolynomial.aeval_inl_add_inr`:
  evaluation at a point of `TrivSqZeroExt A M` gives the value in `A` and the first-order
  expansion in `M`, summed over the variables of the polynomial or over a finite index type.
* `MvPolynomial.aeval_inr_eq_sum_vars` and `MvPolynomial.aeval_single_inr`: at the infinitesimal
  point `w : σ → M` over the origin, the value of `p` has constant component `p(0)` and
  square-zero component `∑ j ∈ p.vars, (coefficient of Xⱼ in p) • w j`. For `w = m eᵢ`, this
  sum reduces to `(coefficient of Xᵢ in p) • m`.
* `MvPolynomial.X_mul_pderiv_prod_X_pow`: the Euler operator `Xⱼ ∂/∂Xⱼ` multiplies the monomial
  `∏ₖ Xₖ ^ βₖ` by `βⱼ`.
* `MvPolynomial.mul_eval_pderiv_eq_sum`: expansion of `x j * (∂P/∂Xⱼ)(x)` over the monomials of
  `P`.
* `MvPolynomial.coeff_pderiv_nonneg`, `MvPolynomial.eval_pderiv_nonneg_of_coeff_nonneg`,
  `MvPolynomial.mul_eval_pderiv_nonneg`, `MvPolynomial.mul_eval_pderiv_pos_of_pos`,
  `MvPolynomial.coord_pos_of_coeff_mul_prod_pow_pos`: partial derivatives of a polynomial with
  nonnegative coefficients have nonnegative coefficients and values at nonnegative points, and
  positivity of a monomial term implies positivity of its variables and weighted partial
  derivatives.
* `MvPolynomial.totalDegree_iterate_pderiv_le`: the `k`-th iterated partial derivative has total
  degree at most `totalDegree p - k`.
* `MvPolynomial.degreeOf_pderiv_le'`, `MvPolynomial.degreeOf_add_sum_C_mul_pderiv_le`: partial
  differentiation and linear combinations of partial derivatives do not increase `degreeOf i`.
* `MvPolynomial.aeval_update_of_degreeOf_le_one`,
  `MvPolynomial.aeval_add_pderiv_of_degreeOf_le_one`: polynomials of degree at most `1` in
  distinguished variables satisfy exact affine evaluation formulas via `pderiv`.
* `MvPolynomial.degreeOf_iterate_pderiv_le`: the `k`-th iterated partial derivative along `Xᵢ` has
  degree at most `degreeOf i p - k` in `Xᵢ`.
* `MvPolynomial.iterate_pderiv_eq_zero_of_degreeOf_lt`: the `k`-th iterated partial derivative
  along `Xᵢ` vanishes when `degreeOf i p < k`.
* `MvPolynomial.coeff_iterate_pderiv_mem`: iterated partial derivatives keep the coefficients in
  an additive submonoid.
* `MvPolynomial.iterate_pderiv_map`: iterated partial derivatives commute with coefficient maps.
* `MvPolynomial.iterate_pderiv_monomial`: the `k`-th iterated partial derivative along `Xᵢ` of the
  monomial `a X^m` is `a mᵢ (mᵢ - 1) ⋯ (mᵢ - k + 1) X^(m - k eᵢ)`.
* `MvPolynomial.eval_iterate_pderiv_X_pow_mul`: where `Xᵢ` vanishes, `∂ⁿ/∂Xᵢⁿ (Xᵢⁿ q)` takes the
  value `n! q`.
* `MvPolynomial.iterate_pderiv_prod_aeval_X`: on a separated product `∏ⱼ Qⱼ(Xⱼ)` of one-variable
  polynomials, the `k`-th iterated partial derivative along `Xᵢ` is `Qᵢ⁽ᵏ⁾(Xᵢ) ∏_{j ≠ i} Qⱼ(Xⱼ)`.
* `MvPolynomial.pderiv_surjective`: over a `ℚ≥0`-algebra every polynomial has an antiderivative
  in each variable.
* `MvPolynomial.eval_sub_eval_sub_sum_pderiv_mem_mul`,
  `MvPolynomial.eval_sub_eval_sub_sum_pderiv_mem_sq`: Taylor's ideal-product estimate
  `p(x') - p(x) - ∑ⱼ ∂ⱼp(t) (x'ⱼ - xⱼ) ∈ I * J`, and its first-order specialisation modulo `I ^ 2`
  over an arbitrary variable type.
* `MvPolynomial.sq_dvd_eval_add_smul_sub_sum_pderiv`: the first-order Taylor estimate
  `d ^ 2 ∣ p(a + d b) - p(a) - d ∑ⱼ ∂ⱼp(a) bⱼ`.
* `MvPolynomial.mul_dvd_eval_sub_eval_sub_sum_pderiv`: Taylor's divisibility estimate
  `d * e ∣ p(x') - p(x) - ∑ⱼ ∂ⱼp(t) (x'ⱼ - xⱼ)`.
* `MvPolynomial.mul_dvd_aeval_sub_aeval_sub_sum_pderiv`: the same estimate at points of an algebra
  over the coefficient ring.
* `MvPolynomial.sq_dvd_aeval_add_smul_sub_sum_pderiv`: the first-order estimate modulo `d ^ 2`
  along the translates `a + d • b` at points of an algebra over the coefficient ring.
* `MvPolynomial.aeval_add_smul_of_sq_eq_zero`: the exact first-order expansion
  `p(a + d b) = p(a) + d ∑ⱼ ∂ⱼp(a) bⱼ` when `d ^ 2 = 0`.
* `MvPolynomial.mem_range_expand_of_forall_pderiv_eq_zero`: over a commutative semiring of
  characteristic `p` without zero divisors, a polynomial with zero partial derivatives is a
  polynomial in the `X i ^ p`.
* `MvPolynomial.pderiv.ext`: over a commutative ring with `HasUniqueDiv`, a polynomial is
  determined by its formal partial derivatives and its constant coefficient.
* `MvPolynomial.eq_C_constantCoeff_of_forall_pderiv_eq_zero`,
  `MvPolynomial.forall_pderiv_eq_zero_iff`: a polynomial has vanishing formal gradient if and only
  if it is constant.
* `MvPolynomial.sub_eq_C_of_forall_pderiv_eq`: two polynomials with equal formal partial
  derivatives differ by the difference of their constant coefficients.
* `MvPolynomial.eval_pderiv_eq_zero_of_forall_eval_add_smul_single`: over an infinite domain, a
  polynomial vanishing on the line through `a` along `Xᵢ` has `∂p/∂Xᵢ` vanishing at `a`.
* `MvPolynomial.eval_iterate_pderiv_eq_zero_of_forall_mem`: a polynomial vanishing on a submodule
  containing the `i`-th standard basis vector has its iterated partial derivatives along `Xᵢ`
  vanishing there.
-/

public section

namespace MvPolynomial

section CommSemiring

variable {R σ τ : Type*} [CommSemiring R]

/-- Multiplication by a variable `Xᵢ` commutes with the partial derivative along another
variable `Xⱼ`. -/
theorem pderiv_X_mul_of_ne {i j : σ} (hij : i ≠ j) (p : MvPolynomial σ R) :
    pderiv j (X i * p) = X i * pderiv j p := by
  rw [Derivation.leibniz, pderiv_X_of_ne hij, smul_zero, add_zero, smul_eq_mul]

/-- If `∂_i ∂_j P = 0`, then also `∂_i ∂_j (∂_k P) = 0`: partial derivatives commute. -/
theorem pderiv_pderiv_pderiv_eq_zero {P : MvPolynomial σ R} {i j : σ}
    (h : pderiv i (pderiv j P) = 0) (k : σ) : pderiv i (pderiv j (pderiv k P)) = 0 := by
  rw [pderiv_comm j k, pderiv_comm i k, h, map_zero]

/-- **The chain rule**: `∂/∂Y_j (p(f)) = ∑ᵢ (∂p/∂Xᵢ)(f) · ∂fᵢ/∂Y_j` for a substitution
`Xᵢ ↦ fᵢ` of polynomials in the variables `Y`. -/
theorem pderiv_aeval [Fintype σ] (f : σ → MvPolynomial τ R) (j : τ) (p : MvPolynomial σ R) :
    pderiv j (aeval f p) = ∑ i, aeval f (pderiv i p) * pderiv j (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply,
      apply_ite, mul_assoc]

/-- **The chain rule** for a substitution `Xᵢ ↦ fᵢ` of univariate polynomials:
`(p(f))' = ∑ᵢ (∂p/∂Xᵢ)(f) · fᵢ'`. -/
theorem derivative_aeval [Fintype σ] (f : σ → Polynomial R) (p : MvPolynomial σ R) :
    Polynomial.derivative (aeval f p) =
      ∑ i, aeval f (pderiv i p) * Polynomial.derivative (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz, pderiv_X,
      smul_eq_mul, map_add, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp [mul_comm, mul_left_comm, add_comm]

/-- **The chain rule** over an arbitrary type of variables:
`∂/∂Y_j (p(f)) = ∑ᵢ (∂p/∂Xᵢ)(f) · ∂fᵢ/∂Y_j`, the sum running over any finite set `s` containing the
variables of `p`. -/
theorem pderiv_aeval_of_vars_subset (f : σ → MvPolynomial τ R) (j : τ) {p : MvPolynomial σ R}
    {s : Finset σ} (hs : p.vars ⊆ s) :
    pderiv j (aeval f p) = ∑ i ∈ s, aeval f (pderiv i p) * pderiv j (f i) := by
  -- Write `p` as a polynomial in the variables indexed by `s` and apply the finite chain rule.
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p ((↑) : s → σ) Subtype.val_injective
    (by simpa using hs)
  rw [aeval_rename, pderiv_aeval, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_rename Subtype.val_injective, aeval_rename, Function.comp_apply]

/-- Partial differentiation introduces no new variables. -/
theorem vars_pderiv_subset (i : σ) (p : MvPolynomial σ R) : (pderiv i p).vars ⊆ p.vars := by
  classical
  intro j hj
  obtain ⟨m, hm, hjm⟩ := (mem_vars_iff_mem_support j).1 hj
  rw [mem_support_iff, coeff_pderiv] at hm
  refine (mem_vars_iff_mem_support j).2
    ⟨m + Finsupp.single i 1, mem_support_iff.2 (left_ne_zero_of_mul hm), ?_⟩
  simp only [Finsupp.mem_support_iff, add_apply] at hjm ⊢
  omega

/-- Partial derivatives vanish outside the finitely many variables of a polynomial, so any family
built from the partial derivatives along an injective family of variables by zero-preserving maps
has finite support. -/
theorem hasFiniteSupport_pderiv {κ M : Type*} [Zero M] {e : κ → σ} (he : Function.Injective e)
    (p : MvPolynomial σ R) (φ : κ → MvPolynomial σ R → M) (hφ : ∀ k, φ k 0 = 0) :
    Function.HasFiniteSupport fun k ↦ φ k (pderiv (e k) p) := by
  refine (p.vars.finite_toSet.preimage he.injOn).subset fun k hk ↦ ?_
  by_contra h
  exact hk (by simp only [pderiv_eq_zero_of_notMem_vars h, hφ])

/-- Given any natural-valued level on the variables, all partial derivatives above some
level vanish on each polynomial. -/
theorem exists_forall_pderiv_eq_zero (p : MvPolynomial σ R) (level : σ → ℕ) :
    ∃ N : ℕ, ∀ i : σ, N ≤ level i → pderiv i p = 0 := by
  classical
  have hf := hasFiniteSupport_pderiv (e := fun i : σ ↦ i)
    Function.injective_id p (fun _ q ↦ q) (fun _ ↦ rfl)
  refine ⟨hf.toFinset.sup level + 1, fun i hi ↦ ?_⟩
  by_contra hp
  have hmem : i ∈ hf.toFinset := (Set.Finite.mem_toFinset hf).2 hp
  have h := Finset.le_sup (f := level) hmem
  omega

/-- Every `R`-linear derivation `D` on `MvPolynomial σ R` (with `σ` possibly infinite) expands in
the variables of `p`: `D p = ∑ i ∈ p.vars, pderiv i p • D (X i)`. -/
theorem derivation_apply_eq_sum_vars {M : Type*} [AddCommMonoid M] [Module R M]
    [Module (MvPolynomial σ R) M] [IsScalarTower R (MvPolynomial σ R) M]
    (D : Derivation R (MvPolynomial σ R) M) (p : MvPolynomial σ R) :
    D p = ∑ i ∈ p.vars, pderiv i p • D (X i) := by
  classical
  -- `q ↦ ∑ i ∈ p.vars, pderiv i q • D (X i)` is a derivation agreeing with `D` on `p.vars`
  let D' : Derivation R (MvPolynomial σ R) M :=
    ∑ i ∈ p.vars, (LinearMap.toSpanSingleton _ _ (D (X i))).compDer (pderiv i)
  have hD' : ∀ q, D' q = ∑ i ∈ p.vars, pderiv i q • D (X i) := fun q ↦ by simp [D']
  rw [← hD']
  exact derivation_eq_of_forall_mem_vars fun j hj ↦ by simp [hD', pderiv_X, Pi.single_apply, hj]

/-- For finitely many variables, every `R`-linear derivation `D` on `MvPolynomial σ R` expands
over all variables: `D p = ∑ i, pderiv i p • D (X i)`. -/
theorem derivation_apply_eq_sum [Fintype σ] {M : Type*} [AddCommMonoid M] [Module R M]
    [Module (MvPolynomial σ R) M] [IsScalarTower R (MvPolynomial σ R) M]
    (D : Derivation R (MvPolynomial σ R) M) (p : MvPolynomial σ R) :
    D p = ∑ i, pderiv i p • D (X i) := by
  rw [derivation_apply_eq_sum_vars]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [pderiv_eq_zero_of_notMem_vars hi, zero_smul]

/-- The Euler operator `Xⱼ ∂/∂Xⱼ` multiplies the monomial `∏ₖ Xₖ ^ βₖ` by its degree `βⱼ` in
`Xⱼ`. -/
theorem X_mul_pderiv_prod_X_pow [Fintype σ] (β : σ → ℕ) (j : σ) :
    X j * pderiv j (∏ k, X k ^ β k : MvPolynomial σ R) =
      (β j : MvPolynomial σ R) * ∏ k, X k ^ β k := by
  have hm : (∏ k, X k ^ β k : MvPolynomial σ R) =
      monomial (Finsupp.equivFunOnFinite.symm β) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    simp
  rw [hm, X_mul_pderiv_monomial, nsmul_eq_mul]
  simp

/-- Expansion of `x j * (∂P/∂Xⱼ)(x)` over the monomials of `P`. -/
theorem mul_eval_pderiv_eq_sum (P : MvPolynomial σ R) (x : σ → R) (j : σ) :
    x j * eval x (pderiv j P) =
      ∑ m ∈ P.support, P.coeff m * (m j : R) * ∏ k ∈ m.support, x k ^ m k := by
  have h : X j * pderiv j P = ∑ m ∈ P.support, m j • monomial m (P.coeff m) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ X_mul_pderiv_monomial
  have hev := congrArg (eval x) h
  simp only [map_mul, eval_X, map_sum, nsmul_eq_mul, map_natCast, eval_monomial,
    Finsupp.prod] at hev
  rw [hev]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_left_comm, mul_assoc]

/-- Partial differentiation lowers the total degree by at least one. -/
theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have h := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at h
  omega

/-- The `k`-th iterated partial derivative lowers the total degree by at least `k`. -/
theorem totalDegree_iterate_pderiv_le (i : σ) (k : ℕ) (p : MvPolynomial σ R) :
    ((pderiv i)^[k] p).totalDegree ≤ p.totalDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := totalDegree_pderiv_le i ((pderiv i)^[k] p)
    omega

/-- Partial differentiation along `Xᵢ` lowers the degree in `Xᵢ` by at least one. -/
theorem degreeOf_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).degreeOf i ≤ p.degreeOf i - 1 := by
  classical
  refine degreeOf_le_iff.2 fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have h := monomial_le_degreeOf i (mem_support_iff.2 (left_ne_zero_of_mul hm))
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  omega

/-- Partial differentiation along `Xⱼ` does not increase the degree in `Xᵢ`. -/
theorem degreeOf_pderiv_le' (i j : σ) (p : MvPolynomial σ R) :
    (pderiv j p).degreeOf i ≤ p.degreeOf i := by
  classical
  have h := factorial_smul_hasseDeriv_single j 1 p
  simp only [Nat.factorial_one, one_smul, Function.iterate_one] at h
  rw [← h]
  exact (degreeOf_hasseDeriv_le (Finsupp.single j 1) p i).trans (Nat.sub_le _ _)

/-- Adding a linear combination of partial derivatives does not increase `degreeOf i`. -/
theorem degreeOf_add_sum_C_mul_pderiv_le {ι : Type*} (i : σ) (s : Finset ι) (c : ι → R)
    (j : ι → σ) (p : MvPolynomial σ R) :
    (p + ∑ t ∈ s, C (c t) * pderiv (j t) p).degreeOf i ≤ p.degreeOf i :=
  (degreeOf_add_le i _ _).trans <| max_le le_rfl <| (degreeOf_sum_le i s _).trans <|
    Finset.sup_le fun t _ ↦
      (degreeOf_C_mul_le (pderiv (j t) p) i (c t)).trans (degreeOf_pderiv_le' i (j t) p)

private theorem monomial_aeval_update_of_le_one {S : Type*} [CommSemiring S] [Algebra R S]
    [DecidableEq σ] (m : σ →₀ ℕ) (r : R) {w : σ} (hmw : m w ≤ 1)
    {z : σ → S} (hzw : z w = 0) (c : S) :
    aeval (Function.update z w c) (monomial m r) =
      aeval z (monomial m r) + c * aeval z (pderiv w (monomial m r)) := by
  simp only [pderiv_monomial, aeval_monomial]
  rcases (by omega : m w = 0 ∨ m w = 1) with h0 | h1
  · have hprod : (m.prod fun s k ↦ (Function.update z w c s) ^ k) = m.prod fun s k ↦ z s ^ k :=
      Finset.prod_congr rfl fun s hs ↦ by
        have hsw : s ≠ w := fun h ↦ (Finsupp.mem_support_iff.1 hs) (h ▸ h0)
        simp [hsw]
    simp [h0, hprod]
  · have hw_mem : w ∈ m.support := by simp [Finsupp.mem_support_iff, h1]
    have hzero : (m.prod fun s k ↦ z s ^ k) = 0 :=
      Finset.prod_eq_zero (i := w) hw_mem (by simp [h1, hzw])
    have hsub :
        c * ((m - Finsupp.single w (1 : ℕ)).prod fun s k ↦ z s ^ k) =
          m.prod fun s k ↦ (Function.update z w c s) ^ k := by
      rw [Finsupp.prod_of_support_subset (m - Finsupp.single w (1 : ℕ)) Finsupp.support_tsub
        (fun s k ↦ z s ^ k) (fun _ _ ↦ pow_zero _), Finsupp.prod,
        ← Finset.mul_prod_erase m.support (fun s ↦ (Function.update z w c s) ^ m s) hw_mem,
        ← Finset.mul_prod_erase m.support (fun s ↦ z s ^ (m - Finsupp.single w (1 : ℕ)) s) hw_mem]
      simp only [Function.update_self, h1, pow_one, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hsw : s ≠ w := (Finset.mem_erase.1 hs).1
      simp [hsw]
    rw [hzero, mul_zero, zero_add, h1, Nat.cast_one, mul_one, ← mul_left_comm, hsub]

/-- A polynomial of degree at most `1` in `X_w` is affine in that coordinate: changing a zero
coordinate `z w = 0` to `c` adds `c * (∂f/∂X_w)(z)`. -/
theorem aeval_update_of_degreeOf_le_one {S : Type*} [CommSemiring S] [Algebra R S]
    [DecidableEq σ] {f : MvPolynomial σ R} {w : σ} (hw : f.degreeOf w ≤ 1)
    {z : σ → S} (hzw : z w = 0) (c : S) :
    aeval (Function.update z w c) f = aeval z f + c * aeval z (pderiv w f) := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm ↦
    monomial_aeval_update_of_le_one m (f.coeff m) (degreeOf_le_iff.1 hw m hm) hzw c

/-- Evaluating `f + C α * ∂f/∂X_u + C β * ∂f/∂X_v` (with `α + β = 1`) at a point `z` with
`z u = z v = 0`, for `f` of degree at most `1` in `X_u` and `X_v`, yields the affine combination
of evaluating `f` with `u` or `v` updated to `1`. -/
theorem aeval_add_pderiv_of_degreeOf_le_one {S : Type*} [CommSemiring S] [Algebra R S]
    [DecidableEq σ] {f : MvPolynomial σ R} {u v : σ}
    (hu : f.degreeOf u ≤ 1) (hv : f.degreeOf v ≤ 1) {α β : R} (hαβ : α + β = 1)
    {z : σ → S} (hzu : z u = 0) (hzv : z v = 0) :
    aeval z (f + C α * pderiv u f + C β * pderiv v f) =
      algebraMap R S α * aeval (Function.update z u 1) f +
        algebraMap R S β * aeval (Function.update z v 1) f := by
  rw [aeval_update_of_degreeOf_le_one hu hzu 1, aeval_update_of_degreeOf_le_one hv hzv 1]
  have h1 : algebraMap R S α + algebraMap R S β = 1 := by rw [← map_add, hαβ, map_one]
  simp only [map_add, map_mul, aeval_C, one_mul, mul_add]
  calc aeval z f + algebraMap R S α * aeval z (pderiv u f) +
        algebraMap R S β * aeval z (pderiv v f)
      = (algebraMap R S α + algebraMap R S β) * aeval z f +
        algebraMap R S α * aeval z (pderiv u f) +
        algebraMap R S β * aeval z (pderiv v f) := by rw [h1, one_mul]
    _ = _ := by ring

/-- The `k`-th iterated partial derivative along `Xᵢ` lowers the degree in `Xᵢ` by at least
`k`. -/
theorem degreeOf_iterate_pderiv_le (i : σ) (k : ℕ) (p : MvPolynomial σ R) :
    ((pderiv i)^[k] p).degreeOf i ≤ p.degreeOf i - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := degreeOf_pderiv_le i ((pderiv i)^[k] p)
    omega

/-- The `k`-th iterated partial derivative along `Xᵢ` of a polynomial of degree less than `k` in
`Xᵢ` vanishes. -/
theorem iterate_pderiv_eq_zero_of_degreeOf_lt {i : σ} {k : ℕ} {p : MvPolynomial σ R}
    (h : p.degreeOf i < k) : (pderiv i)^[k] p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Function.iterate_succ_apply']
  refine pderiv_eq_zero_of_notMem_vars fun hi ↦ mem_vars_iff_degreeOf_ne_zero.1 hi ?_
  have := degreeOf_iterate_pderiv_le i (p.degreeOf i + k) p
  omega

/-- Partial differentiation keeps the coefficients in an additive submonoid of the coefficient
ring, such as a subring. -/
theorem coeff_pderiv_mem {S : Type*} [SetLike S R] [AddSubmonoidClass S R] {s : S}
    {p : MvPolynomial σ R} (hp : ∀ m, p.coeff m ∈ s) (i : σ) (m : σ →₀ ℕ) :
    (pderiv i p).coeff m ∈ s := by
  rw [coeff_pderiv, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]
  exact nsmul_mem (hp _) _

/-- Iterated partial differentiation keeps the coefficients in an additive submonoid of the
coefficient ring, such as a subring. -/
theorem coeff_iterate_pderiv_mem {S : Type*} [SetLike S R] [AddSubmonoidClass S R] {s : S}
    {p : MvPolynomial σ R} (hp : ∀ m, p.coeff m ∈ s) (i : σ) (k : ℕ) (m : σ →₀ ℕ) :
    ((pderiv i)^[k] p).coeff m ∈ s := by
  induction k generalizing m with
  | zero => exact hp m
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact coeff_pderiv_mem ih i m

/-- Iterated partial differentiation commutes with mapping the coefficients along a ring
homomorphism. -/
@[simp]
theorem iterate_pderiv_map {S : Type*} [CommSemiring S] (φ : R →+* S) (i : σ) (k : ℕ)
    (p : MvPolynomial σ R) : (pderiv i)^[k] (p.map φ) = ((pderiv i)^[k] p).map φ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pderiv_map, Function.iterate_succ_apply']

/-- The `k`-th iterated partial derivative along `Xᵢ` of a monomial is
`∂ᵏ/∂Xᵢᵏ (a X^m) = a mᵢ (mᵢ - 1) ⋯ (mᵢ - k + 1) X^(m - k eᵢ)`; it vanishes for `k > mᵢ`. -/
@[simp]
theorem iterate_pderiv_monomial (i : σ) (k : ℕ) (m : σ →₀ ℕ) (a : R) :
    (pderiv i)^[k] (monomial m a) =
      monomial (m - Finsupp.single i k) (a * (m i).descFactorial k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : m - Finsupp.single i k - Finsupp.single i 1 = m - Finsupp.single i (k + 1) := by
      rw [tsub_tsub, ← Finsupp.single_add]
    rw [Function.iterate_succ_apply', ih, pderiv_monomial, hm]
    congr 1
    simp [Nat.descFactorial_succ]
    ring

/-- At a point where `Xᵢ` vanishes, `∂ⁿ/∂Xᵢⁿ (Xᵢⁿ q)` takes the value `n! q`. -/
theorem eval_iterate_pderiv_X_pow_mul {i : σ} {a : σ → R} (ha : a i = 0) (n : ℕ)
    (q : MvPolynomial σ R) :
    eval a ((pderiv i)^[n] (X i ^ n * q)) = n.factorial • eval a q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, iterate_pderiv_monomial,
      add_tsub_cancel_left, eval_monomial, add_apply, Finsupp.single_eq_same]
    obtain hm | hm := eq_or_ne (m i) 0
    · simp only [hm, add_zero, Nat.descFactorial_self, nsmul_eq_mul]
      ring
    -- The monomial `X ^ m` contains `Xᵢ`, so it vanishes at `a`.
    have h0 : m.prod (fun j e => a j ^ e) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [ha, hm])
    simp [h0]
  | add p q hp hq => rw [mul_add, iterate_map_add, map_add, hp, hq, map_add, smul_add]

/-- Iterated partial differentiation along `Xᵢ` of a one-variable polynomial in `Xᵢ` is iterated
differentiation of the polynomial. -/
theorem iterate_pderiv_aeval_X_self (i : σ) (k : ℕ) (p : Polynomial R) :
    (pderiv i)^[k] (Polynomial.aeval (X i : MvPolynomial σ R) p) =
      Polynomial.aeval (X i) (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- **Partial derivatives of a separated product.** For one-variable polynomials `Qⱼ` and
`i ∈ s`, the `k`-th iterated partial derivative along `Xᵢ` of `∏_{j ∈ s} Qⱼ(Xⱼ)` is
`Qᵢ⁽ᵏ⁾(Xᵢ) ∏_{j ∈ s, j ≠ i} Qⱼ(Xⱼ)`: the other factors do not involve `Xᵢ`. -/
theorem iterate_pderiv_prod_aeval_X [DecidableEq σ] {s : Finset σ} {i : σ} (hi : i ∈ s)
    (Q : σ → Polynomial R) (k : ℕ) :
    (pderiv i)^[k] (∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial σ R) (Q j)) =
      Polynomial.aeval (X i) (Polynomial.derivative^[k] (Q i)) *
        ∏ j ∈ s.erase i, Polynomial.aeval (X j) (Q j) := by
  -- The factors other than the `i`-th do not involve `Xᵢ`, so their product is a constant for
  -- `∂/∂Xᵢ`.
  have hg : pderiv i (∏ j ∈ s.erase i, Polynomial.aeval (X j : MvPolynomial σ R) (Q j)) = 0 :=
    Finset.prod_induction _ (fun g ↦ pderiv i g = 0)
      (fun a b ha hb ↦ by simp [Derivation.leibniz, ha, hb]) pderiv_one
      fun j hj ↦ by simp [Derivation.map_aeval, pderiv_X_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.mul_prod_erase s _ hi]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.map_aeval, hg, mul_comm]

/-- Over a `ℚ≥0`-algebra every partial derivative `∂/∂Xᵢ` is surjective: the monomial `a X^s` is
the partial derivative of `(s i + 1)⁻¹ a X^(s + eᵢ)`. -/
theorem pderiv_surjective [Algebra ℚ≥0 R] (i : σ) : Function.Surjective (pderiv (R := R) i) := by
  classical
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | monomial s a =>
    refine ⟨monomial (s + Finsupp.single i 1) ((s i + 1 : ℚ≥0)⁻¹ • a), ?_⟩
    -- Turn the factor `(s + eᵢ) i` from `pderiv_monomial` into a `ℚ≥0` scalar, which `simp`
    -- then cancels against `(s i + 1)⁻¹`.
    simp only [pderiv_monomial, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ≥0]
    simp

end CommSemiring

section TrivSqZeroExt

variable {σ R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [IsScalarTower R A M]

/-- **Evaluation in a trivial square-zero extension.** Evaluating a polynomial `f` over `R` at
`v + w` in `TrivSqZeroExt A M` gives `f(v)` in the base `A` plus `∑ j ∈ f.vars, ∂ⱼf(v) • w j` in
the square-zero module `M`. -/
theorem aeval_inl_add_inr_eq_sum_vars (f : MvPolynomial σ R) (v : σ → A) (w : σ → M) :
    aeval (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt A M) f =
      TrivSqZeroExt.inl (aeval v f) +
        TrivSqZeroExt.inr (∑ j ∈ f.vars, aeval v (pderiv j f) • w j) := by
  let φ : MvPolynomial σ R →ₐ[R] TrivSqZeroExt A M :=
    aeval fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)
  have hφ : (TrivSqZeroExt.fstHom R A M).comp φ = aeval v := by
    ext i
    simp [φ]
  -- Regard M as a module over the polynomial algebra by evaluation at v.
  let : Algebra (MvPolynomial σ R) A := (aeval v).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial σ R) A := IsScalarTower.of_algHom (aeval v)
  let : Module (MvPolynomial σ R) M := Module.compHom M (aeval v).toRingHom
  have : IsScalarTower (MvPolynomial σ R) A M :=
    IsScalarTower.of_compHom (MvPolynomial σ R) A M
  have hsmul (p : MvPolynomial σ R) (m : M) : p • m = aeval v p • m := rfl
  have : IsScalarTower R (MvPolynomial σ R) M :=
    ⟨fun r p m ↦ by simp only [hsmul, map_smul, smul_assoc]⟩
  let D : Derivation R (MvPolynomial σ R) M :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift R (MvPolynomial σ R) A).symm ⟨φ, hφ⟩
  have hD (p : MvPolynomial σ R) : D p = (φ p).snd :=
    TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨φ, hφ⟩ p
  have hX (i : σ) : D (X i) = w i := by
    rw [hD]
    simp [φ]
  have hfst : (φ f).fst = aeval v f := DFunLike.congr_fun hφ f
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (φ f), hfst, ← hD, derivation_apply_eq_sum_vars]
  simp only [hX, hsmul]

/-- **Evaluation in a trivial square-zero extension (finitely many variables).** Evaluating a
polynomial `f` over `R` at `v + w` in `TrivSqZeroExt A M` gives its value at `v` plus
`∑ j, ∂ⱼf(v) • w j`. -/
theorem aeval_inl_add_inr [Fintype σ] (f : MvPolynomial σ R) (v : σ → A) (w : σ → M) :
    aeval (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j) :
        σ → TrivSqZeroExt A M) f =
      TrivSqZeroExt.inl (aeval v f) + TrivSqZeroExt.inr (∑ j, aeval v (pderiv j f) • w j) := by
  rw [aeval_inl_add_inr_eq_sum_vars]
  congr 2
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_smul]

/-- **Evaluation at an infinitesimal point in a trivial square-zero extension.** Evaluating `p`
over `R` at `w` in the square-zero ideal `M` of `TrivSqZeroExt A M` gives the constant
coefficient of `p` plus `∑ i ∈ p.vars, (coeff of Xᵢ in p) • w i`. -/
theorem aeval_inr_eq_sum_vars (p : MvPolynomial σ R) (w : σ → M) :
    aeval (fun i ↦ (TrivSqZeroExt.inr (w i) : TrivSqZeroExt A M)) p =
      TrivSqZeroExt.inl (algebraMap R A (constantCoeff p)) +
        TrivSqZeroExt.inr (∑ i ∈ p.vars, p.coeff (Finsupp.single i 1) • w i) := by
  simpa [constantCoeff_eq, coeff_pderiv, algebraMap_smul] using
    aeval_inl_add_inr_eq_sum_vars (A := A) p 0 w

/-- Evaluating `p` at the point of `TrivSqZeroExt A M` whose coordinate `i` is `inr m` and whose
other coordinates are `0` gives `p(0) + inr ((coefficient of Xᵢ in p) • m)`. -/
theorem aeval_single_inr [DecidableEq σ] (i : σ) (m : M) (p : MvPolynomial σ R) :
    aeval (Pi.single i (TrivSqZeroExt.inr m : TrivSqZeroExt A M)) p =
      TrivSqZeroExt.inl (algebraMap R A (constantCoeff p)) +
        TrivSqZeroExt.inr (p.coeff (Finsupp.single i 1) • m) := by
  have hsingle : (Pi.single i (TrivSqZeroExt.inr m : TrivSqZeroExt A M) : σ → TrivSqZeroExt A M) =
      fun j ↦ TrivSqZeroExt.inr ((Pi.single i m : σ → M) j) := by
    funext j
    by_cases hji : j = i <;> simp [hji]
  rw [hsingle, aeval_inr_eq_sum_vars]
  congr 2
  by_cases hi : i ∈ p.vars
  · simp [Pi.single_apply, hi]
  · have hcoeff : p.coeff (Finsupp.single i 1) = 0 := by
      simpa [coeff_pderiv] using congrArg (fun q : MvPolynomial σ R ↦ q.coeff 0)
        (pderiv_eq_zero_of_notMem_vars hi)
    simp [Pi.single_apply, hi, hcoeff]

end TrivSqZeroExt

section OrderedCommSemiring

variable {R σ : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Every partial derivative of a polynomial with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_pderiv_nonneg {P : MvPolynomial σ R} (hP : ∀ m, 0 ≤ P.coeff m) (j : σ)
    (m : σ →₀ ℕ) : 0 ≤ (pderiv j P).coeff m := by
  rw [coeff_pderiv]
  exact mul_nonneg (hP _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)

/-- Evaluating a partial derivative of a polynomial with nonnegative coefficients at a nonnegative
vector yields a nonnegative value. -/
theorem eval_pderiv_nonneg_of_coeff_nonneg {P : MvPolynomial σ R} (hP : ∀ m, 0 ≤ P.coeff m)
    {x : σ → R} (hx : ∀ k, 0 ≤ x k) (j : σ) : 0 ≤ eval x (pderiv j P) :=
  eval_nonneg_of_coeff_nonneg (coeff_pderiv_nonneg hP j) hx

/-- Multiplying a nonnegative coordinate by the partial derivative of a polynomial with nonnegative
coefficients at a nonnegative vector yields a nonnegative value. -/
theorem mul_eval_pderiv_nonneg {P : MvPolynomial σ R} (hP : ∀ m, 0 ≤ P.coeff m)
    {x : σ → R} (hx : ∀ k, 0 ≤ x k) (j : σ) : 0 ≤ x j * eval x (pderiv j P) :=
  mul_nonneg (hx j) (eval_pderiv_nonneg_of_coeff_nonneg hP hx j)

omit [IsOrderedRing R] in
/-- If a monomial term `P.coeff m * ∏ k ∈ m.support, x k ^ m k` of a polynomial `P` with
nonnegative coefficients is positive at a nonnegative vector `x`, then
`0 < x j * eval x (pderiv j P)` for every `j ∈ m.support`. -/
theorem mul_eval_pderiv_pos_of_pos [IsStrictOrderedRing R] {P : MvPolynomial σ R}
    (hP : ∀ m, 0 ≤ P.coeff m) {x : σ → R} (hx : ∀ k, 0 ≤ x k) {m : σ →₀ ℕ}
    (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k) {j : σ} (hj : j ∈ m.support) :
    0 < x j * eval x (pderiv j P) := by
  have hm : m ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul htm.ne')
  have hmj : (0 : R) < (m j : R) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  rw [P.mul_eval_pderiv_eq_sum]
  have hterm_j : 0 < P.coeff m * (m j : R) * ∏ k ∈ m.support, x k ^ m k := by
    rw [mul_right_comm, mul_comm (P.coeff m * _)]
    exact mul_pos hmj htm
  exact lt_of_lt_of_le hterm_j (Finset.single_le_sum
    (f := fun n ↦ P.coeff n * (n j : R) * ∏ k ∈ n.support, x k ^ n k)
    (fun n _ ↦ by
      rw [mul_right_comm]
      exact mul_nonneg (coeff_mul_prod_pow_nonneg hP hx n) (Nat.cast_nonneg _)) hm)

omit [IsOrderedRing R] in
/-- If a monomial term `P.coeff m * ∏ k ∈ m.support, x k ^ m k` is positive at a nonnegative vector
`x`, then every variable `j ∈ m.support` has `0 < x j`. -/
theorem coord_pos_of_coeff_mul_prod_pow_pos {P : MvPolynomial σ R} {x : σ → R}
    (hx : ∀ k, 0 ≤ x k) {m : σ →₀ ℕ} (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k)
    {j : σ} (hj : j ∈ m.support) : 0 < x j := by
  rcases (hx j).eq_or_lt with hx0 | hpos
  · exfalso
    have hprod : ∏ k ∈ m.support, x k ^ m k = 0 :=
      Finset.prod_eq_zero hj (by rw [← hx0, zero_pow (Finsupp.mem_support_iff.mp hj)])
    rw [hprod, mul_zero] at htm
    exact lt_irrefl 0 htm
  · exact hpos

end OrderedCommSemiring

section CommRing

variable {R σ : Type*} [CommRing R]

/-- **Ideal-product Taylor estimate in several variables.** If `xᵢ - tᵢ ∈ I`, `x'ᵢ - tᵢ ∈ I` and
`x'ᵢ - xᵢ ∈ J` for every `i`, then the gradient at `t` linearises `p` from `x` to `x'` up to an
error in `I * J`. -/
theorem eval_sub_eval_sub_sum_pderiv_mem_mul [Fintype σ] (p : MvPolynomial σ R) {I J : Ideal R}
    {t x x' : σ → R} (hx : ∀ i, x i - t i ∈ I) (hx' : ∀ i, x' i - t i ∈ I)
    (hxx' : ∀ i, x' i - x i ∈ J) :
    eval x' p - eval x p - ∑ j, eval t (pderiv j p) * (x' j - x j) ∈ I * J := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hlin : eval x' (p + q) - eval x (p + q) -
          ∑ j, eval t (pderiv j (p + q)) * (x' j - x j) =
        (eval x' p - eval x p - ∑ j, eval t (pderiv j p) * (x' j - x j)) +
          (eval x' q - eval x q - ∑ j, eval t (pderiv j q) * (x' j - x j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hlin]
    exact (I * J).add_mem hp hq
  | mul_X p i hp =>
    classical
    set S := ∑ j, eval t (pderiv j p) * (x' j - x j)
    have hS : S ∈ J := J.sum_mem fun j _ ↦ J.mul_mem_left _ (hxx' j)
    have hsum : ∑ j, eval t (pderiv j (p * X i)) * (x' j - x j) =
        t i * S + eval t p * (x' i - x i) := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
        Finset.sum_add_distrib, S, Finset.mul_sum, Pi.single_apply]
      simp only [apply_ite (eval t), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
      ring
    have hlin : eval x' (p * X i) - eval x (p * X i) -
          ∑ j, eval t (pderiv j (p * X i)) * (x' j - x j) =
        (eval x' p - eval x p - S) * x' i + (x' i - t i) * S +
          (eval x p - eval t p) * (x' i - x i) := by
      rw [hsum]
      simp only [map_mul, eval_X]
      ring
    rw [hlin]
    exact (I * J).add_mem
      ((I * J).add_mem ((I * J).mul_mem_right _ hp) (Ideal.mul_mem_mul (hx' i) hS))
      (Ideal.mul_mem_mul (eval_sub_eval_mem p hx) (hxx' i))

/-- **First-order Taylor estimate modulo `I ^ 2` over an arbitrary variable type.** Let `s` be a
finite set of indices containing every variable of `p` at which `b` and `a` differ. If `bᵢ - aᵢ ∈ I`
for every `i ∈ s`, then `p(b) - p(a) - ∑_{j ∈ s} ∂ⱼp(a) (bⱼ - aⱼ) ∈ I ^ 2`. -/
theorem eval_sub_eval_sub_sum_pderiv_mem_sq (p : MvPolynomial σ R) {I : Ideal R}
    {a b : σ → R} {s : Finset σ} (hs : ∀ i ∈ p.vars, b i ≠ a i → i ∈ s)
    (hb : ∀ i ∈ s, b i - a i ∈ I) :
    eval b p - eval a p - ∑ j ∈ s, eval a (pderiv j p) * (b j - a j) ∈ I ^ 2 := by
  classical
  let u : Finset σ := s ∪ p.vars
  have hpv : p.vars ⊆ u := Finset.subset_union_right
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p ((↑) : u → σ) Subtype.val_injective
    (by simpa using hpv)
  have hcoord (k : u) : (b ∘ Subtype.val) k - (a ∘ Subtype.val) k ∈ I := by
    by_cases hks : (k : σ) ∈ s
    · exact hb k hks
    · have hk : b k = a k := by
        by_contra hne
        rcases Finset.mem_union.mp k.property with hks' | hkv
        · exact hks hks'
        · exact hks (hs k hkv hne)
      simp [hk]
  have hmem := eval_sub_eval_sub_sum_pderiv_mem_mul q (I := I) (J := I)
    (t := a ∘ Subtype.val) (x := a ∘ Subtype.val) (x' := b ∘ Subtype.val)
    (fun _ ↦ by simp) hcoord hcoord
  rw [← sq] at hmem
  have hsum : (∑ k : u, eval (a ∘ Subtype.val) (pderiv k q) * (b k - a k)) =
      ∑ j ∈ s, eval a (pderiv j p) * (b j - a j) := by
    have h1 : (∑ k : u, eval (a ∘ Subtype.val) (pderiv k q) * (b k - a k)) =
        ∑ j ∈ u, eval a (pderiv j p) * (b j - a j) := by
      rw [← Finset.sum_coe_sort u]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hq, pderiv_rename Subtype.val_injective, eval_rename]
    rw [h1]
    refine (Finset.sum_subset Finset.subset_union_left fun j _ hjs ↦ ?_).symm
    by_cases hjv : j ∈ p.vars
    · have hjb : b j = a j := by
        by_contra hne
        exact hjs (hs j hjv hne)
      simp [hjb]
    · simp [pderiv_eq_zero_of_notMem_vars hjv]
  have heval_b : eval (b ∘ Subtype.val) q = eval b p := by
    rw [← hq, eval_rename]
  have heval_a : eval (a ∘ Subtype.val) q = eval a p := by
    rw [← hq, eval_rename]
  simpa only [Function.comp_apply, heval_b, heval_a, hsum] using hmem

/-- **First-order Taylor estimate modulo `d ^ 2` along the translates `a + d • b`.** Summing
over the finitely many variables of `p`, `p(a + d b) - p(a) - d ∑ⱼ ∂ⱼp(a) bⱼ` is divisible by
`d ^ 2`. -/
theorem sq_dvd_eval_add_smul_sub_sum_pderiv (p : MvPolynomial σ R) (d : R) (a b : σ → R) :
    d ^ 2 ∣ eval (a + d • b) p - eval a p - d * ∑ j ∈ p.vars, eval a (pderiv j p) * b j := by
  have h := eval_sub_eval_sub_sum_pderiv_mem_sq p (I := Ideal.span {d}) (a := a)
    (b := a + d • b) (s := p.vars) (fun i hi _ ↦ hi)
    (fun i _ ↦ Ideal.mem_span_singleton.2 ⟨b i, by simp⟩)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  convert h using 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_left_comm]

/-- **Taylor's estimate in several variables.** If `d ∣ xᵢ - tᵢ`, `d ∣ e` and `e ∣ x'ᵢ - xᵢ` for
every `i`, then the gradient at `t` linearises `p` from `x` to `x'` up to an error divisible by
`d * e`. -/
theorem mul_dvd_eval_sub_eval_sub_sum_pderiv [Fintype σ] (p : MvPolynomial σ R) {d e : R}
    {t x x' : σ → R} (hx : ∀ i, d ∣ x i - t i) (hde : d ∣ e) (hxx' : ∀ i, e ∣ x' i - x i) :
    d * e ∣ eval x' p - eval x p - ∑ j, eval t (pderiv j p) * (x' j - x j) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
  refine eval_sub_eval_sub_sum_pderiv_mem_mul p (fun i ↦ Ideal.mem_span_singleton.mpr (hx i))
    (fun i ↦ Ideal.mem_span_singleton.mpr ?_) (fun i ↦ Ideal.mem_span_singleton.mpr (hxx' i))
  simpa using dvd_add (hde.trans (hxx' i)) (hx i)

/-- **Taylor's divisibility estimate at points of an algebra.** For a polynomial `p` over `R` and
points `t, x, x'` of a commutative `R`-algebra `S`, if `d ∣ xᵢ - tᵢ`, `d ∣ e` and `e ∣ x'ᵢ - xᵢ` for
every `i`, then the gradient at `t` linearises `p` from `x` to `x'` up to an error divisible by
`d * e`. -/
theorem mul_dvd_aeval_sub_aeval_sub_sum_pderiv {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] [Fintype σ] (p : MvPolynomial σ R) {d e : S} {t x x' : σ → S}
    (hx : ∀ i, d ∣ x i - t i) (hde : d ∣ e) (hxx' : ∀ i, e ∣ x' i - x i) :
    d * e ∣ aeval x' p - aeval x p - ∑ j, aeval t (pderiv j p) * (x' j - x j) := by
  simpa only [aeval_def, eval₂_eq_eval_map, pderiv_map] using
    mul_dvd_eval_sub_eval_sub_sum_pderiv (map (algebraMap R S) p) hx hde hxx'

/-- **First-order Taylor estimate modulo `d ^ 2` at points of an algebra.** For a polynomial `p`
over `R` and points `a, b` of a commutative `R`-algebra `S`,
`p(a + d b) - p(a) - d ∑ⱼ ∂ⱼp(a) bⱼ` is divisible by `d ^ 2`. -/
theorem sq_dvd_aeval_add_smul_sub_sum_pderiv {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] [Fintype σ] (p : MvPolynomial σ R) (d : S) (a b : σ → S) :
    d ^ 2 ∣ aeval (a + d • b) p - aeval a p - d * ∑ j, aeval a (pderiv j p) * b j := by
  have h := mul_dvd_aeval_sub_aeval_sub_sum_pderiv p (d := d) (e := d) (t := a) (x := a)
    (x' := a + d • b) (fun i ↦ by simp) dvd_rfl (fun i ↦ by simp)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at h
  rw [sq, Finset.mul_sum]
  convert h using 2
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **First-order Taylor expansion along a square-zero direction.** For a polynomial `p` over `R`,
points `a, b` of a commutative `R`-algebra `S` and `d ∈ S` with `d ^ 2 = 0`,
`p(a + d b) = p(a) + d ∑ⱼ ∂ⱼp(a) bⱼ`. This is the several-variable form of
`Polynomial.aeval_add_of_sq_eq_zero`. -/
theorem aeval_add_smul_of_sq_eq_zero {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    [Fintype σ] (p : MvPolynomial σ R) {d : S} (hd : d ^ 2 = 0) (a b : σ → S) :
    aeval (a + d • b) p = aeval a p + d * ∑ j, aeval a (pderiv j p) * b j := by
  have h := sq_dvd_aeval_add_smul_sub_sum_pderiv p d a b
  rwa [hd, zero_dvd_iff, sub_sub, sub_eq_zero] at h

end CommRing

/-- Over a commutative semiring of characteristic `p` without zero divisors, a polynomial
whose partial derivatives vanish is a polynomial in the `X i ^ p`. In characteristic zero,
the image of expansion consists of constants. See Carbery and Iliopoulou, *Counting joints
in vector spaces over arbitrary fields*, Lemma 2.4. -/
theorem mem_range_expand_of_forall_pderiv_eq_zero {σ R : Type*} [CommSemiring R]
    [NoZeroDivisors R] (f : MvPolynomial σ R) (p : ℕ) [CharP R p]
    (hf : ∀ i, pderiv i f = 0) : f ∈ (expand p).range := by
  rw [f.as_sum]
  refine sum_mem fun m hm ↦ ?_
  have hdvd (i : σ) : p ∣ m i := by
    by_cases hi : m i = 0
    · simp [hi]
    -- Read the coefficient one degree lower in variable i.
    obtain ⟨a, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
    have h := coeff_pderiv (i := i) f a
    simp only [hf, AddMonoidAlgebra.coeff_zero, zero_apply, add_comm a] at h
    have hz := (mul_eq_zero.mp h.symm).resolve_left (mem_support_iff.mp hm)
    simpa [← CharP.cast_eq_zero_iff R p, add_comm] using hz
  obtain ⟨a, ha⟩ := Finsupp.exists_pointwise_smul_eq_of_forall_dvd (s := fun _ ↦ p) hdvd
  rw [Finsupp.const_pointwise_smul] at ha
  rw [AlgHom.mem_range]
  exact ⟨monomial a (f.coeff m), by rw [expand_monomial, ha]⟩

section UniqueDiv

variable {R σ : Type*} [CommRing R] [HasUniqueDiv R]

/-- Over a commutative ring with `HasUniqueDiv`, a multivariate polynomial is uniquely determined
by its formal partial derivatives and its constant coefficient. -/
theorem pderiv.ext {φ ψ : MvPolynomial σ R}
    (hD : ∀ i, pderiv i φ = pderiv i ψ) (hc : constantCoeff φ = constantCoeff ψ) :
    φ = ψ := by
  apply coe_injective σ R
  apply MvPowerSeries.pderiv.ext
  · intro i
    rw [MvPowerSeries.pderiv_coe, MvPowerSeries.pderiv_coe, hD i]
  · simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_coe,
      ← constantCoeff_eq] using hc

/-- If all formal partial derivatives of `φ` vanish, then `φ` equals its constant term. -/
theorem eq_C_constantCoeff_of_forall_pderiv_eq_zero {φ : MvPolynomial σ R}
    (hφ : ∀ i, pderiv i φ = 0) :
    φ = C (constantCoeff φ) :=
  pderiv.ext (fun i ↦ by rw [hφ i, pderiv_C]) (by simp)

/-- Over a commutative ring with `HasUniqueDiv`, all formal partial derivatives of `φ` vanish if
and only if `φ` is constant. -/
theorem forall_pderiv_eq_zero_iff {φ : MvPolynomial σ R} :
    (∀ i, pderiv i φ = 0) ↔ ∃ c : R, φ = C c :=
  ⟨fun h ↦ ⟨constantCoeff φ, eq_C_constantCoeff_of_forall_pderiv_eq_zero h⟩,
    fun ⟨_, hc⟩ _ ↦ hc ▸ pderiv_C⟩

/-- Two polynomials with the same formal partial derivatives differ by the constant given by the
difference of their constant coefficients. -/
theorem sub_eq_C_of_forall_pderiv_eq {φ ψ : MvPolynomial σ R}
    (hD : ∀ i, pderiv i φ = pderiv i ψ) :
    φ - ψ = C (constantCoeff φ - constantCoeff ψ) := by
  simpa only [map_sub] using
    eq_C_constantCoeff_of_forall_pderiv_eq_zero (φ := φ - ψ) fun i ↦ by simp [hD i]

end UniqueDiv

section InfiniteDomain

variable {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R]

/-- If a polynomial vanishes on the affine line through `a` in the direction of the `i`-th
coordinate, then so does its partial derivative `∂p/∂Xᵢ` at `a`. -/
theorem eval_pderiv_eq_zero_of_forall_eval_add_smul_single [DecidableEq σ]
    {p : MvPolynomial σ R} {a : σ → R} {i : σ}
    (h : ∀ t : R, eval (a + t • Pi.single i 1) p = 0) : eval a (pderiv i p) = 0 := by
  -- Restrict `p` to the line `u ↦ a + u eᵢ`, as a polynomial in one variable `u`.
  let f : σ → MvPolynomial Unit R := fun j ↦ C (a j) + C ((Pi.single i 1 : σ → R) j) * X ()
  have heval (q : MvPolynomial σ R) (u : Unit → R) :
      eval u (aeval f q) = eval (a + u () • Pi.single i 1) q := by
    have hpt : (fun j ↦ eval u (f j)) = a + u () • Pi.single i 1 := by
      funext j
      simp [f, mul_comm]
    rw [← hpt]
    simpa only [aeval_eq_eval] using comp_aeval_apply (f := f) (aeval u) q
  have hline : aeval f p = 0 := MvPolynomial.funext fun u ↦ by simp [heval, h]
  have hderiv : pderiv () (aeval f p) = aeval f (pderiv i p) := by
    rw [pderiv_aeval_of_vars_subset f () (Finset.subset_insert i p.vars),
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [f, hj]) (by simp)]
    simp [f]
  rw [hline, map_zero] at hderiv
  have h0 := congrArg (eval fun _ ↦ 0) hderiv
  rwa [heval, map_zero, zero_smul, add_zero, eq_comm] at h0

/-- If a polynomial vanishes on a submodule `W` containing the `i`-th standard basis vector, then
so do all its iterated partial derivatives `∂ᵏp/∂Xᵢᵏ`. -/
theorem eval_iterate_pderiv_eq_zero_of_forall_mem [DecidableEq σ]
    {W : Submodule R (σ → R)} {i : σ} (hi : Pi.single i 1 ∈ W) {p : MvPolynomial σ R}
    (hp : ∀ w ∈ W, eval w p = 0) (k : ℕ) : ∀ w ∈ W, eval w ((pderiv i)^[k] p) = 0 := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply']
    exact eval_pderiv_eq_zero_of_forall_eval_add_smul_single fun t ↦
      ih _ (W.add_mem hw (W.smul_mem t hi))

end InfiniteDomain

end MvPolynomial

namespace Derivation

open MvPolynomial

variable {k R σ : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R] [DecidableEq σ]

/-- **A derivation dual to a family of elements acts as a partial derivative.** If
`D (x j) = 1` for `j = i` and `D (x j) = 0` otherwise, then `D (p(x)) = (∂p/∂Xᵢ)(x)` for every
polynomial `p`. -/
theorem map_aeval_eq_aeval_pderiv (D : Derivation k R R) {x : σ → R} {i : σ}
    (hx : ∀ j, D (x j) = if i = j then 1 else 0) (p : MvPolynomial σ k) :
    D (aeval x p) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    by_cases h : i = j <;> simp [leibniz, hp, hx, h, mul_comm, add_comm]

omit [DecidableEq σ] in
/-- **The chain rule for a derivation**: for an `R`-derivation `D` out of a `k`-algebra `A` and a
polynomial `q` in finitely many variables with coefficients in a commutative semiring `k` over
which `R` is an algebra, `D (q(x)) = ∑ᵢ (∂q/∂Xᵢ)(x) • D xᵢ`. -/
theorem map_aeval_eq_sum {A M : Type*} [CommSemiring A] [Algebra k A] [Algebra R A]
    [IsScalarTower k R A] [AddCommMonoid M] [Module A M] [Module R M] [Fintype σ]
    (D : Derivation R A M) (x : σ → A) (q : MvPolynomial σ k) :
    D (aeval x q) = ∑ i, aeval x (pderiv i q) • D (x i) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k R A]
  | add q r hq hr => simp [hq, hr, add_smul, Finset.sum_add_distrib]
  | mul_X q j hq =>
    simp [leibniz, hq, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Pi.single_apply,
      mul_smul, apply_ite, ite_smul]

end Derivation

namespace MvPolynomial

variable {R σ τ : Type*} [CommSemiring R]

/-- Partial differentiation commutes with renaming when the selected fiber is a singleton. -/
theorem pderiv_rename_of_fiber {e : σ → τ} {i : σ}
    (he : ∀ j, e j = e i → j = i) (P : MvPolynomial σ R) :
    pderiv (e i) (rename e P) = rename e (pderiv i P) := by
  classical
  have heq : ∀ j, e j = e i ↔ i = j := by
    intro j
    exact ⟨fun h ↦ (he j h).symm, fun h ↦ congrArg e h.symm⟩
  have hx : ∀ j, pderiv (R := R) (e i) ((X ∘ e) j) = if i = j then 1 else 0 := by
    intro j
    simp only [Function.comp_apply, pderiv_X, Pi.single_apply, heq j]
  simpa only [rename_eq_aeval] using
    Derivation.map_aeval_eq_aeval_pderiv (pderiv (R := R) (e i)) hx P

end MvPolynomial
