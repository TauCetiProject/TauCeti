/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Evaluated formal Hessians of multivariate polynomials

For a multivariate polynomial `p : MvPolynomial σ R` over a commutative semiring `R` and a point
`x : σ → R`, the evaluated formal Hessian `MvPolynomial.hessianEval p x` is the `σ × σ` matrix
with `(a, b)` entry `eval x (pderiv a (pderiv b p))`. Unlike `TauCeti.hessian` in
`TauCeti.RingTheory.LocalRing.Hessian`, which forms the unevaluated matrix of derivations over a
commutative ring, `MvPolynomial.hessianEval` works over any commutative semiring and evaluates at
a point directly.

## Main declarations

* `MvPolynomial.hessianEval`: the evaluated formal Hessian matrix of a multivariate polynomial.
* `MvPolynomial.hessianEval_transpose`: symmetry of the evaluated formal Hessian.
* `MvPolynomial.hessianEval_eq_zero_of_totalDegree_le_one`: polynomials of total degree at most `1`
  have vanishing Hessian.
* `MvPolynomial.hessianEval_aeval`: the general chain rule for evaluated Hessians under polynomial
  substitutions.
* `MvPolynomial.hessianEval_aeval_of_totalDegree_le_one`: the affine chain rule
  `(aeval f p).hessianEval x = Lᵀ * p.hessianEval (eval x ∘ f) * L` when every `f i` has total
  degree at most `1`.
* `MvPolynomial.rank_hessianEval_aeval_le`: substitutions of total degree at most `1` do not
  increase the rank of the evaluated Hessian, for arbitrary (not necessarily finite) variable types.
-/

public section

noncomputable section

namespace MvPolynomial

open Finset Matrix Module

/-- The evaluated formal Hessian matrix of a multivariate polynomial `p` at a point `x`: its
`(a, b)` entry is `eval x (pderiv a (pderiv b p))`. -/
@[expose]
def hessianEval {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (x : σ → R) :
    Matrix σ σ R :=
  Matrix.of fun a b ↦ eval x (pderiv a (pderiv b p))

/-- The `(a, b)` entry of `p.hessianEval x` is `eval x (pderiv a (pderiv b p))`. -/
@[simp]
theorem hessianEval_apply {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (x : σ → R)
    (a b : σ) : p.hessianEval x a b = eval x (pderiv a (pderiv b p)) :=
  rfl

/-- The evaluated formal Hessian matrix of a multivariate polynomial is symmetric. -/
@[simp]
theorem hessianEval_transpose {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (x : σ → R) :
    (p.hessianEval x)ᵀ = p.hessianEval x := by
  ext a b
  simp only [Matrix.transpose_apply, hessianEval_apply, pderiv_comm]

/-- Any multivariate polynomial of total degree at most `1` has vanishing evaluated Hessian. -/
theorem hessianEval_eq_zero_of_totalDegree_le_one {σ R : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} (hg : g.totalDegree ≤ 1) (x : σ → R) :
    g.hessianEval x = 0 := by
  ext a b
  have hdeg : (pderiv b g).totalDegree = 0 := by
    have := totalDegree_pderiv_le b g
    omega
  rw [hessianEval_apply, Matrix.zero_apply, totalDegree_eq_zero_iff_eq_C.mp hdeg, pderiv_C,
    map_zero]

/-- **Chain rule for evaluated Hessians.** Under any polynomial substitution `f`, the evaluated
Hessian of `aeval f p` at `x` equals `Lᵀ * p.hessianEval (eval x ∘ f) * L` plus the linear
combination of the coordinate Hessians weighted by the first partial derivatives of `p`, where
`L i a = eval x (pderiv a (f i))`. -/
theorem hessianEval_aeval {σ τ R : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) (f : σ → MvPolynomial τ R) (x : τ → R) :
    (aeval f p).hessianEval x =
      (Matrix.of fun i a ↦ eval x (pderiv a (f i)))ᵀ *
        p.hessianEval (fun i ↦ eval x (f i)) *
        (Matrix.of fun i a ↦ eval x (pderiv a (f i))) +
        ∑ i : σ, eval (fun j ↦ eval x (f j)) (pderiv i p) • (f i).hessianEval x := by
  ext a b
  have heval (q : MvPolynomial σ R) : eval x (aeval f q) = eval (fun i ↦ eval x (f i)) q := by
    simpa only [aeval_eq_eval] using comp_aeval_apply f (aeval x) q
  simp only [hessianEval_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pderiv_aeval, map_sum,
    Derivation.leibniz, smul_eq_mul, map_add, map_mul, heval, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Affine chain rule for Hessians.** If every coordinate `f i` has total degree at most `1`,
then the evaluated Hessian of `aeval f p` at `x` equals `Lᵀ * p.hessianEval (eval x ∘ f) * L`,
where `L` is the Jacobian matrix `L i a = eval x (pderiv a (f i))`. -/
theorem hessianEval_aeval_of_totalDegree_le_one {σ τ R : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (x : τ → R) :
    (aeval f p).hessianEval x =
      (Matrix.of fun i a ↦ eval x (pderiv a (f i)))ᵀ *
        p.hessianEval (fun i ↦ eval x (f i)) *
        Matrix.of fun i a ↦ eval x (pderiv a (f i)) := by
  rw [hessianEval_aeval]
  simp [fun i ↦ hessianEval_eq_zero_of_totalDegree_le_one (hf i) x]

/-- Substitutions of total degree at most `1` do not increase the rank of the evaluated Hessian. -/
theorem rank_hessianEval_aeval_le {σ : Type u} {τ : Type v} {R : Type w}
    [CommSemiring R] [StrongRankCondition R] (p : MvPolynomial σ R)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1) (x : τ → R) :
    ((aeval f p).hessianEval x).rank ≤ (p.hessianEval (fun i ↦ eval x (f i))).rank := by
  classical
  let H := p.hessianEval (fun i ↦ eval x (f i))
  let H' := (aeval f p).hessianEval x
  have heval (q : MvPolynomial σ R) : eval x (aeval f q) = eval (fun i ↦ eval x (f i)) q := by
    simpa only [aeval_eq_eval] using comp_aeval_apply f (aeval x) q
  have hzero (i : σ) (a b : τ) : eval x (pderiv a (pderiv b (f i))) = 0 :=
    congrFun (congrFun (hessianEval_eq_zero_of_totalDegree_le_one (hf i) x) a) b
  have hentry (a b : τ) :
      H' a b = ∑ i ∈ p.vars, ∑ j ∈ p.vars,
        eval x (pderiv a (f i)) * H i j * eval x (pderiv b (f j)) := by
    simp only [H', H, hessianEval_apply, pderiv_aeval_of_vars_subset f b subset_rfl, map_sum,
      Derivation.leibniz, smul_eq_mul, map_add, map_mul, hzero, mul_zero, zero_add,
      pderiv_aeval_of_vars_subset f a (vars_pderiv_subset _ p), heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let T : (σ → R) →ₗ[R] (τ → R) :=
    { toFun := fun v a ↦ ∑ i ∈ p.vars, eval x (pderiv a (f i)) * v i
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum] }
  have hspan_le : Submodule.span R (Set.range H'.col) ≤
      (Submodule.span R (Set.range H.col)).map T := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨∑ j ∈ p.vars, eval x (pderiv b (f j)) • H.col j,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    ext a
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, hentry, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfin : H.cRank < Cardinal.aleph0 := by
    have hsub : Submodule.span R (Set.range H.col) ≤
        Submodule.span R ((p.vars.image H.col : Finset (σ → R)) : Set (σ → R)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ p.vars
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem H.col hj))
      · exact (funext fun i ↦ by
          simp [H, Matrix.col_apply, pderiv_eq_zero_of_notMem_vars hj] : H.col j = 0) ▸
            Submodule.zero_mem _
    exact (Submodule.rank_mono hsub).trans_lt (rank_span_of_finset _)
  have hcrank : Cardinal.lift.{max u w} H'.cRank ≤ Cardinal.lift.{max v w} H.cRank :=
    (Cardinal.lift_monotone (Submodule.rank_mono hspan_le)).trans (lift_rank_map_le T _)
  simpa [Matrix.cRank_toNat_eq_rank] using Cardinal.toNat_le_toNat hcrank (by simpa using hfin)

end MvPolynomial
