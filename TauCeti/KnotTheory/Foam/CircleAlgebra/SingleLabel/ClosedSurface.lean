/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.DualBasis
public import TauCeti.KnotTheory.Foam.NilPreFoam.AdjoinRoot
import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Specialization

/-!
# Closed one-labelled surfaces in the circle algebras

The universal coefficient system for the one-labelled circle of rank `N` is the circle polynomial
`P` of degree `N` over `R[e₁, …, e_N]` (`TauCeti.CircleAlgebra.singleLabelPolynomial`); its circle
algebra is the quotient by `P`, with the trace `ε` reading off the coefficient of `x^(N-1)`. This
file applies the evaluation `TauCeti.SurfaceType.adjoinRootEval` of closed connected surfaces in
monic polynomial quotients to `P`:

* the undecorated sphere evaluates to `0` unless `N = 1`, and the undecorated torus to `N`;
* in `N` independent roots `Xᵢ`, the undecorated surface of genus `g + 1` evaluates to
  `∑ᵢ (∏_{j ≠ i} (Xᵢ - Xⱼ))^g`. This is a sum over the `N` colorings of the surface, as in the
  closed formula of Robert and Wagner, in the normalization where the sphere decorated by `x^(N-1)`
  evaluates to `1`;
* at rank two, where `P = x² - e₁x + e₂`, the undecorated surface of genus `g` evaluates to
  `2 (e₁² - 4e₂)^((g-1)/2)` for odd `g` and to `0` for even `g`.

The values in the `T`-family `TauCeti.CircleAlgebra.tFamilySpecialization`, whose circle polynomial
is `x² - T` over `R[T]`, are the case `t = T` of
`TauCeti.SurfaceType.adjoinRootEval_X_sq_sub_C_one_of_odd`.

These are values of the algebraic evaluation `TauCeti.SurfaceType.barNatanEval` on abstract surface
types; no statement about embedded surfaces or about link cobordisms is made here.

## Main statements

* `TauCeti.CircleAlgebra.barNatanEval_singleLabel`: comparison with the Chern presentation of the
  universal one-labelled circle, for every normalization `σ` of the sphere.
* `TauCeti.CircleAlgebra.aeval_esymm_adjoinRootEval_singleLabelPolynomial_orientable_succ_one`: the
  universal value of a surface of positive genus in terms of `N` independent roots.
* `TauCeti.CircleAlgebra.adjoinRootEval_singleLabelPolynomial_two_one_of_odd`: the rank-two values.

## References

* L.-H. Robert, E. Wagner, *A closed formula for the evaluation of sl_N-foams*, Quantum Topol. 11
  (2020), 411-487, cited in the numbering of arXiv:1702.04140v3: Definition 2.12.
* M. Ehrig, D. Tubbenhauer, P. Wedrich, *Functoriality of colored link homologies*, Proc. Lond.
  Math. Soc. 117 (2018), 996-1040, cited in the numbering of arXiv:1703.06691v2: Example 2.5 and
  Remark 2.24, for the circle algebra and its trace.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial

namespace CircleAlgebra

open SurfaceType

variable (R : Type*) [CommRing R] (N : ℕ)

/-! ### The universal one-labelled circle -/

/-- The undecorated one-labelled sphere evaluates to zero at every rank other than one. -/
theorem adjoinRootEval_singleLabelPolynomial_orientable_zero_one (hN : N ≠ 1) :
    (orientable 0).adjoinRootEval (singleLabelPolynomial_monic R N) 1 = 0 := by
  nontriviality R
  exact adjoinRootEval_orientable_zero_one _ (by rwa [singleLabelPolynomial_natDegree])

/-- The undecorated one-labelled torus evaluates to the rank `N`. -/
theorem adjoinRootEval_singleLabelPolynomial_orientable_one_one :
    (orientable 1).adjoinRootEval (singleLabelPolynomial_monic R N) 1 = N := by
  nontriviality R
  rw [adjoinRootEval_orientable_one_one, singleLabelPolynomial_natDegree]

/-- **Surfaces of positive genus in independent roots.** Under `e_k ↦ e_k(X₁, …, X_N)` the
universal value of the undecorated one-labelled surface of genus `n + 1` becomes
`∑ᵢ (∏_{j ≠ i} (Xᵢ - Xⱼ))^n`. -/
theorem aeval_esymm_adjoinRootEval_singleLabelPolynomial_orientable_succ_one (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin N ↦ MvPolynomial.esymm (Fin N) R (i.val + 1))
        ((orientable (n + 1)).adjoinRootEval (singleLabelPolynomial_monic R N) 1) =
      ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i,
        (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin N) R)) ^ n := by
  let f : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
    MvPolynomial.aeval fun i : Fin N ↦ MvPolynomial.esymm (Fin N) R (i.val + 1)
  have h := adjoinRootEval_map (orientable (n + 1))
    (f : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) (singleLabelPolynomial_monic R N) 1
  rw [map_one, ← map_one (AdjoinRoot.mk _), adjoinRootEval_orientable_succ_mk_of_eq_prod n _
    (map_singleLabelPolynomial_aeval_esymm R N)] at h
  simpa using h.symm

/-- **Comparison with the Chern presentation.** Evaluating a surface with `n` handles in the
one-labelled circle algebra, with the sphere trace normalized by `σ`, is `σ σ⁻ⁿ` times its
evaluation in the quotient by the circle polynomial. At `σ = 1` the two agree. -/
theorem barNatanEval_singleLabel (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) (s : SurfaceType)
    (z : CircleAlgebra R N 1) :
    letI := singleLabelCoalgebra R N hN σ
    s.barNatanEval (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) z =
      (σ * σ⁻¹ ^ s.handles : (MvPolynomial (Fin N) R)ˣ) *
        s.adjoinRootEval (singleLabelPolynomial_monic R N) (singleLabelEquiv R N hN z) := by
  let := singleLabelCoalgebra R N hN σ
  have := singleLabelCoalgebra_isFrobenius R N hN σ
  rw [barNatanEval_apply, singleLabelCoalgebra_counit, singleLabelSphereTrace_apply, map_mul,
    map_pow, singleLabelEquiv_handleElem]
  simp [adjoinRootEval_apply, _root_.smul_pow, mul_assoc, -AdjoinRoot.smul_mk]

/-! ### Rank two -/

private theorem singleLabelPolynomial_two_eq_add :
    singleLabelPolynomial R 2 =
      X ^ 2 + C (-MvPolynomial.X 0) * X + C (MvPolynomial.X 1) := by
  rw [singleLabelPolynomial_two, map_neg]
  ring

/-- At rank two the undecorated one-labelled surfaces of even genus evaluate to zero. -/
theorem adjoinRootEval_singleLabelPolynomial_two_one_of_even {n : ℕ} (hn : Even n) :
    (orientable n).adjoinRootEval (singleLabelPolynomial_monic R 2) 1 = 0 :=
  adjoinRootEval_quadratic_one_of_even hn _ (singleLabelPolynomial_two_eq_add R)

/-- At rank two the undecorated one-labelled surface of odd genus `n` evaluates to
`2 (e₁² - 4e₂)^((n-1)/2)`. -/
theorem adjoinRootEval_singleLabelPolynomial_two_one_of_odd {n : ℕ} (hn : Odd n) :
    (orientable n).adjoinRootEval (singleLabelPolynomial_monic R 2) 1 =
      2 * (MvPolynomial.X 0 ^ 2 - 4 * MvPolynomial.X 1) ^ (n / 2) := by
  rw [adjoinRootEval_quadratic_one_of_odd hn _ (singleLabelPolynomial_two_eq_add R), neg_sq]

end CircleAlgebra

end TauCeti
