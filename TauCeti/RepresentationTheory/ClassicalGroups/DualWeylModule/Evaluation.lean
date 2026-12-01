/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis
import TauCeti.RingTheory.MvPolynomial.Evaluation.Span

/-!
# Spanning a Weyl module by evaluations

In the basis dual to the standard bideterminant basis, an evaluation vector has coordinates
obtained by evaluating each standard bideterminant on the same matrix. These vectors span even
if each entry is restricted to an infinite subset of the field and a polynomial nonvanishing
condition is imposed. In particular, complex arrays with entries that are roots of unity can
be used to test linear maps on the Weyl module.

## Main definitions

* `TauCeti.DualWeylModule.evalVector μ hμ y`: the values of the standard bideterminants at a matrix
  `y`.

## Main results

* `TauCeti.DualWeylModule.evalVector_map`: base change of evaluation vectors.
* `TauCeti.DualWeylModule.span_range_evalVector_eq_top`: evaluations on a box with infinite sides
  span.

The evaluation criterion is the field case of `New.GL.ext_weylEval` in
[lsernau/grh-lean][short-proof], using the standard bideterminant basis.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/WeylKernel.lean
-/

public section

open MvPolynomial Set

namespace TauCeti.DualWeylModule

section EvalVector

variable {R : Type*} [CommRing R] {N n : ℕ} (μ : YoungDiagram)

/-- The **evaluation vector** of a matrix `y` with `n ≥ μ.colLen 0` columns: the values at `y` of
the standard bideterminants of the tableaux of shape `μ` in `N` letters. -/
noncomputable def evalVector (hμ : μ.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R) :
    BoundedSSYT N μ → R :=
  fun U => eval (fun p => y p.1 p.2) (bideterminant R μ hμ (ssytFilling U))

@[simp]
theorem evalVector_apply (hμ : μ.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R)
    (U : BoundedSSYT N μ) :
    evalVector μ hμ y U = eval (fun p => y p.1 p.2) (bideterminant R μ hμ (ssytFilling U)) :=
  (rfl)

/-- **Base change of evaluation vectors.** The evaluation vector of the image of `y` under a
homomorphism of commutative rings `φ : R → S` is the image of the evaluation vector of `y`. -/
theorem evalVector_map {S : Type*} [CommRing S] (hμ : μ.colLen 0 ≤ n) (φ : R →+* S)
    (y : Matrix (Fin N) (Fin n) R) :
    evalVector μ hμ (y.map φ) = φ ∘ evalVector μ hμ y := by
  have hy : (fun p : Fin N × Fin n ↦ y.map φ p.1 p.2) = φ ∘ fun p ↦ y p.1 p.2 :=
    funext fun _ ↦ Matrix.map_apply
  funext U
  rw [Function.comp_apply, evalVector_apply, evalVector_apply, ← map_bideterminant R φ, eval_map,
    eval₂_comp, hy]

end EvalVector

/-- Evaluation vectors of the matrices in a box with infinite sides span the Weyl module in dual
basis coordinates. The matrices can be restricted to the complement of
the zero locus of a nonzero polynomial, for example a product of specified minors. -/
theorem span_range_evalVector_eq_top {K : Type*} [Field K] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) {s : Fin N × Fin n → Set K}
    (hs : ∀ i, (s i).Infinite) {g : MvPolynomial (Fin N × Fin n) K} (hg : g ≠ 0) :
    Submodule.span K (Set.range fun x : {x ∈ pi univ s | eval x g ≠ 0} ↦
      evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) = ⊤ := by
  have hv : (fun x : {x ∈ pi univ s | eval x g ≠ 0} ↦
      evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) =
        fun x U ↦ eval x.val (bideterminant K μ hμ (ssytFilling U)) := by
    funext x U
    simp only [evalVector_apply, Matrix.of_apply, Prod.mk.eta]
  rw [hv]
  exact (span_range_eval_eq_top_iff _ hs hg).2
    (linearIndependent_bideterminant_ssytFilling K N μ hμ)

end TauCeti.DualWeylModule
