/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial evaluation over products

Polynomial evaluation commutes with projection to each coordinate of a product of
semirings. This lets coordinatewise arguments use `Polynomial.eval_map_apply`
without folding function application back into a ring homomorphism. For a finite product,
`piEquiv_apply` and `coeff_piEquiv_symm` describe the polynomial/Pi equivalence in both directions.
-/

public section

namespace Polynomial

/-- Evaluating a polynomial over a product commutes with projection to a coordinate. -/
@[simp] theorem eval_map_evalRingHom {ι : Type*} {R : ι → Type*}
    [∀ i, Semiring (R i)] (p : (∀ i, R i)[X]) (x : ∀ i, R i) (i : ι) :
    (p.map (Pi.evalRingHom R i)).eval (x i) = p.eval x i := by
  simpa only [Pi.evalRingHom_apply] using p.eval_map_apply (Pi.evalRingHom R i) x

/-- The polynomial/Pi equivalence projects the coefficients to each coordinate. -/
@[simp] theorem piEquiv_apply {ι : Type*} [Finite ι] (R : ι → Type*)
    [∀ i, Semiring (R i)] (p : Polynomial (∀ i, R i)) (i : ι) :
    piEquiv R p i = p.map (Pi.evalRingHom R i) := by
  unfold piEquiv
  -- The unfolded bijectivity proof is a conjunction, so ofBijective_apply does not match
  -- at rewrite transparency. Expose the underlying homomorphism to project its coordinate.
  change (RingHom.pi fun i => mapRingHom (Pi.evalRingHom R i)) p i = _
  simp only [RingHom.pi_apply, coe_mapRingHom]

/-- A coefficient of the polynomial assembled from a finite family is computed coordinatewise. -/
@[simp] theorem coeff_piEquiv_symm {ι : Type*} [Finite ι] (R : ι → Type*)
    [∀ i, Semiring (R i)] (p : ∀ i, Polynomial (R i)) (m : ℕ) (i : ι) :
    ((piEquiv R).symm p).coeff m i = (p i).coeff m := by
  simpa only [piEquiv_apply, coeff_map, Pi.evalRingHom_apply] using
    congrArg (fun q : ∀ i, Polynomial (R i) => (q i).coeff m)
      ((piEquiv R).apply_symm_apply p)

end Polynomial

/-- A submodule containing all powers of a function contains every polynomial in it. -/
theorem Submodule.eval_comp_mem_of_pow_mem {R X : Type*} [Semiring R]
    (M : Submodule R (X → R)) {f : X → R} (hf : ∀ n : ℕ, (fun x => f x ^ n) ∈ M)
    (p : Polynomial R) : (fun x => p.eval (f x)) ∈ M := by
  have hp : (fun x => p.eval (f x)) =
      ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • (fun x => f x ^ n) := by
    funext x
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hp]
  exact M.sum_smul_mem _ fun n _ => hf n
