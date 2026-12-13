/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

/-!
# Based charts in the opposite algebra

In the opposite algebra an alternating chart has the same normalized monomials with the
negated form. This uses the centrality of the scalars and the linear equivalence of the
underlying modules.
-/

public section

namespace TauCeti.BasedChart

open MulOpposite

variable {R L B : Type*} [CommSemiring R] [AddCommGroup L] [Semiring B] [Algebra R B]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

/-- A chart with alternating form in the opposite algebra, obtained by negating the form and
taking the opposite of every normalized monomial. -/
def op (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) : BasedChart u (-Λ) Bᵐᵒᵖ where
  monomial a := Units.opEquiv.symm (MulOpposite.op (M.monomial a))
  monomial_zero := by simp
  monomial_mul a b := by
    apply Units.ext
    apply unop_injective
    simp only [Units.val_mul, Units.coe_opEquiv_symm, unop_mul, unop_op, Units.coe_map]
    rw [M.val_monomial_mul, Algebra.smul_def, ← hΛ.neg_eq a b, add_comm b a]
    exact Algebra.commutes _ _
  linearIndependent := by
    simpa only [Units.coe_opEquiv_symm, unop_op, Function.comp_def,
      coe_opLinearEquiv_toLinearMap] using
      M.linearIndependent.map_injOn (opLinearEquiv R : B ≃ₗ[R] Bᵐᵒᵖ).toLinearMap
        (opLinearEquiv R).injective.injOn

@[simp]
theorem op_monomial (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) (a : L) :
    (M.op hΛ).monomial a = Units.opEquiv.symm (MulOpposite.op (M.monomial a)) := (rfl)

/-- Taking the opposite chart transports the subalgebra on any set of exponents. -/
@[simp]
theorem subalgebra_op (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) {S : Type*} [SetLike S L] (N : S) :
    (M.op hΛ).subalgebra N = (M.subalgebra N).op := by
  rw [subalgebra_eq_adjoin, subalgebra_eq_adjoin, Subalgebra.op_adjoin,
    ← MulOpposite.opEquiv_symm_apply, ← Equiv.image_eq_preimage_symm, MulOpposite.opEquiv_apply,
    Set.image_image]
  simp only [op_monomial, Units.coe_opEquiv_symm, unop_op]

end TauCeti.BasedChart
