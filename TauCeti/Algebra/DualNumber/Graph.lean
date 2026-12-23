/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.DualNumber.TensorProduct
import TauCeti.Algebra.DualNumber.Kernel

/-!
# Dual-number graph evaluation

The ring map associated to a dual-number point extends evaluation of the coefficient
algebra and fixes the infinitesimal. Its kernel is principal when the kernel of the
reduced evaluation is principal.
-/

public section

open DualNumber TrivSqZeroExt TauCeti

namespace AlgHom

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The section-ring map of the graph in dual-number coordinates. -/
noncomputable def dualNumberGraphAlgHom (φ : A →ₐ[R] R[ε]) : A[ε] →ₐ[R] R[ε] :=
  (Algebra.TensorProduct.productMap (AlgHom.id R R[ε]) φ).comp
    (tensorDualNumberAlgEquiv (R := R) (A := A)).symm.toAlgHom

/-- Graph evaluation in tensor coordinates composes the product map with the inverse chart. -/
theorem dualNumberGraphAlgHom_def (φ : A →ₐ[R] R[ε]) :
    φ.dualNumberGraphAlgHom =
      (Algebra.TensorProduct.productMap (AlgHom.id R R[ε]) φ).comp
        (tensorDualNumberAlgEquiv (R := R) (A := A)).symm.toAlgHom := by
  simp only [dualNumberGraphAlgHom]

/-- The graph evaluates a constant section at the given deformed point. -/
@[simp]
theorem dualNumberGraphAlgHom_inl (φ : A →ₐ[R] R[ε]) (a : A) :
    φ.dualNumberGraphAlgHom (inl a) = φ a := by
  simp only [dualNumberGraphAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    tensorDualNumberAlgEquiv_symm_inl,
    Algebra.TensorProduct.productMap_right_apply]

/-- The graph fixes the infinitesimal from the parameter scheme. -/
@[simp]
theorem dualNumberGraphAlgHom_eps (φ : A →ₐ[R] R[ε]) :
    φ.dualNumberGraphAlgHom ε = ε := by
  simp [dualNumberGraphAlgHom]

end Semiring

/-- If the reduction of a dual-number point vanishes precisely on `(t)`, the affine
graph is cut out by `t - ε λ`, where `λ` is the infinitesimal value of `t`. -/
theorem ker_dualNumberGraphAlgHom_eq_span_singleton
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (φ : A →ₐ[R] R[ε]) {t : A}
    (ht : RingHom.ker ((fstHom R R R : R[ε] →+* R).comp φ.toRingHom) = Ideal.span {t}) :
    RingHom.ker φ.dualNumberGraphAlgHom.toRingHom =
      Ideal.span {inl t - inr (algebraMap R A (φ t).snd)} := by
  refine φ.dualNumberGraphAlgHom.toRingHom.ker_eq_span_singleton_of_ker_scalar_eq_span_singleton
    φ.dualNumberGraphAlgHom_eps ?_ ht ?_
  · intro a
    simp only [dualNumberGraphAlgHom_inl, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, fstHom_apply]
  · simpa only [algebraMap_eq_inl, fst_inl, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, dualNumberGraphAlgHom_inl, fstHom_apply]
      using congrArg TrivSqZeroExt.fst (φ.commutes (φ t).snd)

end AlgHom
