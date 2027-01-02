/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Basic
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Equiv
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension

/-!
# Descent for scalars of a Clifford algebra

Let `q` be a quadratic form on `R^n` and let `S` be a commutative `R`-algebra with `R → S`
injective, for example a faithfully flat one. An element of `C(q)` whose image in `C(q_S)` is a
scalar is itself a scalar
(`CliffordAlgebra.exists_eq_algebraMap_of_baseChangeHom_eq_algebraMap`). Nothing is assumed of `q`
or of `2`, and `S` need not be flat: `C(q)` is free and its scalars are a direct summand.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.2, for Clifford algebras of quadratic
  spaces over a ring.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

variable {R : Type*} [CommRing R]

/-- Being a scalar of the Clifford algebra descends along an algebra `S` with `R → S` injective. -/
theorem exists_eq_algebraMap_of_baseChangeHom_eq_algebraMap {n : Type*} [Fintype n] [LinearOrder n]
    {q : QuadraticForm R (n → R)} (S : Type*) [CommRing S] [Algebra R S]
    [FaithfulSMul R S] {x : CliffordAlgebra q}
    (h : ∃ s, baseChangeHom q S x = algebraMap S _ s) :
    ∃ r, x = algebraMap R (CliffordAlgebra q) r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨f, hf⟩ := exists_leftInverse_algebraMap_of_projective q
  have h1 : (1 : S) ⊗ₜ[R] x = s ⊗ₜ[R] (1 : CliffordAlgebra q) := by
    rw [← baseChangeFormEquiv_symm_baseChangeHom, hs, AlgEquiv.commutes,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  -- the linear retraction `f` of the scalars recovers `s` as the image of `f x`
  have h2 : algebraMap R S (f x) = s := by
    have := congrArg (TensorProduct.rid R S ∘ f.lTensor S) h1
    have h1' : f 1 = 1 := by simpa using hf 1
    simpa [h1', Algebra.smul_def] using this
  refine ⟨f x, Module.Flat.tensorProduct_mk_injective (R := R) (S := S) (M := CliffordAlgebra q) ?_⟩
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, h1, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, h2, mul_one]

end CliffordAlgebra
