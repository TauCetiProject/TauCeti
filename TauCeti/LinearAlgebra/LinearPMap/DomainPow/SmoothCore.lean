/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

/-!
# The smooth core of a partial endomorphism

The smooth core is the submodule of vectors to which the operator can be applied arbitrarily
many times. The restriction to this submodule is an everywhere-defined linear endomorphism.
For a Dirac operator this is the underlying module of smooth vectors in the finiteness
condition of Connes' reconstruction theorem.

## References

* A. Connes, *On the spectral characterization of manifolds*, §2,
  [arXiv:0810.2088v1](https://arxiv.org/abs/0810.2088v1).
-/

public section

namespace LinearPMap

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The smooth core is the intersection of the domains of all natural powers of `A`. -/
def smoothCore (A : E →ₗ.[R] E) : Submodule R E :=
  ⨅ n : ℕ, A.domainPow n

/-- A vector is in the smooth core if it belongs to each iterated domain. -/
@[simp]
theorem mem_smoothCore {A : E →ₗ.[R] E} {x : E} :
    x ∈ A.smoothCore ↔ ∀ n, x ∈ A.domainPow n :=
  Submodule.mem_iInf _

/-- The smooth core is contained in every iterated domain. -/
theorem smoothCore_le_domainPow (A : E →ₗ.[R] E) (n : ℕ) :
    A.smoothCore ≤ A.domainPow n :=
  iInf_le _ n

/-- The operator is defined on the whole smooth core. -/
theorem smoothCore_le_domain (A : E →ₗ.[R] E) : A.smoothCore ≤ A.domain := by
  simpa only [domainPow_one] using A.smoothCore_le_domainPow 1

/-- The operator preserves its smooth core. -/
theorem isInvariant_smoothCore (A : E →ₗ.[R] E) : A.IsInvariant A.smoothCore :=
  A.isInvariant_iInf_domainPow

/-- Restrict the operator to an everywhere-defined linear endomorphism of its smooth core. -/
def smoothCoreRestrict (A : E →ₗ.[R] E) : A.smoothCore →ₗ[R] A.smoothCore :=
  (A.toFun.comp (Submodule.inclusion A.smoothCore_le_domain)).codRestrict A.smoothCore
    fun x ↦ A.isInvariant_smoothCore.apply_mem ⟨x, A.smoothCore_le_domain x.property⟩ x.property

/-- The endomorphism of the smooth core acts by the original partial map. -/
@[simp]
theorem coe_smoothCoreRestrict_apply (A : E →ₗ.[R] E) (x : A.smoothCore) :
    (A.smoothCoreRestrict x : E) = A ⟨x, A.smoothCore_le_domain x.property⟩ :=
  (rfl)

/-- An invariant submodule contained in the domain is contained in the smooth core. -/
theorem IsInvariant.le_smoothCore {A : E →ₗ.[R] E} {U : Submodule R E}
    (hU : A.IsInvariant U) (hdom : U ≤ A.domain) : U ≤ A.smoothCore := by
  intro x hx
  rw [mem_smoothCore]
  intro n
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    exact mem_domainPow_succ.2 ⟨hdom hx, ih (hU.apply_mem ⟨x, hdom hx⟩ hx)⟩

end LinearPMap
