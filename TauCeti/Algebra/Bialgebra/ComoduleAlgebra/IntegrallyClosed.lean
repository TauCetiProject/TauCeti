/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Invariants of a normal affine scheme are normal

Let `H` be a bialgebra over a commutative semiring `R`, flat as an `R`-module, and let `A` be a
commutative `H`-comodule algebra: an action of the affine monoid scheme
`G = Spec H` on the affine scheme `X = Spec A`. A quotient of invariant functions which
lies in `A` is itself invariant (`TauCeti.ComoduleAlgebra.mem_coinvariants_of_mul_mem`, stated for
any comodule algebra `A`, not necessarily commutative): if `b` and `a * b` are invariant and right
multiplication by `b` is injective, then `a` is invariant, because this multiplication is a morphism
of comodules, and injective ones reflect invariance by flatness of `H`.

Consequently, if `A` is an integrally closed domain, so is the ring of invariants `A^{co H}`
(`TauCeti.ComoduleAlgebra.isIntegrallyClosed_coinvariants`): if a nonzero invariant divides an
invariant in `A`, the quotient is invariant, so
`TauCeti.IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd` applies. Geometrically, the affine
quotient `X // G` of a normal integral affine scheme is normal. No reductivity hypothesis is needed.
Over a field every `H` is flat.

## Main results

* `TauCeti.ComoduleAlgebra.mem_coinvariants_of_mul_mem`: invariants are closed under division
  inside `A`.
* `TauCeti.ComoduleAlgebra.isIntegrallyClosed_coinvariants`: the invariants of an integrally closed
  domain are integrally closed.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §2.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

section Semiring

variable {R : Type*} {H : Type*} {A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Module.Flat R H] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- **Invariants are closed under division inside `A`**, for a flat bialgebra `H`: if `b` and
`a * b` are invariant and right multiplication by `b` is injective, then `a` is invariant. -/
theorem mem_coinvariants_of_mul_mem {a b : A} (hb : b ∈ coinvariants R H A)
    (hb0 : IsRightRegular b) (hab : a * b ∈ coinvariants R H A) :
    a ∈ coinvariants R H A := by
  rw [mem_coinvariants_iff_mem_fixedSubcomodule] at hab ⊢
  exact ((mulRightHom b hb).mem_fixedSubcomodule_iff_of_injective
    (fun _ _ h ↦ hb0 (by simpa only [mulRightHom_apply] using h)) a).1 (by rwa [mulRightHom_apply])

end Semiring

variable {R : Type*} {H : Type*} {A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Module.Flat R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- **The invariants of an integrally closed domain are integrally closed**: the affine quotient
of a normal integral affine scheme by a flat affine monoid scheme is normal. -/
theorem isIntegrallyClosed_coinvariants [IsDomain A] [IsIntegrallyClosed A] :
    IsIntegrallyClosed (coinvariants R H A) := by
  refine IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd (A := A)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ Subtype.val_injective)
    fun {a b} hb ⟨c, hc⟩ ↦ ?_
  rw [Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply] at hc
  have hb0 : (b : A) ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hcB : c ∈ coinvariants R H A :=
    mem_coinvariants_of_mul_mem b.property (IsRegular.of_ne_zero hb0).right
      (by rw [mul_comm, ← hc]; exact a.property)
  exact ⟨⟨c, hcB⟩, Subtype.ext hc⟩

end TauCeti.ComoduleAlgebra
