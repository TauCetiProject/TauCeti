/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Peirce
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Jordan.Spectral

/-!
# Primitive idempotents and their Peirce spaces

A nonzero idempotent `c` whose Peirce `1`-space is the line through `c` is primitive
(`TauCeti.Jordan.isPrimitiveIdempotent_of_peirceSpace_one_eq_span`): an idempotent fixed by `c`
is then a scalar multiple `t • c` with `t² = t`, so it is `0` or `c`. This direction needs no
Jordan identity: only commutativity, and scalars without zero divisors acting without torsion.

When `2` is invertible, a nonzero idempotent `c` of a commutative Jordan algebra is primitive
exactly when its Peirce subalgebra has only the idempotents `0` and `1`
(`IsIdempotentElem.isPrimitiveIdempotent_iff_forall_peirceOneSubalgebra`), and an element of the
Peirce subalgebra of any idempotent is primitive there exactly when it is primitive in `J`
(`TauCeti.isPrimitiveIdempotent_coe_peirceOneSubalgebra_iff`).

Conversely, in a finite-dimensional formally real Jordan algebra over a real closed field, the
Peirce `1`-space of a primitive idempotent `c` is the line through `c`
(`TauCeti.IsPrimitiveIdempotent.peirceSpace_one_eq_span`). The Peirce `1`-space is again a
finite-dimensional formally real Jordan algebra, with unit `c`
(`TauCeti.Jordan.peirceOneSubalgebra`), and primitivity of `c` says that `0` and `c` are its only
idempotents. By the spectral theorem every one of its elements is then a multiple of `c`
(`TauCeti.Jordan.span_singleton_one_eq_top_of_forall_isIdempotentElem`).

Together, `TauCeti.Jordan.isPrimitiveIdempotent_iff_peirceSpace_one_eq_span` characterizes the
primitive idempotents of such an algebra as the nonzero elements `c` with `J_1(c) = K c`. The
ambient algebra need not have a unit.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1 and Section IV.1.
-/

public section

namespace TauCeti

namespace Jordan

/-- A nonzero element whose Peirce `1`-space is the line it spans is a primitive idempotent. -/
theorem isPrimitiveIdempotent_of_peirceSpace_one_eq_span {R J : Type*} [CommRing R]
    [IsCancelMulZero R] [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J]
    [Module.IsTorsionFree R J] {c : J} (hc0 : c ≠ 0) (h : peirceSpace R c 1 = R ∙ c) :
    IsPrimitiveIdempotent c := by
  have := IsScalarTower.of_commMagma R J
  have hc : c * c = c := by
    simpa only [mem_peirceSpace, one_smul] using h.ge (Submodule.mem_span_singleton_self c)
  refine isPrimitiveIdempotent_of_eq_zero_or_eq hc hc0 fun f hf hcf _ ↦ ?_
  have hf1 : f ∈ peirceSpace R c 1 := by rwa [mem_peirceSpace, one_smul]
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (h.le hf1)
  have ht : IsIdempotentElem t := smul_left_injective R hc0 <| by
    simpa only [smul_mul_smul_comm, hc, smul_smul] using hf.eq
  rcases ht.eq_zero_or_one with rfl | rfl
  · exact .inl (zero_smul R c)
  · exact .inr (one_smul R c)

section Subalgebra

variable {R J : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J]

/-- In a commutative Jordan algebra over a commutative ring `R` with `2` invertible, for any
idempotent `c`, an element of `peirceOneSubalgebra R hc` is primitive there iff it is primitive
in the ambient algebra. -/
@[simp]
theorem _root_.TauCeti.isPrimitiveIdempotent_coe_peirceOneSubalgebra_iff {c : J}
    {hc : IsIdempotentElem c} {d : peirceOneSubalgebra R hc} :
    IsPrimitiveIdempotent (d : J) ↔ IsPrimitiveIdempotent d := by
  constructor
  · intro hd
    refine isPrimitiveIdempotent_of_eq_zero_or_eq (Subtype.ext hd.isIdempotentElem.eq)
      (fun h ↦ hd.ne_zero (congrArg Subtype.val h)) fun q hq hdq _ ↦ ?_
    exact (hd.eq_zero_or_eq (congrArg Subtype.val hq.eq) (congrArg Subtype.val hdq)
      (congrArg Subtype.val ((mul_comm _ _).trans hdq))).imp Subtype.ext Subtype.ext
  · intro hd
    refine isPrimitiveIdempotent_of_eq_zero_or_eq (congrArg Subtype.val hd.isIdempotentElem.eq)
      (fun h ↦ hd.ne_zero (Subtype.ext h)) fun q hq hdq _ ↦ ?_
    have hcq : c * q = q :=
      IsIdempotentElem.mul_eq_self_of_mul_eq_self
        (congrArg Subtype.val hd.isIdempotentElem.eq) (isSMulRegular_two R J)
        ((mem_peirceOneSubalgebra hc).mp d.property) hdq
    exact (hd.eq_zero_or_eq (f := ⟨q, (mem_peirceOneSubalgebra hc).mpr hcq⟩)
      (Subtype.ext hq.eq) (Subtype.ext hdq) (Subtype.ext ((mul_comm _ _).trans hdq))).imp
      (congrArg Subtype.val) (congrArg Subtype.val)

/-- In a commutative Jordan algebra over a commutative ring `R` with `2` invertible, a nonzero
idempotent `c` is primitive iff the only idempotents of `peirceOneSubalgebra R hc` are `0` and
`1`. -/
theorem _root_.IsIdempotentElem.isPrimitiveIdempotent_iff_forall_peirceOneSubalgebra {c : J}
    (hc : IsIdempotentElem c) (hc0 : c ≠ 0) :
    IsPrimitiveIdempotent c ↔
      ∀ d : peirceOneSubalgebra R hc, IsIdempotentElem d → d = 0 ∨ d = 1 := by
  have : Nontrivial (peirceOneSubalgebra R hc) :=
    ⟨1, 0, fun h ↦ hc0 ((coe_one_peirceOneSubalgebra hc).symm.trans (congrArg Subtype.val h))⟩
  rw [← isPrimitiveIdempotent_one_iff, ← isPrimitiveIdempotent_coe_peirceOneSubalgebra_iff,
    coe_one_peirceOneSubalgebra]

end Subalgebra

end Jordan

open Jordan

/-- In a finite-dimensional formally real Jordan algebra over a real closed field, the Peirce
`1`-space of a primitive idempotent `c` is the line through `c`. -/
theorem IsPrimitiveIdempotent.peirceSpace_one_eq_span (K : Type*) [Field K] [IsRealClosed K]
    {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] {c : J}
    (hc : IsPrimitiveIdempotent c) : peirceSpace K c 1 = K ∙ c := by
  have hci := hc.isIdempotentElem
  -- The Peirce subalgebra has unit `c`, so primitivity says it has no idempotents but `0`, `1`.
  have htop := span_singleton_one_eq_top_of_forall_isIdempotentElem K
    (hci.isPrimitiveIdempotent_iff_forall_peirceOneSubalgebra (R := K) hc.ne_zero |>.mp hc)
  refine le_antisymm (fun y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · rw [← toSubmodule_peirceOneSubalgebra hci, NonUnitalSubalgebra.mem_toSubmodule] at hy
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (htop.ge (Submodule.mem_top (x := ⟨y, hy⟩)))
    exact Submodule.mem_span_singleton.mpr ⟨t, by
      simpa only [NonUnitalSubalgebra.coe_smul, coe_one_peirceOneSubalgebra] using
        congrArg Subtype.val ht⟩
  · simpa only [mem_peirceSpace, one_smul] using hci.eq

namespace Jordan

/-- **Primitive idempotents and their Peirce spaces.** In a finite-dimensional formally real
Jordan algebra over a real closed field, an element `c` is a primitive idempotent exactly when it
is nonzero and its Peirce `1`-space is the line through `c`. -/
theorem isPrimitiveIdempotent_iff_peirceSpace_one_eq_span (K : Type*) [Field K] [IsRealClosed K]
    {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] {c : J} :
    IsPrimitiveIdempotent c ↔ c ≠ 0 ∧ peirceSpace K c 1 = K ∙ c :=
  ⟨fun hc ↦ ⟨hc.ne_zero, hc.peirceSpace_one_eq_span K⟩,
    fun ⟨hc0, h⟩ ↦ isPrimitiveIdempotent_of_peirceSpace_one_eq_span hc0 h⟩

end Jordan

end TauCeti
