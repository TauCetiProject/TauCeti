/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Peirce
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Jordan.Spectral.Basic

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

The coefficient along that line of the projection to the Peirce `1`-space is a linear functional
`TauCeti.Jordan.primitiveCoord`, with `primitiveCoord K hp x • p = peirceOne K p x`.

Together, `TauCeti.Jordan.isPrimitiveIdempotent_iff_peirceSpace_one_eq_span` characterizes the
primitive idempotents of such an algebra as the nonzero elements `c` with `J_1(c) = K c`. The
ambient algebra need not have a unit.

Hence two primitive idempotents `p` and `q` compress each other to multiples of themselves. The
fundamental formula shows that the two multiples are the same: `P(p) q = t • p` and
`P(q) p = t • q` for one scalar `t`, where `P` is the quadratic representation
(`TauCeti.IsPrimitiveIdempotent.exists_quadratic_apply_eq_smul`).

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
  refine ⟨.of_map (NonUnitalSubsemiringClass.subtype (peirceOneSubalgebra R hc))
    Subtype.val_injective, fun hd ↦ ?_⟩
  have hdd : IsIdempotentElem (d : J) :=
    hd.isIdempotentElem.map (NonUnitalSubsemiringClass.subtype (peirceOneSubalgebra R hc))
  refine isPrimitiveIdempotent_of_eq_zero_or_eq hdd (by simpa using hd.ne_zero) fun q hq hdq _ ↦ ?_
  lift q to peirceOneSubalgebra R hc using (mem_peirceOneSubalgebra hc).mpr <|
    hdd.mul_eq_self_of_mul_eq_self (isSMulRegular_two R J)
      ((mem_peirceOneSubalgebra hc).mp d.property) hdq
  have hdq' : d * q = q := Subtype.ext (by rw [NonUnitalSubalgebra.coe_mul, hdq])
  have hqq : q * q = q := Subtype.ext (by rw [NonUnitalSubalgebra.coe_mul, hq.eq])
  simpa using hd.eq_zero_or_eq hqq hdq' ((mul_comm q d).trans hdq')

/-- In a commutative Jordan algebra over a commutative ring `R` with `2` invertible, a nonzero
idempotent `c` is primitive iff the only idempotents of `peirceOneSubalgebra R hc` are `0` and
`1`. -/
theorem _root_.IsIdempotentElem.isPrimitiveIdempotent_iff_forall_peirceOneSubalgebra {c : J}
    (hc : IsIdempotentElem c) (hc0 : c ≠ 0) :
    IsPrimitiveIdempotent c ↔
      ∀ d : peirceOneSubalgebra R hc, IsIdempotentElem d → d = 0 ∨ d = 1 := by
  have : Nontrivial (peirceOneSubalgebra R hc) :=
    ⟨1, 0, fun h ↦ hc0 (by
      rw [← coe_one_peirceOneSubalgebra (R := R) hc, h, NonUnitalSubalgebra.coe_zero])⟩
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

/-- Two primitive idempotents `p` and `q` compress each other to the same multiple:
`P(p) q = t • p` and `P(q) p = t • q` for a single scalar `t`. -/
theorem IsPrimitiveIdempotent.exists_quadratic_apply_eq_smul (K : Type*) [Field K]
    [IsRealClosed K] {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] {p q : J}
    (hp : IsPrimitiveIdempotent p) (hq : IsPrimitiveIdempotent q) :
    ∃ t : K, quadratic K p q = t • p ∧ quadratic K q p = t • q := by
  have := IsScalarTower.of_commMagma K J
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have coord {x : J} (hx : IsPrimitiveIdempotent x) (y : J) : ∃ t : K, quadratic K x y = t • x := by
    have h := peirceOne_mem_peirceSpace (R := K) hx.isIdempotentElem.eq y
    rw [hx.peirceSpace_one_eq_span K, Submodule.mem_span_singleton] at h
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [ht, quadratic_apply, hx.isIdempotentElem.eq, peirceOne_apply]⟩
  -- The fundamental formula for `P(P(x) y)`, evaluated at `x`.
  have key {x y : J} (hx : IsPrimitiveIdempotent x) {a b : K} (ha : quadratic K x y = a • x)
      (hb : quadratic K y x = b • y) : a * a = b * a := by
    have hx' : quadratic K x x = x := by
      rw [quadratic_apply, hx.isIdempotentElem.eq, hx.isIdempotentElem.eq, two_smul,
        add_sub_cancel_left]
    have h := LinearMap.congr_fun (fundamentalFormula K (isSMulRegular_two K J) x y) x
    rw [ha, quadratic_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hx', hb, map_smul, ha, smul_smul, sq] at h
    exact smul_left_injective K hx.ne_zero h
  obtain ⟨a, ha⟩ := coord hp q
  obtain ⟨b, hb⟩ := coord hq p
  obtain rfl : a = b := by
    by_cases h : a = 0
    · have h' := key hq hb ha
      rw [h, zero_mul, mul_self_eq_zero] at h'
      exact h.trans h'.symm
    · exact mul_right_cancel₀ h (key hp ha hb)
  exact ⟨a, ha, hb⟩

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

/-! ### The coordinate along a primitive idempotent -/

section PrimitiveCoord

variable (K : Type*) [Field K] [IsRealClosed K] {J : Type*} [NonUnitalNonAssocCommRing J]
  [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]
  {p x : J}

private theorem peirceOne_mem_span_singleton (hp : IsPrimitiveIdempotent p) (x : J) :
    peirceOne K p x ∈ K ∙ p := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [← hp.peirceSpace_one_eq_span K]
  exact peirceOne_mem_peirceSpace hp.isIdempotentElem.eq x

/-- The coordinate functional along a primitive idempotent `p` of a finite-dimensional formally
real Jordan algebra over a real closed field. Its value at `x` is the scalar `t` such that the
projection of `x` to the Peirce `1`-space of `p` is `t • p`. -/
noncomputable def primitiveCoord (hp : IsPrimitiveIdempotent p) : J →ₗ[K] K :=
  (LinearEquiv.coord K J p hp.ne_zero).toLinearMap ∘ₗ
    (peirceOne K p).codRestrict (K ∙ p) (peirceOne_mem_span_singleton K hp)

/-- The coordinate along `p` is characterized by `primitiveCoord K hp x • p = peirceOne K p x`. -/
theorem primitiveCoord_smul_eq_peirceOne (hp : IsPrimitiveIdempotent p) (x : J) :
    primitiveCoord K hp x • p = peirceOne K p x := by
  rw [primitiveCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coord_apply_smul, LinearMap.codRestrict_apply]

/-- The coordinate of `p` along itself is `1`. -/
@[simp]
theorem primitiveCoord_self (hp : IsPrimitiveIdempotent p) : primitiveCoord K hp p = 1 := by
  apply smul_left_injective K hp.ne_zero
  dsimp only
  rw [primitiveCoord_smul_eq_peirceOne, one_smul]
  exact peirceOne_of_mem_peirceSpace_one
    (mem_peirceSpace.mpr (by rw [one_smul, hp.isIdempotentElem.eq]))

/-- The coordinate along `p` vanishes on the Peirce `0`-space of `p`. -/
theorem primitiveCoord_of_mem_peirceSpace_zero (hp : IsPrimitiveIdempotent p)
    (hx : x ∈ peirceSpace K p 0) : primitiveCoord K hp x = 0 := by
  apply smul_left_injective K hp.ne_zero
  dsimp only
  rw [primitiveCoord_smul_eq_peirceOne, zero_smul, peirceOne_of_mem_peirceSpace_zero hx]

/-- The coordinate along `p` vanishes on the Peirce half-space of `p`. -/
theorem primitiveCoord_of_mem_peirceSpace_invOf_two [Invertible (2 : K)]
    (hp : IsPrimitiveIdempotent p) (hx : x ∈ peirceSpace K p ⅟(2 : K)) :
    primitiveCoord K hp x = 0 := by
  apply smul_left_injective K hp.ne_zero
  dsimp only
  rw [primitiveCoord_smul_eq_peirceOne, zero_smul, peirceOne_of_mem_peirceSpace_invOf_two hx]

end PrimitiveCoord

end Jordan

end TauCeti
