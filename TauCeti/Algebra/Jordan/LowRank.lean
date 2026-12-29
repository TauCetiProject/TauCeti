/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Algebra.Jordan.Frame.Basic
public import TauCeti.Algebra.Jordan.Frame.Peirce
public import TauCeti.Algebra.Jordan.SpinFactor
public import TauCeti.Algebra.Jordan.TraceForm
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Jordan.Primitive
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Classification of rank-one and rank-two Euclidean Jordan algebras

For finite-dimensional formally real unital commutative Jordan algebras over a real closed field
`K`, we construct explicit models from frames of size one and two.

* **Rank one:** `1 : J` is primitive if and only if `J` admits a `Fin 1` Jordan frame
  (`isPrimitiveIdempotent_one_iff_exists_isJordanFrame`), in which case
  `TauCeti.Jordan.rankOneEquiv` (and `TauCeti.Jordan.rankOneEquivOfFrame`) is an explicit unital
  Jordan isomorphism `J ≃ₗ[K] K` inverse to `t ↦ t • 1`.
* **Coordinate functionals:** For any primitive idempotent `p`, `TauCeti.Jordan.primitiveCoord` is
  the linear functional `J →ₗ[K] K` satisfying `primitiveCoord K hp x • p = peirceOne K p x`.
* **Rank two:** If `c : Fin 2 → J` is a Jordan frame over a real closed field `K`, then
  `mulTrace K (c 0) = mulTrace K (c 1)` (`mulTrace_frameTwo_eq`), and when `2` is invertible every
  `u, v ∈ peirceBlock K c s(0, 1)` satisfy
  `u * v = ((⅟2 / mulTrace K (c 0)) * traceForm K u v) • 1`, and
  `TauCeti.Jordan.rankTwoEquiv` is an explicit unital Jordan isomorphism
  `J ≃ₗ[K] SpinFactor (rankTwoForm K c)` sending `t • 1 + s • (c 0 - c 1) + u` to
  `SpinFactor.mk (rankTwoForm K c) t (s, u)`, where `rankTwoForm K c` is symmetric (and positive
  definite in `rankTwoForm_posDef` when `K` is ordered).

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Corollary IV.1.5.
-/

public section

noncomputable section

namespace TauCeti.Jordan

/-! ## Rank-one classification -/

section RankOne

/-- In a unital commutative algebra over a commutative ring `K`, the `1`-Peirce space of the unit
is the whole algebra. -/
theorem peirceSpace_one_one (K : Type*) [CommRing K] {J : Type*} [NonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] : peirceSpace K (1 : J) 1 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_peirceSpace.mpr (by rw [one_mul, one_smul])

/-- In a Jordan algebra with a `Fin 1` Jordan frame, the identity element `1` is primitive. -/
theorem isPrimitiveIdempotent_one_of_isJordanFrame_fin_one {J : Type*} [NonAssocSemiring J]
    {c : Fin 1 → J} (hc : IsJordanFrame c) : IsPrimitiveIdempotent (1 : J) :=
  ((Fin.sum_univ_one (f := c)).symm.trans hc.sum_eq_one) ▸ hc.isPrimitive 0

/-- In a unital, possibly nonassociative semiring `J`, `1` is primitive iff `J` admits a `Fin 1`
Jordan frame. -/
theorem isPrimitiveIdempotent_one_iff_exists_isJordanFrame {J : Type*} [NonAssocSemiring J] :
    IsPrimitiveIdempotent (1 : J) ↔ ∃ c : Fin 1 → J, IsJordanFrame c :=
  ⟨fun h1 ↦ ⟨fun _ ↦ 1,
      ⟨⟨fun _ ↦ h1.ne_zero, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by simp⟩,
        fun _ ↦ h1⟩⟩,
    fun ⟨_, hc⟩ ↦ isPrimitiveIdempotent_one_of_isJordanFrame_fin_one hc⟩

variable (K : Type*) [Field K] [IsRealClosed K]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- For a finite-dimensional formally real unital commutative Jordan algebra `J` over a real
closed field `K`, if `1 : J` is primitive, then `Submodule.span K {(1 : J)} = ⊤`. -/
theorem span_one_eq_top_of_isPrimitiveIdempotent (h1 : IsPrimitiveIdempotent (1 : J)) :
    Submodule.span K {(1 : J)} = ⊤ :=
  (h1.peirceSpace_one_eq_span K).symm.trans (peirceSpace_one_one K)

/-- **Rank-one classification.** For a finite-dimensional formally real unital commutative
Jordan algebra `J` over a real closed field `K`, if `1 : J` is primitive, `rankOneEquiv K h1` is
the canonical `K`-linear equivalence `J ≃ₗ[K] K` inverse to `t ↦ t • 1`. -/
def rankOneEquiv (h1 : IsPrimitiveIdempotent (1 : J)) : J ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K J (1 : J)) (by
    refine ⟨smul_left_injective K h1.ne_zero, LinearMap.range_eq_top.mp ?_⟩
    rw [LinearMap.range_toSpanSingleton, span_one_eq_top_of_isPrimitiveIdempotent K h1])).symm

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, the inverse of `rankOneEquiv` sends `t` to `t • 1`.
-/
@[simp]
theorem rankOneEquiv_symm_apply (h1 : IsPrimitiveIdempotent (1 : J)) (t : K) :
    (rankOneEquiv K h1).symm t = t • (1 : J) := by rfl

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `rankOneEquiv` sends `t • 1` to `t`. -/
theorem rankOneEquiv_smul_one (h1 : IsPrimitiveIdempotent (1 : J)) (t : K) :
    rankOneEquiv K h1 (t • (1 : J)) = t := by
  rw [← rankOneEquiv_symm_apply K h1 t, LinearEquiv.apply_symm_apply]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `rankOneEquiv` sends `1` to `1`. -/
@[simp]
theorem rankOneEquiv_one (h1 : IsPrimitiveIdempotent (1 : J)) : rankOneEquiv K h1 1 = 1 := by
  rw [← one_smul K (1 : J), rankOneEquiv_smul_one]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `rankOneEquiv` preserves multiplication. -/
theorem rankOneEquiv_mul (h1 : IsPrimitiveIdempotent (1 : J)) (x y : J) :
    rankOneEquiv K h1 (x * y) = rankOneEquiv K h1 x * rankOneEquiv K h1 y := by
  set a := rankOneEquiv K h1 x
  set b := rankOneEquiv K h1 y
  have hx : a • (1 : J) = x := by
    rw [← rankOneEquiv_symm_apply K h1 a]
    exact (rankOneEquiv K h1).symm_apply_apply x
  have hy : b • (1 : J) = y := by
    rw [← rankOneEquiv_symm_apply K h1 b]
    exact (rankOneEquiv K h1).symm_apply_apply y
  rw [← hx, ← hy, mul_smul_comm, mul_one, smul_smul, mul_comm b a, rankOneEquiv_smul_one]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `J` has dimension one. -/
theorem finrank_eq_one_of_isPrimitiveIdempotent_one (h1 : IsPrimitiveIdempotent (1 : J)) :
    Module.finrank K J = 1 :=
  (rankOneEquiv K h1).finrank_eq.trans (Module.finrank_self K)

/-- For a finite-dimensional formally real unital commutative Jordan algebra `J` over a real
closed field `K`, the canonical unital Jordan equivalence `J ≃ₗ[K] K` determined by a `Fin 1`
Jordan frame. -/
def rankOneEquivOfFrame {c : Fin 1 → J} (hc : IsJordanFrame c) : J ≃ₗ[K] K :=
  rankOneEquiv K (isPrimitiveIdempotent_one_of_isJordanFrame_fin_one hc)

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 1` Jordan frame, the inverse of `rankOneEquivOfFrame` sends `t` to `t •
1`. -/
@[simp]
theorem rankOneEquivOfFrame_symm_apply {c : Fin 1 → J} (hc : IsJordanFrame c) (t : K) :
    (rankOneEquivOfFrame K hc).symm t = t • (1 : J) :=
  rankOneEquiv_symm_apply K _ t

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 1` Jordan frame, `rankOneEquivOfFrame` sends `1` to `1`. -/
@[simp]
theorem rankOneEquivOfFrame_one {c : Fin 1 → J} (hc : IsJordanFrame c) :
    rankOneEquivOfFrame K hc 1 = 1 :=
  rankOneEquiv_one K (isPrimitiveIdempotent_one_of_isJordanFrame_fin_one hc)

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 1` Jordan frame, `rankOneEquivOfFrame` preserves multiplication. -/
theorem rankOneEquivOfFrame_mul {c : Fin 1 → J} (hc : IsJordanFrame c) (x y : J) :
    rankOneEquivOfFrame K hc (x * y) =
      rankOneEquivOfFrame K hc x * rankOneEquivOfFrame K hc y :=
  rankOneEquiv_mul K (isPrimitiveIdempotent_one_of_isJordanFrame_fin_one hc) x y

end RankOne

/-! ## Coordinate functionals along primitive idempotents -/

section PrimitiveCoord

variable (K : Type*) [Field K] [IsRealClosed K]
  {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- For a finite-dimensional formally real commutative Jordan algebra `J` over a real closed
field `K`, the `K`-linear coordinate functional `J →ₗ[K] K` along a primitive idempotent `p`,
characterized by `primitiveCoord K hp x • p = peirceOne K p x`. -/
def primitiveCoord {p : J} (hp : IsPrimitiveIdempotent p) : J →ₗ[K] K :=
  (LinearEquiv.coord K J p hp.ne_zero).toLinearMap.comp
    ((peirceOne K p).codRestrict (Submodule.span K {p}) fun x ↦ by
      have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      rw [← hp.peirceSpace_one_eq_span K]
      exact peirceOne_mem_peirceSpace hp.isIdempotentElem.eq x)

/-- In a finite-dimensional formally real commutative Jordan algebra over a real closed field
`K`, for a primitive idempotent `p`, `primitiveCoord K hp x • p = peirceOne K p x`. -/
theorem primitiveCoord_smul {p : J} (hp : IsPrimitiveIdempotent p) (x : J) :
    primitiveCoord K hp x • p = peirceOne K p x := by
  exact LinearEquiv.coord_apply_smul K J p hp.ne_zero
    ⟨peirceOne K p x, by
      have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      rw [← hp.peirceSpace_one_eq_span K]
      exact peirceOne_mem_peirceSpace hp.isIdempotentElem.eq x⟩

/-- In a finite-dimensional formally real commutative Jordan algebra over a real closed field
`K`, for a primitive idempotent `p`, `primitiveCoord K hp p = 1`. -/
@[simp]
theorem primitiveCoord_self {p : J} (hp : IsPrimitiveIdempotent p) :
    primitiveCoord K hp p = 1 := by
  apply smul_left_injective K hp.ne_zero
  dsimp only
  rw [primitiveCoord_smul K, one_smul]
  exact peirceOne_of_mem_peirceSpace_one
    (mem_peirceSpace.mpr (by rw [one_smul, hp.isIdempotentElem.eq]))

/-- In a finite-dimensional formally real commutative Jordan algebra over a real closed field
`K`, for a primitive idempotent `p`, `primitiveCoord K hp` vanishes on `peirceSpace K p 0`. -/
theorem primitiveCoord_of_mem_peirceSpace_zero {p x : J} (hp : IsPrimitiveIdempotent p)
    (hx : x ∈ peirceSpace K p 0) : primitiveCoord K hp x = 0 := by
  apply smul_left_injective K hp.ne_zero
  dsimp only
  rw [primitiveCoord_smul K, zero_smul]
  exact peirceOne_of_mem_peirceSpace_zero hx

/-- In a finite-dimensional formally real commutative Jordan algebra over a real closed field
`K`, for a primitive idempotent `p`, with `2` invertible, `primitiveCoord K hp` vanishes on
`peirceSpace K p ⅟2`. -/
theorem primitiveCoord_of_mem_peirceSpace_invOf_two [Invertible (2 : K)] {p x : J}
    (hp : IsPrimitiveIdempotent p) (hx : x ∈ peirceSpace K p ⅟(2 : K)) :
    primitiveCoord K hp x = 0 := by
  apply smul_left_injective K hp.ne_zero
  dsimp only
  rw [primitiveCoord_smul K, zero_smul]
  exact peirceOne_of_mem_peirceSpace_invOf_two hx

end PrimitiveCoord

/-! ## Rank-two Peirce structure, trace symmetry, and spin-factor isomorphism -/

section RankTwoHelpers

private theorem frameTwo_add {J : Type*} [NonAssocCommSemiring J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : c 0 + c 1 = 1 := by
  simpa [Fin.sum_univ_two] using hc.sum_eq_one

private theorem frameTwo_sub_sq {J : Type*} [NonAssocCommRing J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : (c 0 - c 1) * (c 0 - c 1) = 1 := by
  rw [sub_mul, mul_sub, mul_sub, (hc.isIdempotentElem 0).eq, (hc.isIdempotentElem 1).eq,
    hc.orthogonal (by decide : (0 : Fin 2) ≠ 1), hc.orthogonal (by decide : (1 : Fin 2) ≠ 0),
    sub_zero, zero_sub, sub_neg_eq_add]
  exact frameTwo_add hc

private theorem frameTwo_sub_mul_of_mem_peirceBlock (K : Type*) [CommRing K] [Invertible (2 : K)]
    {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {c : Fin 2 → J}
    {u : J} (hu : u ∈ peirceBlock K c s(0, 1)) : (c 0 - c 1) * u = 0 := by
  obtain ⟨h0, h1⟩ := (mem_peirceBlock_offDiag (by decide : (0 : Fin 2) ≠ 1)).mp hu
  rw [sub_mul, h0, h1, sub_self]

private theorem peirceSpace_zero_eq_peirceSpace_one_of_add_eq_one (K : Type*) [CommRing K]
    {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {a b : J}
    (hab : a + b = 1) : peirceSpace K a 0 = peirceSpace K b 1 := by
  rw [eq_sub_of_add_eq hab, peirceSpace_one_sub, sub_zero]

private theorem peirceSpace_zero_eq_peirceSpace_one (K : Type*) [CommRing K] {J : Type*}
    [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : peirceSpace K (c 0) 0 = peirceSpace K (c 1) 1 :=
  peirceSpace_zero_eq_peirceSpace_one_of_add_eq_one K (frameTwo_add hc)

private theorem peirceSpace_one_eq_peirceSpace_zero (K : Type*) [CommRing K] {J : Type*}
    [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : peirceSpace K (c 0) 1 = peirceSpace K (c 1) 0 :=
  (peirceSpace_zero_eq_peirceSpace_one_of_add_eq_one K
    ((add_comm (c 1) (c 0)).trans (frameTwo_add hc))).symm

private theorem peirceSpace_half_eq_inf_of_add_eq_one (K : Type*) [CommRing K] [Invertible (2 : K)]
    {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {a b : J}
    (hab : a + b = 1) :
    peirceSpace K a ⅟(2 : K) = peirceSpace K a ⅟(2 : K) ⊓ peirceSpace K b ⅟(2 : K) := by
  have hhalf : 1 - ⅟(2 : K) = ⅟(2 : K) :=
    (eq_sub_of_add_eq (invOf_two_add_invOf_two (R := K))).symm
  have hb : peirceSpace K b ⅟(2 : K) = peirceSpace K a ⅟(2 : K) := by
    rw [eq_sub_of_add_eq' hab, peirceSpace_one_sub, hhalf]
  rw [hb, inf_idem]

private theorem peirceSpace_half_eq_peirceBlock (K : Type*) [CommRing K] [Invertible (2 : K)]
    {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : peirceSpace K (c 0) ⅟(2 : K) = peirceBlock K c s(0, 1) := by
  rw [peirceBlock_offDiag c (by decide : (0 : Fin 2) ≠ 1)]
  exact peirceSpace_half_eq_inf_of_add_eq_one K (frameTwo_add hc)

private theorem peirceSpace_half_one_eq_peirceBlock (K : Type*) [CommRing K] [Invertible (2 : K)]
    {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : peirceSpace K (c 1) ⅟(2 : K) = peirceBlock K c s(0, 1) := by
  rw [peirceBlock_offDiag c (by decide : (0 : Fin 2) ≠ 1), inf_comm]
  exact peirceSpace_half_eq_inf_of_add_eq_one K ((add_comm (c 1) (c 0)).trans (frameTwo_add hc))

end RankTwoHelpers

attribute [local instance] IsScalarTower.of_commMagma

section RankTwo

variable (K : Type*) [Field K] [IsRealClosed K] [Invertible (2 : K)]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

omit [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J] in
private theorem peirceHalf_mem_peirceBlock {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J) :
    peirceHalf K (c 0) x ∈ peirceBlock K c s(0, 1) := by
  rw [← peirceSpace_half_eq_peirceBlock K hc]
  exact peirceHalf_mem_peirceSpace (R := K) (hc.isIdempotentElem 0).eq x

omit [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J] in
private theorem peirceZero_eq_peirceOne {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J) :
    peirceZero K (c 0) x = peirceOne K (c 1) x := by
  have hz : peirceZero K (c 0) x ∈ peirceSpace K (c 1) 1 := by
    rw [← peirceSpace_zero_eq_peirceSpace_one K hc]
    exact peirceZero_mem_peirceSpace (R := K) (hc.isIdempotentElem 0).eq x
  have hh : peirceHalf K (c 0) x ∈ peirceSpace K (c 1) ⅟(2 : K) := by
    rw [peirceSpace_half_one_eq_peirceBlock K hc]
    exact peirceHalf_mem_peirceBlock K hc x
  have ho : peirceOne K (c 0) x ∈ peirceSpace K (c 1) 0 := by
    rw [← peirceSpace_one_eq_peirceSpace_zero K hc]
    exact peirceOne_mem_peirceSpace (R := K) (hc.isIdempotentElem 0).eq x
  have hsum : peirceZero K (c 0) x + peirceHalf K (c 0) x + peirceOne K (c 0) x = x := by
    calc peirceZero K (c 0) x + peirceHalf K (c 0) x + peirceOne K (c 0) x
        = peirceOne K (c 0) x + peirceHalf K (c 0) x + peirceZero K (c 0) x := by abel
      _ = x := peirceOne_add_peirceHalf_add_peirceZero (R := K) (c 0) x
  exact (eq_projections_of_add_add_eq hz hh ho hsum).left

private theorem frameTwo_decomp {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J) :
    primitiveCoord K (hc.isPrimitive 0) x • c 0 + primitiveCoord K (hc.isPrimitive 1) x • c 1 +
      peirceHalf K (c 0) x = x := by
  rw [primitiveCoord_smul K, primitiveCoord_smul K, ← peirceZero_eq_peirceOne K hc x]
  calc peirceOne K (c 0) x + peirceZero K (c 0) x + peirceHalf K (c 0) x
      = peirceOne K (c 0) x + peirceHalf K (c 0) x + peirceZero K (c 0) x := by abel
    _ = x := peirceOne_add_peirceHalf_add_peirceZero (R := K) (c 0) x

private theorem frameTwo_coords {c : Fin 2 → J} (hc : IsJordanFrame c) (a b : K) {u : J}
    (hu : u ∈ peirceBlock K c s(0, 1)) :
    primitiveCoord K (hc.isPrimitive 0) (a • c 0 + b • c 1 + u) = a ∧
      primitiveCoord K (hc.isPrimitive 1) (a • c 0 + b • c 1 + u) = b ∧
      peirceHalf K (c 0) (a • c 0 + b • c 1 + u) = u := by
  have hu0 : u ∈ peirceSpace K (c 0) ⅟(2 : K) :=
    mem_peirceSpace.mpr ((mem_peirceBlock_offDiag (by decide : (0 : Fin 2) ≠ 1)).mp hu).left
  have hu1 : u ∈ peirceSpace K (c 1) ⅟(2 : K) :=
    mem_peirceSpace.mpr ((mem_peirceBlock_offDiag (by decide : (0 : Fin 2) ≠ 1)).mp hu).right
  have hc0_in_1 : c 0 ∈ peirceSpace K (c 1) 0 :=
    mem_peirceSpace.mpr (by rw [hc.orthogonal (by decide : (1 : Fin 2) ≠ 0), zero_smul])
  have hc1_in_0 : c 1 ∈ peirceSpace K (c 0) 0 :=
    mem_peirceSpace.mpr (by rw [hc.orthogonal (by decide : (0 : Fin 2) ≠ 1), zero_smul])
  have hc0_self : c 0 ∈ peirceSpace K (c 0) 1 :=
    mem_peirceSpace.mpr (by rw [one_smul, (hc.isIdempotentElem 0).eq])
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, primitiveCoord_self,
      primitiveCoord_of_mem_peirceSpace_zero K (hc.isPrimitive 0) hc1_in_0,
      primitiveCoord_of_mem_peirceSpace_invOf_two K (hc.isPrimitive 0) hu0,
      mul_one, mul_zero, add_zero, add_zero]
  · rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      primitiveCoord_of_mem_peirceSpace_zero K (hc.isPrimitive 1) hc0_in_1, primitiveCoord_self,
      primitiveCoord_of_mem_peirceSpace_invOf_two K (hc.isPrimitive 1) hu1,
      mul_zero, mul_one, zero_add, add_zero]
  · rw [map_add, map_add, map_smul, map_smul, peirceHalf_of_mem_peirceSpace_one hc0_self,
      peirceHalf_of_mem_peirceSpace_zero hc1_in_0, peirceHalf_of_mem_peirceSpace_invOf_two hu0,
      smul_zero, smul_zero, zero_add, zero_add]

omit [Invertible (2 : K)] in
/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, the two members of a `Fin 2` Jordan frame have equal multiplication traces. -/
theorem mulTrace_frameTwo_eq {c : Fin 2 → J} (hc : IsJordanFrame c) :
    mulTrace K (c 0) = mulTrace K (c 1) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have dim (i : Fin 2) : Module.finrank K (peirceSpace K (c i) 1) = 1 := by
    rw [(hc.isPrimitive i).peirceSpace_one_eq_span K,
      ← (LinearEquiv.toSpanNonzeroSingleton K J (c i) (hc.nonzero i)).finrank_eq,
      Module.finrank_self]
  rw [mulTrace_eq_finrank_peirceSpace K (hc.isIdempotentElem 0),
    mulTrace_eq_finrank_peirceSpace K (hc.isIdempotentElem 1), dim, dim,
    peirceSpace_half_eq_peirceBlock K hc, peirceSpace_half_one_eq_peirceBlock K hc]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, the product of two elements of
`peirceBlock K c s(0, 1)` is a multiple of `1` determined by the trace form. -/
theorem mul_eq_smul_one_of_mem_peirceBlock {c : Fin 2 → J} (hc : IsJordanFrame c) {u v : J}
    (hu : u ∈ peirceBlock K c s(0, 1)) (hv : v ∈ peirceBlock K c s(0, 1)) :
    u * v = ((⅟(2 : K) / mulTrace K (c 0)) * traceForm K u v) • (1 : J) := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have hmem : u * v ∈ Submodule.span K {c 0} ⊔ Submodule.span K {c 1} := by
    have h := mul_mem_peirceBlock_self_sup hc.toIsCompleteSystem (by decide : (0 : Fin 2) ≠ 1) hu hv
    rwa [peirceBlock_diag, peirceBlock_diag, (hc.isPrimitive 0).peirceSpace_one_eq_span K,
      (hc.isPrimitive 1).peirceSpace_one_eq_span K] at h
  obtain ⟨x₀, hx₀, x₁, hx₁, huv⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx₀
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
  have ht0_lhs : traceForm K (c 0) (u * v) = α * mulTrace K (c 0) := by
    rw [← huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, traceForm_apply,
      traceForm_apply, (hc.isIdempotentElem 0).eq, hc.orthogonal (by decide : (0 : Fin 2) ≠ 1),
      map_zero, mul_zero, add_zero]
  have ht1_lhs : traceForm K (c 1) (u * v) = β * mulTrace K (c 0) := by
    rw [← huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, traceForm_apply,
      traceForm_apply, hc.orthogonal (by decide : (1 : Fin 2) ≠ 0), (hc.isIdempotentElem 1).eq,
      map_zero, mul_zero, zero_add, mulTrace_frameTwo_eq K hc]
  have ht_rhs (i : Fin 2) (hi : c i * u = ⅟(2 : K) • u) :
      traceForm K (c i) (u * v) = ⅟(2 : K) * traceForm K u v := by
    rw [← traceForm_assoc K u (c i) v, mul_comm u (c i), hi,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h01 := (mem_peirceBlock_offDiag (by decide : (0 : Fin 2) ≠ 1)).mp hu
  have ht_ne : mulTrace K (c 0) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one
      (one_le_mulTrace_of_isIdempotentElem K (hc.isIdempotentElem 0) (hc.nonzero 0))).ne'
  have hα : α = (⅟(2 : K) / mulTrace K (c 0)) * traceForm K u v := by
    rw [div_mul_eq_mul_div, eq_div_iff ht_ne]
    exact ht0_lhs.symm.trans (ht_rhs 0 h01.left)
  have hβ : β = (⅟(2 : K) / mulTrace K (c 0)) * traceForm K u v := by
    rw [div_mul_eq_mul_div, eq_div_iff ht_ne]
    exact ht1_lhs.symm.trans (ht_rhs 1 h01.right)
  rw [← huv, hα, hβ, ← smul_add, frameTwo_add hc]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, the square of `u` in `peirceBlock
K c s(0, 1)` equals `((⅟2 / mulTrace K (c 0)) * traceForm K u u) • 1`. -/
theorem mul_self_eq_smul_one_of_mem_peirceBlock {c : Fin 2 → J} (hc : IsJordanFrame c) {u : J}
    (hu : u ∈ peirceBlock K c s(0, 1)) :
    u * u = ((⅟(2 : K) / mulTrace K (c 0)) * traceForm K u u) • (1 : J) :=
  mul_eq_smul_one_of_mem_peirceBlock K hc hu hu

end RankTwo

section RankTwoForm

variable (K : Type*) [Field K] [Invertible (2 : K)]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]

/-- For any pair `c` in a unital commutative, possibly nonassociative algebra over a field `K`
with `2` invertible, this symmetric bilinear form is defined on `K × peirceBlock K c s(0, 1)`.
Positive definiteness in `rankTwoForm_posDef` requires a Jordan frame in a finite-dimensional
formally real Jordan algebra over an ordered real closed field. -/
def rankTwoForm (c : Fin 2 → J) :
    LinearMap.BilinForm K (K × peirceBlock K c s(0, 1)) :=
  let f := LinearMap.fst K K (peirceBlock K c s(0, 1))
  let g := (peirceBlock K c s(0, 1)).subtype.comp (LinearMap.snd K K (peirceBlock K c s(0, 1)))
  (LinearMap.mul K K).compl₁₂ f f +
    (⅟(2 : K) / mulTrace K (c 0)) • (traceForm K (A := J)).compl₁₂ g g

/-- For any pair `c` in a unital commutative, possibly nonassociative algebra over a field `K`
with `2` invertible, evaluate `rankTwoForm K c` in coordinates. -/
@[simp]
theorem rankTwoForm_apply (c : Fin 2 → J)
    (p q : K × peirceBlock K c s(0, 1)) :
    rankTwoForm K c p q =
      p.fst * q.fst + (⅟(2 : K) / mulTrace K (c 0)) * traceForm K p.snd.val q.snd.val := (rfl)

/-- For any pair `c` in a unital commutative, possibly nonassociative algebra over a field `K`
with `2` invertible, `rankTwoForm K c` is symmetric. -/
theorem rankTwoForm_isSymm (c : Fin 2 → J) : (rankTwoForm K c).IsSymm :=
  ⟨fun p q ↦ by
    simp only [rankTwoForm_apply, mul_comm p.fst q.fst, traceForm_comm K p.snd.val q.snd.val]⟩

/-- For any pair `c` in a unital commutative, possibly nonassociative algebra over a field `K`
with `2` invertible, this instance supplies symmetry of `rankTwoForm K c` for `SpinFactor`. -/
instance instFactIsSymmRankTwoForm (c : Fin 2 → J) : Fact (rankTwoForm K c).IsSymm :=
  ⟨rankTwoForm_isSymm K c⟩

end RankTwoForm

section RankTwoEquiv

variable (K : Type*) [Field K] [IsRealClosed K] [Invertible (2 : K)]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over an ordered real
closed field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `rankTwoForm K c` is
positive definite. -/
theorem rankTwoForm_posDef [LinearOrder K] [IsStrictOrderedRing K]
    {c : Fin 2 → J} (hc : IsJordanFrame c) :
    (LinearMap.BilinMap.toQuadraticMap (rankTwoForm K c)).PosDef := by
  intro ⟨s, u⟩ hp
  rw [LinearMap.BilinMap.toQuadraticMap_apply, rankTwoForm_apply]
  have hcoeff : 0 < ⅟(2 : K) / mulTrace K (c 0) :=
    div_pos (invOf_pos.mpr (two_pos (α := K)))
      (lt_of_lt_of_le zero_lt_one
        (one_le_mulTrace_of_isIdempotentElem K (hc.isIdempotentElem 0) (hc.nonzero 0)))
  have htr_nn : 0 ≤ traceForm K u.val u.val := by
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using (posDef_traceForm K).nonneg u.val
  have hterm_nn : 0 ≤ (⅟(2 : K) / mulTrace K (c 0)) * traceForm K u.val u.val :=
    mul_nonneg hcoeff.le htr_nn
  refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg s) hterm_nn) fun h0 ↦ ?_
  obtain ⟨hs0, hu0⟩ := (add_eq_zero_iff_of_nonneg_left (mul_self_nonneg s) hterm_nn).mp h0.symm
  have hu_tr : traceForm K u.val u.val = 0 := (mul_eq_zero.mp hu0).resolve_left hcoeff.ne'
  have hu_zero : u.val = 0 := by
    by_contra hne
    have hpos : 0 < traceForm K u.val u.val := by
      simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using posDef_traceForm K u.val hne
    exact hpos.ne' hu_tr
  exact hp (Prod.ext (mul_self_eq_zero.mp hs0) (Subtype.ext hu_zero))

private theorem rankTwoProd_left_inv {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J) :
    (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x +
        primitiveCoord K (hc.isPrimitive 1) x)) • (1 : J) +
      (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x -
        primitiveCoord K (hc.isPrimitive 1) x)) • (c 0 - c 1) + peirceHalf K (c 0) x = x := by
  have ht : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
  set a := primitiveCoord K (hc.isPrimitive 0) x
  set b := primitiveCoord K (hc.isPrimitive 1) x
  have ha : ⅟(2 : K) * (a + b) + ⅟(2 : K) * (a - b) = a := by
    calc ⅟(2 : K) * (a + b) + ⅟(2 : K) * (a - b) = (2 * ⅟(2 : K)) * a := by ring
      _ = a := by rw [ht, one_mul]
  have hb : ⅟(2 : K) * (a + b) - ⅟(2 : K) * (a - b) = b := by
    calc ⅟(2 : K) * (a + b) - ⅟(2 : K) * (a - b) = (2 * ⅟(2 : K)) * b := by ring
      _ = b := by rw [ht, one_mul]
  have h1 : (⅟(2 : K) * (a + b)) • (c 0 + c 1) + (⅟(2 : K) * (a - b)) • (c 0 - c 1) =
      a • c 0 + b • c 1 := by
    calc (⅟(2 : K) * (a + b)) • (c 0 + c 1) + (⅟(2 : K) * (a - b)) • (c 0 - c 1)
        = (⅟(2 : K) * (a + b) + ⅟(2 : K) * (a - b)) • c 0 +
            (⅟(2 : K) * (a + b) - ⅟(2 : K) * (a - b)) • c 1 := by
          rw [smul_add, smul_sub, add_smul, sub_smul]
          abel
      _ = a • c 0 + b • c 1 := by rw [ha, hb]
  rw [← frameTwo_add hc, h1]
  exact frameTwo_decomp K hc x

private theorem rankTwoProd_coords {c : Fin 2 → J} (hc : IsJordanFrame c)
    (t s : K) (u : peirceBlock K c s(0, 1)) :
    let x := t • (1 : J) + s • (c 0 - c 1) + u.val
    primitiveCoord K (hc.isPrimitive 0) x = t + s ∧
      primitiveCoord K (hc.isPrimitive 1) x = t - s ∧
      peirceHalf K (c 0) x = u.val := by
  have hlin : t • (1 : J) + s • (c 0 - c 1) + u.val =
      (t + s) • c 0 + (t - s) • c 1 + u.val := by
    rw [← frameTwo_add hc, smul_add, smul_sub, add_smul, sub_smul]
    abel
  dsimp only
  rw [hlin]
  exact frameTwo_coords K hc (t + s) (t - s) u.property

private theorem rankTwoProd_right_inv {c : Fin 2 → J} (hc : IsJordanFrame c)
    (p : K × (K × peirceBlock K c s(0, 1))) :
    let x := p.fst • (1 : J) + p.snd.fst • (c 0 - c 1) + p.snd.snd.val
    (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x + primitiveCoord K (hc.isPrimitive 1) x),
      (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x - primitiveCoord K (hc.isPrimitive 1) x),
        ⟨peirceHalf K (c 0) x, peirceHalf_mem_peirceBlock K hc x⟩)) = p := by
  obtain ⟨hφ0, hφ1, hh⟩ := rankTwoProd_coords K hc p.fst p.snd.fst p.snd.snd
  have ht : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext hh))
  · rw [hφ0, hφ1]
    calc ⅟(2 : K) * ((p.fst + p.snd.fst) + (p.fst - p.snd.fst))
        = (2 * ⅟(2 : K)) * p.fst := by ring
      _ = p.fst := by rw [ht, one_mul]
  · rw [hφ0, hφ1]
    calc ⅟(2 : K) * ((p.fst + p.snd.fst) - (p.fst - p.snd.fst))
        = (2 * ⅟(2 : K)) * p.snd.fst := by ring
      _ = p.snd.fst := by rw [ht, one_mul]

/-- For a finite-dimensional formally real unital commutative Jordan algebra `J` over a real
closed field `K` (with `2` invertible), the explicit linear decomposition
`J ≃ₗ[K] K × (K × peirceBlock K c s(0, 1))` induced by a rank-`2` Jordan frame `c`. -/
def rankTwoProdEquiv {c : Fin 2 → J} (hc : IsJordanFrame c) :
    J ≃ₗ[K] K × (K × peirceBlock K c s(0, 1)) where
  toFun x :=
    (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x + primitiveCoord K (hc.isPrimitive 1) x),
      (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x - primitiveCoord K (hc.isPrimitive 1) x),
        ⟨peirceHalf K (c 0) x, peirceHalf_mem_peirceBlock K hc x⟩))
  invFun p := p.fst • (1 : J) + p.snd.fst • (c 0 - c 1) + p.snd.snd.val
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
    · simp only [Prod.fst_add, map_add]
      ring
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      ring
    · exact map_add (peirceHalf K (c 0)) x y
  map_smul' r x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
    · simp only [RingHom.id_apply, Prod.smul_fst, smul_eq_mul, map_smul]
      ring
    · simp only [RingHom.id_apply, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, map_smul]
      ring
    · exact map_smul (peirceHalf K (c 0)) r x
  left_inv := rankTwoProd_left_inv K hc
  right_inv := rankTwoProd_right_inv K hc

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `(rankTwoProdEquiv K hc).symm`
sends `(t, s, u)` to `t • 1 + s • (c 0 - c 1) + u`. -/
@[simp]
theorem rankTwoProdEquiv_symm_apply {c : Fin 2 → J} (hc : IsJordanFrame c)
    (p : K × (K × peirceBlock K c s(0, 1))) :
    (rankTwoProdEquiv K hc).symm p = p.fst • (1 : J) + p.snd.fst • (c 0 - c 1) + p.snd.snd.val :=
  (rfl)

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `dim J = dim (peirceBlock K c
s(0, 1)) + 2`. -/
theorem finrank_rankTwo {c : Fin 2 → J} (hc : IsJordanFrame c) :
    Module.finrank K J = Module.finrank K (peirceBlock K c s(0, 1)) + 2 := by
  rw [(rankTwoProdEquiv K hc).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]
  omega

/-- **Rank-two classification.** For a finite-dimensional formally real unital commutative Jordan
algebra `J` over a real closed field `K` (with `2` invertible) and a `Fin 2` Jordan frame `c`,
`rankTwoEquiv K hc` is an explicit unital Jordan isomorphism
`J ≃ₗ[K] SpinFactor (rankTwoForm K c)` sending `t • 1 + s • (c 0 - c 1) + u` to
`SpinFactor.mk (rankTwoForm K c) t (s, u)`. -/
def rankTwoEquiv {c : Fin 2 → J} (hc : IsJordanFrame c) :
    J ≃ₗ[K] SpinFactor (rankTwoForm K c) :=
  (rankTwoProdEquiv K hc).trans (SpinFactor.toProd (rankTwoForm K c)).symm

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `(rankTwoEquiv K hc).symm` sends
the spin coordinates `(t, s, u)` to `t • 1 + s • (c 0 - c 1) + u`. -/
@[simp]
theorem rankTwoEquiv_symm_apply {c : Fin 2 → J} (hc : IsJordanFrame c)
    (x : SpinFactor (rankTwoForm K c)) :
    (rankTwoEquiv K hc).symm x =
      x.fst • (1 : J) + x.snd.fst • (c 0 - c 1) + x.snd.snd.val := by
  rw [rankTwoEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    SpinFactor.toProd_apply, rankTwoProdEquiv_symm_apply]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `rankTwoEquiv` takes `t • 1 + s •
(c 0 - c 1) + u` to `SpinFactor.mk (rankTwoForm K c) t (s, u)` for `u ∈ peirceBlock K c s(0, 1)`.
-/
theorem rankTwoEquiv_apply_decomp {c : Fin 2 → J} (hc : IsJordanFrame c)
    (t s : K) (u : peirceBlock K c s(0, 1)) :
    rankTwoEquiv K hc (t • (1 : J) + s • (c 0 - c 1) + u.val) =
      SpinFactor.mk (rankTwoForm K c) t (s, u) := by
  have h : (rankTwoEquiv K hc).symm (SpinFactor.mk (rankTwoForm K c) t (s, u)) =
      t • (1 : J) + s • (c 0 - c 1) + u.val := by
    rw [rankTwoEquiv_symm_apply, SpinFactor.fst_mk, SpinFactor.snd_mk]
  rw [← h, LinearEquiv.apply_symm_apply]

private theorem rankTwo_mul_expand {c : Fin 2 → J} (hc : IsJordanFrame c) (t₁ s₁ t₂ s₂ : K)
    {u₁ u₂ : J} (hu₁ : u₁ ∈ peirceBlock K c s(0, 1)) (hu₂ : u₂ ∈ peirceBlock K c s(0, 1)) :
    (t₁ • (1 : J) + s₁ • (c 0 - c 1) + u₁) * (t₂ • (1 : J) + s₂ • (c 0 - c 1) + u₂) =
      (t₁ * t₂ + (s₁ * s₂ + (⅟(2 : K) / mulTrace K (c 0)) * traceForm K u₁ u₂)) • (1 : J) +
        (t₁ * s₂ + t₂ * s₁) • (c 0 - c 1) + (t₁ • u₂ + t₂ • u₁) := by
  have hd2 : (c 0 - c 1) * (c 0 - c 1) = 1 := frameTwo_sub_sq hc
  have hdu₁ : (c 0 - c 1) * u₁ = 0 := frameTwo_sub_mul_of_mem_peirceBlock K hu₁
  have hdu₂ : (c 0 - c 1) * u₂ = 0 := frameTwo_sub_mul_of_mem_peirceBlock K hu₂
  have hu₁d : u₁ * (c 0 - c 1) = 0 := by rw [mul_comm, hdu₁]
  have hu₁₂ : u₁ * u₂ = ((⅟(2 : K) / mulTrace K (c 0)) * traceForm K u₁ u₂) • (1 : J) :=
    mul_eq_smul_one_of_mem_peirceBlock K hc hu₁ hu₂
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hd2, hdu₂, hu₁d, hu₁₂, smul_zero, add_zero, smul_add, smul_smul, add_smul]
  rw [mul_comm t₂ t₁, mul_comm s₂ s₁, mul_comm s₂ t₁]
  abel

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, the inverse of `rankTwoEquiv K
hc` preserves multiplication. -/
theorem rankTwoEquiv_symm_mul {c : Fin 2 → J} (hc : IsJordanFrame c)
    (a b : SpinFactor (rankTwoForm K c)) :
    (rankTwoEquiv K hc).symm (a * b) =
      (rankTwoEquiv K hc).symm a * (rankTwoEquiv K hc).symm b := by
  rw [rankTwoEquiv_symm_apply, rankTwoEquiv_symm_apply, rankTwoEquiv_symm_apply,
    SpinFactor.fst_mul, SpinFactor.snd_mul, rankTwoForm_apply]
  exact (rankTwo_mul_expand K hc a.fst a.snd.fst b.fst b.snd.fst
    a.snd.snd.property b.snd.snd.property).symm

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `rankTwoEquiv K hc` preserves
multiplication. -/
theorem rankTwoEquiv_mul {c : Fin 2 → J} (hc : IsJordanFrame c) (x y : J) :
    rankTwoEquiv K hc (x * y) = rankTwoEquiv K hc x * rankTwoEquiv K hc y := by
  apply (rankTwoEquiv K hc).symm.injective
  rw [LinearEquiv.symm_apply_apply, rankTwoEquiv_symm_mul,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `rankTwoEquiv K hc` preserves the
unit. -/
@[simp]
theorem rankTwoEquiv_one {c : Fin 2 → J} (hc : IsJordanFrame c) : rankTwoEquiv K hc 1 = 1 := by
  have h : (rankTwoEquiv K hc).symm 1 = 1 := by
    have h0 : (0 : peirceBlock K c s(0, 1)).val = 0 := rfl
    rw [rankTwoEquiv_symm_apply, SpinFactor.fst_one, SpinFactor.snd_one,
      Prod.fst_zero, Prod.snd_zero, h0, one_smul, zero_smul, add_zero, add_zero]
  rw [← h, LinearEquiv.apply_symm_apply]

end RankTwoEquiv

end TauCeti.Jordan
