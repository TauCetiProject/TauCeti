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
public import TauCeti.Algebra.Jordan.Primitive
public import TauCeti.Algebra.Jordan.SpinFactor
public import TauCeti.Algebra.Jordan.TraceForm
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Classification of rank-one and rank-two Euclidean Jordan algebras

For finite-dimensional formally real unital commutative Jordan algebras over a real closed field
`K`, we construct explicit models from frames of size one and two.

* **Rank one:** if `1 : J` is primitive, which means that `J` has a `Fin 1` Jordan frame
  (`TauCeti.Jordan.isPrimitiveIdempotent_one_iff_exists_isJordanFrame_fin_one`), then
  `TauCeti.Jordan.rankOneEquiv` is the unital Jordan isomorphism `J ≃ₗ[K] K` inverse to
  `t ↦ t • 1`.
* **Rank two:** let `c : Fin 2 → J` be a Jordan frame. Its members have the same multiplication
  trace (`TauCeti.Jordan.mulTrace_eq_mulTrace_of_isJordanFrame_fin_two`), and any
  `u, v ∈ peirceBlock K c s(0, 1)` satisfy
  `u * v = ((⅟2 / mulTrace K (c 0)) * traceForm K u v) • 1`
  (`TauCeti.Jordan.mul_eq_smul_one_of_mem_peirceBlock`). So
  `t • 1 + s • (c 0 - c 1) + u ↦ (t, (s, u))` is a unital Jordan isomorphism
  `TauCeti.Jordan.rankTwoEquiv` from `J` to the spin factor of the form
  `((s, u), (s', u')) ↦ s * s' + (⅟2 / mulTrace K (c 0)) * traceForm K u u'` on
  `K × peirceBlock K c s(0, 1)`. This form is `TauCeti.Jordan.rankTwoForm K c`, and it is symmetric
  and positive definite (`TauCeti.Jordan.isSymm_rankTwoForm`,
  `TauCeti.Jordan.posDef_rankTwoForm`).

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Corollary IV.1.5.
-/

public section

noncomputable section

namespace TauCeti.Jordan

/-! ## Rank-one classification -/

section RankOne

variable (K : Type*) [Field K] [IsRealClosed K]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- For a finite-dimensional formally real unital commutative Jordan algebra `J` over a real
closed field `K`, if `1 : J` is primitive, then `Submodule.span K {(1 : J)} = ⊤`. -/
theorem span_singleton_one_eq_top_of_isPrimitiveIdempotent_one
    (h1 : IsPrimitiveIdempotent (1 : J)) : Submodule.span K {(1 : J)} = ⊤ :=
  (h1.peirceSpace_one_eq_span K).symm.trans (peirceSpace_one_one K)

/-- **Rank-one classification.** For a finite-dimensional formally real unital commutative
Jordan algebra `J` over a real closed field `K`, if `1 : J` is primitive, `rankOneEquiv K h1` is
the canonical `K`-linear equivalence `J ≃ₗ[K] K` inverse to `t ↦ t • 1`. -/
def rankOneEquiv (h1 : IsPrimitiveIdempotent (1 : J)) : J ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K J (1 : J)) (by
    refine ⟨smul_left_injective K h1.ne_zero, LinearMap.range_eq_top.mp ?_⟩
    rw [LinearMap.range_toSpanSingleton,
      span_singleton_one_eq_top_of_isPrimitiveIdempotent_one K h1])).symm

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, the inverse of `rankOneEquiv` sends `t` to `t • 1`.
-/
@[simp]
theorem rankOneEquiv_symm_apply (h1 : IsPrimitiveIdempotent (1 : J)) (t : K) :
    (rankOneEquiv K h1).symm t = t • (1 : J) := (rfl)

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `rankOneEquiv` sends `t • 1` to `t`. -/
theorem rankOneEquiv_smul_one (h1 : IsPrimitiveIdempotent (1 : J)) (t : K) :
    rankOneEquiv K h1 (t • (1 : J)) = t := by
  rw [← rankOneEquiv_symm_apply K h1 t, LinearEquiv.apply_symm_apply]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, every `x` is `rankOneEquiv K h1 x • 1`. -/
@[simp]
theorem rankOneEquiv_apply_smul_one (h1 : IsPrimitiveIdempotent (1 : J)) (x : J) :
    rankOneEquiv K h1 x • (1 : J) = x := by
  rw [← rankOneEquiv_symm_apply K h1, LinearEquiv.symm_apply_apply]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `rankOneEquiv` sends `1` to `1`. -/
@[simp]
theorem rankOneEquiv_one (h1 : IsPrimitiveIdempotent (1 : J)) : rankOneEquiv K h1 1 = 1 := by
  rw [← one_smul K (1 : J), rankOneEquiv_smul_one]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `rankOneEquiv` preserves multiplication. -/
@[simp]
theorem rankOneEquiv_mul (h1 : IsPrimitiveIdempotent (1 : J)) (x y : J) :
    rankOneEquiv K h1 (x * y) = rankOneEquiv K h1 x * rankOneEquiv K h1 y := by
  have h : x * y = (rankOneEquiv K h1 x * rankOneEquiv K h1 y) • (1 : J) := by
    rw [mul_comm (rankOneEquiv K h1 x), mul_smul, rankOneEquiv_apply_smul_one, ← mul_one x,
      ← mul_smul_comm, mul_one, rankOneEquiv_apply_smul_one]
  rw [h, rankOneEquiv_smul_one]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, if the unit of `J` is primitive, `J` has dimension one. -/
theorem finrank_eq_one_of_isPrimitiveIdempotent_one (h1 : IsPrimitiveIdempotent (1 : J)) :
    Module.finrank K J = 1 :=
  (rankOneEquiv K h1).finrank_eq.trans (Module.finrank_self K)

end RankOne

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

private theorem frameTwo_one_eq {J : Type*} [NonAssocCommRing J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : c 1 = 1 - c 0 := eq_sub_of_add_eq' (frameTwo_add hc)

private theorem peirceSpace_half_eq_peirceBlock (K : Type*) [CommRing K] [Invertible (2 : K)]
    {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] {c : Fin 2 → J}
    (hc : IsJordanFrame c) : peirceSpace K (c 0) ⅟(2 : K) = peirceBlock K c s(0, 1) := by
  rw [peirceBlock_offDiag c (by decide : (0 : Fin 2) ≠ 1), frameTwo_one_eq hc,
    peirceSpace_one_sub_invOf_two, inf_idem]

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

omit [Invertible (2 : K)] in
private theorem frameTwo_decomp {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J) :
    primitiveCoord K (hc.isPrimitive 0) x • c 0 + primitiveCoord K (hc.isPrimitive 1) x • c 1 +
      peirceHalf K (c 0) x = x := by
  rw [primitiveCoord_smul_eq_peirceOne, primitiveCoord_smul_eq_peirceOne, frameTwo_one_eq hc,
    peirceOne_one_sub, add_right_comm, peirceOne_add_peirceHalf_add_peirceZero]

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
  · simp only [map_add, map_smul, smul_eq_mul, primitiveCoord_self,
      primitiveCoord_of_mem_peirceSpace_zero K (hc.isPrimitive 0) hc1_in_0,
      primitiveCoord_of_mem_peirceSpace_invOf_two K (hc.isPrimitive 0) hu0,
      mul_one, mul_zero, add_zero]
  · simp only [map_add, map_smul, smul_eq_mul, primitiveCoord_self,
      primitiveCoord_of_mem_peirceSpace_zero K (hc.isPrimitive 1) hc0_in_1,
      primitiveCoord_of_mem_peirceSpace_invOf_two K (hc.isPrimitive 1) hu1,
      mul_one, mul_zero, zero_add, add_zero]
  · simp only [map_add, map_smul, peirceHalf_of_mem_peirceSpace_one hc0_self,
      peirceHalf_of_mem_peirceSpace_zero hc1_in_0, peirceHalf_of_mem_peirceSpace_invOf_two hu0,
      smul_zero, zero_add]

omit [Invertible (2 : K)] in
/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, the two members of a `Fin 2` Jordan frame have equal multiplication traces. -/
theorem mulTrace_eq_mulTrace_of_isJordanFrame_fin_two {c : Fin 2 → J} (hc : IsJordanFrame c) :
    mulTrace K (c 0) = mulTrace K (c 1) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have dim (i : Fin 2) : Module.finrank K (peirceSpace K (c i) 1) = 1 := by
    rw [(hc.isPrimitive i).peirceSpace_one_eq_span K, finrank_span_singleton (hc.nonzero i)]
  rw [mulTrace_eq_finrank_peirceSpace K (hc.isIdempotentElem 0),
    mulTrace_eq_finrank_peirceSpace K (hc.isIdempotentElem 1), dim, dim, frameTwo_one_eq hc,
    peirceSpace_one_sub_invOf_two]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, the product of two elements of
`peirceBlock K c s(0, 1)` is a multiple of `1` determined by the trace form. -/
theorem mul_eq_smul_one_of_mem_peirceBlock {c : Fin 2 → J} (hc : IsJordanFrame c) {u v : J}
    (hu : u ∈ peirceBlock K c s(0, 1)) (hv : v ∈ peirceBlock K c s(0, 1)) :
    u * v = ((⅟(2 : K) / mulTrace K (c 0)) * traceForm K u v) • (1 : J) := by
  rw [mul_eq_smul_add_smul_of_mem_peirceBlock hc (by decide : (0 : Fin 2) ≠ 1) hu hv,
    ← mulTrace_eq_mulTrace_of_isJordanFrame_fin_two K hc, ← smul_add, frameTwo_add hc]

end RankTwo

section RankTwoForm

variable (K : Type*) [Field K] [Invertible (2 : K)]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]

/-- The bilinear form `((s, u), (s', u')) ↦ s * s' + (⅟2 / mulTrace K (c 0)) * traceForm K u u'` on
`K × peirceBlock K c s(0, 1)`. For a Jordan frame `c` it is the form of the spin factor isomorphic
to `J` by `TauCeti.Jordan.rankTwoEquiv`, where `(s, u)` corresponds to `s • (c 0 - c 1) + u`. It is
defined and symmetric for any pair `c`, and `TauCeti.Jordan.posDef_rankTwoForm` states when it is
positive definite. -/
def rankTwoForm (c : Fin 2 → J) : LinearMap.BilinForm K (K × peirceBlock K c s(0, 1)) :=
  LinearMap.BilinForm.prod (LinearMap.mul K K)
    ((⅟(2 : K) / mulTrace K (c 0)) •
      LinearMap.BilinForm.restrict (traceForm K (A := J)) (peirceBlock K c s(0, 1)))

/-- The value of `rankTwoForm K c` at `(s, u)` and `(s', u')` is
`s * s' + (⅟2 / mulTrace K (c 0)) * traceForm K u u'`. -/
@[simp]
theorem rankTwoForm_apply (c : Fin 2 → J)
    (p q : K × peirceBlock K c s(0, 1)) :
    rankTwoForm K c p q =
      p.fst * q.fst + (⅟(2 : K) / mulTrace K (c 0)) * traceForm K p.snd.val q.snd.val := by
  rw [rankTwoForm, LinearMap.BilinForm.prod_apply, LinearMap.mul_apply', LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    smul_eq_mul]

/-- For any pair `c` in a unital commutative, possibly nonassociative algebra over a field `K`
with `2` invertible, `rankTwoForm K c` is symmetric. -/
theorem isSymm_rankTwoForm (c : Fin 2 → J) : (rankTwoForm K c).IsSymm :=
  LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨⟨mul_comm⟩,
    (LinearMap.BilinForm.IsSymm.restrict ⟨traceForm_comm K⟩ _).smul _⟩

/-- For any pair `c` in a unital commutative, possibly nonassociative algebra over a field `K`
with `2` invertible, this instance supplies symmetry of `rankTwoForm K c` for `SpinFactor`. -/
instance instFactIsSymmRankTwoForm (c : Fin 2 → J) : Fact (rankTwoForm K c).IsSymm :=
  ⟨isSymm_rankTwoForm K c⟩

end RankTwoForm

section RankTwoEquiv

variable (K : Type*) [Field K] [IsRealClosed K] [Invertible (2 : K)]
  {J : Type*} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- In a finite-dimensional formally real unital commutative Jordan algebra over an ordered real
closed field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `rankTwoForm K c` is
positive definite. -/
theorem posDef_rankTwoForm [LinearOrder K] [IsStrictOrderedRing K]
    {c : Fin 2 → J} (hc : IsJordanFrame c) :
    (LinearMap.BilinMap.toQuadraticMap (rankTwoForm K c)).PosDef := by
  have hcoeff : 0 < ⅟(2 : K) / mulTrace K (c 0) :=
    div_pos (invOf_pos.mpr two_pos) (one_pos.trans_le
      (one_le_mulTrace_of_isIdempotentElem K (hc.isIdempotentElem 0) (hc.nonzero 0)))
  rw [rankTwoForm, LinearMap.BilinForm.toQuadraticMap_prod, LinearMap.BilinMap.toQuadraticMap_smul,
    LinearMap.BilinForm.restrict_eq_compl₁₂]
  exact .prod (fun s hs ↦ mul_self_pos.mpr hs) (.smul
    (LinearMap.BilinForm.posDef_toQuadraticMap_compl₁₂ _ (posDef_traceForm K) _
      (Submodule.injective_subtype _)) hcoeff)

private theorem rankTwoProd_left_inv {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J) :
    (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x +
        primitiveCoord K (hc.isPrimitive 1) x)) • (1 : J) +
      (⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x -
        primitiveCoord K (hc.isPrimitive 1) x)) • (c 0 - c 1) + peirceHalf K (c 0) x = x := by
  have ht : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
  set a := primitiveCoord K (hc.isPrimitive 0) x
  set b := primitiveCoord K (hc.isPrimitive 1) x
  have h1 : (⅟(2 : K) * (a + b)) • (c 0 + c 1) + (⅟(2 : K) * (a - b)) • (c 0 - c 1) =
      a • c 0 + b • c 1 := by
    calc _ = ((2 : K) * ⅟(2 : K)) • (a • c 0 + b • c 1) := by module
      _ = _ := by rw [ht, one_smul]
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
    rw [← frameTwo_add hc]
    module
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
    linear_combination p.fst * ht
  · rw [hφ0, hφ1]
    linear_combination p.snd.fst * ht

/-- The linear decomposition behind `rankTwoEquiv`. -/
private def rankTwoProdEquiv {c : Fin 2 → J} (hc : IsJordanFrame c) :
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

private theorem rankTwoProdEquiv_symm_apply {c : Fin 2 → J} (hc : IsJordanFrame c)
    (p : K × (K × peirceBlock K c s(0, 1))) :
    (rankTwoProdEquiv K hc).symm p = p.fst • (1 : J) + p.snd.fst • (c 0 - c 1) + p.snd.snd.val :=
  (rfl)

/-- In a finite-dimensional formally real unital commutative Jordan algebra over a real closed
field `K`, given a `Fin 2` Jordan frame `c` and invertible `2`, `dim J = dim (peirceBlock K c
s(0, 1)) + 2`. -/
theorem finrank_eq_finrank_peirceBlock_add_two {c : Fin 2 → J} (hc : IsJordanFrame c) :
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

section Coordinates

variable {c : Fin 2 → J} (hc : IsJordanFrame c) (x : J)

/-- The coordinate `t` in `x = t • 1 + s • (c 0 - c 1) + u` is half the sum of the coordinates of
`x` along `c 0` and `c 1`. -/
@[simp]
theorem fst_rankTwoEquiv : (rankTwoEquiv K hc x).fst =
    ⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x + primitiveCoord K (hc.isPrimitive 1) x) := by
  rw [rankTwoEquiv, LinearEquiv.trans_apply, SpinFactor.toProd_symm_apply, SpinFactor.fst_mk]
  rfl

/-- The coordinate `s` in `x = t • 1 + s • (c 0 - c 1) + u` is half the difference of the
coordinates of `x` along `c 0` and `c 1`. -/
@[simp]
theorem fst_snd_rankTwoEquiv : (rankTwoEquiv K hc x).snd.fst =
    ⅟(2 : K) * (primitiveCoord K (hc.isPrimitive 0) x - primitiveCoord K (hc.isPrimitive 1) x) := by
  rw [rankTwoEquiv, LinearEquiv.trans_apply, SpinFactor.toProd_symm_apply, SpinFactor.snd_mk]
  rfl

/-- The component `u` in `x = t • 1 + s • (c 0 - c 1) + u` is the projection of `x` to the Peirce
half-space of `c 0`. -/
@[simp]
theorem coe_snd_snd_rankTwoEquiv :
    ((rankTwoEquiv K hc x).snd.snd : J) = peirceHalf K (c 0) x := by
  rw [rankTwoEquiv, LinearEquiv.trans_apply, SpinFactor.toProd_symm_apply, SpinFactor.snd_mk]
  rfl

end Coordinates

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
  module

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
@[simp]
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
    rw [rankTwoEquiv_symm_apply, SpinFactor.fst_one, SpinFactor.snd_one,
      Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, one_smul, zero_smul, add_zero, add_zero]
  rw [← h, LinearEquiv.apply_symm_apply]

end RankTwoEquiv

end TauCeti.Jordan
