/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
import TauCeti.Algebra.Ring.Semireal

/-!
# Positivity criteria, subrings and additive torsion in formally real rings

An additive map strictly positive on squares of nonzero elements certifies formal reality
when left addition in the codomain is monotone (`IsFormallyReal.of_map_mul_self_pos`).
Indeed, the map is strictly positive on every nonempty sum of such squares
(`IsSumNonzeroSq.map_pos`). In particular, a trace that is strictly positive on squares
of nonzero elements witnesses formal reality.

Formal reality pulls back along an injective ring homomorphism, even if it does not preserve
the unit. In particular this applies to individual factors of a product of rings, and to
subsemirings without unit (`NonUnitalSubsemiringClass.instIsFormallyReal`).
Products inherit formal reality by projecting sums of squares with `IsSumSq.map`.

In a formally real ring, an element with vanishing square is zero, and so is `a` whenever
`a * a + s = 0` for a sum of squares `s`. If `n • a = 0` for a positive
natural number `n`, then `n • (a * a) = (n • a) * a` is a sum of `n` squares equal to zero, so
`a * a = 0` and therefore `a = 0`. Hence a formally real ring has unique division by positive
natural numbers (`HasUniqueDiv.of_isFormallyReal`), so it is additively torsion-free.
-/

public section

/-- An additive map positive on squares of nonzero elements is positive on every nonempty
sum of such squares when left addition in the codomain is monotone. -/
theorem IsSumNonzeroSq.map_pos {R M F : Type*} [Add R] [Zero R] [Mul R]
    [AddZeroClass M] [Preorder M] [AddLeftMono M] [FunLike F R M] [AddHomClass F R M]
    {s : R} (hs : IsSumNonzeroSq s) (f : F) (hf : ∀ x : R, x ≠ 0 → 0 < f (x * x)) :
    0 < f s := by
  induction hs with
  | sq ha => exact hf _ ha
  | sq_add ha _ ih =>
    rw [map_add]
    exact Left.add_pos_of_pos_of_nonneg (hf _ ha) ih.le

namespace IsFormallyReal

/-- If left addition in the codomain is monotone, an additive functional strictly positive
on squares of nonzero elements witnesses formal reality. -/
theorem of_map_mul_self_pos {R M F : Type*} [AddCommMonoid R] [Mul R]
    [AddZeroClass M] [Preorder M] [AddLeftMono M]
    [FunLike F R M] [AddMonoidHomClass F R M] (f : F) (hf : ∀ x : R, x ≠ 0 → 0 < f (x * x)) :
    IsFormallyReal R where
  not_isSumNonzeroSq_zero h := by
    simpa only [map_zero, lt_self_iff_false] using h.map_pos f hf

variable {R : Type*} [NonUnitalNonAssocSemiring R] [IsFormallyReal R]

/-- In a formally real ring, an element whose square vanishes is zero. -/
theorem eq_zero_of_mul_self_eq_zero {a : R} (h : a * a = 0) : a = 0 := by
  by_contra ha
  exact not_isSumNonzeroSq_zero (h ▸ IsSumNonzeroSq.sq ha)

/-- In a formally real ring, `a * a + s = 0` with `s` a sum of squares forces `a = 0`. This is the
converse of `IsFormallyReal.of_eq_zero_of_mul_self_add`. -/
theorem eq_zero_of_mul_self_add {s a : R} (hs : IsSumSq s) (h : a * a + s = 0) : a = 0 :=
  eq_zero_of_mul_self_eq_zero <| eq_zero_of_add_right (.mul_self a) hs h

/-- A formally real ring has no additive torsion: `n • a = 0` with `n ≠ 0` forces `a = 0`. -/
theorem eq_zero_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {a : R} (h : n • a = 0) : a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hn)
  refine eq_zero_of_mul_self_add
    (AddSubmonoid.mem_sumSq.mp (nsmul_mem (AddSubmonoid.mem_sumSq.mpr (.mul_self a)) k)) ?_
  rw [← succ_nsmul', ← AddMonoidHom.mulRight_apply, ← map_nsmul, AddMonoidHom.mulRight_apply,
    h, zero_mul]

/-- A ring embedded in a formally real ring is formally real, even for a non-unital
embedding. -/
theorem of_injective {S F : Type*} [NonUnitalNonAssocSemiring S] [FunLike F S R]
    [NonUnitalRingHomClass F S R] (f : F) (hf : Function.Injective f) : IsFormallyReal S := by
  refine of_eq_zero_of_mul_self_add fun {s a} hs h ↦ hf ?_
  rw [map_zero]
  exact eq_zero_of_mul_self_add (hs.map f) (by simpa using congrArg f h)

end IsFormallyReal

/-- A subsemiring without unit of a formally real ring is formally real. -/
instance NonUnitalSubsemiringClass.instIsFormallyReal {S R : Type*} [NonUnitalNonAssocSemiring R]
    [IsFormallyReal R] [SetLike S R] [NonUnitalSubsemiringClass S R] (s : S) :
    IsFormallyReal s :=
  .of_injective (NonUnitalSubsemiringClass.subtype s) Subtype.val_injective

/-- A formally real ring has unique division by positive natural numbers. -/
instance HasUniqueDiv.of_isFormallyReal {R : Type*} [NonUnitalNonAssocRing R]
    [IsFormallyReal R] : HasUniqueDiv R where
  nsmul_right_injective _ hn _ _ h :=
    sub_eq_zero.mp <| IsFormallyReal.eq_zero_of_nsmul_eq_zero hn <| by
      simp only [nsmul_sub, h, sub_self]

/-- A dependent product of formally real nonunital, nonassociative semirings is formally real. -/
instance Pi.instIsFormallyReal {ι : Type*} {A : ι → Type*}
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, IsFormallyReal (A i)] :
    IsFormallyReal (∀ i, A i) := by
  refine IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs h ↦ funext fun i ↦ ?_
  exact IsFormallyReal.eq_zero_of_mul_self_add (hs.map (Pi.evalNonUnitalRingHom A i))
    (congrFun h i)

/-- A binary product of formally real nonunital, nonassociative semirings is formally real. -/
instance Prod.instIsFormallyReal {A B : Type*}
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
    [IsFormallyReal A] [IsFormallyReal B] : IsFormallyReal (A × B) := by
  refine IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs h ↦ Prod.ext ?_ ?_
  · exact IsFormallyReal.eq_zero_of_mul_self_add (hs.map (NonUnitalRingHom.fst A B))
      (congrArg Prod.fst h)
  · exact IsFormallyReal.eq_zero_of_mul_self_add (hs.map (NonUnitalRingHom.snd A B))
      (congrArg Prod.snd h)
