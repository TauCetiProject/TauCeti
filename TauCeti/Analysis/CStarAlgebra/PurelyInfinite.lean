/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.Infinite
public import TauCeti.Analysis.CStarAlgebra.Simple
import TauCeti.Algebra.Order.Star.Basic

/-!
# Purely infinite simple C⋆-algebras

A C⋆-algebra `A` is **purely infinite simple** (`TauCeti.IsPurelyInfiniteSimple`) if it is simple
(`TauCeti.IsCStarSimple`: nonzero, with no closed two-sided ideals other than `⊥` and `⊤`) and every
nonzero closed hereditary C⋆-subalgebra of `A` contains an infinite projection
(`TauCeti.IsInfiniteProjection`) (Rørdam, §4.1). The Cuntz algebras `O_n` are the basic examples;
the Kirchberg algebras of the classification theory are the separable nuclear ones.

## Main results

* `TauCeti.IsHereditary.isInfiniteProjection_coe_iff`: a projection of a hereditary
  `⋆`-subalgebra `B` is infinite in `B` exactly when it is infinite in the ambient algebra, because
  every witness of infiniteness lies in the corner of the projection, hence in `B`.
* `TauCeti.IsPurelyInfiniteSimple.isInfiniteProjection`: in a purely infinite simple C⋆-algebra
  every nonzero projection `p` is infinite. The corner `p A p` is a nonzero hereditary
  C⋆-subalgebra, so it contains an infinite projection `q ≤ p`, and then `p` is infinite
  (`TauCeti.IsInfiniteProjection.of_le`). In particular the unit of a unital purely infinite simple
  C⋆-algebra is infinite (`TauCeti.IsPurelyInfiniteSimple.isInfiniteProjection_one`).
* `TauCeti.IsPurelyInfiniteSimple.of_isHereditary`: a nonzero closed hereditary C⋆-subalgebra of
  a purely infinite simple C⋆-algebra is purely infinite simple; in particular so is every corner
  `p A p` of a nonzero projection `p`.
* `TauCeti.not_isPurelyInfiniteSimple_of_isMulCommutative`: no commutative C⋆-algebra is purely
  infinite simple, since a commutative ring has no infinite projection. For instance `ℂ` is simple
  but not purely infinite.

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
* J. Cuntz, *K-theory for certain C*-algebras*, Ann. of Math. 113 (1981), 181–197.
-/

public section

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

variable (A) in
/-- A C⋆-algebra is **purely infinite simple** if it is simple and every nonzero closed hereditary
C⋆-subalgebra contains an infinite projection. -/
structure IsPurelyInfiniteSimple : Prop where
  /-- A purely infinite simple C⋆-algebra is simple. -/
  isCStarSimple : IsCStarSimple A
  /-- Every nonzero closed hereditary C⋆-subalgebra contains an infinite projection. -/
  exists_isInfiniteProjection : ∀ B : NonUnitalStarSubalgebra ℂ A, IsClosed (B : Set A) →
    IsHereditary B → B ≠ ⊥ → ∃ p ∈ B, IsInfiniteProjection p

/-- Unfold the definition of a purely infinite simple C⋆-algebra. -/
theorem isPurelyInfiniteSimple_iff : IsPurelyInfiniteSimple A ↔ IsCStarSimple A ∧
    ∀ B : NonUnitalStarSubalgebra ℂ A, IsClosed (B : Set A) → IsHereditary B → B ≠ ⊥ →
      ∃ p ∈ B, IsInfiniteProjection p :=
  ⟨fun h ↦ ⟨h.isCStarSimple, h.exists_isInfiniteProjection⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Commutative C⋆-algebras are not purely infinite simple**: a commutative ring has no infinite
projection, while a purely infinite simple C⋆-algebra, being nonzero, has one. -/
theorem not_isPurelyInfiniteSimple_of_isMulCommutative [IsMulCommutative A] :
    ¬ IsPurelyInfiniteSimple A := fun h ↦ by
  have := h.isCStarSimple.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨p, -, hp⟩ := h.exists_isInfiniteProjection ⊤ (by simp)
    NonUnitalStarSubalgebra.isHereditary_top
    fun h ↦ ha (NonUnitalStarAlgebra.mem_bot.mp (h ▸ NonUnitalStarAlgebra.mem_top))
  exact not_isInfiniteProjection_of_isMulCommutative p hp

variable [StarOrderedRing A]

/-- **Infiniteness in a hereditary subalgebra**: a projection `p` of a hereditary `⋆`-subalgebra
`B` is infinite in `B` exactly when it is infinite in `A`. A witness `v` of infiniteness in `A`
satisfies `v = p v p`, so it lies in `B`. -/
theorem IsHereditary.isInfiniteProjection_coe_iff {B : NonUnitalStarSubalgebra ℂ A}
    (hB : IsHereditary B) {p : B} : IsInfiniteProjection (p : A) ↔ IsInfiniteProjection p := by
  have hproj : IsStarProjection (p : A) ↔ IsStarProjection p := by
    simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, ← MulMemClass.coe_mul,
      ← StarMemClass.coe_star, Subtype.val_inj]
  rw [isInfiniteProjection_iff, isInfiniteProjection_iff]
  refine ⟨fun ⟨hp, v, hv, hvp, hne⟩ ↦ ?_, fun ⟨hp, v, hv, hvp, hne⟩ ↦ ?_⟩
  · -- The witness `v = p v p` lies in `B`.
    have hpvp : (p : A) * v * p = v :=
      IsIdempotentElem.mul_mul_eq_self_of_le hp.isIdempotentElem hv.le hvp
    let w : B := ⟨v, hpvp ▸ hB.mul_mem p.property v p.property⟩
    refine ⟨hproj.mp hp, w, Subtype.ext hv, Subtype.coe_le_coe.mp hvp,
      fun h ↦ hne (congrArg Subtype.val h)⟩
  · refine ⟨hproj.mpr hp, v, congrArg Subtype.val hv, Subtype.coe_le_coe.mpr hvp,
      fun h ↦ hne (Subtype.ext h)⟩

namespace IsPurelyInfiniteSimple

/-- **Every nonzero projection of a purely infinite simple C⋆-algebra is infinite.** -/
theorem isInfiniteProjection (h : IsPurelyInfiniteSimple A) {p : A} (hp : IsStarProjection p)
    (hp0 : p ≠ 0) : IsInfiniteProjection p := by
  -- The corner `p A p` is a nonzero closed hereditary subalgebra containing `p`.
  obtain ⟨q, hq, hqi⟩ := h.exists_isInfiniteProjection
    (CStarAlgebra.hereditarySubalgebra p hp.isSelfAdjoint) inferInstance
    (CStarAlgebra.isHereditary_hereditarySubalgebra p hp.isSelfAdjoint)
    (CStarAlgebra.hereditarySubalgebra_eq_bot_iff.not.mpr hp0)
  -- An infinite projection `q` of the corner lies below `p`.
  have hqp : q ≤ p := (hqi.isStarProjection.le_iff_conjugate_right_eq hp).mpr
    ((CStarAlgebra.mem_hereditarySubalgebra_iff_mul_mul_eq_self hp).mp hq)
  exact hqi.of_le hp hqp

/-- The unit of a unital purely infinite simple C⋆-algebra is an infinite projection. -/
theorem isInfiniteProjection_one {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : IsPurelyInfiniteSimple A) : IsInfiniteProjection (1 : A) :=
  have := h.isCStarSimple.nontrivial
  h.isInfiniteProjection (.one A) one_ne_zero

/-- **Hereditary subalgebras of purely infinite simple C⋆-algebras are purely infinite simple**:
a nonzero closed hereditary `⋆`-subalgebra `B` of a purely infinite simple C⋆-algebra is purely
infinite simple. A nonzero closed hereditary subalgebra of `B` is one of `A`, and an infinite
projection of `A` lying in `B` is infinite in `B`. -/
theorem of_isHereditary (h : IsPurelyInfiniteSimple A) {B : NonUnitalStarSubalgebra ℂ A}
    [hBc : IsClosed (B : Set A)] (hB : IsHereditary B) (hB0 : B ≠ ⊥) :
    IsPurelyInfiniteSimple B := by
  refine ⟨h.isCStarSimple.of_isHereditary hB hB0, fun C hCc hC hC0 ↦ ?_⟩
  let C' := C.map (NonUnitalStarSubalgebraClass.subtype B)
  have hC'c : IsClosed (C' : Set A) := by
    rw [NonUnitalStarSubalgebra.coe_map]
    exact hBc.isClosedMap_subtypeVal _ hCc
  have hC'0 : C' ≠ ⊥ := by
    have := NonUnitalStarSubalgebra.nontrivial_iff_ne_bot.mpr hC0
    obtain ⟨⟨c, hcC⟩, hc0⟩ := exists_ne (0 : C)
    refine NonUnitalStarSubalgebra.nontrivial_iff_ne_bot.mp
      ⟨⟨(c : A), c, hcC, rfl⟩, 0, fun h ↦ hc0 ?_⟩
    have hc : (c : A) = 0 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hc)
  obtain ⟨_, ⟨q, hqC, rfl⟩, hq⟩ := h.exists_isInfiniteProjection C' hC'c
    (NonUnitalStarSubalgebra.isHereditary_map_subtype hB hC) hC'0
  exact ⟨q, hqC, hB.isInfiniteProjection_coe_iff.mp hq⟩

end IsPurelyInfiniteSimple

end TauCeti
