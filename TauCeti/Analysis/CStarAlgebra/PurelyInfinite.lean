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
  `⋆`-subalgebra `B` is infinite in `B` exactly when it is infinite in the ambient algebra.
* `TauCeti.IsPurelyInfiniteSimple.isInfiniteProjection`: in a purely infinite simple C⋆-algebra
  every nonzero projection is infinite. In particular the unit of a unital purely infinite simple
  C⋆-algebra is infinite (`TauCeti.IsPurelyInfiniteSimple.isInfiniteProjection_one`).
* `TauCeti.IsPurelyInfiniteSimple.of_isHereditary`: a nonzero closed hereditary C⋆-subalgebra of
  a purely infinite simple C⋆-algebra is purely infinite simple; in particular so is every corner
  `p A p` of a nonzero projection `p`.
* `StarAlgEquiv.isPurelyInfiniteSimple_iff`: pure infiniteness is invariant under
  `⋆`-isomorphism.
* `TauCeti.not_isPurelyInfiniteSimple_of_isMulCommutative`: no commutative C⋆-algebra is purely
  infinite simple. For instance `ℂ` is simple but not purely infinite.

## Implementation notes

The definition takes the order on `A` as a parameter `[PartialOrder A]`, and heredity and
infiniteness are computed in that order. It is Rørdam's notion when the order is the C⋆-order,
that is, under `[StarOrderedRing A]`, which every result below assumes except the unfolding lemma
`TauCeti.isPurelyInfiniteSimple_iff` and the commutative non-example.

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
C⋆-subalgebra contains an infinite projection. Heredity and infiniteness are taken with respect to
the given order on `A`; this is the C⋆-notion when `[StarOrderedRing A]` holds. -/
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

/-- **Commutative C⋆-algebras are not purely infinite simple**, for any order on `A`. -/
@[simp]
theorem not_isPurelyInfiniteSimple_of_isMulCommutative [IsMulCommutative A] :
    ¬ IsPurelyInfiniteSimple A := fun h ↦ by
  -- A commutative ring has no infinite projection, while the nonzero closed hereditary
  -- subalgebra `⊤` contains one.
  have := h.isCStarSimple.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨p, -, hp⟩ := h.exists_isInfiniteProjection ⊤ (by simp)
    NonUnitalStarSubalgebra.isHereditary_top
    fun h ↦ ha (NonUnitalStarAlgebra.mem_bot.mp (h ▸ NonUnitalStarAlgebra.mem_top))
  exact not_isInfiniteProjection_of_isMulCommutative p hp

variable [StarOrderedRing A]

/-- **Infiniteness in a hereditary subalgebra**: a projection `p` of a hereditary `⋆`-subalgebra
`B` is infinite in `B` exactly when it is infinite in `A`. -/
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
infinite simple. -/
theorem of_isHereditary (h : IsPurelyInfiniteSimple A) {B : NonUnitalStarSubalgebra ℂ A}
    [hBc : IsClosed (B : Set A)] (hB : IsHereditary B) (hB0 : B ≠ ⊥) :
    IsPurelyInfiniteSimple B := by
  -- A nonzero closed hereditary subalgebra of `B` is one of `A`, and an infinite projection of `A`
  -- lying in `B` is infinite in `B`.
  refine ⟨h.isCStarSimple.of_isHereditary hB hB0, fun C hCc hC hC0 ↦ ?_⟩
  let C' := C.map (NonUnitalStarSubalgebraClass.subtype B)
  have hC'c : IsClosed (C' : Set A) := by
    rw [NonUnitalStarSubalgebra.coe_map]
    exact hBc.isClosedMap_subtypeVal _ hCc
  have hC'0 : C' ≠ ⊥ := fun h ↦ hC0 <| NonUnitalStarSubalgebra.map_injective Subtype.val_injective
    (h.trans (NonUnitalStarAlgebra.map_bot _).symm)
  obtain ⟨_, ⟨q, hqC, rfl⟩, hq⟩ := h.exists_isInfiniteProjection C' hC'c
    (NonUnitalStarSubalgebra.isHereditary_map_subtype hB hC) hC'0
  exact ⟨q, hqC, hB.isInfiniteProjection_coe_iff.mp hq⟩

/-- A C⋆-algebra `⋆`-isomorphic to a purely infinite simple C⋆-algebra is purely infinite
simple. -/
theorem of_starAlgEquiv {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (h : IsPurelyInfiniteSimple A) (e : A ≃⋆ₐ[ℂ] B) : IsPurelyInfiniteSimple B := by
  refine ⟨h.isCStarSimple.of_starAlgEquiv e, fun D hDc hD hD0 ↦ ?_⟩
  -- Pull `D` back to a nonzero closed hereditary subalgebra of `A`.
  let D' := D.comap (NonUnitalStarAlgHom.ofClass e)
  have hD'c : IsClosed (D' : Set A) := hDc.preimage (StarAlgEquiv.isometry e).continuous
  have hD' : IsHereditary D' := isHereditary_def.mpr fun _ _ ha hab hb ↦
    hD.mem_of_le (map_nonneg e ha) (OrderHomClass.mono e hab) hb
  have hD'0 : D' ≠ ⊥ := fun h ↦ hD0 <| eq_bot_iff.mpr fun y hy ↦ by
    have hy' : e.symm y ∈ D' := by simpa [D', NonUnitalStarSubalgebra.mem_comap] using hy
    simpa [h, NonUnitalStarAlgebra.mem_bot] using hy'
  obtain ⟨p, hp, hpi⟩ := h.exists_isInfiniteProjection D' hD'c hD' hD'0
  exact ⟨e p, hp, (isInfiniteProjection_map_iff e).mpr hpi⟩

end IsPurelyInfiniteSimple

/-- Pure infiniteness of simple C⋆-algebras is invariant under `⋆`-isomorphism. -/
theorem _root_.StarAlgEquiv.isPurelyInfiniteSimple_iff {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    IsPurelyInfiniteSimple A ↔ IsPurelyInfiniteSimple B :=
  ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

end TauCeti
