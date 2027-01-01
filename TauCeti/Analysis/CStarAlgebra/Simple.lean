/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Simple C⋆-algebras

A C⋆-algebra `A` is **simple** (`TauCeti.IsCStarSimple`) if it is nonzero and its only closed
two-sided ideals are `⊥` and `⊤`. This is weaker than Mathlib's algebraic `IsSimpleRing`, which
constrains all two-sided ideals: the compact operators on an infinite-dimensional Hilbert space
are simple as a C⋆-algebra, while the finite-rank operators form a proper nonzero two-sided ideal.
Simplicity in this sense is the standing hypothesis of the classification of purely infinite
simple C⋆-algebras.

The two notions are related as follows.

* Algebraic simplicity implies C⋆-simplicity (`TauCeti.IsCStarSimple.of_isSimpleRing`).
* For unital C⋆-algebras they coincide (`TauCeti.isCStarSimple_iff_isSimpleRing`), because the
  closure of a proper ideal of a unital Banach algebra is proper.

In a simple C⋆-algebra every nonzero element is full, that is, generates the whole algebra as a
closed two-sided ideal (`TauCeti.IsCStarSimple.isFull_iff_ne_zero`). A nonzero closed hereditary
C⋆-subalgebra of a simple C⋆-algebra is again simple (`TauCeti.IsCStarSimple.of_isHereditary`),
since its closed ideals correspond to the closed ideals of the ambient algebra that it generates
(`NonUnitalStarSubalgebra.restrictIdeal_inducedClosedIdeal`). Simplicity is invariant under
`⋆`-isomorphism (`StarAlgEquiv.isCStarSimple_iff`).

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer, 2006, II.5.3.5 and II.5.4.
-/

public section

namespace TauCeti

section Defs

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- A C⋆-algebra is **simple** if it is nonzero and its only closed two-sided ideals are `⊥` and
`⊤`. Unlike `IsSimpleRing`, ideals that are not norm closed are not constrained. -/
structure IsCStarSimple : Prop where
  /-- A simple C⋆-algebra is nonzero. -/
  nontrivial : Nontrivial A
  /-- The only closed two-sided ideals of a simple C⋆-algebra are `⊥` and `⊤`. -/
  eq_bot_or_eq_top : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

variable {A}

/-- Unfold the definition of a simple C⋆-algebra. -/
theorem isCStarSimple_iff : IsCStarSimple A ↔
    Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤ :=
  ⟨fun h ↦ ⟨h.nontrivial, h.eq_bot_or_eq_top⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An algebraically simple C⋆-algebra is simple as a C⋆-algebra. -/
theorem IsCStarSimple.of_isSimpleRing [IsSimpleRing A] : IsCStarSimple A :=
  ⟨inferInstance, fun I _ ↦ IsSimpleRing.simple.eq_bot_or_eq_top I⟩

/-- In a simple C⋆-algebra every nonzero element is full: the closed two-sided ideal it generates
is the whole algebra. -/
theorem IsCStarSimple.isFull (h : IsCStarSimple A) {a : A} (ha : a ≠ 0) : IsFull a :=
  IsFull.of_ne_zero h.eq_bot_or_eq_top ha

/-- In a simple C⋆-algebra an element is full exactly when it is nonzero. -/
theorem IsCStarSimple.isFull_iff_ne_zero (h : IsCStarSimple A) {a : A} : IsFull a ↔ a ≠ 0 := by
  have := h.nontrivial
  refine ⟨?_, h.isFull⟩
  rintro ha rfl
  exact not_isFull_zero ha

/-- A C⋆-algebra `⋆`-isomorphic to a simple C⋆-algebra is simple. -/
theorem IsCStarSimple.of_starAlgEquiv {B : Type*} [NonUnitalCStarAlgebra B] (h : IsCStarSimple A)
    (e : A ≃⋆ₐ[ℂ] B) : IsCStarSimple B := by
  refine ⟨have := h.nontrivial; e.symm.surjective.nontrivial, fun I hI ↦ ?_⟩
  -- Pull `I` back to a closed ideal of `A` along the order isomorphism of ideal lattices.
  let φ := (RingEquiv.ofClass e).symm.mapTwoSidedIdeal
  have hcl : IsClosed (φ I : Set A) := by
    convert hI.preimage (StarAlgEquiv.isometry e).continuous using 1
    ext x
    simp [φ, RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
  simpa using h.eq_bot_or_eq_top _ hcl

/-- Simplicity of C⋆-algebras is invariant under `⋆`-isomorphism. -/
theorem _root_.StarAlgEquiv.isCStarSimple_iff {B : Type*} [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsCStarSimple A ↔ IsCStarSimple B :=
  ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

end Defs

section Unital

variable {A : Type*} [CStarAlgebra A]

/-- A unital simple C⋆-algebra is algebraically simple: the closure of a proper two-sided ideal is
proper. -/
theorem IsCStarSimple.isSimpleRing (h : IsCStarSimple A) : IsSimpleRing A :=
  have := h.nontrivial
  -- The closure of a proper ideal is proper because the units form an open set.
  .of_eq_bot_or_eq_top <| TwoSidedIdeal.eq_bot_or_eq_top_of_forall_isClosed Units.isOpen
    h.eq_bot_or_eq_top

/-- For unital C⋆-algebras, simplicity as a C⋆-algebra is algebraic simplicity. -/
theorem isCStarSimple_iff_isSimpleRing : IsCStarSimple A ↔ IsSimpleRing A :=
  ⟨IsCStarSimple.isSimpleRing, fun _ ↦ .of_isSimpleRing⟩

end Unital

section Hereditary

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Hereditary subalgebras of simple C⋆-algebras are simple**: a nonzero closed hereditary
`⋆`-subalgebra `B` of a simple C⋆-algebra is simple. -/
theorem IsCStarSimple.of_isHereditary (h : IsCStarSimple A) {B : NonUnitalStarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (hB : IsHereditary B) (hB0 : B ≠ ⊥) : IsCStarSimple B := by
  refine ⟨NonUnitalStarSubalgebra.nontrivial_iff_ne_bot.mpr hB0, fun K hK ↦ ?_⟩
  -- A closed ideal `K` of `B` is the restriction of the closed ideal of `A` that it generates,
  -- which is `⊥` or `⊤`.
  rw [← B.restrictIdeal_inducedClosedIdeal hB K (hK := hK)]
  rcases h.eq_bot_or_eq_top _ (B.isClosed_inducedClosedIdeal K) with hK' | hK'
  · exact .inl (hK' ▸ B.restrictIdeal_bot)
  · exact .inr (hK' ▸ B.restrictIdeal_top)

end Hereditary

end TauCeti
