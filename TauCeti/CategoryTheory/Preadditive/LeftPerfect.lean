/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Semilocal
public import TauCeti.CategoryTheory.Preadditive.Semiperfect
public import TauCeti.RingTheory.Jacobson.LeftPerfect
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.SingleObj
import TauCeti.CategoryTheory.Preadditive.Radical.Functor
import TauCeti.CategoryTheory.Preadditive.Radical.Nilpotent
import TauCeti.CategoryTheory.Preadditive.Radical.SingleObj
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Quotient

/-!
# Left perfect preadditive categories

A preadditive category `C` is **left perfect** (`TauCeti.IsLeftPerfectCategory C`) when it is
semilocal, so that every endomorphism ring `End X` is semilocal, and its radical `J(C)` is
T-nilpotent as a left ideal: every sequence `c₀ ⟶ c₁ ⟶ ⋯` of radical morphisms has a vanishing
composite `c₀ ⟶ cₙ`. This is condition (7) of Simson's Theorem 5.4, with the semisimplicity of the
radical quotient `C ⧸ J(C)` expressed through the endomorphism rings
`End X ⧸ Ring.jacobson (End X)` as in Simson's Proposition 1.2; for a small additive category, that
theorem identifies these as the categories over which every module has a projective cover. Right
perfectness of `C` is left perfectness of `Cᵒᵖ`.

A semilocal category whose radical is nilpotent is perfect on both sides
(`TauCeti.IsLeftPerfectCategory.of_pow_eq_bot`, `TauCeti.IsLeftPerfectCategory.op_of_pow_eq_bot`).
In a left perfect category every element of the radical of an endomorphism ring is nilpotent, so
idempotents lift modulo the radical and every `End X` is a semiperfect ring
(`TauCeti.IsLeftPerfectCategory.isSemiperfectRing_end`), so `C` is a semiperfect category
(`TauCeti.IsLeftPerfectCategory.isSemiperfectCategory`).

For a ring `A`, the one-object category `SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules,
is left perfect exactly when `A` is a left perfect ring
(`TauCeti.isLeftPerfectCategory_singleObj_iff`), the radical of `SingleObj Aᵐᵒᵖ` corresponding to
the Jacobson radical of `A`. Through this comparison a semiprimary ring is left perfect
(`TauCeti.IsLeftPerfectRing.of_isSemiprimaryRing`), and so, its opposite being semiprimary, also
right perfect; in particular left Artinian rings are perfect on both sides.

## Main definitions

* `TauCeti.IsLeftPerfectCategory C`: `C` is semilocal and its radical is T-nilpotent as a left
  ideal.

## Main results

* `CategoryTheory.Functor.isLeftPerfectCategory_of_fullyFaithful`: a fully faithful additive
  functor reflects left perfectness.
* `TauCeti.IsLeftPerfectCategory.of_pow_eq_bot`, `TauCeti.IsLeftPerfectCategory.op_of_pow_eq_bot`:
  a semilocal category with nilpotent radical is left and right perfect.
* `TauCeti.IsLeftPerfectCategory.isNilpotent_of_mem_jacobson`: radical endomorphisms in a left
  perfect category are nilpotent.
* `TauCeti.IsLeftPerfectCategory.isSemiperfectRing_end`,
  `TauCeti.IsLeftPerfectCategory.isSemiperfectCategory`: the endomorphism rings of a left perfect
  category are semiperfect, so it is a semiperfect category.
* `TauCeti.isLeftPerfectCategory_singleObj_iff`: `SingleObj Aᵐᵒᵖ` is left perfect iff the ring
  `A` is.
* `TauCeti.IsLeftPerfectRing.of_isSemiprimaryRing`: a semiprimary ring is left perfect.

## References

* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Proposition 1.2 and Theorem 5.4 (7), (8), p. 108, for covariant
  functors, applied here to `Cᵒᵖ`.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, §3, Example (1), p. 475.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Definition (23.18) and Corollary (23.19), p. 353.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preadditive category is **left perfect** if it is semilocal and its radical is T-nilpotent as
a left ideal: every sequence `c₀ ⟶ c₁ ⟶ ⋯` of radical morphisms has a vanishing composite
`c₀ ⟶ cₙ`. -/
class IsLeftPerfectCategory : Prop extends IsSemilocalCategory C where
  /-- The radical of a left perfect category is T-nilpotent as a left ideal. -/
  isTNilpotent : (jacobsonRadicalIdeal C).toLeftMorphismIdeal.IsTNilpotent

variable {C}

namespace IsLeftPerfectCategory

/-- **A fully faithful additive functor reflects left perfectness**: a preadditive category that
embeds fully faithfully into a left perfect one is left perfect. -/
theorem _root_.CategoryTheory.Functor.isLeftPerfectCategory_of_fullyFaithful {D : Type*}
    [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    [IsLeftPerfectCategory D] : IsLeftPerfectCategory C where
  toIsSemilocalCategory := F.isSemilocalCategory_of_fullyFaithful
  isTNilpotent := LeftMorphismIdeal.isTNilpotent_iff.2 fun c f hf ↦ by
    have hmap (n : ℕ) : F.map ((Functor.ofSequence f).map (homOfLE (Nat.zero_le n))) =
        (Functor.ofSequence fun i ↦ F.map (f i)).map (homOfLE (Nat.zero_le n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Functor.ofSequence_map_homOfLE_le_succ _ (Nat.zero_le n), F.map_comp, ih,
          Functor.ofSequence_map_homOfLE_le_succ _ (Nat.zero_le n)]
    obtain ⟨n, hn⟩ := LeftMorphismIdeal.isTNilpotent_iff.1 (isTNilpotent (C := D)) _
        (fun i ↦ F.map (f i)) fun i ↦ by
        have hi := hf i
        rw [MorphismIdeal.toLeftMorphismIdeal_hom, jacobsonRadicalIdeal_hom] at hi ⊢
        exact F.map_mem_jacobsonRadical hi
    -- The image of a sequence of radical morphisms is radical, so its initial composites in `D`
    -- eventually vanish, and faithfulness pulls this vanishing back to `C`.
    exact ⟨n, F.map_injective (by rw [hmap, hn, F.map_zero])⟩

/-- **A semilocal category with nilpotent radical is left perfect.** -/
theorem of_pow_eq_bot [IsSemilocalCategory C] {n : ℕ} (h : jacobsonRadicalIdeal C ^ n = ⊥) :
    IsLeftPerfectCategory C where
  isTNilpotent := LeftMorphismIdeal.isTNilpotent_of_pow_eq_bot h

/-- **A semilocal category with nilpotent radical is right perfect**: its opposite category is
left perfect, the radical of `Cᵒᵖ` being the opposite of the radical of `C`. -/
theorem op_of_pow_eq_bot [IsSemilocalCategory C] {n : ℕ} (h : jacobsonRadicalIdeal C ^ n = ⊥) :
    IsLeftPerfectCategory Cᵒᵖ :=
  of_pow_eq_bot (n := n) <| by
    rw [jacobsonRadicalIdeal_op, ← MorphismIdeal.op_pow, h, MorphismIdeal.op_bot]

/-- Every element of the radical of an endomorphism ring in a left perfect category is
nilpotent. -/
theorem isNilpotent_of_mem_jacobson [IsLeftPerfectCategory C] {X : C} {f : End X}
    (hf : f ∈ Ring.jacobson (End X)) : IsNilpotent f :=
  isTNilpotent.isNilpotent <| by
    rw [MorphismIdeal.toLeftMorphismIdeal_hom, jacobsonRadicalIdeal_hom]
    exact mem_jacobsonRadical_self_iff_mem_jacobson.mpr hf

/-- **The endomorphism rings of a left perfect category are semiperfect**: they are semilocal, and
idempotents lift modulo their radicals, which are nil by T-nilpotence of the radical of `C`. -/
instance isSemiperfectRing_end [IsLeftPerfectCategory C] (X : C) : IsSemiperfectRing (End X) :=
  .of_forall_isNilpotent _ fun _ ↦ isNilpotent_of_mem_jacobson

/-- **A left perfect category is semiperfect**: its endomorphism rings are semiperfect. -/
instance isSemiperfectCategory [IsLeftPerfectCategory C] : IsSemiperfectCategory C where
  isSemiperfectRing_end _ := inferInstance

end IsLeftPerfectCategory

/-- **The one-object category of a ring is left perfect exactly when the ring is.** The left
`A`-modules are the modules over `SingleObj Aᵐᵒᵖ`, whose radical corresponds to the Jacobson
radical of `A`, with T-nilpotence of the radical corresponding to left T-nilpotence. -/
@[simp]
theorem isLeftPerfectCategory_singleObj_iff (A : Type*) [Ring A] :
    IsLeftPerfectCategory (SingleObj Aᵐᵒᵖ) ↔ IsLeftPerfectRing A := by
  have hsemi : IsSemilocalCategory (SingleObj Aᵐᵒᵖ) ↔ IsSemilocalRing A :=
    (isSemilocalCategory_singleObj_iff Aᵐᵒᵖ).trans (isSemilocalRing_mulOpposite_iff A)
  have hnil : (jacobsonRadicalIdeal (SingleObj Aᵐᵒᵖ)).toLeftMorphismIdeal.IsTNilpotent ↔
      IsLeftTNilpotent (Ring.jacobson A : Set A) := by
    rw [← LeftMorphismIdeal.singleObjOrderIso_jacobson,
      LeftMorphismIdeal.isTNilpotent_singleObjOrderIso_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := hsemi.mp h.toIsSemilocalCategory
    exact ⟨hnil.mp h.isTNilpotent⟩
  · have := hsemi.mpr h.toIsSemilocalRing
    exact ⟨hnil.mpr h.isLeftTNilpotent⟩

/-- The one-object category of a left perfect ring is left perfect. -/
instance (A : Type*) [Ring A] [IsLeftPerfectRing A] : IsLeftPerfectCategory (SingleObj Aᵐᵒᵖ) :=
  (isLeftPerfectCategory_singleObj_iff A).mpr ‹_›

/-- **A semiprimary ring is left perfect**: the radical of `SingleObj Aᵐᵒᵖ` is nilpotent with the
exponent of the radical of `A`. Applied to `Aᵐᵒᵖ`, which is again semiprimary, this makes a
semiprimary ring, for instance a left Artinian ring, also right perfect. -/
instance IsLeftPerfectRing.of_isSemiprimaryRing (A : Type*) [Ring A] [IsSemiprimaryRing A] :
    IsLeftPerfectRing A := by
  have : IsSemiprimaryRing (End (SingleObj.star Aᵐᵒᵖ)) :=
    (SingleObj.toEndRingEquiv Aᵐᵒᵖ).isSemiprimaryRing
  -- Every object of `SingleObj Aᵐᵒᵖ` is the unique object, a summand of itself.
  obtain ⟨n, hn⟩ := exists_jacobsonRadicalIdeal_pow_eq_bot (SingleObj.star Aᵐᵒᵖ) fun X ↦
    ⟨1, fun _ ↦ 𝟙 X, fun _ ↦ 𝟙 X, by simp⟩
  exact (isLeftPerfectCategory_singleObj_iff A).mp (.of_pow_eq_bot hn)

end TauCeti
