/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.CategoryTheory.Preadditive.BiproductEnd
import TauCeti.RingTheory.Idempotents.Corner.Semisimple

/-!
# Semisimple endomorphism rings in an additive closure

Let `C` be a preadditive category. If the endomorphism ring of an object `M` is semisimple, so is
the endomorphism ring of every direct summand of `M`, being a corner of `End M`
(`CategoryTheory.Retract.isSemisimpleRing_end`), and that of every finite biproduct `Mⁿ`, being the
ring of `n × n` matrices over `End M`. Hence every object of the additive closure `add M` has a
semisimple endomorphism ring (`TauCeti.isSemisimpleRing_end_of_additiveClosure`). The idempotent
completion of `C` keeps the semisimplicity of endomorphism rings
(`CategoryTheory.Idempotents.Karoubi.isSemisimpleRing_end`), since each of its objects is a direct
summand of an object of `C`.

It follows that a finite biproduct, with repetitions, of members of a hom-orthogonal family has a
semisimple endomorphism ring as soon as each of these members has one
(`CategoryTheory.HomOrthogonal.isSemisimpleRing_end_biproduct`): it lies in the additive closure of
the biproduct of the distinct members, whose endomorphism ring is a product. An example is a
family over a field whose members have only scalar endomorphisms. Neither kernels nor split
idempotents are assumed, so that the criterion applies before the category is known to be abelian;
for abelian categories see `CategoryTheory.IsSemisimpleObject.isSemisimpleRing_end`.
-/

public section

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- A direct summand of an object with semisimple endomorphism ring has a semisimple endomorphism
ring. -/
theorem CategoryTheory.Retract.isSemisimpleRing_end {X Y : C} (h : Retract Y X)
    [IsSemisimpleRing (End X)] : IsSemisimpleRing (End Y) := by
  have he : IsIdempotentElem (End.of (h.r ≫ h.i)) := End.ext <| by simp
  have := he.isSemisimpleRing_corner
  exact (he.endRingEquivCorner h.i h.r h.retract rfl).symm.isSemisimpleRing

/-- **The endomorphism ring of an object of the idempotent completion is semisimple** when that of
the underlying object of `C` is, because the object is a direct summand of the image of the
underlying object. -/
instance CategoryTheory.Idempotents.Karoubi.isSemisimpleRing_end (P : Idempotents.Karoubi C)
    [IsSemisimpleRing (End P.X)] : IsSemisimpleRing (End P) := by
  have : IsSemisimpleRing (End ((Idempotents.toKaroubi C).obj P.X)) :=
    ((Functor.FullyFaithful.ofFullyFaithful (Idempotents.toKaroubi C)).ringEquivEnd
      P.X).isSemisimpleRing
  exact P.retract.isSemisimpleRing_end

variable [HasFiniteBiproducts C]

/-- **If the endomorphism ring of `M` is semisimple, so is that of every object of `add M`.** -/
theorem TauCeti.isSemisimpleRing_end_of_additiveClosure {M X : C} [IsSemisimpleRing (End M)]
    (hX : additiveClosure M X) : IsSemisimpleRing (End X) := by
  obtain ⟨n, ⟨h⟩⟩ := additiveClosure_iff.1 hX
  have : IsSemisimpleRing (End (⨁ fun _ : Fin n ↦ M)) :=
    (biproduct.isBilimit fun _ : Fin n ↦ M).endRingEquivMatrix.symm.isSemisimpleRing
  exact h.isSemisimpleRing_end

/-- **A finite biproduct of members of a hom-orthogonal family has a semisimple endomorphism ring**,
if the endomorphism ring of each member that occurs is semisimple. Members may be repeated. -/
theorem CategoryTheory.HomOrthogonal.isSemisimpleRing_end_biproduct {ι : Type*} {s : ι → C}
    (o : HomOrthogonal s) {α : Type*} [Finite α] (f : α → ι)
    [∀ a, IsSemisimpleRing (End (s (f a)))] : IsSemisimpleRing (End (⨁ fun a ↦ s (f a))) := by
  have := Fintype.ofFinite (Set.range f)
  let t : Set.range f → C := fun i ↦ s i
  have : ∀ i, IsSemisimpleRing (End (t i)) := by
    rintro ⟨_, a, rfl⟩
    exact inferInstanceAs (IsSemisimpleRing (End (s (f a))))
  have : IsSemisimpleRing (End (⨁ t)) :=
    ((biproduct.isBilimit t).endRingEquivPi fun _ _ h ↦
      o (Subtype.coe_injective.ne h)).symm.isSemisimpleRing
  exact TauCeti.isSemisimpleRing_end_of_additiveClosure (M := ⨁ t) <|
    (TauCeti.additiveClosure _).prop_of_isLimit_fan (biproduct.isLimit _) fun a ↦
      TauCeti.additiveClosure_biproduct_summand t ⟨f a, a, rfl⟩
