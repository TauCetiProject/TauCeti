/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Quiver
public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.CategoryTheory.Preadditive.Radical.IrreducibleMorphismQuiver.Valued
public import TauCeti.RingTheory.CentralIdempotent
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Irreducible
import TauCeti.Algebra.Category.FGModuleCat.RepresentationFinite
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Component
import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Weak components of the valued Auslander–Reiten quiver

Let `A` be an Artin algebra over a commutative Artinian ring `R`. Its valued Auslander–Reiten
quiver is the valued quiver of
`TauCeti.IrreducibleMorphismQuiver.valuationMatrix R fun M : ModuleCat A ↦ Module.Finite A M`: the
vertices are the isomorphism classes of finitely generated indecomposable `A`-modules, and there
is an arrow between two classes exactly when the modules admit an irreducible morphism
(`ModuleCat.nonempty_hom_valuedQuiver_of_iff`).

A weakly connected component of this quiver corresponds to a class of finitely generated
indecomposable modules closed under isomorphism and under irreducible morphisms in both
directions. Auslander's bounded-length theorem is stated for irreducible morphisms of
`FGModuleCat A`; these are the irreducible morphisms of `A`-modules between the same modules
(`FGModuleCat.isIrreducibleMorphism_hom`), so the theorem applies to such a class. It shows that
over a connected Artin algebra any component of bounded length contains every vertex, and the
algebra is representation-finite. In particular the valued Auslander–Reiten quiver of a connected
representation-finite Artin algebra is weakly connected.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Theorems VI.1.4 and VII.2.1.
-/

public section

namespace ModuleCat

open CategoryTheory TauCeti
open _root_.Quiver (WeaklyConnectedComponent)
open _root_.Quiver.WeaklyConnectedComponent (mk)
open scoped ModuleCat.Algebra

universe u v w

variable (R : Type u) {A : Type v} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
  [Module.Finite R A]

/-- In the valued Auslander–Reiten quiver of an Artin algebra, an arrow between the classes of two
finitely generated indecomposable modules exists exactly when there is an irreducible morphism
between the modules. -/
theorem nonempty_hom_valuedQuiver_of_iff {M N : ModuleCat.{w} A} (hM : Module.Finite A M)
    (hiM : Indecomposable M) (hN : Module.Finite A N) (hiN : Indecomposable N) :
    Nonempty ((ValuedQuiver.of (IrreducibleMorphismQuiver.of R hM hiM) : ValuedQuiver
        (IrreducibleMorphismQuiver.valuationMatrix R fun M : ModuleCat.{w} A ↦ Module.Finite A M)) ⟶
        ValuedQuiver.of (IrreducibleMorphismQuiver.of R hN hiN)) ↔
      ∃ f : M ⟶ N, IsIrreducibleMorphism f := by
  rw [ValuedQuiver.nonempty_hom_iff, IrreducibleMorphismQuiver.isSome_valuationMatrix_iff]
  let P : ObjectProperty (ModuleCat.{w} A) := fun M ↦ Module.Finite A M
  let eM := IrreducibleMorphismQuiver.representativeIso R (P := P) hM hiM
  let eN := IrreducibleMorphismQuiver.representativeIso R (P := P) hN hiN
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨_, (hf.iso_comp eM.inv).comp_iso eN.hom⟩,
    fun ⟨f, hf⟩ ↦ ⟨_, (hf.iso_comp eM.hom).comp_iso eN.inv⟩⟩

variable [Small.{w} A]

/-- **Auslander's bounded-component theorem.** If one weak component of the valued
Auslander–Reiten quiver of a connected Artin algebra has a uniform bound on the lengths of its
modules, then every vertex belongs to that component and the algebra is representation-finite. -/
theorem forall_weaklyConnectedComponent_mk_eq_and_isRepresentationFinite_of_length_le
    (hA : centralIdempotents A ⊆ {0, 1})
    (c : WeaklyConnectedComponent (ValuedQuiver
      (IrreducibleMorphismQuiver.valuationMatrix R fun M : ModuleCat.{w} A ↦ Module.Finite A M)))
    (b : ℕ) (hb : ∀ x, mk x = c → Module.length A x.vertex.representative ≤ b) :
    (∀ x, mk x = c) ∧ IsRepresentationFinite.{w} A := by
  let vtx (X : FGModuleCat.{w} A) (hX : Indecomposable X.obj) : ValuedQuiver
      (IrreducibleMorphismQuiver.valuationMatrix R fun M : ModuleCat.{w} A ↦ Module.Finite A M) :=
    .of (IrreducibleMorphismQuiver.of R ((ModuleCat.isFG_iff _).mp X.property) hX)
  let S : ObjectProperty (FGModuleCat.{w} A) :=
    fun X ↦ ∃ hX : Indecomposable X.obj, mk (vtx X hX) = c
  have hSiso : S.IsClosedUnderIsomorphisms := ⟨fun {X Y} e ⟨hX, hc⟩ ↦ by
    have hY : Indecomposable Y.obj := hX.of_iso ((ObjectProperty.ι _).mapIso e)
    have he : vtx X hX = vtx Y hY :=
      congrArg ValuedQuiver.of
        ((IrreducibleMorphismQuiver.of_eq_of_iff _ _ _ _).mpr ⟨(ObjectProperty.ι _).mapIso e⟩)
    exact ⟨hY, (congrArg mk he).symm.trans hc⟩⟩
  have hrep (x : ValuedQuiver (IrreducibleMorphismQuiver.valuationMatrix R
      fun M : ModuleCat.{w} A ↦ Module.Finite A M)) :
      vtx ⟨x.vertex.representative, (ModuleCat.isFG_iff _).mpr x.vertex.representative_property.1⟩
        x.vertex.representative_property.2 = x :=
    congrArg ValuedQuiver.of (IrreducibleMorphismQuiver.of_representative x.vertex)
  have hne : ∃ X, S X := by
    induction c using Quotient.ind' with
    | h x => exact ⟨_, x.vertex.representative_property.2, congrArg mk (hrep x)⟩
  have hclosed {X Y : FGModuleCat.{w} A} (f : X ⟶ Y) (hf : IsIrreducibleMorphism f)
      (hX : Indecomposable X.obj) (hY : Indecomposable Y.obj) : S X ↔ S Y := by
    obtain ⟨e⟩ := (nonempty_hom_valuedQuiver_of_iff R _ hX _ hY).mpr
      ⟨f.hom, FGModuleCat.isIrreducibleMorphism_hom R hX hY hf⟩
    have he := TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hY, he.symm.trans h⟩, fun ⟨_, h⟩ ↦ ⟨hX, he.trans h⟩⟩
  have hlength (X : FGModuleCat.{w} A) (h : S X) : Module.length A X.obj ≤ b := by
    obtain ⟨hX, hc⟩ := h
    have e := IrreducibleMorphismQuiver.representativeIso R
      (P := fun M : ModuleCat.{w} A ↦ Module.Finite A M) ((ModuleCat.isFG_iff _).mp X.property) hX
    exact e.toLinearEquiv.length_eq.symm.trans_le (hb (vtx X hX) hc)
  obtain ⟨hall, hfinite⟩ := forall_prop_and_isRepresentationFinite_of_length_le R hA S
    (fun X ⟨hX, _⟩ ↦ hX) hclosed hne b hlength
  refine ⟨fun x ↦ ?_, hfinite⟩
  obtain ⟨_, hx⟩ := hall ⟨x.vertex.representative,
    (ModuleCat.isFG_iff _).mpr x.vertex.representative_property.1⟩
    x.vertex.representative_property.2
  exact (congrArg mk (hrep x)).symm.trans hx

/-- The valued Auslander–Reiten quiver of a connected representation-finite Artin algebra is
weakly connected. This is expressed by saying its type of weak components is a subsingleton,
which also covers the zero algebra. -/
theorem subsingleton_weaklyConnectedComponent_valuedQuiver
    (hA : centralIdempotents A ⊆ {0, 1}) (h : IsRepresentationFinite.{w} A) :
    Subsingleton (WeaklyConnectedComponent (ValuedQuiver (IrreducibleMorphismQuiver.valuationMatrix
      R fun M : ModuleCat.{w} A ↦ Module.Finite A M))) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  obtain ⟨b, hb⟩ := h.exists_length_le
  refine ⟨fun c d ↦ ?_⟩
  induction d using Quotient.ind' with
  | h x =>
    exact ((forall_weaklyConnectedComponent_mk_eq_and_isRepresentationFinite_of_length_le R hA c b
      (fun y _ ↦ hb _ inferInstance y.vertex.representative_property.2)).1 x).symm

end ModuleCat
