/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ProSimplicialSet.Pointed
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero

/-!
# Connected components of pro-simplicial sets

The connected components of a pro-simplicial set form a pro-set, given by the functor
`TauCeti.ProSSet.π₀Functor`: the pro-object presented by the connected components of the levels
of any presentation, obtained by prolonging `SSet.π₀Functor`. It inverts levelwise weak
equivalences, because a weak equivalence of simplicial sets is a bijection on connected
components.

A pro-simplicial set is connected (`TauCeti.ProSSet.IsConnected`) when it is isomorphic to a
pro-object presented by a diagram of connected simplicial sets. This does not ask for a
compatible family of vertices: the tower of nerves of `ℕ` with shift maps is connected but has no
point. The pro-set of components of a connected pro-simplicial set is the constant one-point
pro-set (`TauCeti.ProSSet.IsConnected.nonempty_π₀Functor_obj_iso`). Hence the constant
pro-object on a simplicial set is connected exactly when the simplicial set is
(`TauCeti.ProSSet.isConnected_const_iff`); in particular the constant empty pro-simplicial set is
not connected.

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, Trans. Amer. Math.
  Soc. 353 (2001), §§4–6 and Corollary 7.5.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra

universe u

namespace TauCeti.ProSSet

/-- The pro-set of connected components of a pro-simplicial set: the pro-object presented by the
connected components of the levels. -/
abbrev π₀Functor : ProSSet.{u} ⥤ Pro (Type u) := SSet.π₀Functor.mapPro

variable {I : Type u} [SmallCategory I] [IsCofiltered I]

open SSet.modelCategoryQuillen in
/-- **Levelwise weak equivalences induce isomorphisms of pro-sets of components.** -/
theorem isIso_π₀Functor_map_lim_map_of_weakEquivalence {F G : I ⥤ SSet.{u}} (a : F ⟶ G)
    [∀ i, WeakEquivalence (a.app i)] : IsIso (π₀Functor.map (Pro.lim.map a)) :=
  have (i : I) : IsIso (SSet.π₀Functor.map (a.app i)) :=
    (isIso_iff_bijective _).2 (SSet.bijective_mapπ₀_of_weakEquivalence (a.app i))
  SSet.π₀Functor.isIso_mapPro_map_lim_map a

/-- A pro-simplicial set is *connected* when it is isomorphic to the pro-object presented by a
small cofiltered diagram of connected simplicial sets. No compatible family of vertices is
required. -/
def IsConnected (X : ProSSet.{u}) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J) (F : J ⥤ SSet.{u}),
    (∀ j, (F.obj j).IsConnected) ∧ Nonempty (Pro.mk F ≅ X)

/-- A pro-simplicial set is connected exactly when it is isomorphic to the pro-object presented by
a small cofiltered diagram of connected simplicial sets. -/
theorem isConnected_iff {X : ProSSet.{u}} :
    X.IsConnected ↔ ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J) (F : J ⥤ SSet.{u}),
      (∀ j, (F.obj j).IsConnected) ∧ Nonempty (Pro.mk F ≅ X) :=
  Iff.rfl

/-- The pro-object presented by a diagram of connected simplicial sets is connected. -/
theorem isConnected_mk (F : I ⥤ SSet.{u}) (hF : ∀ i, (F.obj i).IsConnected) :
    IsConnected (Pro.mk F) :=
  ⟨I, inferInstance, inferInstance, F, hF, ⟨Iso.refl _⟩⟩

/-- Connectedness of pro-simplicial sets is invariant under isomorphism. -/
theorem IsConnected.of_iso {X Y : ProSSet.{u}} (hX : X.IsConnected) (e : X ≅ Y) :
    Y.IsConnected := by
  obtain ⟨J, _, _, F, hF, ⟨e'⟩⟩ := hX
  exact ⟨J, inferInstance, inferInstance, F, hF, ⟨e' ≪≫ e⟩⟩

/-- Connectedness of pro-simplicial sets is invariant under isomorphism. -/
theorem isConnected_iff_of_iso {X Y : ProSSet.{u}} (e : X ≅ Y) :
    X.IsConnected ↔ Y.IsConnected :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The constant pro-object on a connected simplicial set is connected. -/
theorem isConnected_const (X : SSet.{u}) [X.IsConnected] : IsConnected (Pro.const.obj X) :=
  (isConnected_mk ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj X) fun _ ↦ ‹_›).of_iso
    (Pro.mkConstIso X)

/-- **The components of a connected pro-simplicial set.** The pro-set of connected components of
a connected pro-simplicial set is the constant one-point pro-set. -/
theorem IsConnected.nonempty_π₀Functor_obj_iso {X : ProSSet.{u}} (hX : X.IsConnected) :
    Nonempty (π₀Functor.obj X ≅ Pro.const.obj PUnit.{u + 1}) := by
  obtain ⟨J, _, _, F, hF, ⟨e⟩⟩ := hX
  have (j : J) : Unique (SSet.π₀ (F.obj j)) :=
    ((SSet.isConnected_iff_nonempty_unique _).1 (hF j)).some
  -- The levels of the components are one-point sets.
  let u : F ⋙ SSet.π₀Functor ≅ (Functor.const J).obj PUnit.{u + 1} :=
    NatIso.ofComponents (fun j ↦ (Equiv.ofUnique (SSet.π₀ (F.obj j)) PUnit).toIso)
      fun _ ↦ rfl
  exact ⟨π₀Functor.mapIso e.symm ≪≫ SSet.π₀Functor.limCompMapProIso.app F ≪≫
    Pro.lim.mapIso u ≪≫ Pro.mkConstIso _⟩

/-- **Connectedness of constant pro-simplicial sets.** The constant pro-object on a simplicial set
is connected exactly when the simplicial set is connected: its pro-set of components is the
constant pro-set on the components of the simplicial set. -/
theorem isConnected_const_iff (X : SSet.{u}) : IsConnected (Pro.const.obj X) ↔ X.IsConnected := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isConnected_const X⟩
  obtain ⟨e⟩ := h.nonempty_π₀Functor_obj_iso
  let e' : SSet.π₀ X ≅ PUnit.{u + 1} :=
    Pro.const.preimageIso ((SSet.π₀Functor.constCompMapProIso.app X).symm ≪≫ e)
  exact (SSet.isConnected_iff_nonempty_unique X).2 ⟨e'.toEquiv.unique⟩

/-- **The empty pro-simplicial set is not connected.** The constant pro-object on a simplicial
set without vertices is not connected. -/
theorem not_isConnected_const_of_not_nonempty {X : SSet.{u}} (hX : ¬ X.Nonempty) :
    ¬ IsConnected (Pro.const.obj X) := fun h ↦
  have := (isConnected_const_iff X).1 h
  hX inferInstance

end TauCeti.ProSSet
