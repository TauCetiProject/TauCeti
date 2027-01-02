/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso

/-!
# Homotopy through the walking isomorphism

For a quasicategory, two vertices are in the same component of its core precisely when a
map from the walking isomorphism joins them. Applied to functor quasicategories this
computes J-homotopy classes, as in *Higher Topos Theory*, Proposition 2.2.5.7.
-/

public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

variable {X C : SSet.{u}}

/-- A vertex regarded as a component of the core. -/
def coreComponent (x : C _⦋0⦌) : π₀ (C.core : SSet) :=
  π₀.mk ⟨x, mem_core_obj_zero x⟩

lemma coreComponent_surjective (C : SSet.{u}) :
    Function.Surjective (coreComponent (C := C)) := by
  intro c
  induction c using π₀.rec with
  | mk x => exact ⟨x.val, rfl⟩

@[simp]
lemma mapπ₀_core_map_coreComponent (p : X ⟶ C) (x : X _⦋0⦌) :
    mapπ₀ (core.map p) (coreComponent x) = coreComponent (p.app _ x) := by
  unfold coreComponent
  rw [mapπ₀_mk]
  apply congrArg π₀.mk
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (core.map_ι p) _) _

lemma coreComponent_eq_iff [Quasicategory C] (x y : C _⦋0⦌) :
    coreComponent x = coreComponent y ↔ ∃ e : C.Edge x y, e.IsEquivalence := by
  rw [coreComponent, coreComponent, π₀.mk_eq_mk_iff_nonempty_edge]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.map C.core.ι, (Edge.isEquivalence_of_kanComplex e).map _⟩
  · rintro ⟨e, he⟩
    exact ⟨Edge.mk ⟨e.edge, e.edge_mem_core_iff.mpr he⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

/-- Two vertices of a quasicategory lie in the same component of the core exactly
when they are isomorphic in its homotopy category. -/
lemma coreComponent_eq_iff_nonempty_iso [Quasicategory C] (x y : C _⦋0⦌) :
    coreComponent x = coreComponent y ↔
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  rw [coreComponent_eq_iff, HomotopyCategory.nonempty_iso_mk_iff]

/-- A coherent isomorphism between two objects exists precisely when they have
the same component in the core. -/
theorem exists_coherentIso_iff_coreComponent_eq [Quasicategory C] (x y : C _⦋0⦌) :
    (∃ h : coherentIso ⟶ C, h.app _ coherentIso.x₀ = x ∧ h.app _ coherentIso.x₁ = y) ↔
      coreComponent x = coreComponent y := by
  rw [coreComponent_eq_iff]
  constructor
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨coherentIso.hom.map h, coherentIso.invStructHom.isEquivalence.map h⟩
  · rintro ⟨e, he⟩
    obtain ⟨h, hh⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).mpr
      (by rw [Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]; exact he)
    rw [← yonedaEquiv.symm_apply_apply coherentIso.edgeInclusion,
      coherentIso.yonedaEquiv_edgeInclusion] at hh
    refine ⟨h, ?_, ?_⟩
    · rw [← coherentIso.hom.yonedaEquiv_symm_edge_app_zero, ← types_comp_apply,
        ← NatTrans.comp_app, hh, e.yonedaEquiv_symm_edge_app_zero]
    · rw [← coherentIso.hom.yonedaEquiv_symm_edge_app_one, ← types_comp_apply,
        ← NatTrans.comp_app, hh, e.yonedaEquiv_symm_edge_app_one]

/-- Maps are J-homotopic if a coherent isomorphism in the function complex joins them. -/
@[expose] def JHomotopic (f g : X ⟶ C) : Prop :=
  ∃ h : coherentIso ⟶ (ihom X).obj C,
    h.app _ coherentIso.x₀ = (ihomObj₀Equiv X C).symm f ∧
    h.app _ coherentIso.x₁ = (ihomObj₀Equiv X C).symm g

theorem jHomotopic_iff [Quasicategory C] (f g : X ⟶ C) :
    JHomotopic f g ↔ coreComponent ((ihomObj₀Equiv X C).symm f) =
      coreComponent ((ihomObj₀Equiv X C).symm g) :=
  exists_coherentIso_iff_coreComponent_eq _ _

/-- J-homotopy is an equivalence relation for diagrams valued in a quasicategory. -/
def jHomotopySetoid (X C : SSet.{u}) [Quasicategory C] : Setoid (X ⟶ C) where
  r := JHomotopic
  iseqv := by
    simp only [show JHomotopic (X := X) (C := C) = _ from
      funext fun f ↦ funext fun g ↦ propext (jHomotopic_iff f g)]
    exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

/-- J-homotopy classes are the connected components of the maximal Kan subcomplex
of the function complex. -/
noncomputable def jHomotopyClassEquiv (X C : SSet.{u}) [Quasicategory C] :
    Quotient (jHomotopySetoid X C) ≃ π₀ (((ihom X).obj C).core : SSet) :=
  Equiv.ofBijective (Quotient.lift (fun f ↦ coreComponent ((ihomObj₀Equiv X C).symm f))
    (fun f g h ↦ (jHomotopic_iff f g).mp h)) (by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ f =>
          induction b using Quotient.inductionOn with
          | _ g => exact fun h ↦ Quotient.sound ((jHomotopic_iff f g).mpr h)
      · intro c
        obtain ⟨v, rfl⟩ := coreComponent_surjective _ c
        obtain ⟨f, rfl⟩ := (ihomObj₀Equiv X C).symm.surjective v
        exact ⟨Quotient.mk _ f, rfl⟩)

@[simp]
lemma jHomotopyClassEquiv_mk [Quasicategory C] (f : X ⟶ C) :
    jHomotopyClassEquiv X C (Quotient.mk _ f) =
      coreComponent ((ihomObj₀Equiv X C).symm f) := by rfl

end SSet
