/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Reflection
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Compact objects and presentability under categorical equivalence

A categorical equivalence is a reflection in both directions. In particular it preserves
and reflects compactness at every cardinal and restricts to a categorical equivalence
of the full quasicategories of compact objects.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet.QCat.IsCategoricalEquivalence

section

variable {C D : QCat.{u}} {F : C ⟶ D} (hF : IsCategoricalEquivalence F)

include hF

/-- A categorical equivalence has a quasi-inverse which is simultaneously a left
and a right adjoint. -/
theorem exists_mutual_adjunction :
    ∃ G : D ⟶ C, IsCategoricalEquivalence G ∧ Nonempty (Bicategory.Adjunction F G) ∧
      Nonempty (Bicategory.Adjunction G F) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence F).1 hF
  let d := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  exact ⟨e.inv, (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨d, rfl⟩,
    ⟨e.adj⟩, ⟨d.adj⟩⟩

/-- A categorical equivalence preserves compact objects without any a priori
assumption on existence of filtered colimits in the target. -/
theorem isCardinalCompact_obj (x : C.obj _⦋0⦌) (κ : Cardinal.{w})
    [IsCardinalCompact x κ] : IsCardinalCompact (F.hom.app _ x) κ := by
  obtain ⟨G, hG, ⟨a⟩, ⟨b⟩⟩ := hF.exists_mutual_adjunction
  have := hG.isFullyFaithful
  have : HasCardinalFilteredColimits C.obj κ := IsCardinalCompact.hasCardinalFilteredColimits x
  have := a.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  have := b.leftAdjoint_preservesCardinalFilteredColimits κ
  exact a.isCardinalCompact_obj x κ

/-- Compactness is preserved and reflected by categorical equivalences. -/
theorem isCardinalCompact_iff (x : C.obj _⦋0⦌) (κ : Cardinal.{w}) :
    IsCardinalCompact (F.hom.app _ x) κ ↔ IsCardinalCompact x κ := by
  refine ⟨fun hx ↦ ?_, fun _ ↦ hF.isCardinalCompact_obj x κ⟩
  obtain ⟨G, hG, _, ⟨b⟩⟩ := hF.exists_mutual_adjunction
  have := hF.isFullyFaithful
  obtain ⟨H, h⟩ := b.exists_homotopy_counit_of_isFullyFaithful
  exact (h x).isCardinalCompact_iff.1 (hG.isCardinalCompact_obj _ κ)

private theorem restrict {A : C.obj.Subcomplex} {B : D.obj.Subcomplex}
    [Quasicategory (A : SSet)] [Quasicategory (B : SSet)] (P : D.obj _⦋0⦌ → Prop)
    (hP : ∀ ⦃y₀ y₁ : D.obj _⦋0⦌⦄
      (e : Edge y₀ y₁), e.IsEquivalence → P y₀ → P y₁)
    (hA : A = C.obj.fullEnhancedSubcategory (fun x ↦ P (F.hom.app _ x)))
    (hB : B = D.obj.fullEnhancedSubcategory P) :
    ∃ e : Bicategory.Equivalence (⟨A, inferInstance⟩ : QCat.{u})
        (⟨B, inferInstance⟩ : QCat.{u}),
      e.hom.hom ≫ B.ι = A.ι ≫ F.hom := by
  subst A B
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1
    (fullEnhancedSubcategory_map (f := F.hom) hF P hP)
  refine ⟨e, ?_⟩
  rw [he]
  exact fullEnhancedSubcategory.map_ι _ _

/-- A categorical equivalence restricts to a categorical equivalence on the full
subcategories of compact objects. -/
theorem compactObjects (κ : Cardinal.{w}) :
    ∃ e : Bicategory.Equivalence (⟨C.obj.compactObjects κ, inferInstance⟩ : QCat.{u})
        (⟨D.obj.compactObjects κ, inferInstance⟩ : QCat.{u}),
      e.hom.hom ≫ (D.obj.compactObjects κ).ι = (C.obj.compactObjects κ).ι ≫ F.hom := by
  apply hF.restrict (IsCardinalCompact · κ) (fun {_ _} _ h ↦ h.isCardinalCompact_iff.1) _
    (SSet.compactObjects_eq _ _)
  rw [SSet.compactObjects_eq]
  exact congrArg _ (funext fun x ↦ propext (hF.isCardinalCompact_iff x κ).symm)

/-- A categorical equivalence preserves the accessibility cardinal. -/
theorem isCardinalAccessible (κ : Cardinal.{w}) [IsCardinalAccessible C.obj κ] :
    IsCardinalAccessible D.obj κ := by
  obtain ⟨G, hG, ⟨a⟩, ⟨b⟩⟩ := hF.exists_mutual_adjunction
  have := hG.isFullyFaithful
  have := b.leftAdjoint_preservesCardinalFilteredColimits κ
  exact a.isCardinalAccessible_of_isFullyFaithful_right κ

/-- Accessibility at a specified cardinal is invariant under categorical equivalence. -/
theorem isCardinalAccessible_iff (κ : Cardinal.{w}) :
    IsCardinalAccessible C.obj κ ↔ IsCardinalAccessible D.obj κ := by
  obtain ⟨_, hG, _⟩ := hF.exists_mutual_adjunction
  exact ⟨fun _ ↦ hF.isCardinalAccessible κ, fun _ ↦ hG.isCardinalAccessible κ⟩

end

variable {C D : QCat.{max w u}} {F : C ⟶ D} (hF : IsCategoricalEquivalence F)

include hF

/-- A quasicategory equivalent to a presentable quasicategory is presentable. -/
theorem isPresentable [IsPresentable.{w, u} C.obj] : IsPresentable.{w, u} D.obj := by
  obtain ⟨κ, _⟩ := IsAccessible.exists_cardinal.{w} (C := C.obj)
  obtain ⟨G, hG, ⟨a⟩, ⟨b⟩⟩ := hF.exists_mutual_adjunction
  have := hG.isFullyFaithful
  have := b.leftAdjoint_preservesCardinalFilteredColimits κ
  exact a.isPresentable_of_isFullyFaithful_right κ

/-- Presentability is invariant under categorical equivalence. -/
theorem isPresentable_iff : IsPresentable.{w, u} C.obj ↔ IsPresentable.{w, u} D.obj := by
  obtain ⟨_, hG, _⟩ := hF.exists_mutual_adjunction
  exact ⟨fun _ ↦ hF.isPresentable.{w, u}, fun _ ↦ hG.isPresentable.{w, u}⟩

end SSet.QCat.IsCategoricalEquivalence
