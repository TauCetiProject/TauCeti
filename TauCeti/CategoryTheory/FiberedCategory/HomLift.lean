/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Opposites

/-!
# Lifts with fixed endpoints, composite projections, and opposite duality

When a morphism `f` of the base already has the source `p.obj a` and target `p.obj b`, a morphism
`φ : a ⟶ b` lifts `f` through `p` exactly when `p.map φ = f`. For arbitrary endpoints, `φ` lifts
`f` exactly when `p.map φ` and `f` are the same arrow of the base, and a morphism into the target
of a lift `φ` of `f` lifts a composite `g ≫ f` exactly when its image is `g ≫ p.map φ`.

Lifts through a composite projection are lifts of the image through the second functor
(`isHomLift_precomp_iff`). Postcomposing the projection preserves lifts (`IsHomLift.map_comp`)
and reflects them when the second functor is faithful and injective on objects
(`isHomLift_comp_iff`).

For opposite functors, `φ` lifts `f` through `p` iff `φ.op` lifts `f.op` through `p.op`
(`IsHomLift.op`, `IsHomLift.of_op`, `IsHomLift.op_iff`), and dually `φ.unop` lifts `f.unop`
through `p` iff `φ` lifts `f` through `p.op` (`IsHomLift.unop`, `IsHomLift.of_unop`,
`IsHomLift.unop_iff`).
-/

public section

namespace CategoryTheory.Functor

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒳] [Category* 𝒮] {p : 𝒳 ⥤ 𝒮}

/-- A morphism `φ : a ⟶ b` lifts a morphism `f : p.obj a ⟶ p.obj b` exactly when `p.map φ = f`. -/
lemma isHomLift_iff_map_eq {a b : 𝒳} {f : p.obj a ⟶ p.obj b} {φ : a ⟶ b} :
    p.IsHomLift f φ ↔ p.map φ = f :=
  ⟨fun _ ↦ (IsHomLift.eq_of_isHomLift p f φ).symm, fun h ↦ h ▸ IsHomLift.map φ⟩

/-- A morphism `φ : a ⟶ b` lifts a morphism `f : R ⟶ S` exactly when `p.map φ` and `f` are equal
as arrows of the base. -/
lemma isHomLift_iff_arrow_mk_eq {R S : 𝒮} {a b : 𝒳} {f : R ⟶ S} {φ : a ⟶ b} :
    p.IsHomLift f φ ↔ Arrow.mk (p.map φ) = Arrow.mk f := by
  rw [Arrow.mk_eq_mk_iff]
  exact ⟨fun _ ↦ ⟨IsHomLift.domain_eq p f φ, IsHomLift.codomain_eq p f φ, IsHomLift.fac' p f φ⟩,
    fun ⟨ha, hb, h⟩ ↦ IsHomLift.of_fac' (p := p) f φ ha hb h⟩

/-- If `φ : b ⟶ c` lies over `f : p.obj b ⟶ S`, then a morphism `ψ : a ⟶ c` lies over `g ≫ f`
exactly when `p.map ψ = g ≫ p.map φ`. -/
lemma isHomLift_comp_iff_map_eq {a b c : 𝒳} {S : 𝒮} {f : p.obj b ⟶ S} {φ : b ⟶ c}
    (hφ : p.IsHomLift f φ) {g : p.obj a ⟶ p.obj b} {ψ : a ⟶ c} :
    p.IsHomLift (g ≫ f) ψ ↔ p.map ψ = g ≫ p.map φ := by
  obtain rfl := IsHomLift.codomain_eq p f φ
  obtain rfl := IsHomLift.eq_of_isHomLift p f φ
  exact isHomLift_iff_map_eq

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Lifting through a composite projection is lifting the image through the second functor. -/
@[simp]
lemma isHomLift_precomp_iff (p : D ⥤ E) (F : C ⥤ D) {R S : E} {a b : C}
    (f : R ⟶ S) (φ : a ⟶ b) :
    (F ⋙ p).IsHomLift f φ ↔ p.IsHomLift f (F.map φ) := by
  rw [isHomLift_iff_arrow_mk_eq, isHomLift_iff_arrow_mk_eq]
  rfl

/-- Postcomposing the projection sends a lift of `f` to a lift of its image. -/
instance IsHomLift.map_comp (p : C ⥤ D) (F : D ⥤ E) {R S : D} {a b : C}
    (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    (p ⋙ F).IsHomLift (F.map f) φ := by
  subst_hom_lift p f φ
  exact IsHomLift.map φ

/-- A faithful functor injective on objects reflects lifts after postcomposition. -/
lemma isHomLift_comp_iff (p : C ⥤ D) (F : D ⥤ E) [F.Faithful]
    (hF : Function.Injective F.obj) {R S : D} {a b : C} (f : R ⟶ S) (φ : a ⟶ b) :
    (p ⋙ F).IsHomLift (F.map f) φ ↔ p.IsHomLift f φ := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  have ha := hF (IsHomLift.domain_eq (p ⋙ F) (F.map f) φ)
  have hb := hF (IsHomLift.codomain_eq (p ⋙ F) (F.map f) φ)
  subst R S
  apply isHomLift_iff_map_eq.mpr
  exact F.map_injective ((isHomLift_iff_map_eq (p := p ⋙ F)).mp h)

end CategoryTheory.Functor

open Opposite

namespace CategoryTheory

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] {p : 𝒳 ⥤ 𝒮}

namespace IsHomLift

/-- If `φ` lifts `f` through `p`, then `φ.op` lifts `f.op` through `p.op`. -/
instance op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    p.op.IsHomLift f.op φ.op := by
  subst_hom_lift p f φ
  exact IsHomLift.map (p := p.op) φ.op

/-- If `φ.op` lifts `f.op` through `p.op`, then `φ` lifts `f` through `p`. -/
lemma of_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.op.IsHomLift f.op φ.op] :
    p.IsHomLift f φ := by
  refine of_fac p f φ (congrArg unop (codomain_eq p.op f.op φ.op))
    (congrArg unop (domain_eq p.op f.op φ.op)) ?_
  have h := congrArg Quiver.Hom.unop (fac p.op f.op φ.op)
  simpa [Functor.op_map] using h

/-- A morphism `φ.op` lifts `f.op` through `p.op` iff `φ` lifts `f` through `p`. -/
@[simp]
lemma op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsHomLift f.op φ.op ↔ p.IsHomLift f φ :=
  ⟨fun _ => of_op f φ, fun _ => inferInstance⟩

/-- If `φ` lifts `f` through `p.op`, then `φ.unop` lifts `f.unop` through `p`. -/
instance unop {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) [p.op.IsHomLift f φ] :
    p.IsHomLift f.unop φ.unop := by
  have : p.op.IsHomLift f.unop.op φ.unop.op := ‹p.op.IsHomLift f φ›
  exact of_op f.unop φ.unop

/-- If `φ.unop` lifts `f.unop` through `p`, then `φ` lifts `f` through `p.op`. -/
lemma of_unop {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f.unop φ.unop] :
    p.op.IsHomLift f φ :=
  IsHomLift.op f.unop φ.unop

/-- A morphism `φ.unop` lifts `f.unop` through `p` iff `φ` lifts `f` through `p.op`. -/
@[simp]
lemma unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsHomLift f.unop φ.unop ↔ p.op.IsHomLift f φ :=
  ⟨fun _ => of_unop f φ, fun _ => inferInstance⟩

end IsHomLift

end CategoryTheory
