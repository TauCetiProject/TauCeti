/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.Order.SuccPred.Archimedean

/-!
# Criteria for eventually constant functors

A functor `F : J ⥤ C` on a succ-archimedean order is eventually constant from `m` as soon as
`F.map (j ⟶ Order.succ j)` is an isomorphism for every `j ≥ m`
(`CategoryTheory.Functor.isEventuallyConstantFrom_of_isIso_map_succ`): every map `j ⟶ j'` with
`m ≤ j` is a composite of such successor maps.

A functor is also eventually constant to `i₀` as soon as it has a cone whose projections at the
objects over `i₀` are isomorphisms (`CategoryTheory.Limits.Cone.isEventuallyConstantTo`), and dually
for cocones (`CategoryTheory.Limits.Cocone.isEventuallyConstantFrom`).
-/

public section

namespace CategoryTheory.Functor

variable {J C : Type*} [Preorder J] [SuccOrder J] [IsSuccArchimedean J] [Category* C]

/-- A functor on a succ-archimedean order whose successor maps are isomorphisms from `m` on is
eventually constant from `m`. -/
theorem isEventuallyConstantFrom_of_isIso_map_succ {F : J ⥤ C} {m : J}
    (h : ∀ j, m ≤ j → IsIso (F.map (homOfLE (Order.le_succ j)))) :
    F.IsEventuallyConstantFrom m := by
  intro j f
  rw [Subsingleton.elim f (homOfLE (leOfHom f))]
  generalize leOfHom f = hmj
  clear f
  induction hmj using Succ.rec with
  | rfl => rw [Subsingleton.elim (homOfLE _) (𝟙 m), F.map_id]; infer_instance
  | succ j hj ih =>
    have := h j hj
    rw [← homOfLE_comp hj (Order.le_succ j), F.map_comp]
    infer_instance

/-- A tower on a succ-archimedean order whose successor transitions are isomorphisms from
`m` on is eventually constant to `op m`. -/
theorem isEventuallyConstantTo_of_isIso_map_succ {F : Jᵒᵖ ⥤ C} {m : J}
    (h : ∀ j, m ≤ j → IsIso (F.map (homOfLE (Order.le_succ j)).op)) :
    F.IsEventuallyConstantTo (Opposite.op m) := by
  have hF : F.rightOp.IsEventuallyConstantFrom m :=
    isEventuallyConstantFrom_of_isIso_map_succ (F := F.rightOp) (m := m) fun j hj ↦ by
      have := h j hj
      exact inferInstanceAs (IsIso ((F.map (homOfLE (Order.le_succ j)).op).op))
  intro j f
  have : IsIso (F.map f).op := hF f.unop
  exact isIso_of_op (F.map f)

end CategoryTheory.Functor

namespace CategoryTheory.Limits

variable {J C : Type*} [Category* J] [Category* C] {F : J ⥤ C}

/-- If the projections of a cone over `F` at all objects over `i₀` are isomorphisms, then `F` is
eventually constant to `i₀`. -/
theorem Cone.isEventuallyConstantTo (c : Cone F) {i₀ : J}
    (h : ∀ ⦃j : J⦄, (j ⟶ i₀) → IsIso (c.π.app j)) : F.IsEventuallyConstantTo i₀ := fun _ f ↦
  have := h f
  have := h (𝟙 i₀)
  IsIso.of_isIso_fac_left (c.w f)

/-- If the inclusions of a cocone under `F` at all objects under `i₀` are isomorphisms, then `F` is
eventually constant from `i₀`. -/
theorem Cocone.isEventuallyConstantFrom (c : Cocone F) {i₀ : J}
    (h : ∀ ⦃j : J⦄, (i₀ ⟶ j) → IsIso (c.ι.app j)) : F.IsEventuallyConstantFrom i₀ := fun _ f ↦
  have := h f
  have := h (𝟙 i₀)
  IsIso.of_isIso_fac_right (c.w f)

end CategoryTheory.Limits
