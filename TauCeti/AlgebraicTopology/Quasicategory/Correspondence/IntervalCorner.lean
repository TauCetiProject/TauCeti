/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PrescribedCone
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ProperIntervals
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Corner

/-!
# Pullback tests on proper interval faces

An interval diagram with a specified value at the full interval is a limit
cone on a face precisely when the rectangle at the outer corner is Cartesian.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] {i k j l : α}

/-- An ordered pair as a monotone function. -/
def pair (h : i ≤ k) : Fin 2 →o α where
  toFun t := if t = 0 then i else k
  monotone' := by
    intro a b hab
    dsimp only
    split
    · split <;> first | exact le_rfl | exact h
    · split
      · grind
      · exact le_rfl

/-- The coordinate rectangle on four ordered points. -/
def box (h : i ≤ k) (e : k ≤ j) (g : j ≤ l) :
    Δ[1] ⊗ Δ[1] ⟶ nerve (Poset.{u} α) where
  app _ := ↾fun t ↦ (show Monotone (fun a ↦
    pt (pair h (t.1.down.toOrderHom a)) (pair g (t.2.down.toOrderHom a).rev)
      (((pair h).monotone (Fin.le_last _)).trans
        (e.trans ((pair g).monotone (Fin.zero_le _))))) from
    fun _ _ w ↦ ⟨(pair h).monotone (t.1.down.toOrderHom.monotone w),
      (pair g).monotone (Fin.rev_le_rev.mpr (t.2.down.toOrderHom.monotone w))⟩).functor
  naturality _ _ _ := rfl

variable [BoundedOrder α] {S : Set α} {a b : α}

namespace Bounds

variable (h : Bounds S a b)

/-- The square generating the limit test on the face. -/
def corner (h : Bounds S a b) : Δ[1] ⊗ Δ[1] ⟶ nerve (Poset.{u} α) :=
  box bot_le h.le le_top

lemma at_zero :
    nerveEquiv ((square.cospan h.corner.{u}).app (op ⦋0⦌) (horn.const 0 2 0 _)) =
      h.right.val := by
  have e : horn.const 0 2 0 (op ⦋0⦌) =
      (horn.ι.{u} 2 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 0) :=
    Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  rw [e, ← types_comp_apply, ← NatTrans.comp_app, square.ι_one_comp_cospan]
  rfl

lemma at_one :
    nerveEquiv ((square.cospan h.corner.{u}).app (op ⦋0⦌) (horn.const 0 2 1 _)) =
      h.left.val := by
  have e : horn.const 0 2 1 (op ⦋0⦌) =
      (horn.ι.{u} 2 0 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 0) :=
    Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  rw [e, ← types_comp_apply, ← NatTrans.comp_app, square.ι_zero_comp_cospan]
  rfl

lemma at_two :
    nerveEquiv ((square.cospan h.corner.{u}).app (op ⦋0⦌) (horn.const 0 2 2 _)) =
      h.middle.val := by
  have e : horn.const 0 2 2 (op ⦋0⦌) =
      (horn.ι.{u} 2 0 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1) :=
    Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  rw [e, ← types_comp_apply, ← NatTrans.comp_app, square.ι_zero_comp_cospan]
  rfl

lemma vertex_mem (v : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    nerveEquiv ((square.cospan h.corner).app _ v) ∈ objects S := by
  obtain ⟨r, hr⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
  have e : v = horn.const 0 2 r _ := Subtype.ext
    (hr.symm.trans (stdSimplex.obj₀Equiv_symm_apply r))
  rw [e]
  fin_cases r
  · erw [h.at_zero]
    exact h.right.property
  · erw [h.at_one]
    exact h.left.property
  · erw [h.at_two]
    exact h.middle.property

/-- The cospan cut out by the corner in the nerve presentation. -/
noncomputable def span (h : Bounds S a b) : (Λ[2, 2] : SSet) ⟶ nerve (objects.{u} S) :=
  nerve.homOfVertex (fun v ↦ ⟨_, h.vertex_mem v⟩)
    (fun _ _ e ↦ nerve.le_of_edge (square.cospan h.corner) e)

lemma span_inclusion :
    h.span.{u} ≫ nerveMap (inclusion S).monotone.functor = square.cospan h.corner := by
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  change (nerveEquiv (h.span.app _ v)).val = _
  rw [span, nerve.nerveEquiv_homOfVertex_app]

lemma leftAnodyne_span : leftAnodyneExtensions h.span.{u} := by
  apply h.initial.leftAnodyne
  · rw [span, nerve.nerveEquiv_homOfVertex_app]
    exact Subtype.ext h.at_zero
  · rw [span, nerve.nerveEquiv_homOfVertex_app]
    exact Subtype.ext h.at_one
  · rw [span, nerve.nerveEquiv_homOfVertex_app]
    exact Subtype.ext h.at_two

/-- The cospan in the subcomplex of the punctured nerve. -/
noncomputable def test (h : Bounds S a b) : (Λ[2, 2] : SSet) ⟶ (face.{u} S : SSet) :=
  h.span ≫ (faceIso S).hom

lemma leftAnodyne_test : leftAnodyneExtensions h.test.{u} :=
  leftAnodyneExtensions.comp_mem _ _ h.leftAnodyne_span (leftAnodyneExtensions.of_isIso _)

@[reassoc (attr := simp)]
lemma test_ι :
    h.test.{u} ≫ (face S).ι ≫ (base α).ι = square.cospan h.corner := by
  rw [test, Category.assoc, faceIso_hom_ι, span_inclusion]

/-- Restricting the ambient cone to the testing cospan gives the corner. -/
@[reassoc]
lemma map_test :
    join.map (𝟙 Δ[0]) h.test ≫ nerveCone.extend ((face S).ι ≫ (base α).ι) (least.{u} α) =
      square.coneIso.hom ≫ h.corner := by
  apply nerve.join_hom_ext_of_preorder
  · rw [join.inl_map_assoc, Category.id_comp, nerveCone.inl_extend,
      square.inl_comp_coneIso_hom_assoc]
    apply yonedaEquiv.injective
    erw [yonedaEquiv_const, yonedaEquiv_comp]
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [join.inr_map_assoc, nerveCone.inr_extend, test_ι, square.cospan_def]

variable {C : SSet.{u}} [Quasicategory C]

/-- The cone on this face is limiting exactly when the corner square is Cartesian. -/
theorem isLimit_iff {p : (face.{u} S : SSet) ⟶ C} (c : (slice p) _⦋0⦌)
    (s : Δ[1] ⊗ Δ[1] ⟶ C)
    (e : join.map (𝟙 Δ[0]) h.test ≫ (slice.objEquiv c).val = square.coneIso.hom ≫ s) :
    slice.IsLimit p c ↔ IsPullbackSquare s :=
  slice.isLimit_iff_isPullbackSquare h.leftAnodyne_test c s e

/-- Test a cone obtained by restricting an ambient interval diagram. -/
theorem isLimit_restrict_iff (g : nerve (Poset α) ⟶ C) :
    slice.IsLimit ((face S).ι ≫ (base α).ι ≫ g)
      ((slice.map (face S).ι (𝟙 C) (by simp)).app _ (nerveCone.cone (least α) g)) ↔
      IsPullbackSquare (h.corner ≫ g) := by
  apply h.isLimit_iff
  rw [slice.objEquiv_map_app_coe, Category.comp_id, nerveCone.cone_val,
    nerveCone.map_iso_hom_assoc, map_test_assoc]

/-- The cospan detects limits over the entire punctured interval poset. -/
lemma leftAnodyne_base (h : Bounds Set.univ a b) :
    leftAnodyneExtensions (h.test.{u} ≫ (face Set.univ).ι) := by
  apply leftAnodyneExtensions.comp_mem _ _ h.leftAnodyne_test
  rw [face_univ]
  exact leftAnodyneExtensions.of_isIso _

/-- In the unrestricted face the limit is computed at a single corner. -/
theorem isLimit_cone_iff (h : Bounds Set.univ a b) (g : nerve (Poset α) ⟶ C) :
    slice.IsLimit _ (nerveCone.cone (least α) g) ↔ IsPullbackSquare (h.corner ≫ g) := by
  apply slice.isLimit_iff_isPullbackSquare h.leftAnodyne_base
  rw [nerveCone.cone_val, nerveCone.map_iso_hom_assoc, Category.assoc h.test,
    ← Category.assoc square.coneIso.hom, ← h.map_test, nerveCone.map_extend]

/-- A single admissible edge suffices for a limit of the whole diagram of
proper intervals. -/
theorem exists_isLimit (h : Bounds Set.univ a b) (p : (base α : SSet) ⟶ C)
    {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
    (he : yonedaEquiv (horn₂₂.ι₁₂ ≫ (h.test ≫ (face Set.univ).ι) ≫ p) ∈ E) :
    ∃ c : (slice p) _⦋0⦌, slice.IsLimit p c :=
  slice.exists_isLimit_of_initialCospan hE h.leftAnodyne_base he

end Bounds

end SSet.properIntervals
