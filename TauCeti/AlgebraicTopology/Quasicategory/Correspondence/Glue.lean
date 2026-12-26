/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Interval

/-!
# Gluing an interval diagram from a square and two triangles

Intervals containing vertex 1 give a square. Those containing vertex 0 or vertex 2
give two triangles, attached to the two sides out of the initial vertex of the square.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}}

/-- The triangle of intervals containing zero. -/
def leftTriangle : Δ[2] ⟶ shape.{u}.obj ⦋2⦌ where
  app _ := ↾fun x ↦ (show Monotone (fun i ↦ interval (n := ⦋2⦌)
    0 (x.down.toOrderHom i).rev (Fin.zero_le _)) from fun _ _ e ↦
    ⟨le_rfl, Fin.rev_le_rev.mpr (x.down.toOrderHom.monotone e)⟩).functor
  naturality _ _ _ := rfl

/-- The triangle of intervals containing two. -/
def rightTriangle : Δ[2] ⟶ shape.{u}.obj ⦋2⦌ where
  app _ := ↾fun x ↦ (show Monotone (fun i ↦ interval (n := ⦋2⦌)
    (x.down.toOrderHom i) 2 (Fin.le_last _)) from fun _ _ e ↦
    ⟨x.down.toOrderHom.monotone e, le_rfl⟩).functor
  naturality _ _ _ := rfl

/-- The square of intervals containing one. -/
def middle : Δ[1] ⊗ Δ[1] ⟶ shape.{u}.obj ⦋2⦌ :=
  rect (SimplexCategory.δ 2) (SimplexCategory.δ 0) (by decide)

variable {d : SimplexCategoryᵒᵖ}

private def clip : Δ[2] ⟶ (Δ[1] : SSet.{u}) := stdSimplex.σ 1

private def project (x : (shape.{u}.obj ⦋2⦌).obj d) : (Δ[1] ⊗ Δ[1]).obj d :=
  (clip.app d ((lower _).app d x), clip.app d ((upper _).app d x))

private lemma clip_lt {i : Fin 3} (h : i ≤ 1) :
    (SimplexCategory.δ (n := 1) 2).toOrderHom
      ((SimplexCategory.σ 1).toOrderHom i) = i :=
  (by decide : ∀ j : Fin 3, j ≤ 1 → (SimplexCategory.δ (n := 1) 2).toOrderHom
    ((SimplexCategory.σ 1).toOrderHom j) = j) i h

private lemma cover (x : (shape.{u}.obj ⦋2⦌).obj d) :
    (∃ y, leftTriangle.app d y = x) ∨ (∃ y, rightTriangle.app d y = x) ∨
      (∃ y, middle.app d y = x) := by
  let i := Fin.last d.unop.len
  let I := OrderDual.ofDual (x.obj i).down
  have h : I.fst = 0 ∨ I.snd = 2 ∨ I.fst ≤ 1 ∧ 1 ≤ I.snd :=
    (by decide : ∀ a b : Fin 3, a ≤ b → a = 0 ∨ b = 2 ∨ a ≤ 1 ∧ 1 ≤ b) _ _ I.fst_le_snd
  rcases h with h | h | ⟨h, k⟩
  · refine Or.inl ⟨(upper _).app d x, ?_⟩
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    exact Prod.ext (le_antisymm (Fin.zero_le _) ((x.monotone (Fin.le_last j)).1.trans_eq h))
      (Fin.rev_rev _)
  · refine Or.inr (Or.inl ⟨(lower _).app d x, ?_⟩)
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    exact Prod.ext rfl (le_antisymm (le_trans (le_of_eq h.symm)
      (x.monotone (Fin.le_last j)).2) (Fin.le_last _))
  · refine Or.inr (Or.inr ⟨project x, ?_⟩)
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    refine Prod.ext (clip_lt ((x.monotone (Fin.le_last j)).1.trans h)) ?_
    exact (by decide : ∀ a : Fin 3, 1 ≤ a → (SimplexCategory.δ (n := 1) 0).toOrderHom
      ((SimplexCategory.σ 1).toOrderHom a.rev).rev = a) _
      (k.trans (x.monotone (Fin.le_last j)).2)

private lemma upper_leftTriangle (x : Δ[2].obj d) :
    (upper ⦋2⦌).app d (leftTriangle.app d x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact Fin.rev_rev (x.down.toOrderHom i)

private lemma lower_rightTriangle (x : Δ[2].obj d) :
    (lower ⦋2⦌).app d (rightTriangle.app d x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

private lemma upper_middle (x : (Δ[1] ⊗ Δ[1]).obj d) :
    (upper ⦋2⦌).app d (middle.app d x) = (stdSimplex.δ 2).app d x.2 := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact (by decide : ∀ j : Fin 2, ((SimplexCategory.δ (n := 1) 0).toOrderHom j.rev).rev =
    (SimplexCategory.δ (n := 1) 2).toOrderHom j) (x.2.down.toOrderHom i)

private lemma lower_middle (x : (Δ[1] ⊗ Δ[1]).obj d) :
    (lower ⦋2⦌).app d (middle.app d x) = (stdSimplex.δ 2).app d x.1 := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

private lemma unclip (x : Δ[1].obj d) : clip.app d ((stdSimplex.δ 2).app d x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact (by decide : ∀ j : Fin 2, (SimplexCategory.σ (n := 1) 1).toOrderHom
    ((SimplexCategory.δ 2).toOrderHom j) = j) (x.down.toOrderHom i)

private lemma project_middle (x : (Δ[1] ⊗ Δ[1]).obj d) : project (middle.app d x) = x := by
  unfold project
  rw [lower_middle, upper_middle, unclip, unclip]
  rfl

open CartesianMonoidalCategory

/-- The side of the square with first coordinate zero. -/
noncomputable def col : Δ[1] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}) :=
  lift (const (stdSimplex.const 1 0 _)) (𝟙 _)

/-- The side of the square with second coordinate zero. -/
noncomputable def row : Δ[1] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}) :=
  lift (𝟙 _) (const (stdSimplex.const 1 0 _))

private lemma col_of_left {x : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj d}
    {y : Δ[2].obj d} (e : leftTriangle.app d y = middle.app d x) :
    col.app d x.2 = x := by
  have h := congrArg (fun z ↦ clip.app d ((lower ⦋2⦌).app d z)) e
  dsimp only at h
  rw [lower_middle, unclip] at h
  exact Prod.ext h rfl

private lemma row_of_right {x : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj d}
    {y : Δ[2].obj d} (e : rightTriangle.app d y = middle.app d x) :
    row.app d x.1 = x := by
  have h := congrArg (fun z ↦ clip.app d ((upper ⦋2⦌).app d z)) e
  dsimp only at h
  rw [upper_middle, unclip] at h
  exact Prod.ext rfl h

private lemma left_right_overlap {x y : (Δ[2] : SSet.{u}).obj d}
    (e : leftTriangle.app d x = rightTriangle.app d y) :
    ∃ z, middle.app d z = rightTriangle.app d y := by
  let t : Δ[1].obj d := stdSimplex.const 1 0 d
  refine ⟨(t, t), ext_interval ?_ ?_⟩
  · rw [← e]
    rfl
  · rfl

/-- A square and triangles extending the two sides at its initial vertex determine a
diagram on the intervals of `[2]`. -/
lemma exists_glue {s : Δ[1] ⊗ Δ[1] ⟶ C} {l r : Δ[2] ⟶ C}
    (hl : stdSimplex.δ 2 ≫ l = col ≫ s) (hr : stdSimplex.δ 2 ≫ r = row ≫ s) :
    ∃ f : shape.obj ⦋2⦌ ⟶ C, leftTriangle ≫ f = l ∧ rightTriangle ≫ f = r ∧ middle ≫ f = s := by
  classical
  let F (d) (x : (shape.obj ⦋2⦌).obj d) : C.obj d :=
    if ∃ z, middle.app d z = x then s.app d (project x)
    else if ∃ y, leftTriangle.app d y = x then l.app d ((upper _).app d x)
    else r.app d ((lower _).app d x)
  have L (d) (x : Δ[2].obj d) : F d (leftTriangle.app d x) = l.app d x := by
    dsimp only [F]
    split
    · next h =>
      obtain ⟨z, e⟩ := h
      have hx := upper_leftTriangle x
      rw [← e, upper_middle] at hx
      rw [← e, project_middle, ← hx]
      exact (congrArg (s.app d) (col_of_left e.symm).symm).trans
        (ConcreteCategory.congr_hom (congr_app hl d) z.2).symm
    · rw [ite_eq_left (show ∃ y, leftTriangle.app d y = leftTriangle.app d x from ⟨x, rfl⟩),
        upper_leftTriangle]
  have R (d) (x : Δ[2].obj d) : F d (rightTriangle.app d x) = r.app d x := by
    dsimp only [F]
    split
    · next h =>
      obtain ⟨z, e⟩ := h
      have hx := lower_rightTriangle x
      rw [← e, lower_middle] at hx
      rw [← e, project_middle, ← hx]
      exact (congrArg (s.app d) (row_of_right e.symm).symm).trans
        (ConcreteCategory.congr_hom (congr_app hr d) z.1).symm
    · next h => rw [ite_eq_right (fun ⟨_, e⟩ ↦ h (left_right_overlap e)), lower_rightTriangle]
  have M (d) (x : (Δ[1] ⊗ Δ[1]).obj d) : F d (middle.app d x) = s.app d x := by
    dsimp only [F]
    rw [ite_eq_left (show ∃ z, middle.app d z = middle.app d x from ⟨x, rfl⟩), project_middle]
  refine ⟨{ app d := ↾(F d), naturality := ?_ }, ?_, ?_, ?_⟩
  · intro d d' θ
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change F d' ((shape.obj ⦋2⦌).map θ x) = C.map θ (F d x)
    rcases cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← leftTriangle.naturality_apply, L, L, l.naturality_apply]
    · rw [← rightTriangle.naturality_apply, R, R, r.naturality_apply]
    · rw [← middle.naturality_apply, M, M, s.naturality_apply]
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ (L d))
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ (R d))
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ (M d))

/-- The restrictions to the two triangles and the square determine the diagram. -/
lemma diagram_ext {f g : shape.obj ⦋2⦌ ⟶ C} (hl : leftTriangle ≫ f = leftTriangle ≫ g)
    (hr : rightTriangle ≫ f = rightTriangle ≫ g) (hs : middle ≫ f = middle ≫ g) : f = g := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rcases cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app hl d) y
  · exact ConcreteCategory.congr_hom (congr_app hr d) y
  · exact ConcreteCategory.congr_hom (congr_app hs d) y

private lemma edge_ext {f g : Δ[1] ⟶ shape.{u}.obj ⦋2⦌}
    (h₀ : (yonedaEquiv f).obj 0 = (yonedaEquiv g).obj 0)
    (h₁ : (yonedaEquiv f).obj 1 = (yonedaEquiv g).obj 1) : f = g := by
  apply yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  match i with
  | 0 => exact h₀
  | 1 => exact h₁

@[reassoc]
lemma left_δ_two : left ≫ shape.{u}.map (SimplexCategory.δ (n := 1) 2) =
    stdSimplex.δ 0 ≫ leftTriangle := edge_ext rfl rfl

@[reassoc]
lemma right_δ_two : right ≫ shape.{u}.map (SimplexCategory.δ (n := 1) 2) =
    lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ middle := edge_ext rfl rfl

@[reassoc]
lemma left_δ_zero : left ≫ shape.{u}.map (SimplexCategory.δ (n := 1) 0) =
    lift (const (stdSimplex.const 1 1 _)) (𝟙 _) ≫ middle := edge_ext rfl rfl

@[reassoc]
lemma right_δ_zero : right ≫ shape.{u}.map (SimplexCategory.δ (n := 1) 0) =
    stdSimplex.δ 0 ≫ rightTriangle := edge_ext rfl rfl

@[reassoc]
lemma left_δ_one : left ≫ shape.{u}.map (SimplexCategory.δ (n := 1) 1) =
    stdSimplex.δ 1 ≫ leftTriangle := edge_ext rfl rfl

@[reassoc]
lemma right_δ_one : right ≫ shape.{u}.map (SimplexCategory.δ (n := 1) 1) =
    stdSimplex.δ 1 ≫ rightTriangle := edge_ext rfl rfl

@[reassoc]
lemma δ_two_leftTriangle :
    stdSimplex.δ 2 ≫ leftTriangle.{u} = col ≫ middle := edge_ext rfl rfl

@[reassoc]
lemma δ_two_rightTriangle :
    stdSimplex.δ 2 ≫ rightTriangle.{u} = row ≫ middle := edge_ext rfl rfl

end SSet.corr
