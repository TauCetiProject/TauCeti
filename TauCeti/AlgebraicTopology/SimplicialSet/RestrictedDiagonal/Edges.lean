/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic

/-!
# Edges of the restricted diagonal

The compactification bisimplex `Cpt₁` consists of a horizontal and a vertical edge
meeting at `(0,1)`. Thus the edges of the restricted diagonal of any bisimplicial set
are composable pairs of a horizontal and a vertical edge. Restriction from the ordinary
diagonal sends a square to its top and right edges.
-/

open CategoryTheory Opposite Simplicial CategoryTheory.Prod

universe u

namespace TauCeti.restrictedDiagonal

open compactificationBisimplex

variable {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

private lemma piece_zero :
    (objEquiv (piece.{u} 1 0)).val = (SimplexCategory.δ 1, 𝟙 ⦋1⦌) := by
  refine Prod.ext ?_ ?_
  · rw [SimplexCategory.δ_one_eq_const]
    exact SimplexCategory.Hom.ext_zero_left _ _
      (Fin.ext (piece_fst_apply.{u} 1 0 0))
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    rw [piece_snd_apply]
    exact Nat.zero_add _

private lemma piece_one :
    (objEquiv (piece.{u} 1 1)).val = (𝟙 ⦋1⦌, SimplexCategory.δ 0) := by
  refine Prod.ext ?_ ?_
  · exact SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Fin.ext (piece_fst_apply.{u} 1 1 i)))
  · rw [SimplexCategory.δ_zero_eq_const]
    exact SimplexCategory.Hom.ext_zero_left _ _ (Fin.ext (piece_snd_apply.{u} 1 1 0))

private lemma corner :
    (compactificationBisimplex.{u}.obj ⦋1⦌).map
      (𝟙 (op ⦋0⦌) ×ₘ (SimplexCategory.δ 0).op) (piece 1 0) =
    (compactificationBisimplex.{u}.obj ⦋1⦌).map
      ((SimplexCategory.δ 1).op ×ₘ 𝟙 (op ⦋0⦌)) (piece 1 1) := by
  apply objEquiv.injective
  apply Subtype.ext
  rw [objEquiv_map_coe, objEquiv_map_coe, piece_zero, piece_one]
  simp

private lemma cover (x : (compactificationBisimplex.{u}.obj ⦋1⦌).obj pq) :
    (∃ f : (op ⦋0⦌, op ⦋1⦌) ⟶ pq, (compactificationBisimplex.obj ⦋1⦌).map f (piece 1 0) = x) ∨
    (∃ g : (op ⦋1⦌, op ⦋0⦌) ⟶ pq, (compactificationBisimplex.obj ⦋1⦌).map g (piece 1 1) = x) := by
  obtain ⟨⟨p⟩, ⟨q⟩⟩ := pq
  obtain ⟨k, f, g, rfl⟩ := exists_map_piece x
  match k with
  | 0 => exact Or.inl ⟨f.op ×ₘ g.op, rfl⟩
  | 1 => exact Or.inr ⟨f.op ×ₘ g.op, rfl⟩

private lemma piece_injective (k : Fin 2) :
    Function.Injective (fun f : (op ⦋k⦌, op ⦋1 - k⦌) ⟶ pq ↦
      (compactificationBisimplex.{u}.obj ⦋1⦌).map f (piece 1 k)) := by
  intro f g h
  have he := map_piece_injective.{u} (p := pq.1.unop) (q := pq.2.unop) k
    (a₁ := (f.1.unop, f.2.unop)) (a₂ := (g.1.unop, g.2.unop)) h
  exact CategoryTheory.Prod.hom_ext (congrArg (fun x => x.1.op) he) (congrArg (fun x => x.2.op) he)

variable (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)

/-- A horizontal and a vertical edge of a bisimplicial set, in that order, with a
common intermediate vertex. -/
public abbrev EdgePair :=
  {e : X.obj (op ⦋0⦌, op ⦋1⦌) × X.obj (op ⦋1⦌, op ⦋0⦌) //
    X.map (𝟙 (op ⦋0⦌) ×ₘ (SimplexCategory.δ 0).op) e.1 =
      X.map ((SimplexCategory.δ 1).op ×ₘ 𝟙 (op ⦋0⦌)) e.2}

private lemma overlap (e : EdgePair X)
    {f : (op ⦋0⦌, op ⦋1⦌) ⟶ pq} {g : (op ⦋1⦌, op ⦋0⦌) ⟶ pq}
    (h : (compactificationBisimplex.{u}.obj ⦋1⦌).map f (piece 1 0) =
      (compactificationBisimplex.obj ⦋1⦌).map g (piece 1 1)) :
    X.map f e.val.1 = X.map g e.val.2 := by
  have h' := congrArg (fun x => (objEquiv x).val) h
  rw [objEquiv_map_coe, objEquiv_map_coe, piece_zero, piece_one, Prod.mk.injEq,
    Category.comp_id, Category.comp_id] at h'
  have hf : (𝟙 (op ⦋0⦌) ×ₘ (SimplexCategory.δ 0).op) ≫ (f.1 ×ₘ g.2) = f :=
    CategoryTheory.Prod.hom_ext (Category.id_comp _) (congrArg Quiver.Hom.op h'.2.symm)
  have hg : ((SimplexCategory.δ 1).op ×ₘ 𝟙 (op ⦋0⦌)) ≫ (f.1 ×ₘ g.2) = g :=
    CategoryTheory.Prod.hom_ext (congrArg Quiver.Hom.op h'.1) (Category.id_comp _)
  have he := congrArg (X.map (f.1 ×ₘ g.2)) e.property
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, hf, hg] at he

private lemma exists_value (e : EdgePair X)
    (x : (compactificationBisimplex.{u}.obj ⦋1⦌).obj pq) :
    ∃ z : X.obj pq,
      (∀ f : (op ⦋0⦌, op ⦋1⦌) ⟶ pq,
        (compactificationBisimplex.obj ⦋1⦌).map f (piece 1 0) = x → z = X.map f e.val.1) ∧
      (∀ g : (op ⦋1⦌, op ⦋0⦌) ⟶ pq,
        (compactificationBisimplex.obj ⦋1⦌).map g (piece 1 1) = x → z = X.map g e.val.2) := by
  obtain ⟨f, rfl⟩ | ⟨g, rfl⟩ := cover x
  · exact ⟨_, fun f' h => congrArg (fun a => X.map a e.val.1) (piece_injective 0 h.symm),
      fun g h => overlap X e h.symm⟩
  · exact ⟨_, fun f h => (overlap X e h).symm,
      fun g' h => congrArg (fun a => X.map a e.val.2) (piece_injective 1 h.symm)⟩

private noncomputable def assemble (e : EdgePair X) :
    compactificationBisimplex.obj ⦋1⦌ ⟶ X where
  app _ := TypeCat.ofHom fun x => (exists_value X e x).choose
  naturality _ _ θ := by
    ext x
    change (exists_value X e ((compactificationBisimplex.obj ⦋1⦌).map θ x)).choose =
      X.map θ (exists_value X e x).choose
    obtain ⟨f, rfl⟩ | ⟨g, rfl⟩ := cover x
    · rw [(exists_value X e _).choose_spec.1 f rfl, ← X.map_comp_apply]
      exact (exists_value X e _).choose_spec.1 _ (Functor.map_comp_apply _ _ _ _)
    · rw [(exists_value X e _).choose_spec.2 g rfl, ← X.map_comp_apply]
      exact (exists_value X e _).choose_spec.2 _ (Functor.map_comp_apply _ _ _ _)

/-- An edge of the restricted diagonal is precisely a composable pair consisting of a
horizontal edge followed by a vertical edge. -/
public noncomputable def edgeEquiv : (restrictedDiagonal X) _⦋1⦌ ≃ EdgePair X where
  toFun τ :=
    ⟨(τ.app _ (piece 1 0), τ.app _ (piece 1 1)), by
      change (compactificationBisimplex.obj ⦋1⦌ ⟶ X) at τ
      exact (τ.naturality_apply _ _).symm.trans
        ((congrArg (τ.app _) corner).trans (τ.naturality_apply _ _))⟩
  invFun := assemble X
  left_inv τ := by
    change (compactificationBisimplex.obj ⦋1⦌ ⟶ X) at τ
    change @Eq (compactificationBisimplex.obj ⦋1⦌ ⟶ X) _ _
    ext pq x
    obtain ⟨f, rfl⟩ | ⟨g, rfl⟩ := cover x
    · exact ((exists_value X _ _).choose_spec.1 f rfl).trans (τ.naturality_apply f _).symm
    · exact ((exists_value X _ _).choose_spec.2 g rfl).trans (τ.naturality_apply g _).symm
  right_inv e := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ((exists_value X e (piece 1 0)).choose_spec.1 (𝟙 _)
        (by rw [CategoryTheory.Functor.map_id]; rfl)).trans (by rw [X.map_id]; rfl)
    · exact ((exists_value X e (piece 1 1)).choose_spec.2 (𝟙 _)
        (by rw [CategoryTheory.Functor.map_id]; rfl)).trans (by rw [X.map_id]; rfl)

public lemma edgeEquiv_apply_coe (τ : (restrictedDiagonal X) _⦋1⦌) :
    (edgeEquiv X τ).val = (τ.app _ (piece 1 0), τ.app _ (piece 1 1)) :=
  (rfl)

/-- Restriction sends the diagonal square to its top and right edges. -/
@[simp]
public lemma edgeEquiv_restrictedDiagonalMap_app (σ : bisimplex.obj ⦋1⦌ ⟶ X) :
    (edgeEquiv X ((restrictedDiagonalMap X).app (op ⦋1⦌) σ)).val =
      (X.map ((SimplexCategory.δ 1).op ×ₘ 𝟙 (op ⦋1⦌)) (bisimplexHomEquiv X ⦋1⦌ σ),
        X.map (𝟙 (op ⦋1⦌) ×ₘ (SimplexCategory.δ 0).op) (bisimplexHomEquiv X ⦋1⦌ σ)) := by
  obtain ⟨x, rfl⟩ := (bisimplexHomEquiv X ⦋1⦌).symm.surjective σ
  rw [Equiv.apply_symm_apply, edgeEquiv_apply_coe, restrictedDiagonalMap_app_apply]
  apply Prod.ext <;> dsimp only
  · rw [NatTrans.comp_app, types_comp_apply, bisimplexHomEquiv_symm_apply_app,
      bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app, piece_zero]
    rfl
  · rw [NatTrans.comp_app, types_comp_apply, bisimplexHomEquiv_symm_apply_app,
      bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app, piece_one]
    rfl

end TauCeti.restrictedDiagonal
