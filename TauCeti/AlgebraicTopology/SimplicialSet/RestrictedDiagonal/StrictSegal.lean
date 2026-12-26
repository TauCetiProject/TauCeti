/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.InnerAnodyne
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Strict descent along the restricted diagonal

When the target is a strict Segal simplicial set, every diagram on the diagonal of
a bisimplicial set extends uniquely along the restricted diagonal. Indeed, on each
compactification bisimplex the restriction is inner anodyne, so the local extensions
exist and are unique. Uniqueness makes them compatible with all simplicial operators.
-/

open CategoryTheory Limits Opposite Simplicial SSet

universe u

namespace SSet.IsStrictSegal

variable {A B Q : SSet.{u}} [Q.IsStrictSegal]

/-- The diagonal of a strict Segal simplicial set is an inner fibration, by uniqueness of
inner horn fillers. -/
private lemma innerFibration_diagonal (Q : SSet.{u}) [Q.IsStrictSegal] :
    InnerFibration (prod.lift (𝟙 Q) (𝟙 Q)) where
  mem _ _ _ := fun ⟨_, h₀, hₙ⟩ ↦ ⟨fun {a b} sq ↦ by
    refine ⟨⟨{ l := b ≫ prod.fst
               fac_left := ?_
               fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, ← sq.w]
      simp
    · apply prod.hom_ext
      · simp
      · simp only [Category.assoc, prod.lift_snd, Category.comp_id]
        apply IsStrictSegal.hom_ext_of_innerHorn h₀ hₙ
        rw [← Category.assoc, ← Category.assoc, ← sq.w]
        simp⟩

/-- Maps into a strict Segal simplicial set extend uniquely along any inner anodyne map. -/
public theorem bijective_precomp_of_innerAnodyneExtensions {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) :
    Function.Bijective (fun f : B ⟶ Q ↦ i ≫ f) := by
  constructor
  · intro f g h
    change i ≫ f = i ≫ g at h
    have := innerFibration_diagonal Q
    have := hi _ (mem_innerFibrations (prod.lift (𝟙 Q) (𝟙 Q)))
    have sq : CommSq (i ≫ f) i (prod.lift (𝟙 Q) (𝟙 Q)) (prod.lift f g) :=
      ⟨prod.hom_ext (by simp) (by simp [h])⟩
    have e₁ := congrArg (· ≫ prod.fst) sq.fac_right
    have e₂ := congrArg (· ≫ prod.snd) sq.fac_right
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at e₁ e₂
    exact e₁.symm.trans e₂
  · intro v
    have := hi _ (mem_innerFibrations (terminal.from Q))
    have sq : CommSq v i (terminal.from Q) (terminal.from B) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left⟩

end SSet.IsStrictSegal

namespace TauCeti

variable {X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u}
  {Q : SSet.{u}} [Q.IsStrictSegal]

namespace compactificationBisimplex

private noncomputable def localEquiv (n : SimplexCategory) (Q : SSet.{u}) [Q.IsStrictSegal] :
    (restrictedDiagonal (compactificationBisimplex.obj n) ⟶ Q) ≃
      (bisimplex.op ⋙ yoneda.obj (compactificationBisimplex.obj n) ⟶ Q) :=
  Equiv.ofBijective (fun f ↦ restrictedDiagonalMap _ ≫ f)
    (IsStrictSegal.bijective_precomp_of_innerAnodyneExtensions
      (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
        (strongInnerAnodyneExtensions_restrictedDiagonalMap n.len)))

variable (v : bisimplex.op ⋙ yoneda.obj X ⟶ Q) {n : SimplexCategory}

/-- The unique extension of the diagram on the ordinary diagonal of a compactification
bisimplex. -/
private noncomputable def fill (τ : compactificationBisimplex.obj n ⟶ X) :
    restrictedDiagonal (compactificationBisimplex.obj n) ⟶ Q :=
  (localEquiv n Q).symm (Functor.whiskerLeft bisimplex.op (yoneda.map τ) ≫ v)

private lemma fill_naturality {m : SimplexCategory} (θ : m ⟶ n)
    (τ : compactificationBisimplex.obj n ⟶ X) :
    restrictedDiagonalFunctor.map (compactificationBisimplex.map θ) ≫ fill v τ =
      fill v (compactificationBisimplex.map θ ≫ τ) := by
  apply (localEquiv m Q).eq_symm_apply.mpr
  refine (restrictedDiagonalMap_naturality_assoc _
    (compactificationBisimplex.map θ) (fill v τ)).trans ?_
  have h : restrictedDiagonalMap _ ≫ fill v τ =
      Functor.whiskerLeft bisimplex.op (yoneda.map τ) ≫ v :=
    (localEquiv n Q).apply_symm_apply _
  exact congrArg (Functor.whiskerLeft bisimplex.op
    (yoneda.map (compactificationBisimplex.map θ)) ≫ ·) h

private lemma fill_restrict (σ : bisimplex.obj n ⟶ X) :
    fill v (compactificationBisimplexToBisimplex.app n ≫ σ) = diagonalExtension σ ≫ v := by
  apply (localEquiv n Q).injective
  rw [fill, Equiv.apply_symm_apply]
  exact (restrictedDiagonalMap_diagonalExtension_assoc σ v).symm

private lemma fill_comp (w : restrictedDiagonal X ⟶ Q)
    (τ : compactificationBisimplex.obj n ⟶ X) :
    fill (restrictedDiagonalMap X ≫ w) τ = restrictedDiagonalFunctor.map τ ≫ w := by
  apply (localEquiv n Q).injective
  rw [fill, Equiv.apply_symm_apply]
  exact (restrictedDiagonalMap_naturality_assoc _ τ w).symm

end compactificationBisimplex

open compactificationBisimplex

/-- Into a strict Segal target, a diagram on the ordinary diagonal determines a unique
diagram on the restricted diagonal. -/
public noncomputable def restrictedDiagonalHomEquiv
    (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) (Q : SSet.{u}) [Q.IsStrictSegal] :
    (restrictedDiagonal X ⟶ Q) ≃ (bisimplex.op ⋙ yoneda.obj X ⟶ Q) where
  toFun w := restrictedDiagonalMap X ≫ w
  invFun v :=
    { app m := TypeCat.ofHom fun τ ↦ (fill v τ).app m (𝟙 _)
      naturality m n θ := by
        ext τ
        change (compactificationBisimplex.obj m.unop ⟶ X) at τ
        change (fill v (compactificationBisimplex.map θ.unop ≫ τ)).app n (𝟙 _) =
          Q.map θ ((fill v τ).app m (𝟙 _))
        rw [← fill_naturality]
        erw [← (fill v τ).naturality_apply θ, restrictedDiagonal_map_apply]
        rfl }
  left_inv w := by
    ext m τ
    change (compactificationBisimplex.obj m.unop ⟶ X) at τ
    change (fill (restrictedDiagonalMap X ≫ w) τ).app m (𝟙 _) = w.app m τ
    rw [fill_comp]
    rfl
  right_inv v := by
    ext m σ
    change (fill v ((restrictedDiagonalMap X).app m σ)).app m (𝟙 _) = v.app m σ
    rw [restrictedDiagonalMap_app_apply, fill_restrict]
    exact congrArg (v.app m) (diagonalExtension_app_id σ)

@[simp]
public lemma restrictedDiagonalHomEquiv_apply (w : restrictedDiagonal X ⟶ Q) :
    restrictedDiagonalHomEquiv X Q w = restrictedDiagonalMap X ≫ w :=
  (rfl)

@[reassoc (attr := simp)]
public lemma restrictedDiagonalMap_restrictedDiagonalHomEquiv_symm
    (v : bisimplex.op ⋙ yoneda.obj X ⟶ Q) :
    restrictedDiagonalMap X ≫ (restrictedDiagonalHomEquiv X Q).symm v = v :=
  (restrictedDiagonalHomEquiv X Q).apply_symm_apply v

end TauCeti
