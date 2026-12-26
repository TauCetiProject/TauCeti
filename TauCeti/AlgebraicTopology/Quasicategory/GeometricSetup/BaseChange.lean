/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Cube
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise

/-!
# Coherent base change of admissible arrows

Given an arbitrary diagram of arrows into `y` and an edge `f : x ⟶ y`, pull back
the diagram along `f`. The diagram of squares is constructed as a limit cone in
the functor quasicategory. Admissibility is only needed for the changing arrows.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {C A : SSet.{u}} {E : Set (C _⦋1⦌)} {x y : C _⦋0⦌} {U : A ⟶ C}

/-- An `A`-indexed family of pullback squares over a fixed edge `f`. -/
structure BaseChangeFamily (H : Homotopy U (const y)) (f : C.Edge x y) where
  /-- The whole coherent diagram of squares. -/
  square : A ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C
  /-- The restriction to the original family is prescribed. -/
  top : A ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ square = H.h
  /-- The restriction to the opposite corner of the cospan is constant in `A`. -/
  right : A ◁ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ square =
    snd _ _ ≫ yonedaEquiv.symm f.edge
  /-- Every component square is Cartesian. -/
  cartesian (a : A _⦋0⦌) : IsPullbackSquare (lift (const a) (𝟙 _) ≫ square)

namespace BaseChangeFamily

variable {H : Homotopy U (const y)} {f : C.Edge x y} (B : BaseChangeFamily H f)

/-- The component square at an object. -/
noncomputable def atObj (a : A _⦋0⦌) : Δ[1] ⊗ Δ[1] ⟶ C :=
  lift (const a) (𝟙 _) ≫ B.square

/-- The family of projections into the original diagram. -/
noncomputable def left : A ⊗ Δ[1] ⟶ C :=
  A ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ B.square

/-- The family of base changed arrows. -/
noncomputable def bottom : A ⊗ Δ[1] ⟶ C :=
  A ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ B.square

/-- The diagram of pullback objects. -/
noncomputable def diagram : A ⟶ C := ι₀ ≫ B.left

lemma left_end : ι₁ ≫ B.left = U := by
  calc
    _ = ι₀ ≫ A ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ B.square := by
      simp only [left, ι₀, ι₁, lift_whiskerLeft_assoc, comp_lift, comp_const, Category.comp_id]
    _ = _ := by rw [B.top, H.h₀]

lemma bottom_end : ι₁ ≫ B.bottom = const x := by
  calc
    _ = ι₀ ≫ A ◁ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ B.square := by
      simp only [bottom, ι₀, ι₁, lift_whiskerLeft_assoc, comp_lift, comp_const, Category.comp_id]
    _ = _ := by
      rw [B.right, ι₀_snd_assoc, const_comp]
      congr 1
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const,
        stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]

/-- The natural transformation from the new diagram to the old one. -/
noncomputable def projection : Homotopy B.diagram U := .mk' B.left rfl B.left_end

/-- The base changed natural transformation into the constant functor at `x`. -/
noncomputable def arrows : Homotopy B.diagram (const x) := .mk' B.bottom
    (by simp only [diagram, left, bottom, ι₀, lift_whiskerLeft_assoc, comp_lift,
      comp_const, Category.comp_id]) B.bottom_end

lemma top_edge (a : A _⦋0⦌) :
    (square.edgeFst (B.atObj a) 1).edge = (H.component a).edge := by
  rw [square.edgeFst_edge, Homotopy.component_edge, ← B.top]
  rfl

lemma right_edge (a : A _⦋0⦌) : (square.edgeSnd (B.atObj a) 1).edge = f.edge := by
  rw [square.edgeSnd_edge]
  change yonedaEquiv (lift (const a) (𝟙 _) ≫
    A ◁ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ B.square) = _
  rw [B.right, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

lemma left_edge (a : A _⦋0⦌) :
    (square.edgeSnd (B.atObj a) 0).edge = (B.projection.component a).edge := by
  rw [square.edgeSnd_edge, Homotopy.component_edge]
  rfl

lemma bottom_edge (a : A _⦋0⦌) :
    (square.edgeFst (B.atObj a) 0).edge = (B.arrows.component a).edge := by
  rw [square.edgeFst_edge, Homotopy.component_edge]
  rfl

/-- Admissibility of the base changed arrows. -/
lemma arrows_mem (hE : IsGeometricSetup C E)
    (h : ∀ a : A _⦋0⦌, (H.component a).edge ∈ E) (a : A _⦋0⦌) :
    (B.arrows.component a).edge ∈ E := by
  rw [← B.bottom_edge]
  exact hE.mem_of_isPullbackSquare (B.cartesian a) (by rw [B.top_edge]; exact h a)

end BaseChangeFamily

/-- Coherent base change of a family of admissible arrows along any morphism. -/
theorem IsGeometricSetup.exists_baseChangeFamily [Quasicategory C] (hE : IsGeometricSetup C E)
    (H : Homotopy U (const y)) (f : C.Edge x y)
    (h : ∀ a : A _⦋0⦌, (H.component a).edge ∈ E) : Nonempty (BaseChangeFamily H f) := by
  let v : A ⊗ Δ[1] ⟶ C := snd _ _ ≫ yonedaEquiv.symm f.edge
  have he : stdSimplex.δ 0 ≫ curry v = stdSimplex.δ 0 ≫ curry H.h := by
    unfold v
    rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, yonedaEquiv_symm_zero,
      whiskerLeft_stdSimplex_δ_zero, Category.assoc, H.h₁, comp_const, comp_const]
  let q := horn₂₂.isPushout.desc (curry v) (curry H.h) he
  have hq : ∀ a : A _⦋0⦌, ∃ c, slice.IsLimit (q ≫ evalAt a C) c := by
    intro a
    obtain ⟨s, hs, hp⟩ := hE.exists_isPullbackSquare (q ≫ evalAt a C) (by
      rw [← Category.assoc, horn₂₂.isPushout.inr_desc, curry_evalAt, ← Homotopy.component_edge]
      exact h a)
    exact ⟨_, (isPullbackSquare_iff_isLimit hs).mp hp⟩
  obtain ⟨c, hc⟩ := slice.exists_forall_isLimit_evalAt hq
  let s := square.coneIso.inv ≫ (slice.objEquiv c).val
  have hs : square.cospan s = q := by
    unfold s
    rw [square.cospan_def, Iso.hom_inv_id_assoc, (slice.objEquiv c).property]
  refine ⟨uncurry s, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, stdSimplex.obj₀Equiv_symm_apply, ← square.ι_zero_comp_cospan,
      hs, horn₂₂.isPushout.inr_desc, uncurry_curry]
  · rw [← uncurry_natural_left, stdSimplex.obj₀Equiv_symm_apply, ← square.ι_one_comp_cospan,
      hs, horn₂₂.isPushout.inl_desc, uncurry_curry]
  · intro a
    rw [← curry_evalAt, curry_uncurry, isPullbackSquare_comp_iff_isLimit]
    apply (hc a).of_val_eq
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, square.objEquiv_cone]
    unfold s
    rw [Iso.hom_inv_id_assoc]

end SSet
