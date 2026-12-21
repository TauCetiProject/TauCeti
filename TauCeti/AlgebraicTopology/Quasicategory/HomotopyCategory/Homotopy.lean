/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Composition and evaluation of homotopy classes of natural transformations

Composition in the homotopy category of a functor quasicategory can be expressed by a
simplicial cylinder with parameter the two-simplex. Taking opposites reverses this
composition, and evaluation at a vertex takes a triangle of transformations to a triangle
of edges.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.Homotopy

open CartesianMonoidalCategory

variable {A B E : SSet.{u}} {f g : A ⟶ B}

@[simp]
lemma op_precomp (H : Homotopy f g) (k : E ⟶ A) :
    (H.precomp k).op = H.op.precomp (opFunctor.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [op_h, precomp_h, precomp_h, op_h, opFunctor.map_comp]
  exact (whisker_exchange_assoc (opFunctor.map k) (stdSimplex.opIso ⦋1⦌).inv
    (opFunctor.map H.h)).symm

@[simp]
lemma op_postcomp (H : Homotopy f g) (k : B ⟶ E) :
    (H.postcomp k).op = H.op.postcomp (opFunctor.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [op_h, postcomp_h, postcomp_h, op_h, opFunctor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Composition of natural transformations in the homotopy category of a functor
quasicategory is witnessed by a two-simplex of the transformations. -/
lemma homMk_comp_eq_iff [B.Quasicategory] {k : A ⟶ B}
    (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g k).symm J) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f k).symm N) ↔
      ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
        A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h := by
  rw [HomotopyCategory.homMk_comp_homMk_eq_iff]
  constructor
  · rintro ⟨t⟩
    refine ⟨MonoidalClosed.uncurry (yonedaEquiv.symm t.simplex), ?_, ?_, ?_⟩
    · rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂,
        ← ihomEdgeEquiv_apply_h, Equiv.apply_symm_apply]
    · rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀,
        ← ihomEdgeEquiv_apply_h, Equiv.apply_symm_apply]
    · rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁,
        ← ihomEdgeEquiv_apply_h, Equiv.apply_symm_apply]
  · rintro ⟨T, h₂, h₀, h₁⟩
    refine ⟨{ simplex := yonedaEquiv (MonoidalClosed.curry T), d₂ := ?_, d₀ := ?_, d₁ := ?_ }⟩
    · change ((ihom A).obj B).δ 2 (yonedaEquiv (MonoidalClosed.curry T)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, h₂]
      exact (ihomEdgeEquiv_symm_apply_edge f g H).symm
    · change ((ihom A).obj B).δ 0 (yonedaEquiv (MonoidalClosed.curry T)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, h₀]
      exact (ihomEdgeEquiv_symm_apply_edge g k J).symm
    · change ((ihom A).obj B).δ 1 (yonedaEquiv (MonoidalClosed.curry T)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, h₁]
      exact (ihomEdgeEquiv_symm_apply_edge f k N).symm

/-- Passing to opposite simplicial sets reverses the two-simplex witnessing a composition
of natural transformations. -/
lemma exists_triangle_op {k : A ⟶ B} (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k)
    (h : ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h) :
    ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T = N.op.h := by
  obtain ⟨T, h₂, h₀, h₁⟩ := h
  have hface (i : Fin 3) : A.op ◁ stdSimplex.δ i ≫
      A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T =
      A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (A ◁ stdSimplex.δ i.rev ≫ T) := by
    have hd : stdSimplex.{u}.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
      have he := stdSimplex.map_comp_opIso_inv (SimplexCategory.δ i)
      rw [SimplexCategory.rev_map_δ] at he
      exact he
    erw [← whiskerLeft_comp_assoc, hd, whiskerLeft_comp, Category.assoc]
  refine ⟨A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T, ?_, ?_, ?_⟩
  · rw [hface, show (2 : Fin 3).rev = 0 from rfl, h₀, op_h]
  · rw [hface, show (0 : Fin 3).rev = 2 from rfl, h₂, op_h]
  · rw [hface, show (1 : Fin 3).rev = 1 from rfl, h₁, op_h]

/-- Composition to the identity in the homotopy category of a functor quasicategory
is witnessed by a two-simplex whose long side is constant. -/
lemma homMk_comp_eq_id_iff [B.Quasicategory] (H : Homotopy f g) (J : Homotopy g f) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _ ↔
    ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = fst A Δ[1] ≫ f := by
  let N := Homotopy.mk' (fst A Δ[1] ≫ f) (ι₀_fst_assoc A f) (ι₁_fst_assoc A f)
  have he : (ihomEdgeEquiv f f).symm N = Edge.id _ := by
    ext
    rw [ihomEdgeEquiv_symm_apply_edge, Homotopy.mk'_h, Edge.id_edge, σ_zero_ihomObj₀Equiv_symm]
  have h := homMk_comp_eq_iff H J N
  rw [he, HomotopyCategory.homMk_id, Homotopy.mk'_h] at h
  exact h

/-- On passing to opposites, a two-simplex with constant long side has constant long side
and its two short sides exchange roles. -/
lemma exists_triangle_id_op (H : Homotopy f g) (J : Homotopy g f)
    (h : ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = fst A Δ[1] ≫ f) :
    ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T =
        fst A.op Δ[1] ≫ opFunctor.map f := by
  let N := Homotopy.mk' (fst A Δ[1] ≫ f) (ι₀_fst_assoc A f) (ι₁_fst_assoc A f)
  obtain ⟨T, h₂, h₀, h₁⟩ := exists_triangle_op H J N h
  refine ⟨T, h₂, h₀, h₁.trans ?_⟩
  rw [op_h, Homotopy.mk'_h, opFunctor.map_comp]
  exact whiskerLeft_fst_assoc _ _ _

/-- The edge of the natural transformation at a vertex of its source. -/
noncomputable def component (H : Homotopy f g) (x : A _⦋0⦌) : Edge (f.app _ x) (g.app _ x) :=
  (((ihomEdgeEquiv f g).symm H).map (evalAt x B)).ofEq
    (evalAt_app_ihomObj₀Equiv_symm x f) (evalAt_app_ihomObj₀Equiv_symm x g)

lemma component_edge (H : Homotopy f g) (x : A _⦋0⦌) :
    (H.component x).edge = SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) :=
  ihomEdgeEquiv_symm_map_evalAt_edge A H x

@[simp]
lemma component_postcomp (H : Homotopy f g) (k : B ⟶ E) (x : A _⦋0⦌) :
    (H.postcomp k).component x = (H.component x).map k := by
  ext
  rw [component_edge, Edge.map_edge, component_edge, Homotopy.postcomp_h,
    ← SSet.yonedaEquiv_comp, Category.assoc]

@[simp]
lemma component_precomp (H : Homotopy f g) (k : E ⟶ A) (x : E _⦋0⦌) :
    (H.precomp k).component x = H.component (k.app _ x) := by
  ext
  rw [component_edge, component_edge, Homotopy.precomp_h, lift_whiskerRight_assoc, const_comp]

/-- An identity composition of homotopies in the homotopy category of the functor
quasicategory induces the identity composition of their components at each vertex. -/
lemma component_homMk_comp_eq_id (H : Homotopy f g) (J : Homotopy g f)
    (h : HomotopyCategory.homMk ((ihomEdgeEquiv f g).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g f).symm J) = 𝟙 _) (x : A _⦋0⦌) :
    HomotopyCategory.homMk (H.component x) ≫ HomotopyCategory.homMk (J.component x) = 𝟙 _ := by
  let hcat := mapHomotopyCategory (evalAt x B)
  have hm := congrArg hcat.map h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hm
  let e := ((ihomEdgeEquiv f g).symm H).map (evalAt x B)
  let e' := ((ihomEdgeEquiv g f).symm J).map (evalAt x B)
  have hm' : HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e' = 𝟙 _ := hm
  have hx := congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm x f)
  have hy := congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm x g)
  have hc : eqToHom hx.symm ≫ HomotopyCategory.homMk e ≫ eqToHom hy =
      HomotopyCategory.homMk (H.component x) := by
    have hh := HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom e (H.component x)
      rfl hx.symm hy rfl rfl
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh
  have hc' : eqToHom hy.symm ≫ HomotopyCategory.homMk e' ≫ eqToHom hx =
      HomotopyCategory.homMk (J.component x) := by
    have hh := HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom e' (J.component x)
      rfl hy.symm hx rfl rfl
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh
  rw [← hc, ← hc', Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Category.assoc (HomotopyCategory.homMk e), hm', Category.id_comp,
    eqToHom_trans, eqToHom_refl]

end SSet.Homotopy
