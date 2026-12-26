/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Ordinal
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Restriction
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Outer triangles after reindexing a Kan complex

The intersection of the first edge and the diagonal of a triangle is
an absolute pullback in the simplex category. In a cosimplicial object
of weakly contractible simplicial sets the corresponding union therefore
includes by a monic weak equivalence. In particular any reindexing of a
Kan complex by an ordinal endofunctor admits left inverses on edges.
-/

public section

universe u v

open CategoryTheory Limits Simplicial MonoidalClosed

namespace SSet.ordinalSubdivision

open SimplexCategory

/-- The first edge and the diagonal intersect in their common initial
vertex, even after applying an arbitrary cosimplicial object. -/
lemma isPullback_first_diagonal {C : Type u} [Category.{v} C]
    (D : SimplexCategory ⥤ C) :
    IsPullback (D.map (δ (n := 0) 1)) (D.map (δ (n := 0) 1))
      (D.map (δ (n := 1) 2)) (D.map (δ (n := 1) 1)) := by
  have h : δ (n := 0) 1 ≫ δ 2 = δ 1 ≫ δ 1 := by ext i : 3; fin_cases i; rfl
  have h' : δ (n := 1) 2 ≫ σ 0 = σ 0 ≫ δ 1 := by ext i : 3; fin_cases i <;> rfl
  have h₀ : δ (n := 0) 1 ≫ σ 0 = 𝟙 _ := δ_comp_σ_succ (i := (0 : Fin 1))
  have h₁ : δ (n := 1) 2 ≫ σ 1 = 𝟙 _ := δ_comp_σ_succ (i := (1 : Fin 2))
  have h₂ : δ (n := 1) 1 ≫ σ 1 = 𝟙 _ := δ_comp_σ_self (i := (1 : Fin 2))
  have h₃ : δ (n := 1) 1 ≫ σ 0 = 𝟙 _ := δ_comp_σ_succ (i := (0 : Fin 2))
  refine IsPullback.mk' (by rw [← D.map_comp, ← D.map_comp, h]) ?_ ?_
  · intro T a b hab _
    have e := hab =≫ D.map (σ 0)
    simpa only [Category.assoc, ← D.map_comp, h₀, D.map_id,
      Category.comp_id] using e
  · intro T a b hab
    have e := hab =≫ D.map (σ 1)
    have e' := hab =≫ D.map (σ 0)
    simp only [Category.assoc, ← D.map_comp, h₁, h₂, D.map_id,
      Category.comp_id] at e
    simp only [Category.assoc, ← D.map_comp, h', h₃, D.map_id,
      Category.comp_id] at e'
    exact ⟨a ≫ D.map (σ 0), by rw [Category.assoc, ← D.map_comp, e', ← e],
      by rw [Category.assoc, ← D.map_comp, e']⟩

private lemma mono_of_section {C : Type u} [Category.{v} C] (D : SimplexCategory ⥤ C)
    {a b : SimplexCategory} {f : a ⟶ b} {g : b ⟶ a} (h : f ≫ g = 𝟙 _) : Mono (D.map f) :=
  mono_of_mono_fac (show D.map f ≫ D.map g = 𝟙 _ by rw [← D.map_comp, h, D.map_id])

private lemma weak_of_contractible {A B : SSet.{u}} [IsWeaklyContractible A]
    [IsWeaklyContractible B] (f : A ⟶ B) : IsWeakHomotopyEquivalence f :=
  .of_postcomp _ (stdSimplex.isTerminalObj₀.from B)

/-- Extend from the union of the initial edge and the diagonal of a cosimplicial
object with contractible terms into a Kan complex. -/
theorem exists_outer_triangle (D : SimplexCategory ⥤ SSet.{u})
    [∀ n, IsWeaklyContractible (D.obj n)] {Z : SSet.{u}} [KanComplex Z]
    (f g : D.obj ⦋1⦌ ⟶ Z) (w : D.map (δ 1) ≫ f = D.map (δ 1) ≫ g) :
    ∃ t : D.obj ⦋2⦌ ⟶ Z, D.map (δ 2) ≫ t = f ∧ D.map (δ 1) ≫ t = g := by
  have : Mono (D.map (δ (n := 0) 1)) :=
    mono_of_section D (g := σ 0) (δ_comp_σ_succ (i := (0 : Fin 1)))
  have : Mono (D.map (δ (n := 1) 2)) :=
    mono_of_section D (g := σ 1) (δ_comp_σ_succ (i := (1 : Fin 2)))
  have : Mono (D.map (δ (n := 1) 1)) :=
    mono_of_section D (g := σ 1) (δ_comp_σ_self (i := (1 : Fin 2)))
  let pb := isPullback_first_diagonal D
  let po := IsPushout.of_hasPushout (D.map (δ (n := 0) 1)) (D.map (δ (n := 0) 1))
  let j := po.desc _ _ pb.w
  have : Mono j := po.desc_mono_of_isPullback pb
  have := weak_of_contractible (D.map (δ (n := 0) 1))
  have := isWeakHomotopyEquivalence_of_isPushout po
  have := (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (pushout.inr (D.map (δ (n := 0) 1)) (D.map (δ (n := 0) 1)))).1 inferInstance
  have := weak_of_contractible j
  obtain ⟨z, hz⟩ := app_surjective_of_rlp_monomorphisms
    (rlp_monomorphisms_pre_app_of_isWeakHomotopyEquivalence j Z) _
    ((ihomObj₀Equiv _ _).symm (po.desc f g w))
  obtain ⟨t, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
  rw [pre_app_app_ihomObj₀Equiv_symm, EmbeddingLike.apply_eq_iff_eq] at hz
  refine ⟨t, ?_, ?_⟩
  · rw [← po.inl_desc _ _ w, ← hz, ← Category.assoc, show pushout.inl _ _ ≫ j = _
      from po.inl_desc _ _ pb.w]
  · rw [← po.inr_desc _ _ w, ← hz, ← Category.assoc, show pushout.inr _ _ ≫ j = _
      from po.inr_desc _ _ pb.w]

variable {K : SSet.{u}} [KanComplex K] (J : SimplexCategory ⥤ SimplexCategory)

/-- Every edge in the reindexed simplicial set has a left inverse triangle. -/
theorem exists_inverse_triangle (e : ((ordinalSubdivision J).obj K) _⦋1⦌) :
    ∃ t : ((ordinalSubdivision J).obj K) _⦋2⦌, ((ordinalSubdivision J).obj K).δ 2 t = e ∧
      ((ordinalSubdivision J).obj K).δ 1 t =
        ((ordinalSubdivision J).obj K).σ 0 (((ordinalSubdivision J).obj K).δ 1 e) := by
  let D := J ⋙ stdSimplex.{u}
  have (n : SimplexCategory) : IsWeaklyContractible (D.obj n) := by
    change IsWeaklyContractible Δ[(J.obj n).len]
    infer_instance
  let f : D.obj ⦋1⦌ ⟶ K := yonedaEquiv.symm e
  let g : D.obj ⦋1⦌ ⟶ K := D.map (σ 0) ≫ D.map (δ 1) ≫ f
  have w : D.map (δ 1) ≫ f = D.map (δ 1) ≫ g := by
    have h : δ (n := 0) 1 ≫ σ 0 = 𝟙 _ := δ_comp_σ_succ (i := (0 : Fin 1))
    unfold g
    rw [← Category.assoc, ← D.map_comp, h, D.map_id, Category.id_comp]
  obtain ⟨t, ht, ht'⟩ := exists_outer_triangle D f g w
  change stdSimplex.map (J.map (δ 2)) ≫ t = yonedaEquiv.symm _ at ht
  change stdSimplex.map (J.map (δ 1)) ≫ t =
    stdSimplex.map (J.map (σ 0)) ≫ stdSimplex.map (J.map (δ 1)) ≫ yonedaEquiv.symm e at ht'
  refine ⟨yonedaEquiv (X := K) (n := J.obj ⦋2⦌) t, ?_, ?_⟩
  · apply (yonedaEquiv (X := K) (n := J.obj ⦋1⦌)).symm.injective
    erw [yonedaEquiv_symm_map, Equiv.symm_apply_apply]
    exact ht
  · apply (yonedaEquiv (X := K) (n := J.obj ⦋1⦌)).symm.injective
    erw [yonedaEquiv_symm_map, Equiv.symm_apply_apply, yonedaEquiv_symm_map,
      yonedaEquiv_symm_map]
    exact ht'

end SSet.ordinalSubdivision
