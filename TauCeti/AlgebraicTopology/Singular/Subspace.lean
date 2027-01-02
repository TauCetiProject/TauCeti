/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Singular simplices of subspaces

The singular simplices of a subspace are characterized by the image of their underlying maps.
This identifies the range subcomplex of a subspace inclusion in a singular simplicial set. A
singular simplex whose image lies in an open set `V` corestricts to a singular simplex of `V`
(`TopCat.toSSetObjCodRestrict`), inverse to the map induced by the inclusion of `V`. Restricting a
subcomplex of singular simplices to open subsets is transitive
(`SSet.Subcomplex.preimage_subtypeVal_preimage_inclusion`).
-/

public section

open Simplicial CategoryTheory Limits Topology TopologicalSpace

universe u

namespace TopCat

variable {X : TopCat.{u}}

/-- A singular simplex belongs to the range of a subspace inclusion exactly when its image is
contained in the subspace. -/
lemma mem_range_toSSet_subtypeVal_iff (S : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) :
    σ ∈ (SSet.Subcomplex.range
      (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))).obj n ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ S := by
  rw [Subfunctor.range_obj,
    (IsInducing.subtypeVal : IsInducing
      (ofHom (ContinuousMap.subtypeVal S))).mem_range_toSSet_map_app_iff n σ]
  rw [ConcreteCategory.hom_ofHom,
    show Set.range (⇑(ContinuousMap.subtypeVal S)) = S from Subtype.range_coe]

/-- Enlarging a subspace enlarges its subcomplex of singular simplices. -/
lemma range_toSSet_subtypeVal_mono {A B : Set X} (h : A ⊆ B) :
    SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) ≤
      SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal B))) :=
  fun n σ hσ ↦ (mem_range_toSSet_subtypeVal_iff _ n σ).2
    (((mem_range_toSSet_subtypeVal_iff _ n σ).1 hσ).trans h)

/-- A singular simplex of an open set `W` comes from the open subset `V ≤ W` exactly when its image
lies in `V`. -/
lemma mem_range_toSSet_map_inclusion_iff {M : Type*} [TopologicalSpace M] {V W : Opens M}
    (h : V ≤ W) (n : SimplexCategoryᵒᵖ) (σ : (toSSet.obj (of W)).obj n) :
    σ ∈ (SSet.Subcomplex.range
      (toSSet.map (ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩))).obj n ↔
      Set.range ((of W).toSSetObjEquiv n σ) ⊆ {x | (x : M) ∈ V} := by
  rw [Subfunctor.range_obj,
    IsInducing.mem_range_toSSet_map_app_iff (IsEmbedding.inclusion h).isInducing n σ]
  exact Iff.of_eq (congrArg _ (Set.range_inclusion h))

/-- For open sets `U ≤ W`, restricting a subcomplex of the singular simplices of `M` to `W` and then
to `U` is restricting it to `U`. -/
lemma _root_.SSet.Subcomplex.preimage_subtypeVal_preimage_inclusion {M : Type u}
    [TopologicalSpace M] (S : (toSSet.obj (of M)).Subcomplex) {U W : Opens M} (h : U ≤ W) :
    (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (W : Set M))))).preimage
        (toSSet.map (ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩)) =
      S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M)))) := by
  rw [← SSet.Subcomplex.preimage_comp, ← Functor.map_comp, ← ofHom_comp]
  -- The composite of the two inclusions is the inclusion of `U` into `M`.
  rfl

section Opens

variable {V : Opens X} {n : SimplexCategoryᵒᵖ}

/-- A singular simplex of `X` whose image lies in an open set `V`, as a singular simplex of `V`. -/
noncomputable def toSSetObjCodRestrict (σ : (toSSet.obj X).obj n)
    (h : Set.range (X.toSSetObjEquiv n σ) ⊆ V) : (toSSet.obj ((Opens.toTopCat X).obj V)).obj n :=
  (toSSetObjEquiv _ n).symm
    ⟨Set.codRestrict _ _ fun z ↦ h ⟨z, rfl⟩, (map_continuous _).codRestrict _⟩

/-- The corestriction of a singular simplex to an open set `V` has the same underlying map,
viewed in `X`. -/
@[simp]
lemma coe_toSSetObjEquiv_toSSetObjCodRestrict (σ : (toSSet.obj X).obj n)
    (h : Set.range (X.toSSetObjEquiv n σ) ⊆ V) (z : Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :
    (toSSetObjEquiv _ n (toSSetObjCodRestrict σ h) z).val = X.toSSetObjEquiv n σ z := by
  rw [toSSetObjCodRestrict, Equiv.apply_symm_apply]
  -- Evaluating a corestriction and coercing back to `X` evaluates the original map.
  rfl

/-- The image in `X` of a singular simplex of an open set `V` lies in `V`. -/
lemma range_toSSetObjEquiv_toSSet_map_inclusion'_subset
    (τ : (toSSet.obj ((Opens.toTopCat X).obj V)).obj n) :
    Set.range (X.toSSetObjEquiv n ((toSSet.map (Opens.inclusion' V)).app n τ)) ⊆ V := by
  rintro _ ⟨z, rfl⟩
  exact (toSSetObjEquiv _ n τ z).property

/-- A simplicial operator preserves containment of the image of a singular simplex. -/
lemma range_toSSetObjEquiv_map_subset (A : Set X) {m n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (hσ : Set.range (X.toSSetObjEquiv _ σ) ⊆ A)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map f.op σ)) ⊆ A := by
  rintro _ ⟨z, rfl⟩
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  exact hσ ⟨_, rfl⟩

/-- The corestriction of a singular simplex to an open set `V`, followed by the inclusion of `V`,
is the singular simplex itself. -/
@[simp]
lemma toSSet_map_inclusion'_toSSetObjCodRestrict (σ : (toSSet.obj X).obj n)
    (h : Set.range (X.toSSetObjEquiv n σ) ⊆ V) :
    (toSSet.map (Opens.inclusion' V)).app n (toSSetObjCodRestrict σ h) = σ := by
  apply (X.toSSetObjEquiv n).injective
  ext z
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  exact coe_toSSetObjEquiv_toSSetObjCodRestrict σ h z

/-- The corestriction to an open set `V` of the image of a singular simplex `τ` of `V` is `τ`. -/
lemma toSSetObjCodRestrict_eq {σ : (toSSet.obj X).obj n}
    (h : Set.range (X.toSSetObjEquiv n σ) ⊆ V) {τ : (toSSet.obj ((Opens.toTopCat X).obj V)).obj n}
    (e : (toSSet.map (Opens.inclusion' V)).app n τ = σ) :
    toSSetObjCodRestrict σ h = τ := by
  subst e
  apply (toSSetObjEquiv _ n).injective
  ext z
  apply Subtype.ext
  rw [coe_toSSetObjEquiv_toSSetObjCodRestrict, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  -- Evaluating the composite with the inclusion of `V` is coercing the value of `τ`.
  rfl

/-- Corestricting a singular simplex to an open set `V` and then including `V` in an open set
`W ⊇ V` is corestricting it to `W`. -/
@[simp]
lemma toSSet_map_homOfLE_toSSetObjCodRestrict {W : Opens X} (hVW : V ≤ W)
    (σ : (toSSet.obj X).obj n) (h : Set.range (X.toSSetObjEquiv n σ) ⊆ V) :
    (toSSet.map ((Opens.toTopCat X).map (homOfLE hVW))).app n (toSSetObjCodRestrict σ h) =
      toSSetObjCodRestrict σ (h.trans hVW) := by
  apply (toSSetObjEquiv _ n).injective
  ext z
  apply Subtype.ext
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, coe_toSSetObjEquiv_toSSetObjCodRestrict]
  exact coe_toSSetObjEquiv_toSSetObjCodRestrict σ h z

end Opens

open scoped Simplicial

/-- Singular simplices of two open sets with the same image in a common open set lift
simultaneously to their intersection. -/
lemma exists_singularSimplex_inf_of_eq {X : TopCat.{u}} {U A B : Opens X}
    (i : A ⟶ U) (j : B ⟶ U) (n : ℕ)
    (s : (toSSet.obj ((Opens.toTopCat X).obj A)) _⦋n⦌)
    (t : (toSSet.obj ((Opens.toTopCat X).obj B)) _⦋n⦌)
    (h : (toSSet.map ((Opens.toTopCat X).map i)).app _ s =
      (toSSet.map ((Opens.toTopCat X).map j)).app _ t) :
    ∃ r : (toSSet.obj ((Opens.toTopCat X).obj (A ⊓ B))) _⦋n⦌,
      (toSSet.map ((Opens.toTopCat X).map (homOfLE inf_le_left))).app _ r = s ∧
        (toSSet.map ((Opens.toTopCat X).map (homOfLE inf_le_right))).app _ r = t := by
  let m := Opposite.op (SimplexCategory.mk n)
  let σ := (toSSet.map (Opens.inclusion' A)).app m s
  have hst : (toSSet.map (Opens.inclusion' B)).app m t = σ := by
    apply (X.toSSetObjEquiv m).injective
    ext z
    have hz := congrArg Subtype.val
      (congrArg (fun q ↦ ((Opens.toTopCat X).obj U).toSSetObjEquiv m q z) h)
    simp only [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply] at hz ⊢
    -- Including either open in U and then X preserves the underlying point.
    exact hz.symm
  have hAB : Set.range (X.toSSetObjEquiv m σ) ⊆ A ⊓ B := by
    intro z hz
    exact ⟨range_toSSetObjEquiv_toSSet_map_inclusion'_subset s hz,
      range_toSSetObjEquiv_toSSet_map_inclusion'_subset t (hst ▸ hz)⟩
  refine ⟨toSSetObjCodRestrict σ hAB, ?_, ?_⟩
  · rw [toSSet_map_homOfLE_toSSetObjCodRestrict]
    exact toSSetObjCodRestrict_eq _ rfl
  · rw [toSSet_map_homOfLE_toSSetObjCodRestrict]
    exact toSSetObjCodRestrict_eq _ hst

end TopCat
