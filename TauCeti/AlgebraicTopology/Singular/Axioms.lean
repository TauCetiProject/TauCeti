/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.HomologyPretheory
public import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# Singular homology as an Eilenberg–Steenrod theory

An excisive map of pairs gives a cover by the interiors of the ambient image
and the target subspace. Apply singular excision to this cover and transport
along the relative comparison with the homology pretheory. The existing
homotopy, exactness and dimension instances then leave only additivity.
Exact coproducts in the coefficient category supply this last axiom.
-/

public section

open CategoryTheory Limits Set

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- A morphism satisfying the excision criterion induces an isomorphism on
relative singular homology in all degrees. -/
theorem isIso_singularHomologyMap_of_isExcisive {P Q : TopPair.{w}} (f : P ⟶ Q)
    [h : IsExcisive f] (n : ℕ) : IsIso (TopPair.singularHomologyMap f R n) := by
  let U : Bool → Set Q.fst := fun i ↦
    if i then interior (range (Hom.fst f)) else interior (range Q.map)
  refine isIso_singularHomologyMap_of_open_cover R f h.isEmbedding_fst ?_ U ?_ ?_ ?_ n
  · intro x hx
    obtain ⟨y, hy⟩ := h.range_fst_map.symm.subset ⟨mem_range_self x, hx⟩
    exact ⟨y, h.isEmbedding_fst.injective hy⟩
  · rintro (_ | _) <;> exact isOpen_interior
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ closure (range (Hom.fst f))ᶜ
    · exact mem_iUnion.mpr ⟨false, h.closure_range_fst_compl hx⟩
    · refine mem_iUnion.mpr ⟨true, ?_⟩
      change x ∈ interior (range (Hom.fst f))
      rwa [← compl_compl (range (Hom.fst f)), interior_compl]
  · rintro (_ | _)
    · exact Or.inl interior_subset
    · exact Or.inr interior_subset

instance : (singularHomologyPretheory.{w} R).HasExcisionIso where
  isIso_of_isExcisive {Q P} f hf n := by
    have := isIso_singularHomologyMap_of_isExcisive R f n
    have : IsIso (((singularHomologyPretheory.{w} R).Hₚ n).map f ≫
        (singularHomologyPretheoryHₚIso R Q n).hom) := by
      rw [singularHomologyPretheoryHₚIso_hom_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (singularHomologyPretheoryHₚIso R Q n).hom

/-- Without an exactness hypothesis on coproducts, additivity is the remaining axiom. -/
theorem singularHomologyPretheory_isEilenbergSteenrod_iff :
    (singularHomologyPretheory.{w} R).IsEilenbergSteenrod ↔
      (singularHomologyPretheory.{w} R).IsAdditive := by
  constructor
  · intro h
    exact h.isAdditive
  · intro h
    exact { isAdditive := h }

/-- Singular homology satisfies all five axioms when coproducts are exact. -/
instance [AB4OfSize.{w} A] : (singularHomologyPretheory.{w} R).IsEilenbergSteenrod :=
  (singularHomologyPretheory_isEilenbergSteenrod_iff R).2 inferInstance

end TopPair
