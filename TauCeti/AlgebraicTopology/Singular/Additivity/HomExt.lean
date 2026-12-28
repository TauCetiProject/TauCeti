/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Additivity

/-!
# Morphisms out of the homology of a disjoint union

If a space `M` is the union of pairwise disjoint open subsets `s i`, its singular homology is the
coproduct of the homologies of the `s i`, so a morphism out of `Hₖ(M; R)` is determined by its
restrictions along the inclusions of the `s i`
(`TauCeti.singularHomologyFunctor_obj_hom_ext_of_iSup_eq_top`). Applied to the components of a
locally connected space, this reduces a statement about all homology classes to connected spaces.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 2.6.
-/

public section

open CategoryTheory Limits TopCat TopologicalSpace AlgebraicTopology Function

universe w v u

namespace TauCeti

variable {ι : Type w} {M : Type w} [TopologicalSpace M] {s : ι → Opens M}
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ι) C] {R : C} {k : ℕ}

/-- **Morphisms out of the homology of a disjoint union are determined on the pieces**: if the
pairwise disjoint open subsets `s i` cover `M`, two morphisms out of `Hₖ(M; R)` which agree after
composition with `Hₖ(s i; R) ⟶ Hₖ(M; R)` for every `i` are equal. -/
theorem singularHomologyFunctor_obj_hom_ext_of_iSup_eq_top (hs : Pairwise (Disjoint on s))
    (hM : ⨆ i, s i = ⊤) {A : C} {φ ψ : ((singularHomologyFunctor C k).obj R).obj (of M) ⟶ A}
    (h : ∀ i, ((singularHomologyFunctor C k).obj R).map
        (ofHom (ContinuousMap.subtypeVal (s i : Set M))) ≫ φ =
      ((singularHomologyFunctor C k).obj R).map
        (ofHom (ContinuousMap.subtypeVal (s i : Set M))) ≫ ψ) : φ = ψ := by
  let F := (singularHomologyFunctor C k).obj R
  let e : of M ≅ of ↥(⨆ i, s i) := isoOfHomeo
    ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr (by rw [hM, Opens.coe_top])))
  rw [← cancel_epi (F.map e.inv)]
  refine (isColimitCofanSingularHomologyOpens s C R k hs).hom_ext fun ⟨i⟩ ↦ ?_
  have hleg : ofHom ⟨Opens.inclusion (le_iSup s i), continuous_inclusion _⟩ ≫ e.inv =
      ofHom (ContinuousMap.subtypeVal (s i : Set M)) := by
    ext; rfl
  have h' := h i
  rw [← hleg, Functor.map_comp, Category.assoc, Category.assoc] at h'
  exact h'

end TauCeti
