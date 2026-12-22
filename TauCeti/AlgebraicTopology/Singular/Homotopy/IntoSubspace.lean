/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Maps homotopic into the subspace vanish in relative homology

If a continuous map `f : S → X` is homotopic to a map `g` with image in `A ⊆ X`, then the classes
pushed forward by `f` vanish in the relative singular homology `H_n(X, A)`
(`TopPair.map_comp_singularHomologyπ_eq_zero_of_homotopic`): `f_* = g_*` by homotopy invariance
(`ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic`), and `g` factors through `A`, whose
classes vanish relative to `A` (`TopPair.homologyMap_comp_singularHomologyπ`).

For instance, the core of a framed tube that is homotopic to a map missing it has vanishing classes
in the homology of the ambient manifold relative to the complement of the core. Both ingredients,
homotopy invariance and relative homology, are in Hatcher, *Algebraic Topology*, §2.1.
-/

public section

open CategoryTheory Limits

universe w

namespace TopPair

/-- **A map homotopic into the subspace vanishes in relative homology.** If `f : S → X` is homotopic
to a map `g` with image in `A`, then `f_*` followed by the map to `H_n(X, A; N)` is zero. -/
theorem map_comp_singularHomologyπ_eq_zero_of_homotopic {S X : Type w} [TopologicalSpace S]
    [TopologicalSpace X] {f g : C(S, X)} (H : f.Homotopic g) {A : Set X} (hg : ∀ s, g s ∈ A)
    {C : Type*} [Category C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (N : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj N).map (TopCat.ofHom f) ≫
      (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ N n = 0 := by
  let P := TopPair.ofSubset (X := TopCat.of X) A
  let F := (AlgebraicTopology.singularHomologyFunctor C n).obj N
  let g' : TopCat.of S ⟶ P.snd := TopCat.ofHom ⟨fun s ↦ ⟨g s, hg s⟩, g.continuous.subtype_mk _⟩
  -- `g` factors through the inclusion of `A`. The ambient space of `P` is `X` only up to
  -- unfolding, so the factorization is stated after applying `F`, where `F.map_comp` applies.
  have hg' : F.map (TopCat.ofHom g) = F.map g' ≫ F.map P.map := by
    rw [← F.map_comp]
    rfl
  rw [ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic N n H, hg']
  -- The pair's ambient space is `X` only up to unfolding, so `Category.assoc` does not match
  -- syntactically and the composite is reassociated by unification.
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (TopPair.homologyMap_comp_singularHomologyπ P N n)).trans comp_zero)

end TopPair
