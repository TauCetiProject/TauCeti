/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Local cohomology along an open embedding

Let `j : X → Y` be an open embedding, `T` a closed subset of `Y` lying in the image of `j`, and
`S = j⁻¹(T)`. Then `j` induces isomorphisms `Hⁿ(Y, Y ∖ T) ≅ Hⁿ(X, X ∖ S)` of relative singular
cohomology, for coefficients in any linear abelian category with coproducts
(`TauCeti.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding`). This is excision for the
open cover of `Y` by the image of `j` and `Y ∖ T`
(`TopPair.isIso_singularCohomologyMap_of_open_cover`), the cohomological counterpart of
`TauCeti.isIso_localHomologyMap`. For `T = {j x}` in a `T₁` space
it says that local cohomology at a point can be computed in any open neighbourhood of the point,
for instance in a compactification.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1 (excision) and Section 3.3 (local homology).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (j : C(X, Y))

/-- **Excision in cohomology along an open embedding.** If `j : X → Y` is an open embedding, `T` is
closed and lies in the image of `j`, and `S = j⁻¹(T)`, then `j` induces isomorphisms
`Hⁿ(Y, Y ∖ T; R, M) ≅ Hⁿ(X, X ∖ S; R, M)`. -/
theorem isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding (hj : IsOpenEmbedding j)
    {S : Set X} {T : Set Y} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y) (B := Sᶜ) (B' := Tᶜ)
        (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h.subset))) n) := by
  -- The open sets `j(X)` and `Y ∖ T` cover `Y`; the first lies in the image of `j`, the second in
  -- the subspace `Y ∖ T` of the pair.
  refine TopPair.isIso_singularCohomologyMap_of_open_cover _
    (by rw [TopPair.ofSubsetMap_fst]; exact hj.isEmbedding) ?_
    (fun b : Bool ↦ bif b then range j else Tᶜ)
    (fun b ↦ by cases b; exacts [hT.isOpen_compl, hj.isOpen_range]) ?_ ?_ n
  · intro x hx
    rw [TopPair.range_ofSubset_map, TopPair.ofSubsetMap_fst] at hx
    rw [TopPair.range_ofSubset_map]
    exact fun hxS ↦ hx (h.symm.subset hxS)
  · rw [← union_eq_iUnion]
    exact eq_univ_of_forall fun y ↦ (em (y ∈ T)).imp (fun hy ↦ hTj hy) id
  · rintro (_ | _)
    · exact Or.inl TopPair.range_ofSubset_map.symm.subset
    · refine Or.inr ?_
      rw [TopPair.ofSubsetMap_fst]
      exact subset_rfl

end TauCeti
