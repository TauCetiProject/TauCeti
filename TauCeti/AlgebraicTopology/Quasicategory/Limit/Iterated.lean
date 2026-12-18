/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice

/-!
# Restricting cocones under families of cones in a quasicategory

Let `p : K ⟶ C` be a diagram in a quasicategory. Restricting a family of cones over `p` along a
right anodyne extension, for example to the last vertex of a simplex, does not change the cocones
`SSet.slice.under` under it: the restriction is a trivial fibration (`SSet.slice.under.rlp_map`,
`SSet.slice.under.rlp_δ_zero`). Dually for cones over families of cocones
(`SSet.coslice.over.rlp_map`, `SSet.coslice.over.rlp_δ_one`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and §2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

variable {K C A A' B B' : SSet.{u}} {p : K ⟶ C}

namespace slice

/-- In a quasicategory, restriction along a right anodyne extension of the parameters is a trivial
fibration. -/
lemma under.rlp_map [Quasicategory C] (θ : A' ⟶ A) (hθ : rightAnodyneExtensions θ)
    {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    (monomorphisms SSet.{u}).rlp (under.map θ h) := by
  -- The map is the relative coslice map of `C ⟶ Δ[0]`, followed by an isomorphism.
  let i := join.map θ (𝟙 K)
  let F := (slice.homEquiv f).val
  have : IsIso (coslice.map i (𝟙 _) (by simp) :
      coslice (F ≫ terminal.from C) ⟶ coslice (i ≫ F ≫ terminal.from C)) :=
    isIso_of_isTerminal (coslice.isTerminal _ terminalIsTerminal)
      (coslice.isTerminal _ terminalIsTerminal) _
  have key (q) (w : i ≫ F ≫ 𝟙 C = q) :
      (monomorphisms SSet.{u}).rlp (coslice.map i (𝟙 C) w) := by
    obtain rfl : i ≫ F = q := by simpa using w
    rw [← coslice.restrictionMap_fst i (terminal.from C) F]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (coslice.rlp_restrictionMap i
        (join.rightAnodyneExtensions_map_id_of_rightAnodyneExtensions hθ K) _ F)
      (rlp_of_isIso _ _)
  rw [under.map_def]
  exact key _ _

/-- In a quasicategory, restriction of cocones under an edge of cones to its target is a trivial
fibration. -/
lemma under.rlp_δ_zero [Quasicategory C] (f : (slice p) _⦋1⦌) {f' : (slice p) _⦋0⦌}
    (h : (slice p).δ 0 f = f') : (monomorphisms SSet.{u}).rlp (under.δ 0 f h) := by
  refine under.rlp_map _ ?_ _
  have e : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last _)) = stdSimplex.δ 0 :=
    congrArg _ SimplexCategory.δ_zero_eq_const.symm
  exact e ▸ rightAnodyneExtensions_last.{u} 0

end slice

namespace coslice

/-- In a quasicategory, restriction along a left anodyne extension of the parameters is a trivial
fibration. -/
lemma over.rlp_map [Quasicategory C] (κ : B' ⟶ B) (hκ : leftAnodyneExtensions κ)
    {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    (monomorphisms SSet.{u}).rlp (over.map κ h) := by
  -- The map is the relative slice map of `C ⟶ Δ[0]`, followed by an isomorphism.
  let i := join.map (𝟙 K) κ
  let F := (coslice.homEquiv g).val
  have : IsIso (slice.map i (𝟙 _) (by simp) :
      slice (F ≫ terminal.from C) ⟶ slice (i ≫ F ≫ terminal.from C)) :=
    isIso_of_isTerminal (slice.isTerminal _ terminalIsTerminal)
      (slice.isTerminal _ terminalIsTerminal) _
  have key (q) (w : i ≫ F ≫ 𝟙 C = q) :
      (monomorphisms SSet.{u}).rlp (slice.map i (𝟙 C) w) := by
    obtain rfl : i ≫ F = q := by simpa using w
    rw [← slice.restrictionMap_fst i (terminal.from C) F]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (slice.rlp_restrictionMap i
        (join.leftAnodyneExtensions_map_id_of_leftAnodyneExtensions hκ K) _ F)
      (rlp_of_isIso _ _)
  rw [over.map_def]
  exact key _ _

/-- In a quasicategory, restriction of cones over an edge of cocones to its source is a trivial
fibration. -/
lemma over.rlp_δ_one [Quasicategory C] (g : (coslice p) _⦋1⦌) {g' : (coslice p) _⦋0⦌}
    (h : (coslice p).δ 1 g = g') : (monomorphisms SSet.{u}).rlp (over.δ 1 g h) := by
  refine over.rlp_map _ ?_ _
  have e : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0) = stdSimplex.δ 1 :=
    congrArg _ SimplexCategory.δ_one_eq_const.symm
  exact e ▸ leftAnodyneExtensions_zero.{u} 0

end coslice

end SSet
