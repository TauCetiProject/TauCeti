/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# The map from the cylinder to the cone

For a simplicial set `Z`, the map `SSet.join.cylinderToCone Z : Z ⊗ Δ[1] ⟶ Δ[0] ⋆ Z` lies over
`Δ[1]`, collapses the start `Z ⊗ {0}` of the cylinder to the cone point and is the inclusion of `Z`
on the end `Z ⊗ {1}`. It turns a cone `Δ[0] ⋆ Z ⟶ X` with cone point `x` into a homotopy from the
constant map at `x` to its restriction to `Z`.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.2.1, where the analogous comparison of the join with
  the alternative join is studied.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.join

/-- The map from the cylinder `Z ⊗ Δ[1]` to the cone `Δ[0] ⋆ Z` over `Δ[1]` which collapses
`Z ⊗ {0}` to the cone point and is the identity of `Z` on `Z ⊗ {1}`. -/
noncomputable def cylinderToCone (Z : SSet.{u}) : Z ⊗ Δ[1] ⟶ join Δ[0] Z :=
  homEquiv.symm
    { p := snd _ _
      left := stdSimplex.isTerminalObj₀.from _
      right := (joinFiber _ 1).ι ≫ fst _ _ }

/-- The join data of the cylinder-to-cone map: its left fibre is collapsed to the cone point,
and its right fibre is projected to `Z`. -/
@[simp]
lemma homEquiv_cylinderToCone (Z : SSet.{u}) :
    homEquiv (cylinderToCone Z) =
      { p := snd Z Δ[1]
        left := stdSimplex.isTerminalObj₀.from _
        right := (joinFiber _ 1).ι ≫ fst _ _ } :=
  Equiv.apply_symm_apply _ _

variable {Z W : SSet.{u}}

/-- The map from the cylinder to the cone lies over `Δ[1]`. -/
@[reassoc (attr := simp)]
lemma cylinderToCone_π : cylinderToCone Z ≫ π Δ[0] Z = snd Z Δ[1] :=
  homEquiv_symm_comp_π _

/-- The map from the cylinder to the cone collapses the start of the cylinder to the cone point. -/
@[reassoc (attr := simp)]
lemma ι₀_cylinderToCone :
    ι₀ ≫ cylinderToCone Z = stdSimplex.isTerminalObj₀.from Z ≫ inl Δ[0] Z := by
  rw [cylinderToCone, comp_homEquiv_symm_left _ ((range_le_joinFiber_iff _ _ _).2 ?_),
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from Z)]
  simp

/-- The map from the cylinder to the cone is the inclusion of `Z` on the end of the cylinder. -/
@[reassoc (attr := simp)]
lemma ι₁_cylinderToCone : ι₁ ≫ cylinderToCone Z = inr Δ[0] Z := by
  rw [cylinderToCone, comp_homEquiv_symm_right _ ((range_le_joinFiber_iff _ _ _).2 ?_)]
  · simp
  · simp

/-- The map from the cylinder to the cone is natural. -/
@[reassoc]
lemma whiskerRight_cylinderToCone (f : Z ⟶ W) :
    f ▷ Δ[1] ≫ cylinderToCone W = cylinderToCone Z ≫ map (𝟙 _) f := by
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp_map, cylinderToCone, cylinderToCone, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  -- On each fibre both sides are computed pointwise: the components of `f ▷ Δ[1]`, of the fibre
  -- inclusions and of `fst` are the evident maps of tuples, so the two sides agree by `rfl`.
  exact JoinData.ext (by simp) (fun _ _ _ _ ↦ by
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    rfl) (fun _ _ _ _ ↦ by
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    rfl)

end SSet.join
