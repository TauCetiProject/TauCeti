/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.FrobeniusInverted
public import TauCeti.Topology.Sheaves.Cohomology.Instances

import TauCeti.Topology.Sheaves.Cohomology.FilteredColimit

/-!
# Cohomology of Frobenius-inverted Witt vectors

For a scheme `X` and a prime `p`, the Witt vector Frobenius `F : WO_X → WO_X` acts on the Witt
vector cohomology groups `Hⁿ(X, WO_X)`, the sheaf cohomology of `WO_X` as a sheaf of abelian
groups. Bhatt and Scholze define the Frobenius-inverted Witt vector cohomology
`RΓ(X, WO_X)[1/F]` as the colimit `colim (RΓ(X, WO_X) →F RΓ(X, WO_X) →F ⋯)`; since sequential
colimits of abelian groups are exact, its `n`-th cohomology group is
`colim (Hⁿ(X, WO_X) →F Hⁿ(X, WO_X) →F ⋯)`.

This file proves that, for `X` quasi-compact and quasi-separated, this colimit is the cohomology
`Hⁿ(X, W(𝒪_X)[1/F])` of the sheaf `W(𝒪_X)[1/F]` of Frobenius-inverted Witt vectors
(`AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorCohomologyCocone`), with colimit
maps induced by the stage maps `x ↦ F⁻ᵏ x`. The sheaf is itself the colimit of
`WO_X →F WO_X →F ⋯` as a sheaf of abelian groups
(`AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone`), and on a
quasi-compact quasi-separated space with a basis of quasi-compact open sets, such as a scheme,
sheaf cohomology commutes with filtered colimits
(`TauCeti.Topology.preservesColimitsOfShape_functorH`, applied to sequences along an endomorphism
in `TauCeti.Topology.isColimitFunctorHOfSequence`). The comparison is degreewise; the
statement for complexes, `RΓ(X, W(𝒪_X)[1/F]) ≅ RΓ(X, WO_X)[1/F]`, is not formalized here.

Concretely, every class in `Hⁿ(X, W(𝒪_X)[1/F])` is `F⁻ᵏ y` for a class `y` of `Hⁿ(X, WO_X)`
(`AlgebraicGeometry.Scheme.exists_H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq`), and
`F⁻ᵏ y` vanishes exactly when an iterate of the Frobenius kills `y`
(`AlgebraicGeometry.Scheme.H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq_zero_iff`). In
particular `Hⁿ(X, W(𝒪_X)[1/F])` vanishes exactly when the Frobenius of `Hⁿ(X, WO_X)` is locally
nilpotent
(`AlgebraicGeometry.Scheme.subsingleton_H_frobeniusInvertedWittVectorAddCommGrpSheaf_iff`).

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorCohomologyCocone`: the cocone over
  `Hⁿ(X, WO_X) →F Hⁿ(X, WO_X) →F ⋯` with vertex `Hⁿ(X, W(𝒪_X)[1/F])`.

## Main results

* `AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorCohomologyCocone`: for `X`
  quasi-compact and quasi-separated, `Hⁿ(X, W(𝒪_X)[1/F]) = colim (Hⁿ(X, WO_X) →F ⋯)`.
* `AlgebraicGeometry.Scheme.exists_H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq` and
  `AlgebraicGeometry.Scheme.H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq_zero_iff`: the
  classes of `Hⁿ(X, W(𝒪_X)[1/F])` and their vanishing.
* `AlgebraicGeometry.Scheme.subsingleton_H_frobeniusInvertedWittVectorAddCommGrpSheaf_iff`:
  `Hⁿ(X, W(𝒪_X)[1/F]) = 0` if and only if every class of `Hⁿ(X, WO_X)` is killed by an iterate of
  the Frobenius.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §11.5, Proposition 11.41 and Notation 11.42.
* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739), for cohomology and filtered
  colimits.
-/

public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

-- The body is exposed: even to state that `ι.app k` is the map induced by the `k`-th stage map,
-- the vertex must unfold to the cohomology of `X.frobeniusInvertedWittVectorAddCommGrpSheaf p`,
-- and the `@[simps]` lemma is proved by `rfl`.
/-- The cocone over `Hⁿ(X, WO_X) →F Hⁿ(X, WO_X) →F ⋯`, the Witt vector cohomology in degree `n`
with the Frobenius induced by `F : WO_X → WO_X`, with vertex `Hⁿ(X, W(𝒪_X)[1/F])` and the maps
induced by the stage maps `x ↦ F⁻ᵏ x`. For `X` quasi-compact and quasi-separated it is a colimit
cocone (`AlgebraicGeometry.Scheme.isColimitFrobeniusInvertedWittVectorCohomologyCocone`). -/
@[expose, simps pt]
def frobeniusInvertedWittVectorCohomologyCocone (n : ℕ) :
    Cocone (Functor.ofSequence fun _ : ℕ ↦
      (Sheaf.functorH (Opens.grothendieckTopology X) n).map
        (X.wittVectorAddCommGrpSheafFrobenius p)) where
  pt := (Sheaf.functorH _ n).obj (X.frobeniusInvertedWittVectorAddCommGrpSheaf p)
  ι := NatTrans.ofSequence
    (fun k ↦ (Sheaf.functorH _ n).map (X.frobeniusInvertedWittVectorAddCommGrpSheafι p k))
    fun k ↦ by
      simp only [Functor.const_obj_map, Functor.ofSequence_map_homOfLE_succ, ← Functor.map_comp,
        wittVectorAddCommGrpSheafFrobenius_comp_frobeniusInvertedWittVectorAddCommGrpSheafι_succ]
      -- The identity is that of the vertex, while the target of the map is written as the `k`-th
      -- object of the constant functor at the vertex, so `simp` does not see `Category.comp_id`.
      exact (Category.comp_id _).symm

/-- The maps of `AlgebraicGeometry.Scheme.frobeniusInvertedWittVectorCohomologyCocone` are induced
by the stage maps `x ↦ F⁻ᵏ x`. -/
@[simp]
theorem frobeniusInvertedWittVectorCohomologyCocone_ι_app (n k : ℕ) :
    (X.frobeniusInvertedWittVectorCohomologyCocone p n).ι.app k =
      (Sheaf.functorH _ n).map (X.frobeniusInvertedWittVectorAddCommGrpSheafι p k) :=
  (rfl)

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- **Cohomology of Frobenius-inverted Witt vectors.** For a quasi-compact quasi-separated scheme
`X`, the cohomology `Hⁿ(X, W(𝒪_X)[1/F])` of the sheaf of Frobenius-inverted Witt vectors is the
colimit of `Hⁿ(X, WO_X) →F Hⁿ(X, WO_X) →F ⋯`, the `n`-th Frobenius-inverted Witt vector cohomology
group of `X`. -/
def isColimitFrobeniusInvertedWittVectorCohomologyCocone (n : ℕ) :
    IsColimit (X.frobeniusInvertedWittVectorCohomologyCocone p n) :=
  TauCeti.Topology.isColimitFunctorHOfSequence _
    (X.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone p) n (Iso.refl _) fun k ↦ by
      rw [frobeniusInvertedWittVectorAddCommGrpSheafCocone_ι_app,
        frobeniusInvertedWittVectorCohomologyCocone_ι_app, Iso.refl_hom]
      -- As in `frobeniusInvertedWittVectorCohomologyCocone`, the identity is that of the vertex,
      -- written differently from the target of the map, so `rw` does not see `Category.comp_id`.
      exact Category.comp_id _

/-- On a quasi-compact quasi-separated scheme, every class of `Hⁿ(X, W(𝒪_X)[1/F])` is `F⁻ᵏ y` for
some `k` and some class `y` of `Hⁿ(X, WO_X)`. -/
theorem exists_H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq {n : ℕ}
    (x : Sheaf.H (X.frobeniusInvertedWittVectorAddCommGrpSheaf p) n) :
    ∃ (k : ℕ) (y : Sheaf.H (X.wittVectorAddCommGrpSheaf p) n),
      Sheaf.H.map (X.frobeniusInvertedWittVectorAddCommGrpSheafι p k) n y = x :=
  -- The maps of the cocone are the stage maps by
  -- `frobeniusInvertedWittVectorAddCommGrpSheafCocone_ι_app`, which holds by `rfl`; `simp` cannot
  -- rewrite with it here, because the types of the classes are written through the cocone.
  TauCeti.Topology.isColimit_ofSequence_exists_H_map_eq _
    (X.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone p) x

/-- On a quasi-compact quasi-separated scheme, the image `F⁻ᵏ y` in `Hⁿ(X, W(𝒪_X)[1/F])` of a class
`y` of `Hⁿ(X, WO_X)` vanishes if and only if some iterate of the Frobenius of `Hⁿ(X, WO_X)` kills
`y`. -/
theorem H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq_zero_iff {n k : ℕ}
    (y : Sheaf.H (X.wittVectorAddCommGrpSheaf p) n) :
    Sheaf.H.map (X.frobeniusInvertedWittVectorAddCommGrpSheafι p k) n y = 0 ↔
      ∃ m, (⇑(Sheaf.H.map (X.wittVectorAddCommGrpSheafFrobenius p) n))^[m] y = 0 :=
  -- As in `exists_H_map_frobeniusInvertedWittVectorAddCommGrpSheafι_eq`, the maps of the cocone
  -- are the stage maps by `rfl`.
  TauCeti.Topology.isColimit_ofSequence_H_map_eq_zero_iff _
    (X.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone p) k y

/-- On a quasi-compact quasi-separated scheme, `Hⁿ(X, W(𝒪_X)[1/F])` vanishes if and only if the
Frobenius of `Hⁿ(X, WO_X)` is locally nilpotent: every class is killed by some iterate. -/
theorem subsingleton_H_frobeniusInvertedWittVectorAddCommGrpSheaf_iff {n : ℕ} :
    Subsingleton (Sheaf.H (X.frobeniusInvertedWittVectorAddCommGrpSheaf p) n) ↔
      ∀ y : Sheaf.H (X.wittVectorAddCommGrpSheaf p) n,
        ∃ m, (⇑(Sheaf.H.map (X.wittVectorAddCommGrpSheafFrobenius p) n))^[m] y = 0 :=
  TauCeti.Topology.isColimit_ofSequence_subsingleton_H_iff _
    (X.isColimitFrobeniusInvertedWittVectorAddCommGrpSheafCocone p)

end AlgebraicGeometry.Scheme
