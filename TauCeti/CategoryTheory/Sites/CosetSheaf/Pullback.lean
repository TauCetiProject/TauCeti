/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic

/-!
# The kernel pair of the projection to a coset sheaf

Let `i : N ⟶ G` be a morphism of presheaves of groups on a site `(C, J)`, with coset sheaf
`G/N = TauCeti.CategoryTheory.cosetSheaf J i` and projection `π : G ⟶ G/N`. Right multiplication
`G × N ⟶ G, (g, n) ↦ g i(n)` (`TauCeti.CategoryTheory.cosetPresheaf.mulRight`) and the first
projection `G × N ⟶ G` have the same composite with `π`. When `i` is injective and the presheaf of
left cosets is separated, which by `TauCeti.CategoryTheory.cosetPresheaf.isSeparated_iff` means
that membership in the image of `N` is a local property, the resulting square is a pullback:

```text
G × N ──(g, n) ↦ g i(n)──▶ G
  │                         │
 fst                        π
  ▼                         ▼
  G ────────── π ────────▶ G/N
```

that is, `G × N ≅ G ×_{G/N} G`: `N` acts freely on `G` on the right, and its orbits are the fibres
of `π`, which is moreover locally surjective
(`TauCeti.CategoryTheory.cosetSheaf.isLocallySurjective_π`). No normality of the image of `N` is
needed. Before sheafification the square is a pullback without the separatedness assumption
(`TauCeti.CategoryTheory.cosetPresheaf.isPullback_π`).

## Main results

* `TauCeti.CategoryTheory.cosetSheaf.mulRight_π`: right multiplication by `N` does not change
  the class.
* `TauCeti.CategoryTheory.cosetSheaf.isPullback_π`: the square above is a pullback.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
* `CommHopfAlgCat.isPullback_homogeneousQuotientPresheafTorsor`, the earlier formalization of this
  square for the homogeneous quotient of an affine group by a closed subgroup, whose pointwise
  argument is generalized in `TauCeti.CategoryTheory.cosetPresheaf.isPullback_fst_mulRight`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits

namespace TauCeti.CategoryTheory.cosetSheaf

universe w' w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {N G : Cᵒᵖ ⥤ GrpCat.{w}} (i : N ⟶ G) [HasWeakSheafify J (Type (max w w'))]

/-- Right multiplication by the image of `N` and the first projection have the same composite with
the projection to `G/N`. -/
@[reassoc (attr := simp)]
theorem mulRight_π : cosetPresheaf.mulRight.{w'} i ≫ π J i = fst _ _ ≫ π.{w'} J i := by
  rw [π_def, cosetPresheaf.mulRight_π_assoc]

/-- **The kernel pair of the projection to `G/N`.** If `i` is injective and the presheaf of left
cosets is separated, then `G × N ≅ G ×_{G/N} G` through `(g, n) ↦ (g, g i(n))`. -/
theorem isPullback_π [J.WEqualsLocallyBijective (Type (max w w'))]
    (hi : Presieve.IsSeparated J (cosetPresheaf.{w'} i))
    (hinj : ∀ X, Function.Injective (i.app X)) :
    IsPullback (fst _ _) (cosetPresheaf.mulRight.{w'} i) (π.{w'} J i) (π J i) :=
  cosetPresheaf.isPullback_fst_mulRight i hinj _ (π_app_eq_iff J i hi)

end TauCeti.CategoryTheory.cosetSheaf
