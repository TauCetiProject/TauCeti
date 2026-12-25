/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal

/-!
# The conormal sheaf of a section

Let `X` be a scheme over `Spec R` and let `e : Spec R ⟶ X` be a section of the structure
morphism which is a closed immersion, as every section of a separated morphism is. The conormal
sheaf of `e` is the pullback of the relative differentials along `e`:

`C_e ≅ e^* Ω_{X/R}`.

The statement is proved for any closed immersion `i : Y ⟶ X` whose composite with the structure
morphism is étale, for instance an isomorphism, so `Y` need not be literally `Spec R`.

For the identity section of a group scheme this identifies the conormal sheaf of the unit with
the cotangent space `e^* Ω_{G/R}` at the unit. Together with
`TauCeti.GroupScheme.conormalDiagonalIsoPullbackOne`, which identifies the conormal sheaf of the
diagonal of a flat group scheme with the pullback of the conormal sheaf of the unit, it shows that
the conormal sheaf of the diagonal is `π^* e^* Ω_{G/R}` for the structure morphism `π`. Since the
conormal sheaf of the diagonal is `Ω_{G/R}`, this is the description of the differentials of a
group scheme by invariant differentials; that last identification is not proved here.

The closed subscheme `Z` cut out by `e` maps isomorphically, so étale, to `Spec R`; hence it is
smooth over `R` with vanishing differentials. Its conormal sequence
`C_e ⟶ e^* Ω_{X/R} ⟶ Ω_{Z/R} ⟶ 0`
(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_conormalSequence`) is therefore short exact
with last term zero, so its first map is an isomorphism. The vanishing of the differentials is
`TauCeti.AlgebraicGeometry.isZero_relativeDifferentials_of_formallyUnramified`, since an étale
morphism is formally unramified.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.isIso_conormalMap`: the conormal map of an ideal sheaf
  whose closed subscheme is étale over `Spec R` is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.isIso_conormalMap`: the conormal map `C_i ⟶ i^* Ω_{X/R}` of a
  closed immersion `i` (`AlgebraicGeometry.Scheme.Hom.conormalMap`) is an isomorphism when `Y` is
  étale over `Spec R`, for instance for sections.

## References

* [The Stacks Project, Tag 0474](https://stacks.math.columbia.edu/tag/0474), Lemma 29.33.16: the
  conormal sequence of an immersion with a left inverse, and the conormal sheaf of a section.
* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I), invariant
  differentials of a group scheme.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

namespace IdealSheafData

/-- **The conormal map of an étale closed subscheme is an isomorphism.** If the closed subscheme
cut out by an ideal sheaf `I` on `X` is étale over `Spec R`, for instance if it maps isomorphically
to `Spec R` as for the ideal sheaf of a section of `X ⟶ Spec R`, then the conormal map
`I/I² ⟶ i^* Ω_{X/R}` is an isomorphism. -/
instance isIso_conormalMap (I : X.IdealSheafData) [Etale (I.subscheme ↘ Spec (.of R))] :
    IsIso (I.conormalMap R) :=
  (I.shortExact_conormalSequence R).isIso_f_iff.mpr
    (TauCeti.AlgebraicGeometry.isZero_relativeDifferentials_of_formallyUnramified R I.subscheme)

end IdealSheafData

namespace Hom

variable {Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]

/-- **The conormal sheaf of a section.** Let `i : Y ⟶ X` be a closed immersion such that
`Y ⟶ X ⟶ Spec R` is étale, for instance an isomorphism as for a section of `X ⟶ Spec R` which is
a closed immersion. Then the conormal map is an isomorphism `C_i ≅ i^* Ω_{X/R}`: the conormal
sheaf of `i` is the pullback of the relative differentials. -/
theorem isIso_conormalMap [Etale (i ≫ X ↘ Spec (.of R))] : IsIso (i.conormalMap R) := by
  -- `V(ker i) ⟶ Spec R` is `(V(ker i) ≅ Y) ⟶ X ⟶ Spec R`, an isomorphism followed by an étale map.
  have : Etale (i.ker.subscheme ↘ Spec (.of R)) := by
    rw [IdealSheafData.over_eq_subschemeι_comp, ← IsIso.inv_hom_id_assoc i.toImage
      (i.ker.subschemeι ≫ _), ← Category.assoc i.toImage, ← imageι, i.toImage_imageι]
    infer_instance
  have := i.ker.isIso_conormalMap R
  rw [conormalMap_def]
  -- Every factor but the pulled-back conormal map of the ideal sheaf is an isomorphism; the
  -- factors are stated for sheaves of modules, so their instances are supplied explicitly.
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' (Iso.isIso_hom _)
    (IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' (Functor.map_isIso _ _)
      (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _)))))

end Hom

end AlgebraicGeometry.Scheme
