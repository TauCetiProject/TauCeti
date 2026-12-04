/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Algebra.DirectSum.DecompositionPi
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cone
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Pi

/-!
# Deligne complexes of finite direct sums

For a finite family of real Dolbeault complexes `Aᵢ` and an integer `p`, the Deligne complex
`D(⨁ᵢ Aᵢ, p)` of their direct sum `TauCeti.Hodge.DolbeaultComplex.pi` is the biproduct of the
Deligne complexes `D(Aᵢ, p)`: the maps induced by the projections onto the summands and the
inclusions of the summands form a bilimit bicone. The same holds for the Deligne cones.

The projections and inclusions of these bicones are induced by morphisms of real Dolbeault
complexes, so the comparison between the Deligne complex and the Deligne cone of the direct sum
commutes with them: this is the naturality of the inclusion, of the projection and of the homotopy
(`TauCeti.Hodge.DolbeaultComplex.deligneMap_comp_deligneToCone`,
`TauCeti.Hodge.DolbeaultComplex.deligneConeMap_comp_coneToDeligne` and
`TauCeti.Hodge.DolbeaultComplex.deligneConeHomotopy_hom_comp_deligneConeMap_f`). In this sense
the comparison of the direct sum is the direct sum of the comparisons.

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.deligneComplexBicone`: the bicone on the Deligne complexes of
  the summands with apex the Deligne complex of the direct sum.
* `TauCeti.Hodge.DolbeaultComplex.deligneComplexBiconeIsBilimit`: it is a bilimit, so the Deligne
  complex of a finite direct sum is the biproduct of the Deligne complexes.
* `TauCeti.Hodge.DolbeaultComplex.deligneConeBicone` and
  `TauCeti.Hodge.DolbeaultComplex.deligneConeBiconeIsBilimit`: the same for the Deligne cones.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Remark 5.11 and Proposition 5.12.
-/

public section

open CategoryTheory Limits

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {ι : Type} [DecidableEq ι] {A : ι → Type u} [∀ i, AddCommGroup (A i)]
  [∀ i, Module ℂ (A i)] {𝒜 : ∀ i, ℤ × ℤ → Submodule ℂ (A i)} (X : ∀ i, DolbeaultComplex (𝒜 i))

section Complex

variable [Finite ι] [∀ i, DirectSum.Decomposition (𝒜 i)]

/-- The bicone on the Deligne complexes `D(Aᵢ, p)` of a finite family of real Dolbeault complexes
with apex the Deligne complex of their direct sum, whose projections and inclusions are induced by
the projections onto the summands and the inclusions of the summands. -/
-- Expose the apex so that the types of the projections and inclusions reduce to the Deligne
-- complex of the direct sum.
@[expose]
noncomputable def deligneComplexBicone (p : ℤ) : Bicone fun i ↦ (X i).deligneComplex p where
  pt := (pi X).deligneComplex p
  π i := deligneMap (Hom.proj X i) p
  ι i := deligneMap (Hom.single X i) p
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [← deligneMap_comp, Hom.proj_comp_single, deligneMap_id, eqToHom_refl]
    · ext n x
      refine Subtype.ext ?_
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
        Function.comp_apply, deligneMap_f_apply, Hom.single_apply, Hom.proj_apply,
        Pi.single_eq_of_ne' h, HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact (Submodule.coe_zero (p := (X j).delignePiece p n)).symm

/-- The apex of the bicone of Deligne complexes is the Deligne complex of the direct sum. -/
@[simp]
theorem deligneComplexBicone_pt (p : ℤ) :
    (deligneComplexBicone X p).pt = (pi X).deligneComplex p :=
  (rfl)

/-- The projections of the bicone of Deligne complexes are induced by the projections onto the
summands. -/
@[simp]
theorem deligneComplexBicone_π (p : ℤ) (i : ι) :
    (deligneComplexBicone X p).π i = deligneMap (Hom.proj X i) p :=
  (rfl)

/-- The inclusions of the bicone of Deligne complexes are induced by the inclusions of the
summands. -/
@[simp]
theorem deligneComplexBicone_ι (p : ℤ) (i : ι) :
    (deligneComplexBicone X p).ι i = deligneMap (Hom.single X i) p :=
  (rfl)

/-- The Deligne complex of a finite direct sum of real Dolbeault complexes is the biproduct of
their Deligne complexes. -/
noncomputable def deligneComplexBiconeIsBilimit (p : ℤ) :
    (deligneComplexBicone X p).IsBilimit :=
  letI := Fintype.ofFinite ι
  have total : ∑ i, deligneMap (Hom.proj X i) p ≫ deligneMap (Hom.single X i) p =
      𝟙 ((pi X).deligneComplex p) := by
    ext n x
    rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum]
    simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    refine Subtype.ext ((Submodule.coe_sum (p := (pi X).delignePiece p n) _ _).trans ?_)
    simp [Finset.univ_sum_single]
  isBilimitOfTotal _ total

end Complex

section Cone

/-- The bicone on the Deligne cones of a finite family of real Dolbeault complexes with apex the
Deligne cone of their direct sum, whose projections and inclusions are induced by the projections
onto the summands and the inclusions of the summands. -/
-- Expose the apex so that the types of the projections and inclusions reduce to the Deligne cone of
-- the direct sum.
@[expose]
noncomputable def deligneConeBicone (p : ℤ) : Bicone fun i ↦ (X i).deligneCone p where
  pt := (pi X).deligneCone p
  π i := deligneConeMap (Hom.proj X i) p
  ι i := deligneConeMap (Hom.single X i) p
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [← deligneConeMap_comp, Hom.proj_comp_single, deligneConeMap_id, eqToHom_refl]
    · ext n x
      refine Subtype.ext ?_
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
        Function.comp_apply, deligneConeMap_f_apply, Hom.single_apply, Hom.proj_apply,
        Pi.single_eq_of_ne' h, Prod.mk_zero_zero, HomologicalComplex.zero_f, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      exact (Submodule.coe_zero (p := (X j).deligneConePiece p n)).symm

/-- The apex of the bicone of Deligne cones is the Deligne cone of the direct sum. -/
@[simp]
theorem deligneConeBicone_pt (p : ℤ) : (deligneConeBicone X p).pt = (pi X).deligneCone p :=
  (rfl)

/-- The projections of the bicone of Deligne cones are induced by the projections onto the
summands. -/
@[simp]
theorem deligneConeBicone_π (p : ℤ) (i : ι) :
    (deligneConeBicone X p).π i = deligneConeMap (Hom.proj X i) p :=
  (rfl)

/-- The inclusions of the bicone of Deligne cones are induced by the inclusions of the
summands. -/
@[simp]
theorem deligneConeBicone_ι (p : ℤ) (i : ι) :
    (deligneConeBicone X p).ι i = deligneConeMap (Hom.single X i) p :=
  (rfl)

variable [Finite ι] in
/-- The Deligne cone of a finite direct sum of real Dolbeault complexes is the biproduct of their
Deligne cones. -/
noncomputable def deligneConeBiconeIsBilimit (p : ℤ) : (deligneConeBicone X p).IsBilimit :=
  letI := Fintype.ofFinite ι
  have total : ∑ i, deligneConeMap (Hom.proj X i) p ≫ deligneConeMap (Hom.single X i) p =
      𝟙 ((pi X).deligneCone p) := by
    ext n x
    rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum]
    simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    refine Subtype.ext ((Submodule.coe_sum (p := (pi X).deligneConePiece p n) _ _).trans ?_)
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
  isBilimitOfTotal _ total

end Cone

end DolbeaultComplex

end TauCeti.Hodge
