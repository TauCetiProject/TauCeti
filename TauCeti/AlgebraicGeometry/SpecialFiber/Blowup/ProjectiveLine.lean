/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.SpecialFiber
public import TauCeti.AlgebraicGeometry.SpecialFiber.Blowup.RationalPoint
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Data.Fin.VecNotation

/-!
# Blowing up `ℙ¹` over a discrete valuation ring twice

Let `R` be a discrete valuation ring with residue field `k`. The projective line `ℙ¹_R` is a
regular proper model whose special fibre is a single reduced component `C ≅ ℙ¹_k`, of
self-intersection `0`. This file computes the classical example of intersection theory on a
regular model: blow up `ℙ¹_R` at the `k`-rational point `∞` at infinity of the special fibre, and
then at the point `q` where the strict transform `C′` of `C` meets the exceptional curve `E`.

* After the first blowup, `C′` and `E` have intersection matrix `!![-1, 1; 1, -1]`: in particular
  the exceptional curve has `E² = -1`.
* After the second blowup, the special fibre consists of exactly three components, the strict
  transforms `C′′` and `E′` and the new exceptional curve `F`, with multiplicities `1`, `1` and
  `2`: the special fibre is `C′′ + E′ + 2F`. Their intersection matrix is
  `!![-2, 0, 1; 0, -2, 1; 1, 1, -1]`, that is `C′′² = E′² = -2`, `F² = -1`,
  `C′′ · F = E′ · F = 1` and `C′′ · E′ = 0`.
* The intersection form `xᵀ A x` of this matrix is `-((x₀ + x₁ - x₂)² + (x₀ - x₁)²)`. It is
  negative semidefinite and vanishes exactly on the multiples of `(1, 1, 2)`, the vector of
  multiplicities; with the opposite sign convention the form would be positive semidefinite.

This instantiates the general results of the module
`TauCeti.AlgebraicGeometry.SpecialFiber.Blowup.RationalPoint` for regular models with irreducible
special fibre; the hypotheses they need on the two blowups are verified here, and those on `ℙ¹_R`
in the module `TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.SpecialFiber`. The
blowups are the abbreviations `TauCeti.AlgebraicGeometry.projectiveLine.infinityBlowup` and
`TauCeti.AlgebraicGeometry.projectiveLine.doubleBlowup`, with their structure morphisms to
`Spec R` and the indexings `infinityBlowupComponentEquiv` and `doubleBlowupComponentEquiv` of the
components of their special fibres by strict transforms and the exceptional curve. The point `q`
is `TauCeti.AlgebraicGeometry.projectiveLine.blowupCrossingPoint`, and
`TauCeti.AlgebraicGeometry.projectiveLine.doubleBlowupComponent` lists the components `C′′`,
`E′`, `F` of the special fibre of the second blowup.

## Main results

All in the namespace `TauCeti.AlgebraicGeometry.projectiveLine`:

* `submatrix_specialFiberIntersectionMatrix_infinityBlowupComponentEquiv`: the intersection
  matrix `!![-1, 1; 1, -1]` of `(C′, E)` on `Bl_∞ ℙ¹_R`.
* `closure_inter_closure_eq_singleton_blowupCrossingPoint`: `C′ ∩ E = {q}`.
* `submatrix_specialFiberIntersectionMatrix_doubleBlowupComponent`,
  `specialFiberMultiplicity_comp_doubleBlowupComponent` and `bijective_doubleBlowupComponent`:
  the special fibre of `Bl_q Bl_∞ ℙ¹_R` is `C′′ + E′ + 2F` with intersection matrix
  `!![-2, 0, 1; 0, -2, 1; 1, 1, -1]`.
* `dotProduct_mulVec_doubleBlowupComponent_nonpos` and
  `dotProduct_mulVec_doubleBlowupComponent_eq_zero_iff`: `xᵀ A x ≤ 0`, with equality exactly on
  the multiples of `(1, 1, 2)`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, for blowups of regular
  arithmetic surfaces and the intersection numbers of exceptional divisors and strict transforms.
* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), for the
  intersection matrix of the special fibre of a regular model.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing
open scoped Matrix

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

variable (R : Type u) [CommRing R]

/-! ### The first blowup -/

section LocalRing

variable [IsLocalRing R]

/-- The blowup `Bl_∞ ℙ¹_R` of `ℙ¹_R` at the point `∞` at infinity of its special fibre. -/
abbrev infinityBlowup : Scheme.{u} :=
  ((projectiveLine R).fromSpecResidueField (infinitySection R (closedPoint R))).ker.blowup

/-- The structure morphism `Bl_∞ ℙ¹_R ⟶ Spec R`. -/
abbrev infinityBlowupToBase : infinityBlowup R ⟶ Spec (.of R) :=
  ((projectiveLine R).fromSpecResidueField (infinitySection R (closedPoint R))).ker.blowupToBase ≫
    (projectiveLine R ↘ Spec (.of R))

/-- The blowup `Bl_∞ ℙ¹_R` over a local domain is integral. -/
instance isIntegral_infinityBlowup [IsDomain R] : IsIntegral (infinityBlowup R) :=
  Scheme.isIntegral_blowup_ker_fromSpecResidueField fun h ↦ by
    -- `∞` is a closed point, but the generic point of the nontrivial scheme `ℙ¹_R` is not.
    have hc := isClosed_singleton_infinitySection_closedPoint R
    rw [h, ← closure_eq_iff_isClosed, (genericPoint_spec (projectiveLine R)).def] at hc
    exact not_subsingleton (projectiveLine R)
      (Set.subsingleton_of_univ_subsingleton (hc ▸ Set.subsingleton_singleton))

/-- The blowup `Bl_∞ ℙ¹_R` over a Noetherian local ring is Noetherian. -/
instance isNoetherian_infinityBlowup [IsNoetherianRing R] : IsNoetherian (infinityBlowup R) :=
  Scheme.IdealSheafData.isNoetherian_blowup _

end LocalRing

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The blowup `Bl_∞ ℙ¹_R` is regular. -/
instance isRegular_infinityBlowup : IsRegular (infinityBlowup R) :=
  Scheme.isRegular_blowup_ker_fromSpecResidueField
    (isClosed_singleton_infinitySection_closedPoint R)
    (ringKrullDim_stalk_infinitySection_closedPoint R)

/-- The generic point of `Bl_∞ ℙ¹_R` does not lie over the closed point of `Spec R`. -/
theorem infinityBlowupToBase_genericPoint_ne_closedPoint :
    infinityBlowupToBase R (genericPoint (infinityBlowup R)) ≠ closedPoint R :=
  (projectiveLine R ↘ Spec (.of R)).blowupToBase_comp_apply_genericPoint_ne_closedPoint
    (base_genericPoint_ne_closedPoint R) (section_apply (infinitySection_over R) _)

/-- **The components of the special fibre of `Bl_∞ ℙ¹_R`**: the strict transform `C′` of the
special fibre of `ℙ¹_R`, indexed by `some`, and the exceptional curve `E`, indexed by `none`. -/
abbrev infinityBlowupComponentEquiv :
    Option ((projectiveLine R ↘ Spec (.of R)).finite_setOf_base_eq_closedPoint
        ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
          (base_genericPoint_ne_closedPoint R)) (base_genericPoint_ne_closedPoint R)).toFinset ≃
      ((infinityBlowupToBase R).finite_setOf_base_eq_closedPoint
        ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
          (base_genericPoint_ne_closedPoint R))
        (infinityBlowupToBase_genericPoint_ne_closedPoint R)).toFinset :=
  (projectiveLine R ↘ Spec (.of R)).pointBlowupSpecialFiberComponentEquiv
    (base_genericPoint_ne_closedPoint R) (isClosed_singleton_infinitySection_closedPoint R)
    (ringKrullDim_stalk_infinitySection_closedPoint R) (section_apply (infinitySection_over R) _)

/-- **Blowing up `ℙ¹_R` at the point at infinity of the special fibre.** In the blowup
`Bl_∞ ℙ¹_R`, the strict transform `C′` of the special fibre and the exceptional curve `E` have
intersection matrix `!![-1, 1; 1, -1]`: `C′² = C² - 1 = -1`, `C′ · E = 1` and `E² = -1`. -/
theorem submatrix_specialFiberIntersectionMatrix_infinityBlowupComponentEquiv :
    ((infinityBlowupToBase R).specialFiberIntersectionMatrix
        (infinityBlowupToBase_genericPoint_ne_closedPoint R)).submatrix
      ![infinityBlowupComponentEquiv R (some (specialFiberComponent R)),
        infinityBlowupComponentEquiv R none]
      ![infinityBlowupComponentEquiv R (some (specialFiberComponent R)),
        infinityBlowupComponentEquiv R none] =
      !![-1, 1; 1, -1] := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [Scheme.Hom.submatrix_specialFiberIntersectionMatrix_pointBlowup_of_stalkOrder_eq_one
      (projectiveLine R ↘ Spec (.of R)) (coheight_le_two R) (base_genericPoint_ne_closedPoint R)
      (isClosed_singleton_infinitySection_closedPoint R)
      (ringKrullDim_stalk_infinitySection_closedPoint R) (section_apply (infinitySection_over R) _)
      (residueDegree_eq_one_of_section (infinitySection_over R) _)
      (stalkOrder_specialFiberComponent_infinitySection_closedPoint R),
    (projectiveLine R ↘ Spec (.of R)).specialFiberIntersectionMatrix_eq_zero_of_subsingleton
      (coheight_le_two R) (base_genericPoint_ne_closedPoint R) hϖ.maximalIdeal_eq]
  norm_num

/-! ### The crossing point -/

/-- The strict transform `C′` of the special fibre and the exceptional curve `E` of `Bl_∞ ℙ¹_R`
meet in exactly one point. -/
private theorem exists_closure_inter_closure_infinityBlowupComponentEquiv_eq_singleton :
    ∃ q, closure {((infinityBlowupComponentEquiv R (some (specialFiberComponent R)) :
          CodimensionOnePoint (infinityBlowup R)) : infinityBlowup R)} ∩
        closure {((infinityBlowupComponentEquiv R none :
          CodimensionOnePoint (infinityBlowup R)) : infinityBlowup R)} = {q} :=
  (projectiveLine R ↘ Spec (.of R)).exists_closure_inter_closure_pointBlowup_eq_singleton
    (coheight_le_two R) (base_genericPoint_ne_closedPoint R)
    (isClosed_singleton_infinitySection_closedPoint R)
    (ringKrullDim_stalk_infinitySection_closedPoint R) (section_apply (infinitySection_over R) _)
    (residueDegree_eq_one_of_section (infinitySection_over R) _)
    (stalkOrder_specialFiberComponent_infinitySection_closedPoint R)

/-- **The crossing point.** The point `q` of `Bl_∞ ℙ¹_R` where the strict transform `C′` of the
special fibre meets the exceptional curve `E`. It is their only common point
(`TauCeti.AlgebraicGeometry.projectiveLine.closure_inter_closure_eq_singleton_blowupCrossingPoint`).
-/
def blowupCrossingPoint : infinityBlowup R :=
  (exists_closure_inter_closure_infinityBlowupComponentEquiv_eq_singleton R).choose

/-- The strict transform `C′` of the special fibre and the exceptional curve `E` of `Bl_∞ ℙ¹_R`
meet exactly at `TauCeti.AlgebraicGeometry.projectiveLine.blowupCrossingPoint`. -/
theorem closure_inter_closure_eq_singleton_blowupCrossingPoint :
    closure {((infinityBlowupComponentEquiv R (some (specialFiberComponent R)) :
          CodimensionOnePoint (infinityBlowup R)) : infinityBlowup R)} ∩
        closure {((infinityBlowupComponentEquiv R none :
          CodimensionOnePoint (infinityBlowup R)) : infinityBlowup R)} =
      {blowupCrossingPoint R} :=
  (exists_closure_inter_closure_infinityBlowupComponentEquiv_eq_singleton R).choose_spec

private theorem blowupCrossingPoint_mem_closure_inter_closure :
    blowupCrossingPoint R ∈
      closure {((infinityBlowupComponentEquiv R (some (specialFiberComponent R)) :
          CodimensionOnePoint (infinityBlowup R)) : infinityBlowup R)} ∩
        closure {((infinityBlowupComponentEquiv R none :
          CodimensionOnePoint (infinityBlowup R)) : infinityBlowup R)} := by
  rw [closure_inter_closure_eq_singleton_blowupCrossingPoint]
  exact Set.mem_singleton _

/-- The strict transform of the special fibre and the exceptional curve are distinct
components. -/
private theorem infinityBlowupComponentEquiv_some_ne_none :
    (infinityBlowupComponentEquiv R (some (specialFiberComponent R)) :
        CodimensionOnePoint (infinityBlowup R)) ≠
      (infinityBlowupComponentEquiv R none : CodimensionOnePoint (infinityBlowup R)) :=
  fun h ↦ Option.some_ne_none _ (Equiv.injective _ (Subtype.ext h))

/-- The crossing point is a closed point of `Bl_∞ ℙ¹_R`. -/
theorem isClosed_singleton_blowupCrossingPoint :
    IsClosed ({blowupCrossingPoint R} : Set (infinityBlowup R)) :=
  CodimensionOnePoint.isClosed_singleton_of_mem_closure_inter_closure
    (Scheme.IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two
      (isClosed_singleton_infinitySection_closedPoint R)
      (ringKrullDim_stalk_infinitySection_closedPoint R) (coheight_le_two R))
    (infinityBlowupComponentEquiv_some_ne_none R) (blowupCrossingPoint_mem_closure_inter_closure R)

/-- The crossing point has a two-dimensional local ring. -/
theorem ringKrullDim_stalk_blowupCrossingPoint :
    ringKrullDim ((infinityBlowup R).presheaf.stalk (blowupCrossingPoint R)) = 2 :=
  CodimensionOnePoint.ringKrullDim_stalk_eq_two_of_mem_closure_inter_closure
    (Scheme.IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two
      (isClosed_singleton_infinitySection_closedPoint R)
      (ringKrullDim_stalk_infinitySection_closedPoint R) (coheight_le_two R) _)
    (infinityBlowupComponentEquiv_some_ne_none R) (blowupCrossingPoint_mem_closure_inter_closure R)

/-- The crossing point lies over the closed point of `Spec R`: it lies on the exceptional curve,
which lies over the closed point. -/
theorem infinityBlowupToBase_blowupCrossingPoint :
    infinityBlowupToBase R (blowupCrossingPoint R) = closedPoint R :=
  (infinityBlowupToBase R).closure_singleton_subset_preimage_closedPoint
    ((Set.Finite.mem_toFinset _).mp (infinityBlowupComponentEquiv R none).property)
    (blowupCrossingPoint_mem_closure_inter_closure R).2

/-! ### The second blowup -/

/-- The blowup `Bl_q Bl_∞ ℙ¹_R` of `Bl_∞ ℙ¹_R` at the crossing point `q`
(`TauCeti.AlgebraicGeometry.projectiveLine.blowupCrossingPoint`). -/
abbrev doubleBlowup : Scheme.{u} :=
  ((infinityBlowup R).fromSpecResidueField (blowupCrossingPoint R)).ker.blowup

/-- The structure morphism `Bl_q Bl_∞ ℙ¹_R ⟶ Spec R`. -/
abbrev doubleBlowupToBase : doubleBlowup R ⟶ Spec (.of R) :=
  ((infinityBlowup R).fromSpecResidueField (blowupCrossingPoint R)).ker.blowupToBase ≫
    infinityBlowupToBase R

/-- The blowup `Bl_q Bl_∞ ℙ¹_R` is integral. -/
instance isIntegral_doubleBlowup : IsIntegral (doubleBlowup R) :=
  Scheme.isIntegral_blowup_ker_fromSpecResidueField fun h ↦
    infinityBlowupToBase_genericPoint_ne_closedPoint R
      (h ▸ infinityBlowupToBase_blowupCrossingPoint R)

/-- The blowup `Bl_q Bl_∞ ℙ¹_R` is Noetherian. -/
instance isNoetherian_doubleBlowup : IsNoetherian (doubleBlowup R) :=
  Scheme.IdealSheafData.isNoetherian_blowup _

/-- The blowup `Bl_q Bl_∞ ℙ¹_R` is regular. -/
instance isRegular_doubleBlowup : IsRegular (doubleBlowup R) :=
  Scheme.isRegular_blowup_ker_fromSpecResidueField (isClosed_singleton_blowupCrossingPoint R)
    (ringKrullDim_stalk_blowupCrossingPoint R)

/-- The generic point of `Bl_q Bl_∞ ℙ¹_R` does not lie over the closed point of `Spec R`. -/
theorem doubleBlowupToBase_genericPoint_ne_closedPoint :
    doubleBlowupToBase R (genericPoint (doubleBlowup R)) ≠ closedPoint R :=
  (infinityBlowupToBase R).blowupToBase_comp_apply_genericPoint_ne_closedPoint
    (infinityBlowupToBase_genericPoint_ne_closedPoint R)
    (infinityBlowupToBase_blowupCrossingPoint R)

/-- **The components of the special fibre of `Bl_q Bl_∞ ℙ¹_R`**: the strict transforms of the
components of the special fibre of `Bl_∞ ℙ¹_R`, indexed by `some`, and the exceptional curve of
the second blowup, indexed by `none`. -/
abbrev doubleBlowupComponentEquiv :
    Option ((infinityBlowupToBase R).finite_setOf_base_eq_closedPoint
        ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
          (base_genericPoint_ne_closedPoint R))
        (infinityBlowupToBase_genericPoint_ne_closedPoint R)).toFinset ≃
      ((doubleBlowupToBase R).finite_setOf_base_eq_closedPoint
        ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
          (base_genericPoint_ne_closedPoint R))
        (doubleBlowupToBase_genericPoint_ne_closedPoint R)).toFinset :=
  (infinityBlowupToBase R).pointBlowupSpecialFiberComponentEquiv
    (infinityBlowupToBase_genericPoint_ne_closedPoint R) (isClosed_singleton_blowupCrossingPoint R)
    (ringKrullDim_stalk_blowupCrossingPoint R) (infinityBlowupToBase_blowupCrossingPoint R)

/-- **The components `C′′`, `E′` and `F` of the special fibre after two blowups.** The special
fibre of `Bl_q Bl_∞ ℙ¹_R` has the components `C′′`, `E′` and `F`, listed in this order: the
strict transforms of the special fibre `C` of `ℙ¹_R` and of the first exceptional curve `E`, and
the second exceptional curve. They are all the components, each listed once
(`TauCeti.AlgebraicGeometry.projectiveLine.bijective_doubleBlowupComponent`). -/
def doubleBlowupComponent :
    Fin 3 → ((doubleBlowupToBase R).finite_setOf_base_eq_closedPoint
      ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
        (base_genericPoint_ne_closedPoint R))
      (doubleBlowupToBase_genericPoint_ne_closedPoint R)).toFinset :=
  ![doubleBlowupComponentEquiv R
      (some (infinityBlowupComponentEquiv R (some (specialFiberComponent R)))),
    doubleBlowupComponentEquiv R (some (infinityBlowupComponentEquiv R none)),
    doubleBlowupComponentEquiv R none]

/-- The first component after two blowups is the strict transform `C′′` of the special fibre of
`ℙ¹_R`. -/
@[simp]
theorem doubleBlowupComponent_zero :
    doubleBlowupComponent R 0 =
      doubleBlowupComponentEquiv R
        (some (infinityBlowupComponentEquiv R (some (specialFiberComponent R)))) :=
  (rfl)

/-- The second component after two blowups is the strict transform `E′` of the first exceptional
curve. -/
@[simp]
theorem doubleBlowupComponent_one :
    doubleBlowupComponent R 1 =
      doubleBlowupComponentEquiv R (some (infinityBlowupComponentEquiv R none)) :=
  (rfl)

/-- The third component after two blowups is the second exceptional curve `F`. -/
@[simp]
theorem doubleBlowupComponent_two : doubleBlowupComponent R 2 = doubleBlowupComponentEquiv R none :=
  (rfl)

/-- **The intersection matrix after two blowups.** Blow up `ℙ¹_R` at the point at infinity of
the special fibre and then at the crossing point `q` of the strict transform `C′` of the special
fibre with the exceptional curve `E`. On the components `(C′′, E′, F)`
(`TauCeti.AlgebraicGeometry.projectiveLine.doubleBlowupComponent`) of the special fibre, the
intersection matrix is `!![-2, 0, 1; 0, -2, 1; 1, 1, -1]`. -/
theorem submatrix_specialFiberIntersectionMatrix_doubleBlowupComponent :
    ((doubleBlowupToBase R).specialFiberIntersectionMatrix
        (doubleBlowupToBase_genericPoint_ne_closedPoint R)).submatrix
      (doubleBlowupComponent R) (doubleBlowupComponent R) =
      !![-2, 0, 1; 0, -2, 1; 1, 1, -1] := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact Scheme.Hom.submatrix_specialFiberIntersectionMatrix_pointBlowup_pointBlowup_of_subsingleton
    (projectiveLine R ↘ Spec (.of R)) (coheight_le_two R) (base_genericPoint_ne_closedPoint R)
    (isClosed_singleton_infinitySection_closedPoint R)
    (ringKrullDim_stalk_infinitySection_closedPoint R) (section_apply (infinitySection_over R) _)
    (specialFiberComponent R) (residueDegree_eq_one_of_section (infinitySection_over R) _)
    (stalkOrder_specialFiberComponent_infinitySection_closedPoint R)
    (isClosed_singleton_blowupCrossingPoint R) (ringKrullDim_stalk_blowupCrossingPoint R)
    (infinityBlowupToBase_blowupCrossingPoint R) (blowupCrossingPoint_mem_closure_inter_closure R)
    hϖ.maximalIdeal_eq

/-- **The multiplicities after two blowups.** The components `C′′`, `E′` and `F` of the special
fibre of `Bl_q Bl_∞ ℙ¹_R` have multiplicities `1`, `1` and `2`: the special fibre is
`C′′ + E′ + 2F`. -/
theorem specialFiberMultiplicity_comp_doubleBlowupComponent {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) :
    (doubleBlowupToBase R).specialFiberMultiplicity ϖ ∘ (fun i ↦ doubleBlowupComponent R i) =
      ![1, 1, 2] := by
  have h := (projectiveLine R ↘ Spec (.of R)).specialFiberMultiplicity_pointBlowup_pointBlowup
    (coheight_le_two R) (base_genericPoint_ne_closedPoint R)
    (isClosed_singleton_infinitySection_closedPoint R)
    (ringKrullDim_stalk_infinitySection_closedPoint R) (section_apply (infinitySection_over R) _)
    (specialFiberComponent R) (residueDegree_eq_one_of_section (infinitySection_over R) _)
    (stalkOrder_specialFiberComponent_infinitySection_closedPoint R)
    (isClosed_singleton_blowupCrossingPoint R) (ringKrullDim_stalk_blowupCrossingPoint R)
    (blowupCrossingPoint_mem_closure_inter_closure R) hϖ
  rw [specialFiberMultiplicity_eq_one R hϖ _
    ((Set.Finite.mem_toFinset _).mp (specialFiberComponent R).property), one_smul] at h
  refine (congrArg ((doubleBlowupToBase R).specialFiberMultiplicity ϖ ∘ ·) ?_).trans h
  rw [doubleBlowupComponent, ← Function.comp_def, Matrix.comp_vec3]
  simp only [Scheme.Hom.coe_pointBlowupSpecialFiberComponentEquiv, Option.map_some, Option.map_none]

/-- **The components after two blowups are `C′′`, `E′` and `F`.** The components listed by
`TauCeti.AlgebraicGeometry.projectiveLine.doubleBlowupComponent` are all the components of the
special fibre of `Bl_q Bl_∞ ℙ¹_R`, each listed once. -/
theorem bijective_doubleBlowupComponent : Function.Bijective (doubleBlowupComponent R) :=
  Scheme.Hom.bijective_vecCons_pointBlowupSpecialFiberComponentEquiv_pointBlowup_pointBlowup
    (projectiveLine R ↘ Spec (.of R)) (base_genericPoint_ne_closedPoint R)
    (isClosed_singleton_infinitySection_closedPoint R)
    (ringKrullDim_stalk_infinitySection_closedPoint R) (section_apply (infinitySection_over R) _)
    (specialFiberComponent R) (isClosed_singleton_blowupCrossingPoint R)
    (ringKrullDim_stalk_blowupCrossingPoint R) (infinityBlowupToBase_blowupCrossingPoint R)

/-! ### The intersection form after two blowups -/

section QuadraticForm

variable {K : Type*} [Ring K] [LinearOrder K]

omit [LinearOrder K] in
/-- The intersection form of the special fibre of `Bl_q Bl_∞ ℙ¹_R`, on the components
`(C′′, E′, F)`, is `-((x₀ + x₁ - x₂)² + (x₀ - x₁)²)`. -/
private theorem dotProduct_mulVec_doubleBlowupComponent_eq (v : Fin 3 → K) :
    v ⬝ᵥ (((doubleBlowupToBase R).specialFiberIntersectionMatrix
        (doubleBlowupToBase_genericPoint_ne_closedPoint R)).submatrix
        (doubleBlowupComponent R) (doubleBlowupComponent R)).map (Int.cast : ℤ → K) *ᵥ v =
      -((v 0 + v 1 - v 2) ^ 2 + (v 0 - v 1) ^ 2) := by
  rw [submatrix_specialFiberIntersectionMatrix_doubleBlowupComponent]
  simp only [dotProduct, Matrix.mulVec, Int.reduceNeg, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_ofNat,
    neg_mul, Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, zero_add, neg_add_rev]
  noncomm_ring

/-- **The intersection form after two blowups is negative semidefinite.** On the components
`(C′′, E′, F)` of the special fibre of `Bl_q Bl_∞ ℙ¹_R`, the intersection matrix `A` satisfies
`xᵀ A x ≤ 0` for every vector `x` over a ring with a linear order making it an ordered ring, as
for every regular model
(`AlgebraicGeometry.Scheme.Hom.dotProduct_mulVec_specialFiberIntersectionMatrix_nonpos`). -/
theorem dotProduct_mulVec_doubleBlowupComponent_nonpos [IsOrderedRing K] (v : Fin 3 → K) :
    v ⬝ᵥ (((doubleBlowupToBase R).specialFiberIntersectionMatrix
        (doubleBlowupToBase_genericPoint_ne_closedPoint R)).submatrix
        (doubleBlowupComponent R) (doubleBlowupComponent R)).map (Int.cast : ℤ → K) *ᵥ v ≤ 0 := by
  rw [dotProduct_mulVec_doubleBlowupComponent_eq]
  exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **The isotropic vectors of the intersection form after two blowups.** On the components
`(C′′, E′, F)` of the special fibre of `Bl_q Bl_∞ ℙ¹_R`, the intersection matrix `A` satisfies
`xᵀ A x = 0` exactly for the multiples of `(1, 1, 2)`, the vector of multiplicities
(`TauCeti.AlgebraicGeometry.projectiveLine.specialFiberMultiplicity_comp_doubleBlowupComponent`),
over a ring with a linear order making it a strict ordered ring. This is what
`AlgebraicGeometry.Scheme.Hom.dotProduct_mulVec_specialFiberIntersectionMatrix_eq_zero_iff`
predicts for a connected special fibre. -/
theorem dotProduct_mulVec_doubleBlowupComponent_eq_zero_iff [IsStrictOrderedRing K]
    (v : Fin 3 → K) :
    v ⬝ᵥ (((doubleBlowupToBase R).specialFiberIntersectionMatrix
        (doubleBlowupToBase_genericPoint_ne_closedPoint R)).submatrix
        (doubleBlowupComponent R) (doubleBlowupComponent R)).map (Int.cast : ℤ → K) *ᵥ v = 0 ↔
      ∃ t : K, v = t • ![1, 1, 2] := by
  rw [dotProduct_mulVec_doubleBlowupComponent_eq, neg_eq_zero, sq_add_sq_eq_zero,
    sub_eq_zero (a := v 0)]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₂, sub_eq_zero] at h₁
    refine ⟨v 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simpa using h₂
    · simp
    · simpa [mul_two] using h₁.symm
  · rintro ⟨t, rfl⟩
    simp [mul_two]

end QuadraticForm

end DiscreteValuationRing

end TauCeti.AlgebraicGeometry.projectiveLine
