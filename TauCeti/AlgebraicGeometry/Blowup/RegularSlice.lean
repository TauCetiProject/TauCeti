/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.ReesAlgebra.Map
import TauCeti.RingTheory.Regular.AssociatedGraded

/-!
# Fibres of a blowup through a regular slice

Let `a, b` be elements of a commutative ring `R`. If `a, b` is a regular sequence, every fibre of
the blowup of `Spec R` along `V(a, b)` over a point of the centre is a projective line. This file
proves the same for centres which are not cut out by a regular sequence, such as a plane through
the vertex of the threefold node `xy = zw`, over those points of the centre that have a *regular
slice*.

Let `R → P` be a ring homomorphism under which the images of `a, b` form a weakly regular sequence
of `P`; geometrically, `Spec P` is for example a closed subscheme of `Spec R` in which the centre
becomes a complete intersection. Let `S` be a `P`-algebra in which `a` and `b` vanish. Then the
fibre of the blowup `Proj R[(a, b)t] ⟶ Spec R` over `Spec S ⟶ Spec R` is the projective line `ℙ¹_S`,
and the ideal of the exceptional divisor restricts to `𝒪(1)` on it. The homomorphism `R → P` need
not be flat, and the blowup of `Spec P` is not assumed to be the base change of that of `Spec R`.

The proof is algebraic. Composing `R[(a, b)t] → P[(a, b)t] → gr P` with the presentation of the
associated graded ring of a regular sequence as a polynomial ring gives a graded homomorphism
`R[(a, b)t] → S[X₀, X₁]` with `a t ↦ X₀` and `b t ↦ X₁`. Since `a t` and `b t` generate the Rees
algebra, this homomorphism is the base change of the Rees algebra along `R → S`.

## Main definitions

* `TauCeti.AlgebraicGeometry.regularSliceMap`: the graded homomorphism
  `R[(a, b)t] → S[X₀, X₁]`.
* `TauCeti.AlgebraicGeometry.regularSliceι`: the induced morphism `ℙ¹_S ⟶ Proj R[(a, b)t]`.

## Main results

* `TauCeti.AlgebraicGeometry.isPullback_regularSliceι`: `ℙ¹_S` is the fibre of the blowup of
  `Spec R` over `Spec S`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_regularSliceι_blowupChartSpec`: the same for
  the blowup of a scheme, over an affine chart.
* `AlgebraicGeometry.Scheme.IdealSheafData.pullback_regularSliceι_mk_toInvertibleSheaf`: the class
  of the exceptional ideal restricts to that of `𝒪(1)`.
* `TauCeti.AlgebraicGeometry.notMem_isoLocus_of_isPullback_projectiveLine`: a morphism is not an
  isomorphism near a point over which its fibre is a projective line.

## References

* [The Stacks Project, Section *Blowing up*](https://stacks.math.columbia.edu/tag/01OF)
* W. Fulton, *Intersection Theory*, 2nd ed., Appendix B.6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry reesAlgebra RingTheory.Sequence

universe u

namespace TauCeti.AlgebraicGeometry

variable {R P : Type u} (S : Type u) [CommRing R] [CommRing P] [CommRing S] [Algebra R P]
  [Algebra P S] [Algebra R S] [IsScalarTower R P S] {a b : R}

local notation "J" => Ideal.ofList [algebraMap R P a, algebraMap R P b]
local notation "𝒫" => TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)

private theorem span_pair_le_comap : Ideal.span {a, b} ≤ (J).comap (algebraMap R P) := by
  rw [Ideal.span_le]
  rintro _ (rfl | rfl) <;> exact Ideal.subset_span (by simp)

private theorem ofList_pair_le_ker (ha : algebraMap R S a = 0) (hb : algebraMap R S b = 0) :
    J ≤ RingHom.ker (algebraMap P S) := by
  rw [Ideal.ofList, Ideal.span_le]
  rintro _ hx
  obtain rfl | rfl : _ = algebraMap R P a ∨ _ = algebraMap R P b := by simpa using hx
  all_goals simpa [← IsScalarTower.algebraMap_apply]

/-- The structure of `S` as an algebra over `P ⧸ (a, b)`, when `a` and `b` vanish in `S`. -/
private abbrev quotientAlgebra (ha : algebraMap R S a = 0) (hb : algebraMap R S b = 0) :
    Algebra (P ⧸ J) S :=
  (Ideal.Quotient.lift _ (algebraMap P S) (ofList_pair_le_ker S ha hb)).toAlgebra

/-- Let `a, b ∈ R` become a weakly regular sequence in the `R`-algebra `P`, and vanish in the
`P`-algebra `S`. This is the homomorphism of graded rings `R[(a, b)t] → S[X₀, X₁]` extending
`R → S` with `a t ↦ X₀` and `b t ↦ X₁`. -/
def regularSliceMap (h : IsWeaklyRegular P [algebraMap R P a, algebraMap R P b])
    (ha : algebraMap R S a = 0) (hb : algebraMap R S b = 0) :
    grade (Ideal.span {a, b}) →+*ᵍ 𝒫 :=
  letI := quotientAlgebra (P := P) S ha hb
  (projectiveLine.coefficientMap (P ⧸ J) S).comp
    ((h.associatedGradedToSymmetricAlgebra rfl).toGradedRingHom.comp
      ((gradedToAssociatedGraded J).comp (gradedMap (algebraMap R P) span_pair_le_comap)))

variable (h : IsWeaklyRegular P [algebraMap R P a, algebraMap R P b])
  (ha : algebraMap R S a = 0) (hb : algebraMap R S b = 0)

/-- The slice homomorphism extends `R → S`. -/
@[simp]
theorem regularSliceMap_algebraMap (r : R) :
    regularSliceMap S h ha hb (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) := by
  let := quotientAlgebra (P := P) S ha hb
  have hr := (h.symmetricAlgebraEquivAssociatedGraded rfl).symm.commutes
    (Ideal.Quotient.mk _ (algebraMap R P r))
  rw [Ideal.AssociatedGraded.algebraMap_quotient_mk] at hr
  simp only [regularSliceMap, GradedRingHom.comp_apply, gradedMap_apply,
    RingHom.reesAlgebraMap_algebraMap, gradedToAssociatedGraded_apply, AlgHom.commutes]
  refine (congrArg _ ((h.associatedGradedToSymmetricAlgebra_apply rfl _).trans hr)).trans ?_
  exact (projectiveLine.coefficientMap_algebraMap _ S _).trans
    (congrArg _ (IsScalarTower.algebraMap_apply R P S r).symm)

private theorem regularSliceMap_monomialDegreeOne (i : Fin 2) {x : R}
    (hx : x ∈ Ideal.span {a, b})
    (hi : algebraMap R P x = [algebraMap R P a, algebraMap R P b][(i : ℕ)]'i.isLt) :
    regularSliceMap S h ha hb (monomialDegreeOne hx) = projectiveLine.coord S i := by
  let := quotientAlgebra (P := P) S ha hb
  simp only [regularSliceMap, GradedRingHom.comp_apply, gradedMap_apply, map_monomialDegreeOne,
    gradedToAssociatedGraded_apply, toAssociatedGraded_monomialDegreeOne]
  refine .trans (congrArg _ ?_) (projectiveLine.coefficientMap_coord (P ⧸ J) S i)
  refine (h.associatedGradedToSymmetricAlgebra_apply rfl _).trans ?_
  refine (AlgEquiv.symm_apply_eq _).mpr ?_
  refine .trans ?_ (congrArg _ ((projectiveLine.coord_eq_ι_basisFun _ i).trans
    (congrArg _ (Pi.basisFun_apply _ _ i)))).symm
  refine .trans ?_ (h.symmetricAlgebraEquivAssociatedGraded_ι_single rfl i).symm
  exact congrArg _ (Subtype.ext hi)

/-- The slice homomorphism sends `a t` to the first homogeneous coordinate. -/
@[simp]
theorem regularSliceMap_monomialDegreeOne_left (hx : a ∈ Ideal.span {a, b}) :
    regularSliceMap S h ha hb (monomialDegreeOne hx) = projectiveLine.coord S 0 :=
  regularSliceMap_monomialDegreeOne S h ha hb 0 hx rfl

/-- The slice homomorphism sends `b t` to the second homogeneous coordinate. -/
@[simp]
theorem regularSliceMap_monomialDegreeOne_right (hx : b ∈ Ideal.span {a, b}) :
    regularSliceMap S h ha hb (monomialDegreeOne hx) = projectiveLine.coord S 1 :=
  regularSliceMap_monomialDegreeOne S h ha hb 1 hx rfl

/-- **The slice homomorphism is a base change.** It exhibits the homogeneous coordinate ring
`S[X₀, X₁]` of `ℙ¹_S` as `S ⊗[R] R[(a, b)t]`. -/
theorem isBaseChange_regularSliceMap :
    IsBaseChange S ({ toRingHom := (regularSliceMap S h ha hb).toRingHom
                      commutes' := regularSliceMap_algebraMap S h ha hb } :
      reesAlgebra (Ideal.span {a, b}) →ₐ[R] SymmetricAlgebra S (Fin 2 → S)).toLinearMap := by
  have hs : Ideal.span (Set.range ![a, b]) = Ideal.span {a, b} := by
    rw [Matrix.range_cons_cons_empty]
  refine MvPolynomial.isBaseChange_of_adjoin_range_eq_top
    (adjoin_range_monomialDegreeOne_eq_top hs) _
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun S (Fin 2))).symm fun i ↦ ?_
  refine (regularSliceMap_monomialDegreeOne S h ha hb i _ (by fin_cases i <;> rfl)).trans ?_
  rw [projectiveLine.coord_eq_ι_basisFun, SymmetricAlgebra.equivMvPolynomial_symm_X]

/-- Let `a, b ∈ R` become a weakly regular sequence in the `R`-algebra `P`, and vanish in the
`P`-algebra `S`. This is the morphism from `ℙ¹_S` to the blowup `Proj R[(a, b)t]` of `Spec R` along
`V(a, b)` whose image is the fibre over `Spec S` (`isPullback_regularSliceι`). -/
def regularSliceι : projectiveLine S ⟶ Proj (grade (Ideal.span {a, b})) :=
  Proj.map (regularSliceMap S h ha hb) (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
    (regularSliceMap_algebraMap S h ha hb) (isBaseChange_regularSliceMap S h ha hb))

/-- **The fibre of a blowup through a regular slice is a projective line.** Let `a, b ∈ R` become a
weakly regular sequence in the `R`-algebra `P`, and vanish in the `P`-algebra `S`. Then the fibre of
the blowup of `Spec R` along `V(a, b)` over `Spec S` is `ℙ¹_S`. -/
theorem isPullback_regularSliceι :
    IsPullback (regularSliceι S h ha hb) (projectiveLine S ↘ Spec (.of S))
      (Proj.toSpecCoeff (grade (Ideal.span {a, b})))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [Proj.over_eq_toSpecCoeff_homogeneousSubmodule]
  exact Proj.isPullback_map_of_isBaseChange _ _ (regularSliceMap_algebraMap S h ha hb)
    (isBaseChange_regularSliceMap S h ha hb)

/-- The twisting sheaf `𝒪(n)` of the blowup of `Spec R` along `V(a, b)` restricts to `𝒪(n)` on the
fibre `ℙ¹_S` through a regular slice. -/
def regularSliceιPullbackTwistingSheafIso (n : ℤ) :
    (Scheme.Modules.pullback (regularSliceι S h ha hb)).obj
      (Proj.twistingSheaf (grade (Ideal.span {a, b})) n) ≅ Proj.twistingSheaf 𝒫 n :=
  Proj.pullbackTwistingSheafIso _ _ (fun x : Ideal.span {a, b} ↦ monomialDegreeOne x.property)
    (fun x ↦ monomialDegreeOne_mem_grade x.property)
    (iSup_basicOpen_monomialDegreeOne (s := fun x : Ideal.span {a, b} ↦ (x : R)) (by simp)) n

/-- **A morphism with a projective line as a fibre is not an isomorphism there.** If the fibre of
`f : X ⟶ Y` along `b : Spec K ⟶ Y` is `ℙ¹_K`, then `f` is not an isomorphism over any neighbourhood
of a point in the image of `b`. -/
theorem notMem_isoLocus_of_isPullback_projectiveLine {X Y : Scheme.{u}} {f : X ⟶ Y} {K : Type u}
    [CommRing K] {g : projectiveLine K ⟶ X} {b : Spec (.of K) ⟶ Y}
    (H : IsPullback g (projectiveLine K ↘ Spec (.of K)) f b) (x : Spec (.of K)) :
    b x ∉ f.isoLocus := by
  intro hx
  let p : PrimeSpectrum K := x
  let κ := p.asIdeal.ResidueField
  let o : Spec (.of κ) := (⊥ : PrimeSpectrum κ)
  have hp : Spec.map (CommRingCat.ofHom (algebraMap K κ)) o = x :=
    PrimeSpectrum.ext p.asIdeal.ker_algebraMap_residueField
  rw [← hp, ← Scheme.Hom.comp_apply] at hx
  -- Otherwise `ℙ¹_κ ⟶ Spec κ` is injective, for the residue field `κ` of `x`.
  have hsub := Scheme.Hom.subsingleton_preimage_singleton_of_mem_isoLocus _
    (f.preimage_isoLocus_le_of_isPullback
      ((projectiveLine.isPullback_baseChangeProjection K κ).paste_horiz H).flip hx)
  obtain ⟨y, z, hyz⟩ := exists_pair_ne (projectiveLine κ)
  exact hyz (hsub (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData) {R P : Type u} (S : Type u) [CommRing R]
  [CommRing P] [CommRing S] [Algebra R P] [Algebra P S] [Algebra R S] [IsScalarTower R P S]
  {a b : R} (h : IsWeaklyRegular P [algebraMap R P a, algebraMap R P b])
  (ha : algebraMap R S a = 0) (hb : algebraMap R S b = 0)
  (f : Spec (.of R) ⟶ X) [IsOpenImmersion f]
  (hI : I.comap f = ofIdealSpec (Ideal.span {a, b} : Ideal R))

/-- **The fibre of a scheme blowup through a regular slice.** Suppose that on the affine chart
`f : Spec R ⟶ X` the centre is `V(a, b)`, that `a, b` become a weakly regular sequence in the
`R`-algebra `P`, and that they vanish in the `P`-algebra `S`. Then the fibre of `Bl_I X ⟶ X` over
`Spec S ⟶ Spec R ⟶ X` is `ℙ¹_S`. -/
theorem isPullback_regularSliceι_blowupChartSpec :
    IsPullback (regularSliceι S h ha hb ≫ I.blowupChartSpec f hI)
      (projectiveLine S ↘ Spec (.of S)) I.blowupToBase
      (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ f) :=
  (isPullback_regularSliceι S h ha hb).paste_horiz (I.isPullback_blowupChartSpec f hI).flip

/-- **The exceptional ideal is `𝒪(1)` on the fibre through a regular slice.** In the situation of
`isPullback_regularSliceι_blowupChartSpec`, the line-bundle class of the exceptional ideal of
`Bl_I X` restricts to the class of `𝒪(1)` on the fibre `ℙ¹_S`. -/
theorem pullback_regularSliceι_mk_toInvertibleSheaf :
    LineBundleClass.pullback (regularSliceι S h ha hb ≫ I.blowupChartSpec f hI)
        (LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) =
      projectiveLine.twistingSheafClass S 1 := by
  rw [← LineBundleClass.pullback_comp, pullback_blowupChartSpec_mk_toInvertibleSheaf,
    LineBundleClass.pullback_mk, projectiveLine.twistingSheafClass_eq_mk,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨regularSliceιPullbackTwistingSheafIso S h ha hb 1⟩

end AlgebraicGeometry.Scheme.IdealSheafData
