/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.RingTheory.Node.Cotangent.Relative
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber

/-!
# The differentials of a nodal curve along its singular locus

Let `X` be a nodal relative curve over an arbitrary affine base `Spec R`: syntomic of relative
dimension one, with relative singular subscheme `Sing(X/R)` unramified over `R`. At every point
`x` of `Sing(X/R)` the fibre `κ(x) ⊗ Ω_{X/R}` has dimension exactly two. It is at least two by
the definition of the singular locus as the zero locus of the first Fitting ideal of `Ω_{X/R}`.
The upper bound is `TauCeti.finrank_tensor_kaehlerDifferential_le_two`, applied to `Γ(X, U)`;
it follows by base change to the residue field of the image of `x` in the base.

When `R` is a field, the ring-level result `TauCeti.finrank_cotangentSpace_eq_two` also identifies
the Zariski cotangent space `𝔪/𝔪²` of the local ring at a node with this plane. For a general
base, the assertion here is only about relative differentials: the absolute cotangent space can
have larger dimension.

The input from the nodal criterion is
`AlgebraicGeometry.Scheme.formallyUnramified_quotient_singularLocus_ideal`: on an affine open `U`,
the quotient of `Γ(X, U)` by the ideal of the singular locus is unramified over the base. Over a
field `K`, it also shows that the singular ideal generates the maximal ideal of the local ring at
every point of the singular locus.

## Main results

* `AlgebraicGeometry.Scheme.finrank_residueField_tensor_kaehlerDifferential_eq_two`: at every point
  of the singular locus of a nodal relative curve over an arbitrary affine base, the fibre of
  the relative differentials has dimension two.
* `AlgebraicGeometry.Scheme.map_singularLocus_ideal_eq_maximalIdeal`: over a field, the singular
  ideal generates the maximal ideal of the local ring at a prime containing it.
* `AtWorstNodalOfRelativeDimensionOne.mem_smoothLocus_of_isPrincipal_maximalIdeal_stalk` and
  `AtWorstNodalOfRelativeDimensionOne.mem_smoothLocus_of_isEffectiveCartier_ker`:
  a nodal relative curve is smooth at a point whose local ring has principal maximal ideal, for
  instance at a point whose ideal is invertible.

## References

* [Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46): nodal
  curves over a field.
* [Stacks Project, Lemma 53.20.1, Tag 0C59](https://stacks.math.columbia.edu/tag/0C59): the
  singular-locus criterion for families of nodal curves.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

/-- **The relative differentials of a nodal curve along its nodes.** Let `X` be a nodal relative
curve over `Spec R`. At every point `x` of the singular locus, and on every affine open `U`
containing it, the fibre `κ(x) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]` has dimension two. -/
theorem _root_.AlgebraicGeometry.Scheme.finrank_residueField_tensor_kaehlerDifferential_eq_two
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R))) {x : X}
    (hx : letI := hnodal.syntomic; x ∈ (X.singularLocus R).support)
    {U : X.affineOpens} (hxU : x ∈ U.val) :
    letI := (X.evaluation U x hxU).hom.toAlgebra
    letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    Module.finrank (X.residueField x) (X.residueField x ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]) = 2 := by
  let : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R)) := hnodal.syntomic
  let := (X.evaluation U x hxU).hom.toAlgebra
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  have := finiteType_sections_of_locallyOfFiniteType R X U
  have hI := X.singularLocus_ideal (R := R) U
  have : Algebra.FormallyUnramified R (Γ(X, U) ⧸ fittingIdeal Γ(X, U) Ω[Γ(X, U)⁄R] 1) :=
    hI ▸ X.formallyUnramified_quotient_singularLocus_ideal hnodal U
  refine le_antisymm (finrank_tensor_kaehlerDifferential_le_two (R := R)) ?_
  exact (Scheme.mem_support_singularLocus_iff (R := R) (X := X) hxU).1 hx

/-- At a prime containing the singular ideal of a nodal curve over a field, the singular ideal
generates the maximal ideal of the local ring, and the cotangent space there has dimension two. -/
private theorem map_singularLocus_ideal_eq_and_finrank_cotangentSpace_eq_two
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (U : X.affineOpens)
    (q : Ideal Γ(X, U)) [q.IsPrime]
    (hq : letI := hnodal.syntomic; (X.singularLocus K).ideal U ≤ q) :
    letI := hnodal.syntomic
    let R := Localization.AtPrime q
    ((X.singularLocus K).ideal U).map (algebraMap Γ(X, U) R) = IsLocalRing.maximalIdeal R ∧
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = 2 := by
  let := hnodal.syntomic
  let A := Γ(X, U)
  let : Algebra K A := ((X.baseRingToStructurePresheaf K).app (op U.val)).hom.toAlgebra
  intro R
  have : Algebra.FiniteType K A := finiteType_sections_of_locallyOfFiniteType K X U
  have : Algebra.EssFiniteType A R := .of_isLocalization R q.primeCompl
  have : Algebra.EssFiniteType K R := .comp K A R
  have hfit := X.singularLocus_ideal (R := K) U
  have : Algebra.FormallyUnramified K (A ⧸ fittingIdeal A Ω[A⁄K] 1) :=
    hfit ▸ X.formallyUnramified_quotient_singularLocus_ideal hnodal U
  have : Algebra.FormallyUnramified K (R ⧸ fittingIdeal R Ω[R⁄K] 1) :=
    formallyUnramified_localization_quotient_fittingIdeal q.primeCompl
  -- an ideal inside `q` stays proper in the localization at `q`
  have hne : (fittingIdeal A Ω[A⁄K] 1).map (algebraMap A R) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint q.primeCompl R _).mpr
      (Set.disjoint_left.mpr fun _ hx hxI ↦ hx (hq (by rwa [hfit])))
  have hloc := (KaehlerDifferential.isBaseChange_of_formallyEtale K A R).fittingIdeal_eq_map 1
  rw [hfit, ← hloc]
  exact ⟨Ideal.eq_maximalIdeal_of_formallyUnramified_quotient K (hloc ▸ hne),
    finrank_cotangentSpace_eq_two (hloc ▸ hne)⟩

/-- At a prime containing the singular ideal of a nodal curve over a field `K`, the singular ideal
generates the maximal ideal of the local ring: the singular subscheme is unramified over `K`. -/
theorem _root_.AlgebraicGeometry.Scheme.map_singularLocus_ideal_eq_maximalIdeal
    {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (U : X.affineOpens)
    (q : Ideal Γ(X, U)) [q.IsPrime]
    (hq : letI := hnodal.syntomic; (X.singularLocus K).ideal U ≤ q) :
    letI := hnodal.syntomic
    ((X.singularLocus K).ideal U).map (algebraMap Γ(X, U) (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
  (map_singularLocus_ideal_eq_and_finrank_cotangentSpace_eq_two X hnodal U q hq).1

/-- **A nodal curve is smooth where the maximal ideal is principal.** Let `f : X ⟶ S` be a nodal
relative curve and `x` a point of `X`. If the maximal ideal of the local ring of `X` at `x` is
principal, then `x` lies in the smooth locus of `f`. -/
theorem AtWorstNodalOfRelativeDimensionOne.mem_smoothLocus_of_isPrincipal_maximalIdeal_stalk
    {X S : Scheme.{u}} {f : X ⟶ S} (hf : AtWorstNodalOfRelativeDimensionOne f) {x : X}
    (hx : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).IsPrincipal) :
    letI := hf.syntomic; x ∈ f.smoothLocus := by
  let := hf.syntomic
  -- smoothness is tested on the fibre `Y` through `x`: its local ring is a quotient of that of `X`
  obtain ⟨s, y, rfl⟩ : ∃ s y, f.fiberι s y = x := ⟨f x, (f.range_fiberι (f x)).ge rfl⟩
  let K := S.residueField s
  let Y := f.fiber s
  let : Y.Over (Spec (.of K)) := f.fiberOverSpecResidueField s
  have hnodal : AtWorstNodalOfRelativeDimensionOne (Y ↘ Spec (.of K)) :=
    MorphismProperty.pullback_snd _ _ hf
  let := hnodal.syntomic
  have hy : (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).IsPrincipal := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective ((f.fiberι s).stalkMap y).hom
      ((f.fiberι s).stalkMap_surjective y)]
    exact hx.map_ringHom _
  suffices h : y ∈ (Y ↘ Spec (.of K)).smoothLocus from
    (f.preimage_fiberι_smoothLocus s).ge h
  by_contra hys
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  -- the cotangent space at a node is a plane, while a principal maximal ideal gives at most a line
  have h2 := (map_singularLocus_ideal_eq_and_finrank_cotangentSpace_eq_two Y hnodal ⟨U, hU⟩ q
    (((Y.singularLocus K).mem_support_iff_ideal_le_primeIdealOf ⟨U, hU⟩ hyU).mp
      ((Y.mem_support_singularLocus_iff_notMem_smoothLocus y).mpr hys))).2
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyU⟩
  have := hU.isLocalization_stalk ⟨y, hyU⟩
  let e := (IsLocalization.algEquiv q.primeCompl (Y.presheaf.stalk y)
    (Localization.AtPrime q)).toRingEquiv
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have := isNoetherianRing_of_ringEquiv _ e
  have h1 : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsPrincipal := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
    exact hy.map_ringHom e.toRingHom
  have := IsLocalRing.finrank_cotangentSpace_le_one_iff.mpr h1
  omega

/-- **A point of a nodal curve with invertible ideal is a smooth point.** Let `f : X ⟶ S` be a nodal
relative curve and `x` a point of `X`. If the ideal of the reduced closure of `x` is an effective
Cartier divisor, then `x` lies in the smooth locus of `f`. -/
theorem AtWorstNodalOfRelativeDimensionOne.mem_smoothLocus_of_isEffectiveCartier_ker
    {X S : Scheme.{u}} {f : X ⟶ S} (hf : AtWorstNodalOfRelativeDimensionOne f) {x : X}
    (hI : (X.fromSpecResidueField x).ker.IsEffectiveCartier) :
    letI := hf.syntomic; x ∈ f.smoothLocus := by
  obtain ⟨a, -, ha⟩ := hI.exists_stalkIdeal_eq_span_singleton x
  exact hf.mem_smoothLocus_of_isPrincipal_maximalIdeal_stalk
    ⟨a, (X.stalkIdeal_ker_fromSpecResidueField x).symm.trans ha⟩

end TauCeti.AlgebraicGeometry
