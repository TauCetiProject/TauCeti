/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear

/-!
# Oriented local homology generators are natural in the coefficients

Let `φ : M ⇀ E` be a chart of a space `M` at a point `x`, into a real inner product space `E` of
dimension `n + 1`, and let `o` be an orientation of `E`. For every coefficient object `R`, the
chart and the orientation identify the local homology `Hₙ₊₁(M, M ∖ {x}; R)` with `R`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation`): through excision onto the chart, the
connecting morphism onto the reduced homology of a sphere about `φ x`, and the generator of that
homology selected by `o`. This identification is natural in the coefficients: a morphism
`ψ : R ⟶ R'` induces on local homology the map corresponding to `ψ`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`).
Equivalently, the inverse identifications `R ≅ Hₙ₊₁(M, M ∖ {x}; R)` and
`R' ≅ Hₙ₊₁(M, M ∖ {x}; R')` carry `ψ` to the coefficient map
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality`): for module
coefficients, the class corresponding to `r : R` goes to the class corresponding to `ψ r`.

The same holds for a chart into a real normed space of dimension `0`, where the identification
`H_0(M, M ∖ {x}; R) ≅ R` is the augmentation
(`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality`,
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality`). Hence for a
finite-dimensional real normed space `F` of every dimension `d`, including `0`, the identification
`H_d(F, F ∖ {0}; R) ≅ R` selected by an orientation of `F` is natural in the coefficients
(`Orientation.localHomologyIso_hom_coefficient_naturality`,
`Orientation.localHomologyIso_inv_coefficient_naturality`).

The integral local orientations of Tau Ceti are generators of local homology with coefficients
`ULift ℤ`, while homology with coefficients in the ring `ℤ` is the setting of cross products and
of the Künneth theorem. The two are compared by `TopPair.uliftIntSingularHomologyIso`, which is the
coefficient map of `TauCeti.uliftIntIso`. By naturality, it carries the local orientation selected
by an oriented chart to the generator selected by the same oriented chart with coefficients `ℤ`
(`OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`), and
the local orientation selected by an orientation of an inner product space to the generator
selected by that orientation in the identity chart
(`Orientation.uliftIntSingularHomologyIso_hom_localOrientation`). So signs computed with
coefficients `ℤ`, for instance for cross products of generators, apply to local orientations.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`: the
  oriented local homology isomorphism is natural in the coefficients.
* `TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality`: the
  augmentation isomorphism of the local homology of a zero-dimensional chart is natural in the
  coefficients.
* `Orientation.localHomologyIso_hom_coefficient_naturality`: the local homology isomorphism
  selected by an orientation of a finite-dimensional real normed space is natural in the
  coefficients, in every dimension.
* `OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`: read
  with coefficients `ℤ`, the local orientation selected by an oriented chart is the generator
  selected by it.
* `Orientation.uliftIntSingularHomologyIso_hom_localOrientation`: read with coefficients `ℤ`, the
  local orientation selected by an orientation of an inner product space is the generator it
  selects in the identity chart.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations, with coefficients in a
  commutative ring).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (ψ : R ⟶ R')

/-- **The generator of the homology of a sphere selected by an orientation is natural in the
coefficients.** -/
@[reassoc]
theorem reducedSingularHomologySphereIsoOfOrientation_hom_coefficient_naturality {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (o : Orientation ℝ E (Fin (n + 1)))
    (hE : finrank ℝ E = n + 1) :
    (reducedSingularHomologyCoefficientMap ψ n).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereIsoOfOrientation R' o hE).hom =
      (reducedSingularHomologySphereIsoOfOrientation R o hE).hom ≫ ψ := by
  rw [reducedSingularHomologySphereIsoOfOrientation_eq R o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE),
    reducedSingularHomologySphereIsoOfOrientation_eq R' o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE)]
  exact reducedSingularHomologySphereIso_hom_coefficient_naturality ψ _

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The oriented local homology isomorphism is natural in the coefficients.** For a chart `φ` at
`x` into a real inner product space `E` of dimension `n + 1` with an orientation `o`, the
identification `Hₙ₊₁(M, M ∖ {x}; R) ≅ R` selected by `o` carries the map induced by a morphism of
coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) ≫
        (singularHomologyComplSingletonIsoOfOrientation R' φ hx o hE).hom =
      (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).hom ≫ ψ := by
  rw [singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIso_hom_coefficient_naturality_assoc, Category.assoc,
    reducedSingularHomologySphereIsoOfOrientation_hom_coefficient_naturality]

/-- **The oriented local generator is natural in the coefficients**: the generator of
`Hₙ₊₁(M, M ∖ {x}; R)` corresponding to an element of `R` goes, under the map induced by a morphism
of coefficients `ψ`, to the generator corresponding to its image under `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) =
      ψ ≫ (singularHomologyComplSingletonIsoOfOrientation R' φ hx o hE).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality]

section NormedSpace

variable {N F : Type w} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The augmentation isomorphism of the local homology of a zero-dimensional chart is natural in
the coefficients**: the class corresponding to `r` goes, under the map induced by a morphism of
coefficients `ψ`, to the class corresponding to `ψ r`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ N = 0) :
    (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 =
      ψ ≫ (singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx h).inv := by
  have hchart : (singularHomologyComplSingletonIsoOfChart R φ hx 0).inv ≫
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 =
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ 0 ≫
        (singularHomologyComplSingletonIsoOfChart R' φ hx 0).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality]
  have h2 : (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of N))).singularHomologyπ R 0 ≫
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ 0 =
      HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor C).map ψ).app (TopCat.toSSet.obj (TopCat.of N))) 0 ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of N))).singularHomologyπ R' 0 :=
    (SSetPair.homologyπ_coefficient_naturality _ ψ 0).symm
  have h3 : singularHomology₀Section R (φ x : TopCat.of N) ≫ HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor C).map ψ).app (TopCat.toSSet.obj (TopCat.of N))) 0 =
      ψ ≫ singularHomology₀Section R' (φ x : TopCat.of N) := by
    rw [singularHomology₀Section_def, singularHomology₀Section_def]
    exact SSet.ιHomology₀_coefficient_naturality ψ _ _
  rw [singularHomologyComplSingletonIsoOfFinrankEqZero_inv,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv]
  -- The section, the quotient map and the chart are typed on objects that agree only up to
  -- unfolding, so the composites are reassociated by unification rather than by `rw`.
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hchart))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.assoc _ _ _))

/-- **The augmentation isomorphism of the local homology of a zero-dimensional chart is natural in
the coefficients**: the identification `H_0(M, M ∖ {x}; R) ≅ R` carries the map induced by a
morphism of coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ N = 0) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 ≫
        (singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx h).hom =
      (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).hom ≫ ψ := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality]

/-- **The local homology isomorphism selected by an orientation is natural in the coefficients.**
For an orientation `ω` of `F` of dimension `d`, the identification `H_d(F, F ∖ {0}; R) ≅ R` selected
by `ω` carries the map induced by a morphism of coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem _root_.Orientation.localHomologyIso_hom_coefficient_naturality {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ d ≫
        (Orientation.localHomologyIso R' ω hF).hom =
      (Orientation.localHomologyIso R ω hF).hom ≫ ψ := by
  match d, ω, hF with
  | 0, ω, hF =>
    -- In dimension `0` both orientations select the augmentation, up to sign.
    have hpos : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ 0 ≫
        (Orientation.localHomologyIso R' positiveOrientation hF).hom =
        (Orientation.localHomologyIso R positiveOrientation hF).hom ≫ ψ := by
      rw [Orientation.localHomologyIso_positiveOrientation,
        Orientation.localHomologyIso_positiveOrientation,
        singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality]
    have hcard : Nat.card (Fin 0) = finrank ℝ F := by simp [hF]
    rcases ω.eq_or_eq_neg positiveOrientation hcard with rfl | rfl
    · exact hpos
    · rw [Orientation.localHomologyIso_neg_hom, Orientation.localHomologyIso_neg_hom,
        Preadditive.comp_neg, Preadditive.neg_comp, hpos]
  | n + 1, ω, hF =>
    let L : F ≃L[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))) :=
      ContinuousLinearEquiv.ofFinrankEq (hF.trans (finrank_euclideanSpace_ulift_fin (n + 1)).symm)
    rw [Orientation.localHomologyIso_eq R ω hF L, Orientation.localHomologyIso_eq R' ω hF L,
      Iso.trans_hom, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
      TopPair.singularHomologyMapIso_hom, Category.assoc,
      ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
      singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality]

/-- The inverse of the local homology isomorphism selected by an orientation is natural in the
coefficients: the class corresponding to `r` goes to the class corresponding to `ψ r`. -/
@[reassoc]
theorem _root_.Orientation.localHomologyIso_inv_coefficient_naturality {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (Orientation.localHomologyIso R ω hF).inv ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ d =
      ψ ≫ (Orientation.localHomologyIso R' ω hF).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    Orientation.localHomologyIso_hom_coefficient_naturality]

end NormedSpace

end TauCeti

namespace TauCeti

variable {M E : Type} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **Local orientations read with coefficients `ℤ`.** The local orientation selected by an
oriented chart, a class of the local homology with coefficients `ULift ℤ`, is carried by the change
of coefficients to `ℤ` to the generator of `Hₙ₊₁(M, M ∖ {x}; ℤ)` selected by the same oriented
chart. -/
theorem _root_.OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom
        (φ.localOrientationOfOrientedChart hx o hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ) φ hx o hE).inv 1 := by
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    TopPair.uliftIntSingularHomologyIso_hom,
    ← ConcreteCategory.comp_apply,
    singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality,
    ConcreteCategory.comp_apply, uliftIntIso_hom_apply, ULift.one_down]

/-- **Local orientations of vector spaces read with coefficients `ℤ`.** For an orientation `ω` of
a real inner product space `E` of dimension `n + 1`, the change of coefficients from `ULift ℤ` to
`ℤ` carries the local orientation `ω.localOrientation` to the generator of
`Hₙ₊₁(E, E ∖ {0}; ℤ)` selected by `ω` in the identity chart. -/
theorem _root_.Orientation.uliftIntSingularHomologyIso_hom_localOrientation {n : ℕ}
    (ω : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom (ω.localOrientation hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ)
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.mem_refl_source 0) ω hE).inv 1 := by
  rw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl]
  exact OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    _ _ ω hE

end TauCeti
