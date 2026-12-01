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
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`), so the
selected generator with coefficients `R` goes to the image under `ψ` of `1`, with coefficients `R'`.

The integral local orientations of Tau Ceti are generators of local homology with coefficients
`ULift ℤ`, while homology with coefficients in the ring `ℤ` is the setting of cross products and
of the Künneth theorem. The two are compared by `TopPair.uliftIntSingularHomologyIso`, which is the
coefficient map of `TauCeti.uliftIntIso`. By naturality, it carries the local orientation selected
by an oriented chart to the generator selected by the same oriented chart with coefficients `ℤ`
(`TauCeti.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`), and the local
orientation selected by an orientation of an inner product space to the generator selected by that
orientation in the identity chart
(`TauCeti.uliftIntSingularHomologyIso_hom_localOrientation`). So signs computed with coefficients
`ℤ`, for instance for cross products of generators, apply to local orientations.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`: the
  oriented local homology isomorphism is natural in the coefficients.
* `TauCeti.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`: read with coefficients
  `ℤ`, the local orientation selected by an oriented chart is the generator selected by it.
* `TauCeti.uliftIntSingularHomologyIso_hom_localOrientation`: read with coefficients `ℤ`, the local
  orientation selected by an orientation of an inner product space is the generator it selects in
  the identity chart.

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

variable {M E : Type w} [TopologicalSpace M] [T1Space M]

/-- The excision of a chart, `Hₖ(M, M ∖ {x}) ≅ Hₖ(E, E ∖ {φ x})`, is natural in the
coefficients. -/
@[reassoc]
lemma singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality [TopologicalSpace E]
    [T1Space E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (k : ℕ) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        (singularHomologyComplSingletonIsoOfChart R' φ hx k).hom =
      (singularHomologyComplSingletonIsoOfChart R φ hx k).hom ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyCoefficientMap ψ k := by
  -- Both sides are determined on the image of the excision `Hₖ(U, U ∖ {x}) ⟶ Hₖ(M, M ∖ {x})`.
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of M) φ.open_source isClosed_singleton (Set.singleton_subset_iff.2 hx) k
  rw [← cancel_epi (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ) R k),
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom,
    singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom_assoc]
  simp only [TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap]

variable [NormedAddCommGroup E]

/-- The identification `Hₖ₊₁(M, M ∖ {x}) ≅ H~ₖ(Sᵏ)` of the local homology at a point of a chart
with the reduced homology of a sphere is natural in the coefficients. -/
@[reassoc]
lemma singularHomologyComplSingletonIso_hom_coefficient_naturality [NormedSpace ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (k : ℕ) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (k + 1) ≫
        (singularHomologyComplSingletonIso R' φ hx k).hom =
      (singularHomologyComplSingletonIso R φ hx k).hom ≫
        (reducedSingularHomologyCoefficientMap ψ k).app (TopCat.of (sphere (0 : E) 1)) := by
  have h := (reducedSingularHomologyCoefficientMap ψ k).naturality
    (TopCat.ofHom (complSingletonHomotopyEquivSphere (φ x)).toFun)
  simp only [singularHomologyComplSingletonIso_hom, Category.assoc,
    singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality_assoc]
  -- The subspace `(TopPair.ofSubset {φ x}ᶜ).snd` of the pair is `TopCat.of {φ x}ᶜ`, the source of
  -- the radial projection, only after unfolding `TopPair.ofSubset`.
  erw [h, TopPair.reducedSingularHomologyδ_coefficient_naturality_assoc]
  rfl

variable [InnerProductSpace ℝ E]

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

end TauCeti

namespace TopPair

/-- The change of coefficients from `ULift ℤ` to `ℤ` in relative singular homology is the map
induced by the isomorphism `TauCeti.uliftIntIso` of coefficients. -/
lemma uliftIntSingularHomologyIso_hom_eq (P : TopPair.{0}) (n : ℕ) :
    (uliftIntSingularHomologyIso P n).hom =
      P.singularHomologyCoefficientMap TauCeti.uliftIntIso.hom n := by
  rw [uliftIntSingularHomologyIso_hom, singularHomologyCoefficientMap_def]

end TopPair

namespace TauCeti

variable {M E : Type} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **Local orientations read with coefficients `ℤ`.** The local orientation selected by an
oriented chart, a class of the local homology with coefficients `ULift ℤ`, is carried by the change
of coefficients to `ℤ` to the generator of `Hₙ₊₁(M, M ∖ {x}; ℤ)` selected by the same oriented
chart. -/
theorem uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom
        (φ.localOrientationOfOrientedChart hx o hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ) φ hx o hE).inv 1 := by
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    TopPair.uliftIntSingularHomologyIso_hom_eq, ← ConcreteCategory.comp_apply,
    singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality,
    ConcreteCategory.comp_apply, uliftIntIso_hom_apply, ULift.one_down]

/-- **Local orientations of vector spaces read with coefficients `ℤ`.** For an orientation `ω` of
a real inner product space `E` of dimension `n + 1`, the change of coefficients from `ULift ℤ` to
`ℤ` carries the local orientation `ω.localOrientation` to the generator of
`Hₙ₊₁(E, E ∖ {0}; ℤ)` selected by `ω` in the identity chart. -/
theorem uliftIntSingularHomologyIso_hom_localOrientation {n : ℕ}
    (ω : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom (ω.localOrientation hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ)
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.mem_refl_source 0) ω hE).inv 1 := by
  rw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl]
  exact uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart _ _ ω hE

end TauCeti
