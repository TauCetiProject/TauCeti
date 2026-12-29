/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap

/-!
# The direct map of DG Morse complexes as a direct map of row-finite cocycles

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds with Morse functions
`f₀`, `f₁` and Morse–Smale adapted pseudo-gradients, whose trajectories are evaluated into the
Moore loops of `(Y₀, x₀)` through `θ₀ : M → Y₀` and of `(Y, y₀)` through `θ : M' → Y`. For a
based map `g : (Y₀, x₀) → (Y, y₀)` and a homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`, the direct map of
DG Morse complexes (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) goes from the DG
Morse complex of `M` with coefficients in the pullback `g^* 𝓕` of a DG local system `𝓕` on
`(Y, y₀)` to the DG Morse complex of `M'` with coefficients in `𝓕`. It is the continuation map of
a single continuation cocycle (`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`), from the
image `C_*(Ωg) ∘ m₀` of the Barraud–Cornea cocycle `m₀` of `M` to the Barraud–Cornea cocycle `m₁`
of `M'`, after reading the pulled-back coefficients through the pushed-forward cocycle
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_comp_continuationHom`).

Brown models (`TauCeti.BrownModel`), among them the Barraud–Cornea cocycle of a Morse function
with its evaluated Latour cells (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), are
row-finite twisting cocycles, and their direct maps
(`TauCeti.RowFiniteContinuationCocycle.directMap`,
`TauCeti.RowFiniteContinuationCocycle.fibrationDirectMap`) are built from row-finite continuation
cocycles out of an image cocycle `C_*(Ωg) ∘ m`. This file puts the DG Morse direct map in that
form. The row-finite form of the continuation cocycle of the direct map is a row-finite
continuation cocycle from `C_*(Ωg) ∘ m₀` to `m₁`
(`TauCeti.IsAdaptedPseudoGradient.rowFiniteMorseDirectCocycle`), and under the identifications of
the DG Morse complexes with the row-finite twisted complexes
(`TauCeti.TwistingCocycle.twistedCochainComplexIsoToRowFinite`), the DG Morse direct map is its
direct map
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom`).
The same holds for the direct map with a coefficient morphism
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom`),
and for the square of fibre-chain local systems induced by a commutative square `p' ∘ k = g ∘ p`,
it is the direct map of the square
(in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`dgMorseComplexDirectMap_fibrationLocalSystemSquareMap_twistedCochainComplexIsoToRowFinite_hom`).

Direct maps of Brown models correspond to maps of total spaces
(`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom`) when the
continuation cocycle is compatible with the evaluated Latour cells of the two models up to a
homotopy and the fibration comparisons of the two models are quasi-isomorphisms, for instance over
CW bases (`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`). That theorem is stated
for spaces and ground rings in `Type`. With the identifications of this file,
`rowFiniteMorseDirectCocycle` is the continuation cocycle it takes for the DG Morse direct map,
between the Morse Brown models (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`) of `S₀` and
`S₁`. So that theorem applies to the DG Morse direct map in `Type` once such a homotopy is given
and the two fibration comparisons are quasi-isomorphisms.

The statements take the manifolds, the target spaces and the ground ring in one universe, as the
direct maps of Brown models do.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.rowFiniteMorseDirectCocycle`: the continuation cocycle of the
  direct map, as a row-finite continuation cocycle from `C_*(Ωg) ∘ m₀` to `m₁`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexRowFiniteDirectHom`: the direct map out of a DG
  Morse complex along any row-finite continuation cocycle out of `C_*(Ωg) ∘ m₀`, for instance to the
  cocycle of a Brown model of a space that is not a manifold.
* `TauCeti.IsAdaptedPseudoGradient.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso`: its
  kernel in homology is that of the direct map of the row-finite continuation cocycle.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom`:
  the DG Morse direct map is the direct map of `rowFiniteMorseDirectCocycle`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom`:
  the same with a coefficient morphism.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexRowFiniteDirectHom_rowFiniteMorseDirectCocycle`:
  along `rowFiniteMorseDirectCocycle`, the direct map out of the DG Morse complex is the DG Morse
  direct map.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexRowFiniteDirectHom_naturality`: the direct map
  out of the DG Morse complex is natural in the coefficients.
* `homologyMap_dgMorseComplexRowFiniteDirectHom`,
  `homologyMap_dgMorseComplexRowFiniteDirectHom_naturality` and
  `homologyMap_dgMorseComplexRowFiniteDirectHom_rowFiniteMorseDirectCocycle` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): the direct map out of the DG Morse complex in homology.
* `homologyMap_dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom` and
  `homologyMap_dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): the same in homology.
* `dgMorseComplexDirectMap_fibrationLocalSystemSquareMap_twistedCochainComplexIsoToRowFinite_hom`
  (in the namespace `TauCeti.IsAdaptedPseudoGradient`): with the fibre-chain coefficients of a
  commutative square, it is the direct map of the square.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7 (Theorem 7.2.1).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type u} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The direct map out of a DG Morse complex along a row-finite continuation cocycle**: for a
based map `g : (Y₀, x₀) → (Y, y₀)` and a row-finite continuation cocycle `ψ` from the image
`C_*(Ωg) ∘ m₀` of the Barraud–Cornea cocycle `m₀` of `S₀` to a row-finite twisting cocycle `m` over
the loop chains of `(Y, y₀)`, the cochain map from the DG Morse complex of `S₀` with coefficients in
the pullback `g^* 𝓕` to the twisted complex of `m` with coefficients in `𝓕`. It identifies the DG
Morse complex with the row-finite twisted complex of `m₀` and applies the direct map of `ψ`
(`RowFiniteContinuationCocycle.directMap`). The target `(Y, y₀)` need not be a manifold or carry a
Morse function: `m` may be the cocycle of any Brown model of it. -/
def dgMorseComplexRowFiniteDirectHom {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      m.coefficientCochainComplex 𝓕.isDGRightModule :=
  ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
    ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom ≫ ψ.directMap 𝓕

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The direct map out of a DG Morse complex along a row-finite continuation cocycle `ψ` is the
identification with the row-finite twisted complex followed by the direct map of `ψ`. -/
@[reassoc]
theorem dgMorseComplexRowFiniteDirectHom_def {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕 =
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom ≫ ψ.directMap 𝓕 :=
  (rfl)

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The direct map out of a DG Morse complex along a row-finite continuation cocycle `ψ`, in
homology: the homology form of `dgMorseComplexRowFiniteDirectHom_def`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexRowFiniteDirectHom {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕) n =
      HomologicalComplex.homologyMap ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀
          S₀).twistedCochainComplexIsoToRowFinite
            ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom n ≫
        HomologicalComplex.homologyMap (ψ.directMap 𝓕) n :=
  -- The source is stated through `dgMorseComplex` on the left and through the twisted complex it
  -- unfolds to on the right, so the equation is pasted.
  (congrArg (HomologicalComplex.homologyMap · n)
    (hX₀.dgMorseComplexRowFiniteDirectHom_def hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕)).trans
      (HomologicalComplex.homologyMap_comp _ _ n)

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **Naturality of the direct map out of a DG Morse complex in the coefficients**: for a morphism
`α : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, the direct map along a row-finite continuation
cocycle `ψ` commutes with the map of DG Morse complexes induced by `g^* α` and with the coefficient
map of `α` on the twisted complex of `m`. -/
@[reassoc]
theorem dgMorseComplexRowFiniteDirectHom_naturality {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (α : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullback R g hg).map α) ≫
        hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓖 =
      hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕 ≫
        m.coefficientCochainComplexMap _ _ α := by
  rw [dgMorseComplexFunctor_map, dgMorseComplexRowFiniteDirectHom_def,
    dgMorseComplexRowFiniteDirectHom_def]
  -- Move the identification with the row-finite complex past the coefficient map, then use the
  -- naturality of the direct map of `ψ`. The composites are stated through `dgMorseComplex`, and
  -- the two squares through the twisted complex it is by definition (`dgMorseComplex_def`), so
  -- `rw` cannot rewrite with the squares and they are pasted as terms.
  exact ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀
      S₀).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap_assoc
    ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
    ((DGLocalSystem.pullback R g hg).obj 𝓖).isDGRightModule
    ((DGLocalSystem.pullback R g hg).map α) (ψ.directMap 𝓖)).symm.trans
    ((whisker_eq _ (ψ.coefficientCochainComplexMap_pullback_map_comp_directMap α)).trans
      (Category.assoc _ _ _).symm)

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **Naturality of the direct map out of a DG Morse complex in the coefficients, in homology**: the
homology form of `dgMorseComplexRowFiniteDirectHom_naturality`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexRowFiniteDirectHom_naturality {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (α : 𝓕 ⟶ 𝓖) (n : ℤ) :
    HomologicalComplex.homologyMap ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullback R g hg).map α)) n ≫
        HomologicalComplex.homologyMap
          (hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓖) n =
      HomologicalComplex.homologyMap
          (hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕) n ≫
        HomologicalComplex.homologyMap (m.coefficientCochainComplexMap _ _ α) n :=
  -- The objects are stated partly through `dgMorseComplex` and partly through the twisted complex
  -- it is by definition (`dgMorseComplex_def`), so `rw` cannot apply `homologyMap_comp` and the
  -- equation is pasted.
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (hX₀.dgMorseComplexRowFiniteDirectHom_naturality hf₀ hc₀ hdense₀ hθ₀ g hg ψ α)).trans
        (HomologicalComplex.homologyMap_comp _ _ n))

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The kernel of the direct map out of a DG Morse complex** along a row-finite continuation
cocycle `ψ`, in homology, is that of the direct map of `ψ`, through the identification of the DG
Morse complex with the row-finite twisted complex of its Barraud–Cornea cocycle. -/
def kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    Limits.kernel (HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕) n) ≅
      Limits.kernel (HomologicalComplex.homologyMap (ψ.directMap 𝓕) n) :=
  Limits.kernel.mapIso _ _
    (HomologicalComplex.homologyMapIso ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀
      S₀).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule) n) (Iso.refl _)
    ((Category.comp_id _).trans
      (hX₀.homologyMap_dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕 n))

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The identification of the kernels of the direct maps is compatible with their inclusions into
the homology of the DG Morse complex and of the row-finite twisted complex. -/
@[reassoc]
theorem kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso_hom_ι {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    (hX₀.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕
        n).hom ≫ Limits.kernel.ι _ =
      Limits.kernel.ι _ ≫ HomologicalComplex.homologyMap ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀
        hc₀ S₀).twistedCochainComplexIsoToRowFinite
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom n :=
  Limits.kernel.lift_ι _ _ _

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The inverse of the identification of the kernels of the direct maps is compatible with their
inclusions into the homology of the row-finite twisted complex and of the DG Morse complex. -/
@[reassoc]
theorem kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso_inv_ι {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    (hX₀.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕
        n).inv ≫ Limits.kernel.ι _ =
      Limits.kernel.ι _ ≫ HomologicalComplex.homologyMap ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀
        hc₀ S₀).twistedCochainComplexIsoToRowFinite
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).inv n :=
  Limits.kernel.lift_ι _ _ _

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- If the direct map of a row-finite continuation cocycle `ψ` kills a class `z` with `r • z ≠ 0`,
then so does the direct map of `ψ` out of the DG Morse complex. -/
theorem exists_homologyMap_dgMorseComplexRowFiniteDirectHom_eq_zero_and_smul_ne_zero
    {P : Type u} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (r : R) (n : ℤ)
    (h : ∃ z, (HomologicalComplex.homologyMap (ψ.directMap 𝓕) n).hom z = 0 ∧ r • z ≠ 0) :
    ∃ z, (HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg ψ 𝓕) n).hom z = 0 ∧
      r • z ≠ 0 := by
  obtain ⟨z, hz, hrz⟩ := h
  let I := (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
    ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
  let e := (HomologicalComplex.homologyMapIso I n).toLinearEquiv
  refine ⟨e.symm z, ?_, fun h0 ↦ hrz ?_⟩
  · have h1 : (HomologicalComplex.homologyMap I.hom n ≫
        HomologicalComplex.homologyMap (ψ.directMap 𝓕) n).hom (e.symm z) = 0 := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← HomologicalComplex.homologyMapIso_hom,
        ← Iso.toLinearEquiv_apply, e.apply_symm_apply]
      exact hz
    rw [homologyMap_dgMorseComplexRowFiniteDirectHom]
    -- The DG Morse complex is the twisted complex of `I` by definition (`dgMorseComplex_def`).
    exact h1
  · exact (e.symm.map_eq_zero_iff).1 ((e.symm.map_smul r z).trans h0)

/-- **The continuation cocycle of the direct map, in row-finite form**: the row-finite form of
`morseDirectCocycle` (`ContinuationCocycle.toRowFiniteOfMap`), as a row-finite continuation cocycle
out of the image `C_*(Ωg) ∘ m₀` of the Barraud–Cornea cocycle `m₀` of `S₀` for `θ₀`, which is the
Barraud–Cornea cocycle for `g ∘ θ₀` (`map_loopChainMap_barraudCorneaCocycle`), to the
Barraud–Cornea cocycle of `S₁` for `θ`. Its source is the form that direct maps of row-finite
cocycles, such as those of Brown models, take. -/
def rowFiniteMorseDirectCocycle :
    RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map (loopChainMap R g hg))
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite :=
  (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T).toRowFiniteOfMap (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ g hg hc₀ S₀)

/-- The entries of the row-finite continuation cocycle of the direct map are those of the
continuation cocycle of the direct map. -/
@[simp]
theorem rowFiniteMorseDirectCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν x z =
      (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).ν x z := by
  rw [rowFiniteMorseDirectCocycle, ContinuationCocycle.toRowFiniteOfMap_ν,
    ContinuationCocycle.toRowFinite_ν]

open TwistingCocycle in
/-- The isomorphism with pulled-back coefficients, the identification with the row-finite twisted
complex and the continuation map of the row-finite form of `morseDirectCocycle` compose to the
identification with the row-finite twisted complex followed by the direct map of
`rowFiniteMorseDirectCocycle`. -/
private theorem dgMorseComplexPullbackIso_hom_comp_continuationHom_toRowFinite
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
        ((hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := g.comp θ₀)
          (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀).twistedCochainComplexIsoToRowFinite
            𝓕.isDGRightModule).hom ≫
        (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).toRowFinite.continuationHom 𝓕.isDGRightModule =
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom ≫
        (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T).directMap 𝓕 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  refine ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite
    |>.coefficientCochainComplexXEquiv 𝓕.isDGRightModule n).injective (Subtype.ext ?_)
  -- Both sides are coefficient maps of the same rows, applied to the coefficients of `a` read
  -- in `𝓕`.
  refine (RowFiniteContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule n
    ((((hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := g.comp θ₀)
      (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀).twistedCochainComplexIsoToRowFinite
        𝓕.isDGRightModule).hom.f n).hom
      (((hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom.f n).hom a))).trans
    (Eq.trans ?_ (RowFiniteContinuationCocycle.directMap_f_apply _ 𝓕 n
      ((((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom.f n).hom a)).symm)
  have hiso :=
    coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply
      (m := hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := g.comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀) 𝓕.isDGRightModule n
      (((hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom.f n).hom a)
  have hiso₀ :=
    coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply
      (m := hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀)
      ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule n a
  rw [RowFiniteContinuationCocycle.coefficientMap_eq_of_ν_eq
      (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T)
      (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).toRowFinite (ContinuationCocycle.toRowFiniteOfMap_ν _ _), hiso, hiso₀,
    twistedCochainComplexXEquiv_dgMorseComplexPullbackIso_hom_f]
  congr 1
  ext x
  simp

/-- **The DG Morse direct map is a direct map of row-finite cocycles**: under the identifications
of the DG Morse complexes of `M` and `M'` with the row-finite twisted complexes of their
Barraud–Cornea cocycles, the direct map with coefficients in `g^* 𝓕` and `𝓕` is the direct map
`RowFiniteContinuationCocycle.directMap` of `rowFiniteMorseDirectCocycle`. -/
@[reassoc]
theorem dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 ≫
      ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).twistedCochainComplexIsoToRowFinite
        𝓕.isDGRightModule).hom =
    ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom ≫
      (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).directMap 𝓕 := by
  -- The objects of the factors below are stated partly through `dgMorseComplex` and partly
  -- through the twisted complexes it unfolds to, so `rw` and `simp` cannot rewrite across them,
  -- and the squares are pasted as terms. The direct map is the pulled-back coefficient
  -- isomorphism followed by the continuation map of `morseDirectCocycle`, which the
  -- identification with the row-finite complexes carries to the continuation map of its row-finite
  -- form (`hA`), and that composite is the direct map of `rowFiniteMorseDirectCocycle` (`hP`).
  have hA := ContinuationCocycle.continuationHom_twistedCochainComplexIsoToRowFinite_hom
    𝓕.isDGRightModule (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
      hθ g hg H Tm T)
  have hP := hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom_toRowFinite φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕
  rw [dgMorseComplexDirectHom_eq_comp_continuationHom]
  exact (Category.assoc (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom
    ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).continuationHom 𝓕.isDGRightModule)
    ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).twistedCochainComplexIsoToRowFinite
      𝓕.isDGRightModule).hom).trans
      ((whisker_eq (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom hA).trans hP)

/-- **The direct map out of the DG Morse complex along the cocycle of the direct map**: along
`rowFiniteMorseDirectCocycle`, the direct map out of the DG Morse complex of `M` is the DG Morse
direct map followed by the identification of the DG Morse complex of `M'` with the row-finite
twisted complex of its Barraud–Cornea cocycle. -/
@[reassoc]
theorem dgMorseComplexRowFiniteDirectHom_rowFiniteMorseDirectCocycle
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg
        (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T) 𝓕 =
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T 𝓕 ≫
        ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).twistedCochainComplexIsoToRowFinite
          𝓕.isDGRightModule).hom := by
  rw [dgMorseComplexRowFiniteDirectHom_def,
    dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom]

/-- **The direct map out of the DG Morse complex along the cocycle of the direct map, in homology**:
the homology form of `dgMorseComplexRowFiniteDirectHom_rowFiniteMorseDirectCocycle`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexRowFiniteDirectHom_rowFiniteMorseDirectCocycle
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    HomologicalComplex.homologyMap (hX₀.dgMorseComplexRowFiniteDirectHom hf₀ hc₀ hdense₀ hθ₀ g hg
        (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T) 𝓕) n =
      HomologicalComplex.homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕) n ≫
        HomologicalComplex.homologyMap ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁
          S₁).twistedCochainComplexIsoToRowFinite 𝓕.isDGRightModule).hom n :=
  -- The objects are stated partly through `dgMorseComplex` and partly through the twisted complex
  -- it is by definition (`dgMorseComplex_def`), so `rw` cannot apply `homologyMap_comp` and the
  -- equation is pasted.
  (congrArg (HomologicalComplex.homologyMap · n)
    (hX₀.dgMorseComplexRowFiniteDirectHom_rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕)).trans (HomologicalComplex.homologyMap_comp _ _ n)

/-- **The DG Morse direct map in homology is a direct map of row-finite cocycles**: the homology
form of `dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    HomologicalComplex.homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕) n ≫
      HomologicalComplex.homologyMap ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁
        S₁).twistedCochainComplexIsoToRowFinite 𝓕.isDGRightModule).hom n =
    HomologicalComplex.homologyMap ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀
        S₀).twistedCochainComplexIsoToRowFinite
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom n ≫
      HomologicalComplex.homologyMap ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).directMap 𝓕) n :=
  -- As in the chain-level statement, the objects differ in form, so the equation is pasted.
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (hX₀.dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕)).trans
      (HomologicalComplex.homologyMap_comp _ _ n))

/-- **The DG Morse direct map with a coefficient morphism is a direct map of row-finite cocycles**:
for a morphism `α : 𝓖 ⟶ g^* 𝓕` of DG local systems on `(Y₀, x₀)`, under the identifications of
the DG Morse complexes with the row-finite twisted complexes, the direct map with coefficient
morphism `α` is the map induced by `α` followed by the direct map of
`rowFiniteMorseDirectCocycle`. -/
@[reassoc]
theorem dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom
    {𝓖 : DGLocalSystem.{uM} Y₀ x₀ R} {𝓕 : DGLocalSystem.{uM} Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α ≫
      ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).twistedCochainComplexIsoToRowFinite
        𝓕.isDGRightModule).hom =
    ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
        𝓖.isDGRightModule).hom ≫
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.coefficientCochainComplexMap
        _ _ α ≫
      (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).directMap 𝓕 := by
  have hN := (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀)
    |>.twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
      𝓖.isDGRightModule ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule α
  have hD := hX₀.dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕
  rw [dgMorseComplexDirectMap_def, dgMorseComplexFunctor_map]
  -- The objects of the direct map are stated through `dgMorseComplex`, those of the identifications
  -- through the twisted complexes it unfolds to, so the squares `hD` and `hN` are pasted as terms.
  exact (Category.assoc _ _ _).trans ((whisker_eq _ hD).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker hN.symm _).trans (Category.assoc _ _ _))))

/-- **The DG Morse direct map with a coefficient morphism, in homology, is a direct map of
row-finite cocycles**: the homology form of
`dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom
    {𝓖 : DGLocalSystem.{uM} Y₀ x₀ R} {𝓕 : DGLocalSystem.{uM} Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) (n : ℤ) :
    HomologicalComplex.homologyMap (hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T α) n ≫
      HomologicalComplex.homologyMap ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁
        S₁).twistedCochainComplexIsoToRowFinite 𝓕.isDGRightModule).hom n =
    HomologicalComplex.homologyMap ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀
        S₀).twistedCochainComplexIsoToRowFinite 𝓖.isDGRightModule).hom n ≫
      HomologicalComplex.homologyMap ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀
        S₀).toRowFinite.coefficientCochainComplexMap _ _ α) n ≫
      HomologicalComplex.homologyMap ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).directMap 𝓕) n :=
  -- As in the chain-level statement, the objects differ in form, so the equation is pasted.
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (hX₀.dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T α)).trans
      ((HomologicalComplex.homologyMap_comp _ _ n).trans
        (whisker_eq _ (HomologicalComplex.homologyMap_comp _ _ n))))

/-- **The DG Morse direct map of a square of fibrations is the direct map of the square**: for a
commutative square `p' ∘ k = g ∘ p` of maps `p : Z → Y₀` and `p' : Z' → Y`, under the
identifications of the DG Morse complexes with the row-finite twisted complexes, the direct map
with the coefficient morphism `C_*(F'_p) → g^* C_*(F'_{p'})` induced by the square
(`fibrationLocalSystemSquareMap`) is the direct map of the square
`RowFiniteContinuationCocycle.fibrationDirectMap` of `rowFiniteMorseDirectCocycle`. -/
@[reassoc]
theorem
    dgMorseComplexDirectMap_fibrationLocalSystemSquareMap_twistedCochainComplexIsoToRowFinite_hom
    {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)} {p' : C(Z', Y)}
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T (fibrationLocalSystemSquareMap R k g hsq hg) ≫
      ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).twistedCochainComplexIsoToRowFinite
        (fibrationLocalSystem R p' y₀).isDGRightModule).hom =
    ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexIsoToRowFinite
        (fibrationLocalSystem R p x₀).isDGRightModule).hom ≫
      (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).fibrationDirectMap k hsq := by
  rw [RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap]
  exact hX₀.dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T (fibrationLocalSystemSquareMap R k g hsq hg)

end IsAdaptedPseudoGradient

end TauCeti
