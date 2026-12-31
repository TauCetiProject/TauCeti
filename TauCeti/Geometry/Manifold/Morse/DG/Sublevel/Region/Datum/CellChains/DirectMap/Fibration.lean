/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.HomotopyPullback
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

/-!
# Direct maps are maps of total spaces, over every commutative ring

Let `W₀` and `W₁` be regions of closed manifolds with maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, with DG
Morse data `D₀` and `D₁` over a commutative ring `k` and cell chains `Γ₀` and `Γ₁`. A map `W₀ → W₁`
over `Y`, up to a continuous family of Moore paths, induces the direct map
`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap` of DG Morse homology. This file computes
it for coefficients in the DG local system of a map `p : Z → Y`, the chains on the homotopy fibre
of `p`. No condition on `k` is needed, so this includes `k = ℤ`.

If `W₀` and `W₁` are sublevel regions and `p` is a Serre fibration, the DG Morse homology of `Dᵢ` is
the homology of the pullback `Wᵢ ×_Y Z` of `p` along the given map `φᵢ`, the total space of the
pulled-back fibration (`TauCeti.DGMorseRegionDatum.CellChains.pullbackHomologyIso`), and for a map
`g : W₀ → W₁` with `φ₁ ∘ g = φ₀` the square

```
HM_n(W₀; C_*(F)) ----direct map----> HM_n(W₁; C_*(F))
       |                                    |
       ≅                                    ≅
       v                                    v
 H_n(W₀ ×_Y Z) ------(g × 1)_*------> H_n(W₁ ×_Y Z)
```

commutes (`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_pullbackHomologyIso_hom`).
In general, for every map `p` and every map over `Y` up to Moore paths, the direct map corresponds
under the fibration comparisons to the map of homotopy pullbacks which appends the paths
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_fibrationHomologyMap`). In particular
it commutes with the maps to the homology of the total space `Z` itself
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_totalSpaceHomologyMap`).

## Outline of the proof

The fibration comparison of `D₁` pairs a coefficient with the evaluated chains of the Latour cells.
The direct map is induced by a direct cocycle, which covers up to homotopy the push-forward of the
evaluated chains of `D₀` to those of `D₁`. Homotopic families of chains have the same pairing in
homology, and the pairing with the pushed-forward chains is the pairing with the chains of `D₀`
followed by the map of homotopy pullbacks
(`TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift.homologyMap_continuationHom_appendFromMap`).
Only the lifting property of the direct cocycle is used, and no spaces of continuation
trajectories.

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `totalSpaceHomologyMap`: the map from the DG Morse homology with coefficients in the DG local
  system of `p : Z → Y` to the homology of `Z`.
* `pullbackHomologyIso`: for a Serre fibration `p`, the isomorphism of the DG Morse homology with
  the homology of the pullback of `p` along the given map `φ : W → Y`.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `IsDirectCocycle.homologyMap_continuationHom_fibrationHomologyMap`: every direct cocycle induces
  the map of homotopy pullbacks.
* `directHomologyMap_app_fibrationHomologyMap`: so does the direct map in homology.
* `directHomologyMap_app_totalSpaceHomologyMap`: direct maps are compatible with the maps to the
  homology of `Z`.
* `directHomologyMap_app_pullbackHomologyIso_hom`: the direct map of a map `g` over `Y` is the map
  `g × 1` of the total spaces of the pulled-back fibrations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 (Theorem 7.2.1)
  and 9.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum.CellChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains}
  {Z : Type} [TopologicalSpace Z]

/-! ### Maps in cubical homology -/

section CubicalHomology

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (n : ℕ)

private theorem homologyMap_map_comp (f : C(A, B)) (g : C(B, C)) :
    homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom f)) n ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom g)) n =
      homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom (g.comp f))) n := by
  rw [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]

/-- Following the reversed tracks of a homotopy induces an isomorphism on the homology of the
homotopy pullbacks. -/
private theorem isIso_homologyMap_pullbackMap_ofTrack_symm {φ θ : C(A, Y)} (H : φ.Homotopy θ)
    (p : C(Z, Y)) :
    IsIso (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom ((MooreOverMap.ofTrack H.symm).pullbackMap p))) n) := by
  have h := MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H.symm
  rw [ContinuousMap.Homotopy.symm_symm] at h
  have := (MooreOverMap.pullbackHomotopyEquiv _ _ h
    (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H)
      p).quasiIso_normalizedCubicalChainComplex_map (k := k)
  rw [MooreOverMap.pullbackHomotopyEquiv_toFun] at this
  infer_instance

/-- The pullback of a Serre fibration has the homology of the homotopy pullback. -/
private theorem isIso_homologyMap_incl {p : C(Z, Y)}
    (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (φ : C(A, Y)) :
    IsIso (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl p φ))) n) := by
  have := (MooreReplacementPullback.isWeakHomotopyEquivalence_incl hp
    φ).quasiIso_normalizedCubicalChainComplex_map (k := k)
  infer_instance

end CubicalHomology

/-! ### Direct maps and maps of homotopy pullbacks -/

section Square

variable {f : MooreOverMap D₀.eval D₁.eval} {ν : ContinuationCocycle D₀.cocycle D₁.cocycle}

/-- The fibration comparison of a DG Morse datum as a cochain map: the pairing with the evaluated
chains. -/
private def comparisonHom {W : Set M} [DecidablePred (· ∈ W)] {φ : C(W, Y)}
    {D : DGMorseRegionDatum E φ y₀ k} (Γ : D.CellChains) (p : C(Z, Y)) :
    D.cocycle.twistedCochainComplex _ (fibrationLocalSystem k p y₀).isDGRightModule ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreReplacementPullback p D.eval))).extend
        ComplexShape.embeddingDownNat :=
  (D.cocycle.twistedCochainComplexIsoToRowFinite
      (fibrationLocalSystem k p y₀).isDGRightModule).hom ≫
    coefficientPairingCochainMap (K := Unit) _ Γ.evaluatedChain_mem
      Γ.linearCombination_evaluatedChain (MooreReplacementPullback.appendFromMap_op_smul (p := p))

private theorem fibrationHomologyMap_eq {W : Set M} [DecidablePred (· ∈ W)] {φ : C(W, Y)}
    {D : DGMorseRegionDatum E φ y₀ k} (Γ : D.CellChains) (p : C(Z, Y)) (n : ℕ) :
    Γ.fibrationHomologyMap p n = homologyMap (Γ.comparisonHom p) (-n) ≫
      (((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom := by
  rw [fibrationHomologyMap_def,
    IsAdaptedPseudoGradient.dgMorseRegionFibrationHomologyMap_def,
    IsAdaptedPseudoGradient.dgMorseRegionFibrationHom_def, comparisonHom]
  simp only [evaluatedChain_def]
  rfl

/-- A direct cocycle, followed by the comparison of `D₁`, and the comparison of `D₀`, followed by
the map of homotopy pullbacks, induce the same map in homology. -/
private theorem IsDirectCocycle.homologyMap_continuationHom_comp_comparisonHom
    (h : Γ₀.IsDirectCocycle Γ₁ f ν) (p : C(Z, Y)) (i : ℤ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem k p y₀).isDGRightModule ≫
        Γ₁.comparisonHom p) i =
      homologyMap (Γ₀.comparisonHom p ≫ extendMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (f.pullbackMap p))) ComplexShape.embeddingDownNat) i := by
  have key := (isDirectCocycle_iff.1 h).homologyMap_continuationHom_appendFromMap
    Γ₀.evaluatedChain_mem Γ₀.linearCombination_evaluatedChain Γ₁.evaluatedChain_mem
    Γ₁.linearCombination_evaluatedChain p i
  rw [comparisonHom, comparisonHom,
    ContinuationCocycle.continuationHom_twistedCochainComplexIsoToRowFinite_hom_assoc,
    Category.assoc]
  exact (homologyMap_comp _ _ _).trans <| (whisker_eq _ key).trans (homologyMap_comp _ _ _).symm

/-- **Direct cocycles induce the maps of homotopy pullbacks.** Let `ν` be a direct cocycle for a map
`f` over `Y` between the evaluation maps of `D₀` and `D₁`. Under the fibration comparisons, the map
which `ν` induces on DG Morse homology in degree `-n`, with coefficients in the DG local system of a
map `p : Z → Y`, corresponds to the map `(w, (z, γ)) ↦ (f w, (z, γ ⋆ τ w))` on the `n`-th homology
of the homotopy pullbacks, where `τ w` are the paths of `f`. -/
theorem IsDirectCocycle.homologyMap_continuationHom_fibrationHomologyMap
    (h : Γ₀.IsDirectCocycle Γ₁ f ν) (p : C(Z, Y)) (n : ℕ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem k p y₀).isDGRightModule) (-n) ≫
        Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (f.pullbackMap p))) n := by
  have hnat := (homologyMap_comp _ _ _).symm.trans <|
    (h.homologyMap_continuationHom_comp_comparisonHom p (-n)).trans (homologyMap_comp _ _ _)
  rw [fibrationHomologyMap_eq, fibrationHomologyMap_eq]
  -- The source of the comparison is written as a DG Morse complex in the statement and as a twisted
  -- complex in `hnat`, which agree by `complexFunctor_eq_twistedCochainComplexFunctor`, proved by
  -- `rfl`, so the squares are pasted as terms.
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker hnat _).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ (extendHomologyIso_hom_naturality _ _ _)).trans
      (Category.assoc _ _ _).symm

end Square

variable (h₁ : D₁.IsSublevelRegion) (j : MooreOverMap φ₀ φ₁) (p : C(Z, Y)) (n : ℕ)

/-- **The direct map is the map of homotopy pullbacks**, over every commutative ring. Under the
fibration comparisons, the direct map of a map `j` over `Y` on DG Morse homology in degree `-n`,
with coefficients in the DG local system of a map `p : Z → Y`, corresponds to the map which `j`
induces on the `n`-th homology of the homotopy pullbacks of `p` and the evaluation maps. -/
@[reassoc]
theorem directHomologyMap_app_fibrationHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((evalOverMap D₀ D₁ j).pullbackMap p))) n := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  rw [hν.directHomologyMap_app h₁]
  exact hν.homologyMap_continuationHom_fibrationHomologyMap p n

/-! ### The map to the homology of the total space -/

section TotalSpace

variable {W : Set M} [DecidablePred (· ∈ W)] {φ : C(W, Y)} {D : DGMorseRegionDatum E φ y₀ k}
  (Γ : D.CellChains) (p : C(Z, Y)) (n : ℕ)

/-- **The map from DG Morse homology to the homology of the total space**: for a map `p : Z → Y`,
the fibration comparison from the DG Morse homology in degree `-n`, with coefficients in the DG
local system of `p`, to the homology of the homotopy pullback of `p`, followed by the projection to
`Z`. -/
def totalSpaceHomologyMap :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology n :=
  Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
    ((MooreReplacement.proj p).comp
      (ContinuousMap.pullbackSnd D.eval (MooreReplacement.endpoint p))))) n

/-- The map to the homology of the total space is the fibration comparison followed by the
projection. -/
theorem totalSpaceHomologyMap_def :
    Γ.totalSpaceHomologyMap p n =
      Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
        ((MooreReplacement.proj p).comp
          (ContinuousMap.pullbackSnd D.eval (MooreReplacement.endpoint p))))) n :=
  (rfl)

/-- **Naturality in maps over `Y`** of the map to the homology of the total space: for a map
`l : Z → Z'` over `Y`, the map of DG Morse homology induced by the morphism of DG local systems of
`l` corresponds to the map which `l` induces on homology. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_totalSpaceHomologyMap {Z' : Type} [TopologicalSpace Z']
    {p : C(Z, Y)} {q : C(Z', Y)} (l : C(Z, Z')) (hl : q.comp l = p) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        Γ.totalSpaceHomologyMap q n =
      Γ.totalSpaceHomologyMap p n ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  have h : ((MooreReplacement.proj q).comp (ContinuousMap.pullbackSnd D.eval
      (MooreReplacement.endpoint q))).comp (MooreReplacementPullback.mapOver D.eval l hl) =
      l.comp ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd D.eval (MooreReplacement.endpoint p))) :=
    ContinuousMap.ext fun y ↦ by simp
  rw [totalSpaceHomologyMap_def, totalSpaceHomologyMap_def,
    homologyMap_complexFunctor_map_fibrationHomologyMap_assoc, Category.assoc, homologyMap_map_comp,
    homologyMap_map_comp, h]

/-- **The fibration theorem over a sublevel region weakly equivalent to `Y`.** If `φ : W → Y` is a
weak homotopy equivalence, for instance the identity of a closed manifold, the map from DG Morse
homology with coefficients in the DG local system of `p : Z → Y` to the homology of `Z` is an
isomorphism, for every map `p` and over every commutative ring. -/
theorem isIso_totalSpaceHomologyMap (hD : D.IsSublevelRegion) (hφ : φ.IsWeakHomotopyEquivalence) :
    IsIso (Γ.totalSpaceHomologyMap p n) := by
  have heval : D.eval.IsWeakHomotopyEquivalence := hφ.of_homotopic ⟨D.evalHomotopy⟩
  have hsnd : (ContinuousMap.pullbackSnd D.eval
      (MooreReplacement.endpoint p)).IsWeakHomotopyEquivalence := by
    convert TopCat.isWeakHomotopyEquivalence_pullbackSnd (g := _root_.TopCat.ofHom D.eval)
      (MooreReplacement.mem_serreFibrations_endpoint p) heval using 1
    exact ContinuousMap.ext (congrFun (ContinuousMap.coe_pullbackSnd _ _))
  have := ((MooreReplacement.isWeakHomotopyEquivalence_proj p).comp
    hsnd).quasiIso_normalizedCubicalChainComplex_map (k := k)
  have := Γ.isIso_fibrationHomologyMap hD p n
  rw [totalSpaceHomologyMap_def]
  infer_instance

end TotalSpace

/-- **Direct maps are compatible with the maps to the homology of the total space** of a map
`p : Z → Y`. -/
@[reassoc (attr := simp)]
theorem directHomologyMap_app_totalSpaceHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.totalSpaceHomologyMap p n = Γ₀.totalSpaceHomologyMap p n := by
  rw [totalSpaceHomologyMap_def, totalSpaceHomologyMap_def,
    directHomologyMap_app_fibrationHomologyMap_assoc, homologyMap_map_comp,
    MooreOverMap.proj_comp_pullbackSnd_comp_pullbackMap]

/-! ### Serre fibrations: direct maps are maps of pulled-back total spaces -/

section Serre

variable {W : Set M} [DecidablePred (· ∈ W)] {φ : C(W, Y)} {D : DGMorseRegionDatum E φ y₀ k}
  (Γ : D.CellChains) {p : C(Z, Y)}

/-- **The DG Morse homology with coefficients in a Serre fibration is the homology of the total
space of the pulled-back fibration**, over every commutative ring. For a sublevel region `W` with a
map `φ : W → Y` and a Serre fibration `p : Z → Y`, this is the isomorphism from the DG Morse
homology in degree `-n`, with coefficients in the DG local system of `p`, to `H_n(W ×_Y Z)`. It is
determined by the fibration comparison (`pullbackHomologyIso_hom_comp_homologyMap_incl`). -/
def pullbackHomologyIso (hD : D.IsSublevelRegion)
    (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of (Function.Pullback ⇑φ ⇑p))).homology n :=
  Γ.fibrationHomologyIso hD p n ≪≫
    @asIso _ _ _ _ (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom ((MooreOverMap.ofTrack D.evalHomotopy.symm).pullbackMap p))) n)
        (isIso_homologyMap_pullbackMap_ofTrack_symm n D.evalHomotopy p) ≪≫
    (@asIso _ _ _ _ (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl p φ))) n) (isIso_homologyMap_incl n hp φ)).symm

variable (hD : D.IsSublevelRegion) (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (n : ℕ)

/-- The isomorphism with the homology of the pulled-back total space, followed by the inclusion of
the pullback in the homotopy pullback, is the fibration comparison followed by the map which the
homotopy from the evaluation map to `φ` induces. -/
@[reassoc]
theorem pullbackHomologyIso_hom_comp_homologyMap_incl :
    (Γ.pullbackHomologyIso hD hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (MooreReplacementPullback.incl p φ))) n =
      Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((MooreOverMap.ofTrack D.evalHomotopy.symm).pullbackMap p))) n := by
  have := isIso_homologyMap_incl (k := k) n hp φ
  simp [pullbackHomologyIso]

/-- The isomorphism with the homology of the pulled-back total space, followed by the projection to
`Z`, is the map to the homology of `Z`. -/
@[reassoc (attr := simp)]
theorem pullbackHomologyIso_hom_comp_homologyMap_pullbackSnd :
    (Γ.pullbackHomologyIso hD hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.pullbackSnd φ p))) n = Γ.totalSpaceHomologyMap p n := by
  rw [← MooreReplacementPullback.proj_comp_pullbackSnd_comp_incl, ← homologyMap_map_comp,
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc, homologyMap_map_comp,
    MooreOverMap.proj_comp_pullbackSnd_comp_pullbackMap, totalSpaceHomologyMap_def]

/-- **Naturality in maps of Serre fibrations over `Y`** of the isomorphism with the homology of the
pulled-back total space. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_pullbackHomologyIso_hom {Z' : Type} [TopologicalSpace Z']
    {q : C(Z', Y)} (hq : TopCat.serreFibrations (_root_.TopCat.ofHom q)) (l : C(Z, Z'))
    (hl : q.comp l = p) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        (Γ.pullbackHomologyIso hD hq n).hom =
      (Γ.pullbackHomologyIso hD hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.mapPullbackSnd ⇑φ l (congrArg (⇑) hl)))) n := by
  have := isIso_homologyMap_incl (k := k) n hq φ
  rw [← cancel_mono (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl q φ))) n), Category.assoc, Category.assoc,
    pullbackHomologyIso_hom_comp_homologyMap_incl,
    homologyMap_complexFunctor_map_fibrationHomologyMap_assoc, homologyMap_map_comp,
    homologyMap_map_comp, ← MooreReplacementPullback.mapOver_comp_incl l hl,
    ← homologyMap_map_comp n (MooreReplacementPullback.incl p φ),
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc, homologyMap_map_comp,
    MooreOverMap.mapOver_comp_pullbackMap]

/-- **The direct map of a map over `Y` up to Moore paths, for a Serre fibration.** Under the
isomorphisms with the homology of the pulled-back total spaces, followed by their inclusions in the
homotopy pullbacks, the direct map of `j` is the map of homotopy pullbacks which `j` induces. The
evaluation maps of the data do not appear. -/
@[reassoc]
theorem directHomologyMap_app_pullbackHomologyIso_hom_comp_homologyMap_incl
    (h₀ : D₀.IsSublevelRegion) :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        (Γ₁.pullbackHomologyIso h₁ hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom (MooreReplacementPullback.incl p φ₁))) n =
      (Γ₀.pullbackHomologyIso h₀ hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((j.pullbackMap p).comp (MooreReplacementPullback.incl p φ₀)))) n := by
  -- Following the homotopy of `D₁` forwards and backwards can be left out.
  have h : ((MooreOverMap.ofTrack D₁.evalHomotopy.symm).comp (evalOverMap D₀ D₁ j)).Homotopic
      (j.comp (.ofTrack D₀.evalHomotopy.symm)) := by
    simpa only [evalOverMap_def, MooreOverMap.comp_assoc, MooreOverMap.id_comp] using
      (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack D₁.evalHomotopy).comp_left
        (j.comp (.ofTrack D₀.evalHomotopy.symm))
  rw [pullbackHomologyIso_hom_comp_homologyMap_incl,
    directHomologyMap_app_fibrationHomologyMap_assoc, homologyMap_map_comp,
    ← MooreOverMap.pullbackMap_comp, TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
      (f := TopCat.ofHom _) (g := TopCat.ofHom _) (h.pullbackMap p).some n, ← homologyMap_map_comp,
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc, homologyMap_map_comp,
    MooreOverMap.pullbackMap_comp]

/-- **Direct maps are maps of total spaces**, over every commutative ring. Let `g : W₀ → W₁` be a
map of sublevel regions, `φ₁ : W₁ → Y` a map, `D₀` and `D₁` DG Morse data for `φ₁ ∘ g` and `φ₁`, and
`p : Z → Y` a Serre fibration. Under the isomorphisms of the DG Morse homologies with coefficients
in the DG local system of `p` with the homologies of the total spaces `W₀ ×_Y Z` and `W₁ ×_Y Z` of
the pulled-back fibrations, the direct map of `g` is the map induced by `(w, z) ↦ (g w, z)`. -/
@[reassoc]
theorem directHomologyMap_app_pullbackHomologyIso_hom {g : C(W₀, W₁)}
    {D₀ : DGMorseRegionDatum E (φ₁.comp g) y₀ k} (Γ₀ : D₀.CellChains) (h₀ : D₀.IsSublevelRegion) :
    (Γ₀.directHomologyMap Γ₁ h₁ (.ofComp g φ₁) (-n)).app (fibrationLocalSystem k p y₀) ≫
        (Γ₁.pullbackHomologyIso h₁ hp n).hom =
      (Γ₀.pullbackHomologyIso h₀ hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.mapPullbackFst g (φ₁.coe_comp g).symm p))) n := by
  have := isIso_homologyMap_incl (k := k) n hp φ₁
  rw [← cancel_mono (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl p φ₁))) n), Category.assoc, Category.assoc,
    directHomologyMap_app_pullbackHomologyIso_hom_comp_homologyMap_incl h₁ _ hp n h₀,
    homologyMap_map_comp, MooreOverMap.pullbackMap_ofComp_comp_incl]

end Serre

end TauCeti.DGMorseRegionDatum.CellChains
