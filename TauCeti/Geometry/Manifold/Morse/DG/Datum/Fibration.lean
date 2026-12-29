/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Datum.Umkehr
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Independence
import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace

/-!
# Direct maps between DG Morse data are maps of total spaces

Let `D` be a DG Morse datum (`TauCeti.DGMorseDatum`) of a closed manifold `M` with a weak homotopy
equivalence `p : M → Y` to a path-connected space, and coefficients in a ring `k` whose only unit is
`1`, such as `ZMod 2`. For every map `q : Z → Y`, the DG Morse homology of `D` with coefficients in
the chains `C_*(F'_q)` on the fibre of the Moore-path replacement of `q` is the homology of `Z`,

`H_n(M; C_*(F'_q)) ≅ H_n(Z)`.

This is the fibration theorem of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1). The
isomorphism of `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso` is built from a Brown
model whose cocycle is the Barraud–Cornea cocycle of `D`, and there are many of them. This file
shows that all of them give the same isomorphism
(`TauCeti.DGMorseDatum.fibrationHomologyIso_eq`), so the fibration isomorphism
(`TauCeti.DGMorseDatum.fibrationHomologyIso`) depends on the datum only.

It then proves the part of the theorem concerning direct maps. Let `D₀` and `D₁` be DG Morse data of
closed manifolds `M` and `M'`, `T` a continuation datum along a map `φ : M → M'`, and `g : Y₀ → Y` a
based map compatible with `φ` up to homotopy.

* For a commutative square `q' ∘ l = g ∘ q`, the direct map `φ_*` on DG Morse homology, precomposed
  with the map of coefficients `C_*(F'_q) → g^* C_*(F'_{q'})`, is `l_* : H_n(Z) → H_n(Z')`
  (`TauCeti.DGMorseDatum.ContinuationDatum.homologyMap_directHom_fibrationHomologyIso_hom`).
* If moreover `C_*(F'_q) → g^* C_*(F'_{q'})` is a quasi-isomorphism, the DG Morse homology of `M`
  with coefficients in `g^* C_*(F'_{q'})` is `H_n(Z)`, and the direct map itself is `l_*`
  (`TauCeti.DGMorseDatum.ContinuationDatum.homologyMap_directHom_squareFibrationHomologyIso_hom`).
  This applies to a Hurewicz fibration `q' : Z' → Y` and its base change `Z = Y₀ ×_Y Z'`, with `l`
  the projection.

The data are not required to be related to the chains on Latour cells which enter the proof: these
exist for every datum, and the choice does not matter because the fibration isomorphism depends on
the datum only. All the data exist for every continuous map `j : M → M'` of closed connected
manifolds and all Morse functions on `M` and `M'`
(`TauCeti.IsMorse.exists_homologyMap_directHom_fibrationHomologyIso_hom`).

## Main definitions

* `TauCeti.DGMorseDatum.fibrationHomologyIso`: the fibration isomorphism of a DG Morse datum.
* `TauCeti.DGMorseDatum.squareFibrationHomologyIso`: the isomorphism for pulled-back coefficients,
  as for the base change of a Hurewicz fibration.

## Main results

* `TauCeti.DGMorseDatum.fibrationHomologyIso_eq`: every Brown model with the Barraud–Cornea cocycle
  of the datum gives the fibration isomorphism of the datum.
* `TauCeti.DGMorseDatum.homologyMap_dgMorseComplexFunctor_map_fibrationHomologyIso_hom`: naturality
  in maps over `Y`.
* `ContinuationDatum.homologyMap_directHom_fibrationHomologyIso_hom` and
  `ContinuationDatum.homologyMap_directHom_squareFibrationHomologyIso_hom`, in the namespace
  `TauCeti.DGMorseDatum`: direct maps are maps of total spaces.
* `MapDatum.homologyMap_directHom_fibrationHomologyIso_hom` and
  `MapDatum.homologyMap_directHom_squareFibrationHomologyIso_hom`, in the namespace
  `TauCeti.DGMorseDatum`: the same for the direct map of a map datum.
* `TauCeti.IsMorse.exists_homologyMap_directHom_fibrationHomologyIso_hom`: the theorem for every
  continuous map between closed connected manifolds and all Morse functions.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

open IsAdaptedPseudoGradient

namespace DGMorseDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {k : Type} [CommRing k] [Subsingleton kˣ]

/-! ### The fibration isomorphism of a DG Morse datum -/

section FibrationHomologyIso

variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {p : C(M, Y)} {y₀ : Y}
  (D : DGMorseDatum E p y₀ k) (hp : p.IsWeakHomotopyEquivalence)
  {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]

/-- **The fibration isomorphism of a DG Morse datum** `D` of a closed manifold `M`, when `p : M → Y`
is a weak homotopy equivalence to a path-connected space. For a map `q : Z → Y`, the DG Morse
homology of `D` in degree `-n` with coefficients in the chains `C_*(F'_q)` on the fibre of the
Moore-path replacement of `q` is the cubical singular homology `H_n(Z)`. It is
`TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso` for any Brown model with the
Barraud–Cornea cocycle of `D` (`TauCeti.DGMorseDatum.fibrationHomologyIso_eq`). -/
def fibrationHomologyIso (q : C(Z, Y)) (n : ℕ) :
    (D.dgMorseComplexFunctor.obj (fibrationLocalSystem k q y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology n :=
  D.isAdapted.dgMorseFibrationHomologyIso D.isMorse D.subset_closure_range_level D.evalMap_eq
    D.level_ne (D.exists_brownModel_cocycle_eq hp Unit).choose_spec q n

/-- **The fibration isomorphism depends on the DG Morse datum only**: every Brown model `N` whose
cocycle is the Barraud–Cornea cocycle of the datum gives the same isomorphism. In particular it
does not depend on the chains of the Latour cells from which such a model is built
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`). -/
theorem fibrationHomologyIso_eq
    {N : BrownModel Y y₀ Unit k (criticalPoints 𝓘(ℝ, E) D.morseFunction)
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ)}
    (hN : N.cocycle = D.barraudCorneaCocycle.toRowFinite) (q : C(Z, Y)) (n : ℕ) :
    D.fibrationHomologyIso hp q n =
      D.isAdapted.dgMorseFibrationHomologyIso D.isMorse D.subset_closure_range_level D.evalMap_eq
        D.level_ne hN q n :=
  Iso.ext <| (D.isAdapted.dgMorseFibrationHomologyIso_hom ..).trans <|
    (whisker_eq _ (congrArg Iso.hom (BrownModel.fibrationHomologyIsoOfCocycleEq_eq
      (D.exists_brownModel_cocycle_eq hp Unit).choose_spec hN
        (fun _ ↦ Int.natCast_nonneg _) q n))).trans
      (D.isAdapted.dgMorseFibrationHomologyIso_hom ..).symm

/-- **Naturality of the fibration isomorphism in maps over `Y`.** For a map `l : Z → W` over `Y`,
from `q` to `q'`, the map of DG Morse homology induced by the morphism of DG local systems of `l`
(`TauCeti.fibrationLocalSystemMap`) is `l_*` on the homology of the total spaces. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_fibrationHomologyIso_hom {q : C(Z, Y)}
    {q' : C(W, Y)} (l : C(Z, W)) (hl : q'.comp l = q) (n : ℕ) :
    homologyMap (D.dgMorseComplexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        (D.fibrationHomologyIso hp q' n).hom =
      (D.fibrationHomologyIso hp q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n :=
  D.isAdapted.homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom D.isMorse
    D.subset_closure_range_level D.evalMap_eq D.level_ne _ l hl n

variable {X : Type} [TopologicalSpace X] {q : C(Z, Y)} {q' : C(W, X)} {l : C(Z, W)} {g : C(Y, X)}
  {hsq : q'.comp l = g.comp q} {x : X} {hg : g y₀ = x}
  (hl : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap k l g hsq hg))

/-- **The fibration isomorphism of a DG Morse datum with pulled-back coefficients.** For a
commutative square `q' ∘ l = g ∘ q` whose morphism of DG local systems
`C_*(F'_q) → g^* C_*(F'_{q'})` is a quasi-isomorphism, the DG Morse homology of `D` in degree `-n`
with coefficients in `g^* C_*(F'_{q'})` is the homology `H_n(Z)` of the total space of `q`. The
hypothesis holds for the base change of a Hurewicz fibration `q'` along `g`
(`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`). This is the analogue for DG Morse data
of `TauCeti.BrownModel.squareFibrationHomologyIso`. -/
def squareFibrationHomologyIso (n : ℕ) :
    (D.dgMorseComplexFunctor.obj ((DGLocalSystem.pullback k g hg).obj
        (fibrationLocalSystem k q' x))).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology n :=
  haveI := D.quasiIso_dgMorseComplexFunctor_map hl
  (isoOfQuasiIsoAt (D.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l g hsq hg))
    (-n)).symm ≪≫ D.fibrationHomologyIso hp q n

/-- The map of DG Morse homology induced by the square on coefficients, followed by the fibration
isomorphism with pulled-back coefficients, is the fibration isomorphism of `q`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_squareFibrationHomologyIso_hom (n : ℕ) :
    homologyMap (D.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l g hsq hg)) (-n) ≫
        (D.squareFibrationHomologyIso hp hl n).hom = (D.fibrationHomologyIso hp q n).hom :=
  haveI := D.quasiIso_dgMorseComplexFunctor_map hl
  (isoOfQuasiIsoAt (D.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l g hsq hg))
    (-n)).hom_inv_id_assoc _

end FibrationHomologyIso

/-! ### Direct maps -/

section DirectMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {Y₀ : Type} [TopologicalSpace Y₀] [PathConnectedSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {p₁ : C(M', Y)} {y₀ : Y}
  {D₀ : DGMorseDatum E p₀ x₀ k} {D₁ : DGMorseDatum E' p₁ y₀ k}
  (hp₀ : p₀.IsWeakHomotopyEquivalence) (hp₁ : p₁.IsWeakHomotopyEquivalence)
  {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {q : C(Z, Y₀)} {q' : C(Z', Y)}

namespace ContinuationDatum

variable {φ : C(M, M')} [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  (T : D₀.ContinuationDatum D₁ φ) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (h : ∀ x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction, D₁.evalMap (φ x) = y₀)
  (H : (g.comp D₀.evalMap).Homotopy (D₁.evalMap.comp φ))

/-- **Direct maps between DG Morse data are maps of total spaces**
(Barraud–Damian–Humilière–Oancea, Theorem 7.2.1, with coefficients in a commutative ring whose only
unit is `1`, such as `ZMod 2`). Let `T` be a continuation datum along `φ : M → M'` between DG Morse
data `D₀` and `D₁` of closed manifolds, for weak homotopy equivalences `p₀ : M → Y₀` and
`p₁ : M' → Y` to path-connected spaces, and let `g : Y₀ → Y` be a based map with a homotopy `H`
between the evaluation maps. For a commutative square `q' ∘ l = g ∘ q` of maps `q : Z → Y₀` and
`q' : Z' → Y`, the map of coefficients `C_*(F'_q) → g^* C_*(F'_{q'})` followed by the direct map of
`T` is `l_* : H_n(Z) → H_n(Z')` under the fibration isomorphisms of `D₀` and `D₁`. -/
@[reassoc]
theorem homologyMap_directHom_fibrationHomologyIso_hom (l : C(Z, Z'))
    (hsq : q'.comp l = g.comp q) (n : ℕ) :
    homologyMap (D₀.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l g hsq hg) ≫
        (T.directHom g hg h H).app (fibrationLocalSystem k q' y₀)) (-n) ≫
        (D₁.fibrationHomologyIso hp₁ q' n).hom =
      (D₀.fibrationHomologyIso hp₀ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  -- Chains of the Latour cells representing fundamental classes complete the two Barraud–Cornea
  -- cocycles to Brown models, between which the direct cocycle preserves the augmentations.
  obtain ⟨μ₀, Γ₀, hμ₀, hΓ₀, hε₀⟩ := D₀.exists_cellChainSystem_isRepresenting hp₀ Unit
  obtain ⟨μ₁, Γ₁, hμ₁, hΓ₁, hε₁⟩ := D₁.exists_cellChainSystem_isRepresenting hp₁ Unit
  obtain ⟨μT, hμT, hT⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T.representsFundamentalClasses
  have hN₀ := D₀.isAdapted.morseBrownModel_cocycle D₀.isMorseSmale D₀.isMorse D₀.level_ne
    D₀.subset_closure_range_level D₀.evalMap_eq Unit Γ₀ hε₀
  have hN₁ := D₁.isAdapted.morseBrownModel_cocycle D₁.isMorseSmale D₁.isMorse D₁.level_ne
    D₁.subset_closure_range_level D₁.evalMap_eq Unit Γ₁ hε₁
  have hB := BrownModel.homologyMap_directMap_fibrationHomologyIsoOfCocycleEq_hom_of_augmentation_eq
    hN₀ hN₁ _
      (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq
        D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne
        D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq
        g hg H T.markedHomotopy T.chainSystem Unit Γ₀ Γ₁ hε₀ hε₁ fun x hx ↦
          T.isMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting D₀.isMorseSmale
            D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne T.chainSystem Γ₀ Γ₁ hT
            (fun x y _ ↦ hμT x y) (fun x _ ↦ hμ₀ x) hΓ₀ (fun x _ ↦ hμ₁ x) hΓ₁ hx) l hsq n
  have hD := D₀.isAdapted
    |>.homologyMap_dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom φ D₁.isAdapted
      D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne
      D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg
      H T.markedHomotopy T.chainSystem (fibrationLocalSystemSquareMap k l g hsq hg) (-(n : ℤ))
  rw [homologyMap_comp] at hB
  -- The fibration isomorphisms are those of these Brown models. The DG Morse complexes are twisted
  -- complexes only up to unfolding `dgMorseComplex`, so the squares are pasted as terms.
  rw [D₀.fibrationHomologyIso_eq hp₀ hN₀, D₁.fibrationHomologyIso_eq hp₁ hN₁]
  have h₀ := D₀.isAdapted.dgMorseFibrationHomologyIso_hom D₀.isMorse D₀.subset_closure_range_level
    D₀.evalMap_eq D₀.level_ne hN₀ q n
  have h₁ := D₁.isAdapted.dgMorseFibrationHomologyIso_hom D₁.isMorse D₁.subset_closure_range_level
    D₁.evalMap_eq D₁.level_ne hN₁ q' n
  have hdirect : D₀.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l g hsq hg) ≫
      (T.directHom g hg h H).app (fibrationLocalSystem k q' y₀) =
        D₀.isAdapted.dgMorseComplexDirectMap φ D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
          D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
          D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H T.markedHomotopy
          T.chainSystem (fibrationLocalSystemSquareMap k l g hsq hg) :=
    (whisker_eq _ (T.directHom_app g hg h H _)).trans
      (D₀.isAdapted.dgMorseComplexDirectMap_def ..).symm
  rw [hdirect]
  refine (whisker_eq _ h₁).trans (Eq.trans ?_ (eq_whisker h₀ _).symm)
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker hD _).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ hB).trans (Category.assoc _ _ _).symm

/-- **Direct maps with pulled-back coefficients are maps of total spaces**
(Barraud–Damian–Humilière–Oancea, Theorem 7.2.1, with coefficients in a commutative ring whose only
unit is `1`, such as `ZMod 2`). In the situation of
`TauCeti.DGMorseDatum.ContinuationDatum.homologyMap_directHom_fibrationHomologyIso_hom`, suppose
that `C_*(F'_q) → g^* C_*(F'_{q'})` is a quasi-isomorphism. The direct map of `T`, from the DG Morse
homology of `D₀` with coefficients in `g^* C_*(F'_{q'})` to that of `D₁` with coefficients in
`C_*(F'_{q'})`, is `l_* : H_n(Z) → H_n(Z')`. For a Hurewicz fibration `q'` and its base change along
`g` (`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`), it is the map induced by the
projection `Y₀ ×_Y Z' → Z'`. -/
@[reassoc]
theorem homologyMap_directHom_squareFibrationHomologyIso_hom {l : C(Z, Z')}
    {hsq : q'.comp l = g.comp q}
    (hl : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap k l g hsq hg)) (n : ℕ) :
    homologyMap ((T.directHom g hg h H).app (fibrationLocalSystem k q' y₀)) (-n) ≫
        (D₁.fibrationHomologyIso hp₁ q' n).hom =
      (D₀.squareFibrationHomologyIso hp₀ hl n).hom ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  have := D₀.quasiIso_dgMorseComplexFunctor_map hl
  rw [← cancel_epi (homologyMap (D₀.dgMorseComplexFunctor.map
      (fibrationLocalSystemSquareMap k l g hsq hg)) (-(n : ℤ))),
    homologyMap_dgMorseComplexFunctor_map_squareFibrationHomologyIso_hom_assoc]
  have key := T.homologyMap_directHom_fibrationHomologyIso_hom hp₀ hp₁ g hg h H l hsq n
  rw [homologyMap_comp, Category.assoc] at key
  exact key

end ContinuationDatum

namespace MapDatum

variable {j : C(M, M')} {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))] (T : D₀.MapDatum D₁ j g Hj)
  (hg : g x₀ = y₀)

/-- **The direct map of a map datum is a map of total spaces**: for a map datum along `j : M → M'`
and a commutative square `q' ∘ l = g ∘ q`, the map of coefficients `C_*(F'_q) → g^* C_*(F'_{q'})`
followed by the direct map `j_*` is `l_* : H_n(Z) → H_n(Z')` under the fibration isomorphisms of the
opposite data, between whose complexes `j_*` is defined. -/
@[reassoc]
theorem homologyMap_directHom_fibrationHomologyIso_hom (l : C(Z, Z'))
    (hsq : q'.comp l = g.comp q) (n : ℕ) :
    homologyMap (D₀.neg.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l g hsq hg) ≫
        (T.directHom hg).app (fibrationLocalSystem k q' y₀)) (-n) ≫
        (D₁.neg.fibrationHomologyIso hp₁ q' n).hom =
      (D₀.neg.fibrationHomologyIso hp₀ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  rw [directHom_def]
  exact T.negContinuation.homologyMap_directHom_fibrationHomologyIso_hom hp₀ hp₁ g hg _ _ l hsq n

/-- **The direct map of a map datum with pulled-back coefficients is a map of total spaces**: for a
map datum along `j : M → M'` and a commutative square `q' ∘ l = g ∘ q` for which
`C_*(F'_q) → g^* C_*(F'_{q'})` is a quasi-isomorphism, such as the base change along `g` of a
Hurewicz fibration `q'`, the direct map `j_*` from the DG Morse homology of `M` with coefficients in
`g^* C_*(F'_{q'})` to that of `M'` with coefficients in `C_*(F'_{q'})` is `l_*`. -/
@[reassoc]
theorem homologyMap_directHom_squareFibrationHomologyIso_hom {l : C(Z, Z')}
    {hsq : q'.comp l = g.comp q}
    (hl : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap k l g hsq hg)) (n : ℕ) :
    homologyMap ((T.directHom hg).app (fibrationLocalSystem k q' y₀)) (-n) ≫
        (D₁.neg.fibrationHomologyIso hp₁ q' n).hom =
      (D₀.neg.squareFibrationHomologyIso hp₀ hl n).hom ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  rw [directHom_def]
  exact T.negContinuation.homologyMap_directHom_squareFibrationHomologyIso_hom hp₀ hp₁ g hg _ _ hl n

end MapDatum

/-- **Direct maps between closed connected manifolds are maps of total spaces**
(Barraud–Damian–Humilière–Oancea, Theorem 7.2.1, with coefficients in a commutative ring `k` whose
only unit is `1`, such as `ZMod 2`). Let `j : M → M'` be a continuous map between closed connected
manifolds and `m₀` a point of `M`. For all Morse functions `f₀` on `M` and `f₁` on `M'` there are DG
Morse data with these Morse functions, based at `m₀` and `j m₀`, and a continuation datum along a
map `φ` homotopic to `j`, such that for every commutative square `q' ∘ l = j ∘ q` of maps
`q : Z → M` and `q' : Z' → M'` the direct map of DG Morse homology, from coefficients in `C_*(F'_q)`
to coefficients in `C_*(F'_{q'})`, is `l_* : H_n(Z) → H_n(Z')`. -/
theorem _root_.TauCeti.IsMorse.exists_homologyMap_directHom_fibrationHomologyIso_hom
    [PathConnectedSpace M] [PathConnectedSpace M']
    {f₀ : M → ℝ} {f₁ : M' → ℝ} (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (j : C(M, M')) (m₀ : M) (k : Type) [CommRing k] [Subsingleton kˣ] :
    ∃ (D₀ : DGMorseDatum E (.id M) m₀ k) (D₁ : DGMorseDatum E' (.id M') (j m₀) k) (φ : C(M, M'))
      (T : D₀.ContinuationDatum D₁ φ)
      (h : ∀ x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction, D₁.evalMap (φ x) = j m₀)
      (H : (j.comp D₀.evalMap).Homotopy (D₁.evalMap.comp φ)),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧ j.Homotopic φ ∧
      ∀ [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)] (Z Z' : Type) [TopologicalSpace Z]
        [TopologicalSpace Z'] (q : C(Z, M)) (q' : C(Z', M')) (l : C(Z, Z'))
        (hsq : q'.comp l = j.comp q) (n : ℕ),
        homologyMap (D₀.dgMorseComplexFunctor.map (fibrationLocalSystemSquareMap k l j hsq rfl) ≫
            (T.directHom j rfl h H).app (fibrationLocalSystem k q' (j m₀))) (-n) ≫
            (D₁.fibrationHomologyIso .id q' n).hom =
          (D₀.fibrationHomologyIso .id q n).hom ≫
            homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  obtain ⟨D₀, D₁, h₀, h₁, ⟨T⟩⟩ := exists_mapDatum (k := k) (p₀ := .id M) (p₁ := .id M') (x₀ := m₀)
    (y₀ := j m₀) (g := j) hf₀ hf₁ (fun _ ↦ PathConnectedSpace.joined _ _)
    (fun _ ↦ PathConnectedSpace.joined _ _) j rfl (.refl _)
  exact ⟨D₀, D₁, T.map, T.continuation, T.evalMap_map_eq, T.evalHomotopy, h₀, h₁,
    ⟨T.mapHomotopy⟩, fun _ _ _ _ _ _ l hsq n ↦
      T.continuation.homologyMap_directHom_fibrationHomologyIso_hom .id .id j rfl _ _ l hsq n⟩

end DirectMap

end DGMorseDatum

end TauCeti
