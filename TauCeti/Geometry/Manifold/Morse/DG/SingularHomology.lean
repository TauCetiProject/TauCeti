/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.Augmented
public import TauCeti.Geometry.Manifold.Morse.DG.SignedMorseComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing

import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Descent
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CellChainSystem.Augmentation
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.DG.MorseComplex
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting
import TauCeti.Topology.PathSpace.Moore.Replacement.Identity

/-!
# Morse homology is singular homology, by the chains of the unstable manifolds

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
satisfying the Morse–Smale condition. The unstable manifold of a critical point `x` has a
compactification, the Latour cell `Ū(x)`, whose boundary consists of the products
`L(x, y) × Ū(y)` of the spaces of broken trajectories with the smaller cells, and which maps to `M`
by the end point of a broken half-trajectory. Let `S` be a twisting chain system on the trajectory
spaces and `Γ` a system of chains of the Latour cells over it. The push-forwards of the chains of
`Γ` to `M`, the chains `D x` of the unstable manifolds, satisfy

`∂ D x = Σ_y ε(S x y) D y`,

where `ε(S x y)` is the sum of the coefficients of the part of dimension zero of `S x y`: on a face
with `L(x, y)` of positive dimension the end point map forgets the first factor, so that the chain
is degenerate. In consecutive indices `ε(S x y)` counts the trajectories from `x` to `y` with their
coefficients in `S`. So `x ↦ D x` is a chain map to the chains of `M` from the augmented complex of
the Barraud–Cornea cocycle of `S`, the complex of free modules on the critical points with
differential `x ↦ Σ_y ε(S x y) y`. We call it the unstable manifold map.

The main theorem is that the unstable manifold map is a quasi-isomorphism, over every commutative
ring, when `Γ` represents fundamental classes of the Latour cells relative to their boundaries. It
is deduced from the fibration theorem for the DG Morse complex, applied to the identity of a point:
the coefficients are then the chains of a contractible space, and only their augmentation matters.

For the Morse complexes this gives:

* **Modulo two.** The mod-two Morse homology of `f` is the singular homology `H_*(M; ZMod 2)`, by
  the unstable manifold map followed by the comparison `cubicalToSingular` of cubical with
  simplicial singular chains. No choice of signs enters, and suitable `S` and `Γ` exist. It is not
  shown here that the isomorphism in homology is independent of the levels and of `S` and `Γ`.
* **With signs.** For orientations `𝔬` of the unstable manifolds, the unstable manifold map from the
  integral Morse complex of `𝔬` is a quasi-isomorphism whenever `S` gives every trajectory between
  critical points of consecutive index its sign for `𝔬` and `Γ` represents fundamental classes of
  the Latour cells. The existence of such a pair `S`, `Γ` is not shown here. Over every commutative
  ring there are `S` and `Γ` for which the unstable manifold map of the augmented complex is a
  quasi-isomorphism, but it is not shown that their coefficients are the signs of orientations
  `𝔬`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `unstableChain`: the chain of the unstable manifold of a critical point in `M`.
* `unstableCochainMap`: the unstable manifold map from the augmented complex.
* `augmentedHomologyIsoSingularHomology`: the isomorphism it induces from the cohomology of the
  augmented complex to singular homology, when it is a quasi-isomorphism.
* `IsMorseSmale.signedMorseToCubicalChains`, `IsMorseSmale.morseToCubicalChains`: the unstable
  manifold maps of the integral and of the mod-two Morse complex.

## Main results

* `cubicalChainModuleDifferential_unstableChain`: the boundary of the chain of an unstable manifold.
* `quasiIso_unstableCochainMap_of_isRepresenting`: the unstable manifold map is a quasi-isomorphism
  when `Γ` represents fundamental classes of the Latour cells.
* `IsMorseSmale.exists_representsFundamentalClasses_and_quasiIso_unstableCochainMap`: over every
  commutative ring, some chain systems make it one.
* `IsMorseSmale.quasiIso_signedMorseToCubicalChains`, `IsMorseSmale.quasiIso_morseToCubicalChains`:
  the versions for the Morse complexes, under the same hypothesis on `Γ`.
* `IsMorseSmale.exists_isRepresenting_and_quasiIso_morseToCubicalChains_comp_cubicalToSingular`:
  for some chain systems, the mod-two unstable manifold map followed by `cubicalToSingular` is a
  quasi-isomorphism, and induces an isomorphism from mod-two Morse homology to singular homology in
  every degree.
* `IsMorseSmale.exists_quasiIso_morseComplex_singularChains`,
  `IsMorseSmale.nonempty_morseHomology_iso_singularHomology`: the same comparison, with the map
  forgotten.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Theorem 3.1, and the maps between Morse and singular
  chains).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {R : Type*} [CommRing R]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

variable (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The chain of the unstable manifold of a critical point** `x` in `M`: the push-forward of the
chain of the Latour cell of `x`, the compactified unstable manifold, along the end point map to
`M`. -/
def unstableChain (x : criticalPoints 𝓘(ℝ, E) f) : cubicalChainModule M Unit R :=
  Γ.evaluatedChain (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (hX.morseLatourCellEndpoint c x).hom) Unit x

/-- The chain of the unstable manifold of `x` is the chain of its Latour cell, evaluated along the
end point map. -/
theorem unstableChain_def (x : criticalPoints 𝓘(ℝ, E) f) :
    hX.unstableChain hc Γ x = Γ.evaluatedChain
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (hX.morseLatourCellEndpoint c x).hom) Unit x :=
  (rfl)

/-- The chain of the unstable manifold of `x` has dimension `ind x`. -/
theorem unstableChain_mem (x : criticalPoints 𝓘(ℝ, E) f) :
    hX.unstableChain hc Γ x ∈ cubicalChainModuleGrading M Unit R (-ind x) :=
  Γ.evaluatedChain_mem x

/-- The chain of the unstable manifold of `x` lies in the sublevel `{f ≤ f x}`. -/
theorem unstableChain_mem_cubicalChainModuleSupportedIn (x : criticalPoints 𝓘(ℝ, E) f) :
    hX.unstableChain hc Γ x ∈ cubicalChainModuleSupportedIn Unit R {m | f m ≤ f x} :=
  Γ.evaluatedChain_mem_cubicalChainModuleSupportedIn fun v ↦
    (congrArg f (hX.morseLatourCellEndpoint_apply c x v)).trans_le
      (hX.value_fst_le_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 v.property))

/-- **The boundary of the chain of an unstable manifold** is the combination of the chains of the
smaller unstable manifolds, with the augmentations of the chains of the trajectory spaces as
coefficients. -/
theorem cubicalChainModuleDifferential_unstableChain (x : criticalPoints 𝓘(ℝ, E) f) :
    cubicalChainModuleDifferential M Unit R (hX.unstableChain hc Γ x) =
      ∑ y : criticalPoints 𝓘(ℝ, E) f,
        NormalizedCubicalChain.augment (hX.morseBrokenTrajectorySpace c x y) R (S.chain x y 0) •
          hX.unstableChain hc Γ y :=
  Γ.cubicalChainModuleDifferential_evaluatedChain
    (fun x y u v ↦ (hX.morseLatourCellEndpoint_apply c x _).trans
      ((congrArg Prod.fst (hX.coe_morseLatourCellComp_apply hc x y (u, v))).trans
        (hX.morseLatourCellEndpoint_apply c y v).symm)) x

end Chains

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

section General

variable {ι : Type u}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- The boundary of the chain of an unstable manifold, with the entries of the augmented
Barraud–Cornea matrix as coefficients. -/
theorem cubicalChainModuleDifferential_unstableChain_eq_sum_augmentedMatrix
    (x : criticalPoints 𝓘(ℝ, E) f) :
    cubicalChainModuleDifferential M Unit R (hX.unstableChain hc Γ x) =
      ∑ y : criticalPoints 𝓘(ℝ, E) f, (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix
        (loopChainAugmentation Y y₀ R) x y • hX.unstableChain hc Γ y := by
  simp only [augmentedMatrix_barraudCorneaCocycle_apply]
  exact hX.cubicalChainModuleDifferential_unstableChain hc Γ x

/-- **The unstable manifold map**, from the augmented complex of the Barraud–Cornea cocycle to the
normalized cubical chains of `M`, reindexed as a cochain complex in nonpositive degrees. It sends a
critical point `x` to the chain `unstableChain hc Γ x` of its compactified unstable manifold
(`cubicalChainModuleLof_unstableCochainMap_f_basis`). -/
def unstableCochainMap :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ R) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of M)).extend
        ComplexShape.embeddingDownNat :=
  gradedMatrixComplexToCubicalChains (K := Unit) _ _ _ (hX.unstableChain_mem hc Γ)
    (hX.cubicalChainModuleDifferential_unstableChain_eq_sum_augmentedMatrix hf hdense hθ hc Γ)

/-- The unstable manifold map sends a critical point to the chain of its unstable manifold. -/
theorem cubicalChainModuleLof_unstableCochainMap_f_basis {n : ℕ} {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f n = i)
    (x : {x : criticalPoints 𝓘(ℝ, E) f // -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = i}) :
    cubicalChainModuleLof M Unit R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of M)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((hX.unstableCochainMap hf hdense hθ hc Γ).f i).hom
            (gradedMatrixComplexBasis _ _ _ _ i x))) = hX.unstableChain hc Γ x :=
  cubicalChainModuleLof_gradedMatrixComplexToCubicalChains_f_basis _ _ _ _ _ h x

/-- The augmented matrix of the cocycle on the critical points of `M` is that of the cocycle on the
critical points in the region `M`, evaluated in a point. -/
private theorem augmentedMatrix_barraudCorneaCocycle_eq_region
    (x y : criticalPointsIn 𝓘(ℝ, E) f univ) :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix (loopChainAugmentation Y y₀ R) x y =
      (hX.regionBarraudCorneaCocycle hf hdense isSublevelSaturated_univ hc
        (θ := .const _ PUnit.unit.{u + 1}) (fun _ ↦ rfl) S).augmentedMatrix
          (cubicalChainAugmentation (MooreLoopSpace PUnit.{u + 1} PUnit.unit) R) x y := by
  rw [augmentedMatrix_barraudCorneaCocycle_apply, TwistingCocycle.augmentedMatrix_apply,
    regionBarraudCorneaCocycle_m, cubicalChainAugmentation_cubicalChainSumMap]

include hf hdense in
/-- The chain of an unstable manifold in `M` is the push-forward of its chain in the homotopy
pullback over a point. -/
private theorem unstableChain_eq_region [Countable ι] (h : hX.IsMorseSmale)
    (x : criticalPointsIn 𝓘(ℝ, E) f univ) :
    hX.unstableChain hc Γ x =
      cubicalChainModuleLinearMap R ((ContinuousMap.subtypeVal univ).comp
          (MoorePathPullback.proj (.const _ PUnit.unit.{u + 1}) PUnit.unit))
        ((hX.regionCellChainSystem hf hdense isSublevelSaturated_univ hc Γ).evaluatedChain
          (hX.regionCellEvaluation hf hdense isSublevelSaturated_univ hc h fun _ ↦ rfl)
            Unit x) := by
  rw [CellChainSystem.cubicalChainModuleLinearMap_evaluatedChain]
  refine (cubicalChainModuleEquiv M Unit R).injective ?_
  rw [unstableChain, CellChainSystem.cubicalChainModuleEquiv_evaluatedChain,
    CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, regionCellChainSystem_chain]
  exact congrArg (cubicalChainSumMap R · (Γ.chain x)) (ContinuousMap.ext fun v ↦
    (hX.morseLatourCellEndpoint_apply c x v).trans
      ((hX.coe_point_regionCellEvaluation hf hdense isSublevelSaturated_univ hc h
        (fun _ ↦ rfl) x v).symm.trans
          (congrArg Subtype.val (MoorePathPullback.proj_apply _)).symm))

/-- **The unstable manifold map is a quasi-isomorphism** when the chains `Γ` of the Latour cells
represent their fundamental classes `ν`. -/
theorem quasiIso_unstableCochainMap_of_isRepresenting [Countable ι] (h : hX.IsMorseSmale)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν) :
    QuasiIso (hX.unstableCochainMap hf hdense hθ hc Γ) := by
  obtain ⟨b, hb⟩ := (isCompact_range hf.contMDiff.continuous).bddAbove
  let θ' : C((univ : Set M), PUnit.{u + 1}) := .const _ PUnit.unit
  let m := hX.regionBarraudCorneaCocycle hf hdense isSublevelSaturated_univ hc (θ := θ')
    (fun _ ↦ rfl) S
  -- The region fibration theorem for the region `M` and the identity of a point.
  have hΨ := hX.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting hf hdense
    isSublevelSaturated_univ hc h (θ := θ') (fun _ ↦ rfl) (.id PUnit.{u + 1}) Γ (b := b + 1)
    (fun m _ ↦ (hb (mem_range_self m)).trans_lt (lt_add_one b)) (fun _ _ ↦ subset_univ _) hν hΓ
  rw [dgMorseRegionFibrationHom_def] at hΨ
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseRegionComplex`, so the
  -- identification with the row-finite twisted complex is cancelled as a term.
  replace hΨ := (quasiIso_iff_comp_left (m.twistedCochainComplexIsoToRowFinite
    (cubicalChainModule_isDGRightModule
      (MooreReplacement.Fiber (.id PUnit.{u + 1}) PUnit.unit) _ R)).hom _).1 hΨ
  let e := (MooreReplacement.pullbackIdHomotopyEquiv θ').trans
    (Homeomorph.Set.univ M).toHomotopyEquiv
  have hlin := hX.linearCombination_evaluatedChain_regionCellEvaluation hf hdense
    isSublevelSaturated_univ hc h (θ := θ') (fun _ ↦ rfl) Unit Γ
  have key := quasiIso_augmentedPairingCochainMap m
    (hX.regionCellChainSystem hf hdense isSublevelSaturated_univ hc Γ).evaluatedChain_mem hlin
    (q := (ContinuousMap.subtypeVal univ).comp (MoorePathPullback.proj θ' PUnit.unit))
    (fun g y ↦ by simp) MooreReplacementPullback.appendFromMap_op_smul hΨ (g := e.toFun)
    e.quasiIso_normalizedCubicalChainComplex_map (fun x y ↦ by
      rw [ContinuousMap.HomotopyEquiv.trans_apply, MooreReplacement.pullbackIdHomotopyEquiv_apply,
        ← Function.Pullback.fst, MooreReplacementPullback.fst_appendFromMap]
      simp)
  rw [augmentedPairingCochainMap_def] at key
  -- The critical points in the region `M` are the critical points, with the same matrix and chains.
  have hcomp := gradedMatrixComplexIsoOfEquiv_hom_comp_gradedMatrixComplexToCubicalChains
    (m.augmentedMatrix (cubicalChainAugmentation (MooreLoopSpace PUnit.{u + 1} PUnit.unit) R))
    (fun _ _ ↦ m.augmentedMatrix_degree _) (m.augmentedMatrix_mul_self _)
    (fun x ↦ cubicalChainModuleLinearMap_mem _
      ((hX.regionCellChainSystem hf hdense isSublevelSaturated_univ hc Γ).evaluatedChain_mem x))
    (cubicalChainModuleDifferential_linearMap_eq_sum_augmentedMatrix_smul m hlin
      (fun g y ↦ by simp))
    (D' := (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix
      (loopChainAugmentation Y y₀ R))
    (fun _ _ ↦ (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix_degree _)
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix_mul_self _)
    (hX.unstableChain_mem hc Γ)
    (hX.cubicalChainModuleDifferential_unstableChain_eq_sum_augmentedMatrix hf hdense hθ hc Γ)
    (Equiv.subtypeUnivEquiv (p := (· ∈ criticalPointsIn 𝓘(ℝ, E) f univ)) fun x ↦ mem_univ x.val)
    (fun _ ↦ by rw [Equiv.subtypeUnivEquiv_apply])
    (Matrix.ext fun x y ↦ by
      rw [Matrix.submatrix_apply, Equiv.subtypeUnivEquiv_apply, Equiv.subtypeUnivEquiv_apply,
        hX.augmentedMatrix_barraudCorneaCocycle_eq_region hf hdense hθ hc])
    (fun x ↦ (congrArg _ (Equiv.subtypeUnivEquiv_apply _ x)).trans
      (hX.unstableChain_eq_region hf hdense hc Γ h x))
  rw [← hcomp] at key
  exact (quasiIso_iff_comp_left _ _).1 key

variable {hX} in
/-- **The unstable manifold map is a quasi-isomorphism for some chains of the Latour cells**, when
the twisting chain system `S` extends to the Latour cells. -/
theorem ExtendsToLatourCells.exists_quasiIso_unstableCochainMap [Countable ι]
    (hS : hX.ExtendsToLatourCells hc S) (h : hX.IsMorseSmale) :
    ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
      QuasiIso (hX.unstableCochainMap hf hdense hθ hc Γ) :=
  let ⟨_, hν, Γ, hΓ⟩ := (hX.extendsToLatourCells_iff hc).1 hS
  ⟨Γ, hX.quasiIso_unstableCochainMap_of_isRepresenting hf hdense hθ hc Γ h hν hΓ⟩

/-- **The cohomology of the augmented complex is the homology of `M`.** If the unstable manifold map
is a quasi-isomorphism, the cohomology in degree `-n` of the augmented complex of the Barraud–Cornea
cocycle is the singular homology `H_n(M; R)`. The isomorphism is the map in homology of the unstable
manifold map, followed by the comparison of cubical and simplicial singular chains
(`homologyπ_augmentedHomologyIsoSingularHomology_hom`). -/
def augmentedHomologyIsoSingularHomology [QuasiIso (hX.unstableCochainMap hf hdense hθ hc Γ)]
    (n : ℕ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ R)).homology (-(n : ℤ)) ≅
      ((singularChains R).obj (TopCat.of M)).homology n :=
  asIso (homologyMap (hX.unstableCochainMap hf hdense hθ hc Γ) (-(n : ℤ))) ≪≫
    ((normalizedCubicalChainComplex R).obj (TopCat.of M)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl ≪≫
    (singularCubicalHomologyIso R (TopCat.of M) n).symm

/-- The isomorphism `augmentedHomologyIsoSingularHomology` sends the class of a cocycle to the class
of its image under the unstable manifold map, read as a singular cycle. -/
@[reassoc (attr := simp)]
theorem homologyπ_augmentedHomologyIsoSingularHomology_hom
    [QuasiIso (hX.unstableCochainMap hf hdense hθ hc Γ)] (n : ℕ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ R)).homologyπ (-(n : ℤ)) ≫
        (hX.augmentedHomologyIsoSingularHomology hf hdense hθ hc Γ n).hom =
      cyclesMap (hX.unstableCochainMap hf hdense hθ hc Γ) (-(n : ℤ)) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of M)).extendCyclesIso
          ComplexShape.embeddingDownNat rfl).hom ≫
          cyclesMap ((cubicalToSingular R).app (TopCat.of M)) n ≫
            ((singularChains R).obj (TopCat.of M)).homologyπ n := by
  simp [augmentedHomologyIsoSingularHomology]

end General

/-! ### The Morse complexes -/

/-- The map on a Morse complex `K` obtained from the unstable manifold map sends a generator `b` of
degree `n`, which corresponds to the critical point `x`, to the chain of the unstable manifold of
`x`. -/
private theorem cubicalChainModuleLof_homOfExtendIso_unstableCochainMap_f {ι : Type u}
    (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {K : ChainComplex (ModuleCat.{u} R) ℕ}
    (I : (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
      (loopChainAugmentation Y y₀ R) ≅ K.extend ComplexShape.embeddingDownNat) {n : ℕ}
    (x : {x : criticalPoints 𝓘(ℝ, E) f //
      -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = ComplexShape.embeddingDownNat.f n}) {b : K.X n}
    (hb : (K.extendXIso ComplexShape.embeddingDownNat rfl).hom.hom
      ((I.hom.f (ComplexShape.embeddingDownNat.f n)).hom (gradedMatrixComplexBasis _ _ _ _ _ x)) =
        b) :
    cubicalChainModuleLof M Unit R n
      ((homOfExtendIso I (hX.unstableCochainMap hf hdense hθ hc Γ)).f n b) =
        hX.unstableChain hc Γ x := by
  subst hb
  exact (congrArg (cubicalChainModuleLof M Unit R n)
    (extendXIso_hom_comp_homOfExtendIso_f_apply _ _ rfl _)).trans
      (hX.cubicalChainModuleLof_unstableCochainMap_f_basis hf hdense hθ hc Γ rfl x)

namespace IsMorseSmale

section Signed

variable {ι : Type u} {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ}
  (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The unstable manifold map of the integral Morse complex.** If the twisting chain system `S`
gives every trajectory between critical points of consecutive index its sign for the orientations
`𝔬`, this is the chain map from the integral Morse complex with coefficients in `R` to the
normalized cubical chains of `M` which sends a critical point to the chain of its compactified
unstable manifold (`cubicalChainModuleLof_signedMorseToCubicalChains_f_single`). -/
def signedMorseToCubicalChains :
    h.signedMorseComplex 𝔬 hf R ⟶ (normalizedCubicalChainComplex R).obj (TopCat.of M) :=
  homOfExtendIso
    (h.augmentedCochainComplexIsoSignedMorseComplex hf hdense
      (θ := .const M PUnit.unit.{u + 1}) (fun _ ↦ rfl) hc S 𝔬 hS)
    (hX.unstableCochainMap hf hdense (fun _ ↦ rfl) hc Γ)

/-- The unstable manifold map of the integral Morse complex sends a critical point of index `n` to
the chain of its unstable manifold. -/
theorem cubicalChainModuleLof_signedMorseToCubicalChains_f_single {n : ℕ}
    (x : {x : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f x = n}) :
    cubicalChainModuleLof M Unit R n
      ((h.signedMorseToCubicalChains hf hdense hc 𝔬 hS Γ).f n (Finsupp.single x 1)) =
        hX.unstableChain hc Γ x :=
  cubicalChainModuleLof_homOfExtendIso_unstableCochainMap_f _ hf hdense _ hc Γ _
    ⟨x, by simp [x.property]⟩
    (h.extendXIso_hom_augmentedCochainComplexIsoSignedMorseComplex_hom_f_basis hf hdense _ hc S 𝔬
      hS rfl _)

/-- **The unstable manifold map of the integral Morse complex is a quasi-isomorphism** when the
twisting chain system `S` gives the trajectories their signs for `𝔬` and the chains `Γ` over it
represent fundamental classes `ν` of the Latour cells. Integral Morse homology is then the singular
homology of `M`. -/
theorem quasiIso_signedMorseToCubicalChains [Countable ι]
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν) :
    QuasiIso (h.signedMorseToCubicalChains hf hdense hc 𝔬 hS Γ) :=
  have := hX.quasiIso_unstableCochainMap_of_isRepresenting hf hdense
    (θ := .const M PUnit.unit.{u + 1}) (fun _ ↦ rfl) hc Γ h hν hΓ
  quasiIso_homOfExtendIso _ _

end Signed

end IsMorseSmale

end Comparison

section ModTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X}

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

section Map

variable [Fintype (criticalPoints 𝓘(ℝ, E) f)] {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

include h hf hc hdense in
/-- **The homology of `M` is computed by the augmented complex over every commutative ring.** For
levels `c` avoiding the critical values and dense between them, some twisting chain system
representing the fundamental classes of the trajectory spaces and some chains of the Latour cells
over it make the unstable manifold map a quasi-isomorphism. -/
theorem exists_representsFundamentalClasses_and_quasiIso_unstableCochainMap [Countable ι]
    {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (R : Type) [CommRing R] :
    ∃ (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
      (Γ : CellChainSystem (hX.morseLatourCellComp hc) S),
      hX.RepresentsFundamentalClasses hc S ∧
        QuasiIso (hX.unstableCochainMap hf hdense hθ hc Γ) :=
  let ⟨S, hS, hS'⟩ := h.exists_representsFundamentalClasses_and_extendsToLatourCells hf hc hdense R
  let ⟨Γ, hΓ⟩ := hS'.exists_quasiIso_unstableCochainMap hf hdense hθ hc h
  ⟨S, Γ, hS, hΓ⟩

variable {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2)}
  (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1)
  (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The unstable manifold map of the mod-two Morse complex.** If the twisting chain system `S`
gives every trajectory between critical points of consecutive index the coefficient `1`, this is the
chain map from the mod-two Morse complex to the normalized cubical chains of `M` which sends a
critical point to the chain of its compactified unstable manifold
(`cubicalChainModuleLof_morseToCubicalChains_f_single`). -/
def morseToCubicalChains :
    h.morseComplex hf ⟶ (normalizedCubicalChainComplex (ZMod 2)).obj (TopCat.of M) :=
  homOfExtendIso
    (h.augmentedCochainComplexIsoMorseComplex hf hdense (θ := .const M PUnit.unit.{1})
      (fun _ ↦ rfl) hc S hS)
    (hX.unstableCochainMap hf hdense (fun _ ↦ rfl) hc Γ)

/-- The unstable manifold map of the mod-two Morse complex sends a critical point of index `n` to
the chain of its unstable manifold. -/
theorem cubicalChainModuleLof_morseToCubicalChains_f_single {n : ℕ}
    (x : {x : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f x = n}) :
    cubicalChainModuleLof M Unit (ZMod 2) n
      ((h.morseToCubicalChains hf hdense hc hS Γ).f n (Finsupp.single x 1)) =
        hX.unstableChain hc Γ x :=
  cubicalChainModuleLof_homOfExtendIso_unstableCochainMap_f _ hf hdense _ hc Γ _
    ⟨x, by simp [x.property]⟩
    (h.extendXIso_hom_augmentedCochainComplexIsoMorseComplex_hom_f_basis hf hdense _ hc S hS rfl _)

/-- The unstable manifold map of the mod-two Morse complex is a quasi-isomorphism when the chains
`Γ` represent fundamental classes `ν` of the Latour cells. -/
theorem quasiIso_morseToCubicalChains [Countable ι]
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex (ZMod 2)).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν) :
    QuasiIso (h.morseToCubicalChains hf hdense hc hS Γ) :=
  have := hX.quasiIso_unstableCochainMap_of_isRepresenting hf hdense
    (θ := .const M PUnit.unit.{1}) (fun _ ↦ rfl) hc Γ h hν hΓ
  quasiIso_homOfExtendIso _ _

/-- **The unstable manifold map identifies mod-two Morse homology with singular homology**
(compare Hutchings, Theorem 3.1). For countably many levels `c` avoiding the critical values and
dense between them, there are a twisting chain system `S` giving every trajectory between critical
points of consecutive index the coefficient `1`, and chains `Γ` of the Latour cells over it
representing their fundamental classes. For these, the map which sends a critical point to the chain
of its compactified unstable manifold (`cubicalChainModuleLof_morseToCubicalChains_f_single`),
followed by the comparison `cubicalToSingular` with simplicial singular chains, is a
quasi-isomorphism, and the map it induces from Morse homology to singular homology is an isomorphism
in every degree. Independence of the induced map from `c`, `S` and `Γ` is not part of the
statement. -/
theorem exists_isRepresenting_and_quasiIso_morseToCubicalChains_comp_cubicalToSingular
    [Countable ι] :
    ∃ (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
      (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
          ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1)
      (ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
        (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex (ZMod 2)).homology
            (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)
      (Γ : CellChainSystem (hX.morseLatourCellComp hc) S),
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν ∧
      QuasiIso (h.morseToCubicalChains hf hdense hc hS Γ ≫
        (cubicalToSingular (ZMod 2)).app (TopCat.of M)) ∧
      ∀ n : ℕ, IsIso (homologyMap (h.morseToCubicalChains hf hdense hc hS Γ ≫
        (cubicalToSingular (ZMod 2)).app (TopCat.of M)) n) := by
  obtain ⟨μ, hμ, S, hS, ν, hν, Γ, hΓ⟩ :=
    h.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting hf hc hdense (ZMod 2)
  have hS' := h.zeroEquiv_chain_apply_eq_one_of_isRepresenting hf hc (ZMod 2) hμ hS
  have := h.quasiIso_morseToCubicalChains hf hdense hc hS' Γ hν hΓ
  exact ⟨S, hS', ν, Γ, hν, hΓ, inferInstance, fun _ ↦ inferInstance⟩

end Map

/-- **The mod-two Morse complex computes singular homology.** For a Morse–Smale adapted
pseudo-gradient of a Morse function on a compact manifold `M`, there is a quasi-isomorphism from the
mod-two Morse complex to the singular chains of `M` with coefficients in `ZMod 2`. This statement
forgets which map it is: for the explicit one, by the chains of the unstable manifolds, see
`exists_isRepresenting_and_quasiIso_morseToCubicalChains_comp_cubicalToSingular`. -/
theorem exists_quasiIso_morseComplex_singularChains :
    ∃ φ : h.morseComplex hf ⟶ (singularChains (ZMod 2)).obj (TopCat.of M), QuasiIso φ := by
  have := hf.finite_criticalPoints.fintype
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨_, _, _, _, _, _, hφ, _⟩ :=
    h.exists_isRepresenting_and_quasiIso_morseToCubicalChains_comp_cubicalToSingular hf hdense hc
  exact ⟨_, hφ⟩

/-- **Mod-two Morse homology is singular homology**, `HMₙ(f; ZMod 2) ≅ Hₙ(M; ZMod 2)` in every
degree `n`. This statement only says that some isomorphism exists. That the map induced by the
chains of the unstable manifolds is one is
`exists_isRepresenting_and_quasiIso_morseToCubicalChains_comp_cubicalToSingular`. -/
theorem nonempty_morseHomology_iso_singularHomology (n : ℕ) :
    Nonempty ((h.morseComplex hf).homology n ≅
      ((singularChains (ZMod 2)).obj (TopCat.of M)).homology n) :=
  let ⟨φ, _⟩ := h.exists_quasiIso_morseComplex_singularChains hf
  ⟨asIso (homologyMap φ n)⟩

end IsMorseSmale

end ModTwo

end IsAdaptedPseudoGradient

end TauCeti
