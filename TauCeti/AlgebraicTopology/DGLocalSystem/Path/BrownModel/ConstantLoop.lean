/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Pullback
public import TauCeti.Topology.MappingSpace.Sphere.MooreReplacement

/-!
# The homology of a space with coefficients pulled back along the constant loops

Let `Q` be a path-connected space, `x` a point of `Q`, `𝓛₀Q` its contractible free loops,
`i_Q : Q → 𝓛₀Q` the inclusion of the constant loops (`TauCeti.constContractibleLoop`) and `⋆` the
constant loop at `x`. The DG local system `𝓕 = C_*(Ω𝓛₀Q)` of the inclusion of `⋆` into `𝓛₀Q`
(`TauCeti.fibrationLocalSystem`) is the one through which Barraud, Damian, Humilière and Oancea
detect the higher homotopy of `Q` in the proof of their Proposition 5.11. This file computes the
homology of `Q` with coefficients in its pullback `i_Q^* 𝓕`, and the direct map
`i_{Q*} : H_*(Q; i_Q^* 𝓕) → H_*(𝓛₀Q; 𝓕)`, both computed by Brown models
(`TauCeti.BrownModel`).

* The base change along `i_Q` of the based path fibration of `𝓛₀Q`, the Moore-path replacement of
  the inclusion of `⋆`, is the space `P_{⋆→Q} 𝓛₀Q` of Moore paths in `𝓛₀Q` from `⋆` to a constant
  loop (`TauCeti.BasedConstContractibleMoorePaths`), through the homeomorphism
  `TauCeti.constContractibleLoopPullbackHomeomorph`.
* So Brown's theorem with pulled-back coefficients
  (`TauCeti.BrownModel.pullbackFibrationHomologyIso`) gives
  `H_*(Q; i_Q^* 𝓕) ≅ H_*(P_{⋆→Q} 𝓛₀Q)`
  (`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso`), hence
  `H_*(Q; i_Q^* 𝓕) ≅ H_*(Ω²Q)` for the double loop space `Ω²Q = Ω (Ω Q x) (Path.refl x)`, through
  `P_{⋆→Q} 𝓛₀Q ≃ Ω²Q` (`TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`).
* The homology of `𝓛₀Q` with coefficients in `𝓕` is that of the total space of the inclusion of
  `⋆`, a point (`TauCeti.BrownModel.fibrationHomologyIso`), and under these
  isomorphisms `i_{Q*}` is the map induced by `Ω²Q → pt`
  (`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`). So the kernel of `i_{Q*}`
  corresponds to the kernel of `H_*(Ω²Q) → H_*(pt)`, the reduced homology of `Ω²Q`, which is also
  the kernel of the inclusion of path spaces computed in
  `TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel`.

## Main definitions

* `TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso`:
  `H^{-n}(i_Q^* 𝓕 ⊗ K_m) ≅ H_n(P_{⋆→Q} 𝓛₀Q)`.
* `TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`:
  `H^{-n}(i_Q^* 𝓕 ⊗ K_m) ≅ H_n(Ω²Q)`.

## Main results

* `TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`: `i_{Q*}` is the map induced by
  `Ω²Q → pt`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 13.2.5.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex MooreReplacement
open scoped Topology.Homotopy

variable (Q : Type) [TopologicalSpace Q] (x : Q)

namespace BrownModel

variable [PathConnectedSpace Q] {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}
  (M : BrownModel Q x H R P ind)

/-- **The homology of `Q` with coefficients pulled back along the constant loops.** Let `Q` be a
path-connected space, `x` a point of `Q`, `⋆` the constant loop at `x` in the contractible free
loops `𝓛₀Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion of `⋆` into `𝓛₀Q`, and `M` a
Brown model at `x`. The homology in degree `-n` of the twisted complex of `M` with coefficients in
the pullback `i_Q^* 𝓕` along the constant loops `i_Q : Q → 𝓛₀Q` is isomorphic to the cubical
singular homology `H_n(P_{⋆→Q} 𝓛₀Q)` of the Moore paths in `𝓛₀Q` from `⋆` to a constant loop. -/
def constContractibleLoopPullbackHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n :=
  M.pullbackFibrationHomologyIso constContractibleLoop rfl _ n ≪≫
    (ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R
      (constContractibleLoopPullbackHomeomorph Q x).toHomotopyEquiv).toHomologyIso n

/-- `TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` is
`TauCeti.BrownModel.pullbackFibrationHomologyIso` followed by the map induced by the homeomorphism
`TauCeti.constContractibleLoopPullbackHomeomorph`. -/
@[simp]
theorem constContractibleLoopPullbackHomologyIso_hom (n : ℕ) :
    (M.constContractibleLoopPullbackHomologyIso Q x n).hom =
      (M.pullbackFibrationHomologyIso constContractibleLoop rfl _ n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (constContractibleLoopPullbackHomeomorph Q x).toContinuousMap)) n := by
  have he : (constContractibleLoopPullbackHomeomorph Q x).toHomotopyEquiv.toFun =
      (constContractibleLoopPullbackHomeomorph Q x).toContinuousMap :=
    ContinuousMap.ext fun y ↦ congrFun (Homeomorph.coe_toHomotopyEquiv _) y
  rw [constContractibleLoopPullbackHomologyIso, Iso.trans_hom, HomotopyEquiv.toHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv_hom, he]

/-- **The homology of `Q` with coefficients pulled back along the constant loops is that of the
double loop space.** For a path-connected space `Q`, a point `x`, the DG local system
`𝓕 = C_*(Ω𝓛₀Q)` of the inclusion of the constant loop `⋆` at `x` into `𝓛₀Q` and a Brown model `M`
at `x`, the homology in degree `-n` of the twisted complex of `M` with coefficients in `i_Q^* 𝓕` is
isomorphic to the cubical singular homology `H_n(Ω²Q)` of `Ω²Q = Ω (Ω Q x) (Path.refl x)`, through
`P_{⋆→Q} 𝓛₀Q ≃ Ω²Q` (`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`). -/
def constContractibleLoopPullbackDoubleLoopHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of (Ω (Ω Q x) (Path.refl x)))).homology n :=
  M.constContractibleLoopPullbackHomologyIso Q x n ≪≫
    (ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R
      (basedConstContractibleMoorePathsHomotopyEquiv Q x)).toHomologyIso n

/-- `TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso` is
`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` followed by the map induced by the
homotopy equivalence `TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`. -/
@[simp]
theorem constContractibleLoopPullbackDoubleLoopHomologyIso_hom (n : ℕ) :
    (M.constContractibleLoopPullbackDoubleLoopHomologyIso Q x n).hom =
      (M.constContractibleLoopPullbackHomologyIso Q x n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsHomotopyEquiv Q x).toFun)) n := by
  rw [constContractibleLoopPullbackDoubleLoopHomologyIso, Iso.trans_hom,
    HomotopyEquiv.toHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv_hom]

variable {S : Type} {indS : S → ℤ}
  (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H R S indS)

/-- **The direct map of the constant loops is the map from the double loop space to a point.** Let
`Q` be a path-connected space, `x` a point of `Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the
inclusion of the constant loop `⋆` at `x` into `𝓛₀Q`, `M` and `N` Brown models at `x` and `⋆`, and
`ν` a continuation cocycle lifting the constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`, as given
by `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the isomorphisms
`H(Q; i_Q^* 𝓕) ≅ H_n(Ω²Q)`
(`TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`) and
`H(𝓛₀Q; 𝓕) ≅ H_n(pt)` (`TauCeti.BrownModel.fibrationHomologyIso`), the direct
map `i_{Q*}` (`TauCeti.RowFiniteContinuationCocycle.directMap`) is the map induced by `Ω²Q → pt`,
whose kernel is the reduced homology of `Ω²Q`. -/
theorem homologyMap_directMap_constContractibleLoop
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (k y) +
        rowFiniteSignedMap (R := R)
          (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R)
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) R) k
          ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R) N.comparison (ν.ν y))
    (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n) ≫
        (N.fibrationHomologyIso
          (ContinuousMap.const Unit (constContractibleLoop x)) n).hom =
      (M.constContractibleLoopPullbackDoubleLoopHomologyIso Q x n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (ContinuousMap.const (Ω (Ω Q x) (Path.refl x)) ()))) n := by
  rewrite [homologyMap_directMap_fibrationHomologyIso_hom M N ν hk_mem hk,
    constContractibleLoopPullbackDoubleLoopHomologyIso_hom,
    constContractibleLoopPullbackHomologyIso_hom, Category.assoc, Category.assoc,
    ← homologyMap_comp, ← homologyMap_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
  -- The two maps to the point `Unit` agree.
  exact congrArg
    (fun f ↦ _ ≫ homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) n)
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)

end BrownModel

end TauCeti
