/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Pullback
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel
public import TauCeti.Topology.MappingSpace.Sphere.Moore.Replacement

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
* For an aspherical `Q`, such as a torus `ι → S¹` (`Circle.isAspherical_pi`), `i_Q` is a weak
  homotopy equivalence, so `i_{Q*}` is an isomorphism for every DG local system on `𝓛₀Q`, not only
  for `𝓕` (`TauCeti.BrownModel.quasiIso_directMap_constContractibleLoop`): no choice of DG
  coefficients makes its kernel nonzero.

Read in singular homology, through the comparison of cubical and singular homology, the two sides
are `H_n(P_{⋆→Q} 𝓛₀Q)` (`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`) and
the homology `H_n(P_{⋆→𝓛₀Q} 𝓛₀Q)` of the contractible space of Moore paths in `𝓛₀Q` starting at
`⋆` (`TauCeti.BrownModel.constContractibleLoopFibrationSingularHomologyIso`), and `i_{Q*}` is the
map induced by the inclusion `P_{⋆→Q} 𝓛₀Q → P_{⋆→𝓛₀Q} 𝓛₀Q`
(`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom`).
The kernel of that inclusion is computed in
`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel` and
`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel`, and the results there become
Proposition 5.11 of Barraud, Damian, Humilière and Oancea for `i_{Q*}` itself.

* The kernel of `i_{Q*}` in degree `-n` is the reduced homology `H~ₙ(Ω²Q)`
  (`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`).
* If `π₂(Q, x)` is nontrivial, the kernel of `i_{Q*}` in degree `0` contains a copy of the
  coefficient ring, an infinite cyclic subgroup over `ℤ`
  (`exists_injective_homologyMap_directMap_constContractibleLoop_zero` in `TauCeti.BrownModel`).
* The map `i_{Q*}` vanishes in every negative degree `-(n + 1)`
  (`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop_succ_eq_zero`). If moreover
  `π_{j+2}(Q, x)` vanishes for `j ≤ n`, then over `ℤ` its kernel there is `π_{n+3}(Q, x)`
  (`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`).
* Over `ℤ`, if the higher homotopy groups of `Q` detect an integer `d`
  (`TauCeti.HomotopyGroupsDetectDegree`), some class in the kernel of `i_{Q*}` is not killed by `d`
  (`TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`); over
  `ℤ/2`, if `π₂(Q, x)` is nontrivial or squaring is not onto some `π_{ℓ+3}(Q, x)`, the kernel of
  `i_{Q*}` is nonzero in some degree
  (`TauCeti.BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two`).
* Over `ℤ`, a path-connected `Q` is aspherical exactly when `i_{Q*}` is injective in every degree
  (`isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop` in
  `TauCeti.BrownModel`).

These statements carry the Brown models and the continuation cocycle lifting `i_Q` as hypotheses,
as `TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop` does, so they hold for every
such choice.

## Main definitions

* `TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso`:
  `H^{-n}(i_Q^* 𝓕 ⊗ K_m) ≅ H_n(P_{⋆→Q} 𝓛₀Q)`.
* `TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`:
  `H^{-n}(i_Q^* 𝓕 ⊗ K_m) ≅ H_n(Ω²Q)`.
* `TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`,
  `TauCeti.BrownModel.constContractibleLoopFibrationSingularHomologyIso`: the two sides of `i_{Q*}`
  in singular homology.
* `TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`:
  `ker i_{Q*} ≅ H~ₙ(Ω²Q)`.
* `TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`:
  `ker i_{Q*} ≅ π_{n+3}(Q, x)` below the first nontrivial higher homotopy group.

## Main results

* `TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`: `i_{Q*}` is the map induced by
  `Ω²Q → pt`.
* `TauCeti.BrownModel.quasiIso_directMap_constContractibleLoop`: for aspherical `Q`, `i_{Q*}` is an
  isomorphism with coefficients in every DG local system.
* `TauCeti.BrownModel.homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom`:
  `i_{Q*}` is the map induced by the inclusion of path spaces.
* `TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`:
  **Proposition 5.11** for `i_{Q*}`.
* `isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop` in
  `TauCeti.BrownModel`: asphericity is the injectivity of `i_{Q*}`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 13.2.5.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex MooreReplacement AlgebraicTopology
open scoped Topology.Homotopy

universe uM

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
  rw [homologyMap_directMap_fibrationHomologyIso_hom M N ν hk_mem hk]
  simp only [constContractibleLoopPullbackDoubleLoopHomologyIso_hom,
    constContractibleLoopPullbackHomologyIso_hom, Category.assoc, ← homologyMap_comp,
    ← CategoryTheory.Functor.map_comp]
  -- The two sides differ only in their map to `Unit`, and any two such maps are equal.
  exact congrArg (fun f ↦ _ ≫ homologyMap ((normalizedCubicalChainComplex R).map f) n)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

omit [PathConnectedSpace Q] in
/-- **For an aspherical space the direct map of the constant loops is an isomorphism, for every DG
local system.** Let `Q` be aspherical, `x` a point of `Q`, `M` and `N` Brown models at `x` and at
the constant loop `⋆` in `𝓛₀Q`, and `ν` a continuation cocycle lifting the constant loops
`i_Q : Q → 𝓛₀Q` up to a homotopy `k`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Then `i_Q` is a weak homotopy
equivalence, and the direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` is an isomorphism for every
DG local system `𝓕` on `(𝓛₀Q, ⋆)`. For the DG local system `C_*(Ω𝓛₀Q)` of the inclusion of `⋆`,
whose `i_{Q*}` is the map `H_*(Ω²Q) → H_*(pt)`
(`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`), this reflects that `Ω²Q` is
weakly contractible. -/
theorem quasiIso_directMap_constContractibleLoop (hQ : IsAspherical Q x)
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
    (𝓕 : DGLocalSystem.{uM} (contractibleLoops Q) (constContractibleLoop x) R) :
    QuasiIso (ν.directMap 𝓕) :=
  M.quasiIso_directMap N
    (hQ.isWeakHomotopyEquivalence_constContractibleLoop.mooreLoopSpaceMap rfl) ν hk_mem hk 𝓕

/-! ### The direct map of the constant loops on singular homology -/

/-- **The homology of `Q` with coefficients pulled back along the constant loops, in singular
homology.** For a path-connected space `Q`, a point `x`, the DG local system `𝓕 = C_*(Ω𝓛₀Q)` of
the inclusion of the constant loop `⋆` at `x` into `𝓛₀Q` and a Brown model `M` at `x`, the homology
in degree `-n` of the twisted complex of `M` with coefficients in `i_Q^* 𝓕` is isomorphic to the
singular homology `H_n(P_{⋆→Q} 𝓛₀Q)` of the Moore paths in `𝓛₀Q` from `⋆` to a constant loop. -/
def constContractibleLoopPullbackSingularHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n) ≅
      ((singularChains R).obj (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n :=
  M.constContractibleLoopPullbackHomologyIso Q x n ≪≫
    (singularCubicalHomologyIso R (TopCat.of (BasedConstContractibleMoorePaths Q x)) n).symm

/-- `TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso` is
`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` followed by the inverse of the
comparison of cubical and singular homology. -/
@[simp]
theorem constContractibleLoopPullbackSingularHomologyIso_hom (n : ℕ) :
    (M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom =
      (M.constContractibleLoopPullbackHomologyIso Q x n).hom ≫
        (singularCubicalHomologyIso R (TopCat.of (BasedConstContractibleMoorePaths Q x)) n).inv :=
  (rfl)

/-- **The homology of the contractible free loops with coefficients in the path fibration, in
singular homology.** For a point `x` of `Q`, the DG local system `𝓕 = C_*(Ω𝓛₀Q)` of the inclusion
of the constant loop `⋆` at `x` into `𝓛₀Q` and a Brown model `N` at `⋆`, the homology in degree
`-n` of the twisted complex of `N` with coefficients in `𝓕` is isomorphic to the singular homology
`H_n(P_{⋆→𝓛₀Q} 𝓛₀Q)` of the Moore paths in `𝓛₀Q` starting at `⋆`. This space is contractible, so
both sides are the homology of a point. -/
def constContractibleLoopFibrationSingularHomologyIso (n : ℕ) :
    (N.cocycle.coefficientCochainComplex
        (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
          (constContractibleLoop x)).isDGRightModule).homology (-n) ≅
      ((singularChains R).obj
        (TopCat.of (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)))).homology n :=
  -- The map from the contractible space `P_{⋆→𝓛₀Q} 𝓛₀Q` to a point induces an isomorphism on
  -- singular homology.
  haveI : IsIso (homologyMap ((singularChains R).map (TopCat.ofHom (ContinuousMap.const
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) ()))) n) := by
    rw [← singularHomologyFunctor_obj_map_eq_homologyMap]
    exact isIso_singularHomologyFunctor_map_of_contractibleSpace (ModuleCat.of R R) _ n
  N.fibrationHomologyIso (ContinuousMap.const Unit (constContractibleLoop x)) n ≪≫
    (singularCubicalHomologyIso R (TopCat.of Unit) n).symm ≪≫
      (asIso (homologyMap ((singularChains R).map (TopCat.ofHom (ContinuousMap.const
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) ()))) n)).symm

/-- `TauCeti.BrownModel.constContractibleLoopFibrationSingularHomologyIso`, followed by the
isomorphism induced on singular homology by the map from the contractible space
`P_{⋆→𝓛₀Q} 𝓛₀Q` to a point, is `TauCeti.BrownModel.fibrationHomologyIso` followed by the inverse
of the comparison of cubical and singular homology. -/
-- Not a simp lemma: `TauCeti.singularChainComplexFunctor_obj_map` rewrites the chain map inside
-- the left-hand side first, so the `simpNF` linter rejects it.
@[reassoc]
theorem constContractibleLoopFibrationSingularHomologyIso_hom_comp (n : ℕ) :
    (N.constContractibleLoopFibrationSingularHomologyIso Q x n).hom ≫
        homologyMap ((singularChains R).map (TopCat.ofHom (ContinuousMap.const
          (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) ()))) n =
      (N.fibrationHomologyIso (ContinuousMap.const Unit (constContractibleLoop x)) n).hom ≫
        (singularCubicalHomologyIso R (TopCat.of Unit) n).inv := by
  simp [constContractibleLoopFibrationSingularHomologyIso]

section Kernel

open Limits
open scoped Topology

variable {Q x M N}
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

include hk_mem hk

/-- **The direct map of the constant loops is the inclusion of path spaces.** Let `Q` be a
path-connected space, `x` a point of `Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion
of the constant loop `⋆` at `x` into `𝓛₀Q`, `M` and `N` Brown models at `x` and `⋆`, and `ν` a
continuation cocycle lifting the constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the isomorphisms
`H(Q; i_Q^* 𝓕) ≅ H_n(P_{⋆→Q} 𝓛₀Q)`
(`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`) and
`H(𝓛₀Q; 𝓕) ≅ H_n(P_{⋆→𝓛₀Q} 𝓛₀Q)`
(`TauCeti.BrownModel.constContractibleLoopFibrationSingularHomologyIso`) with singular homology,
the direct map `i_{Q*}` is the map induced by the inclusion `P_{⋆→Q} 𝓛₀Q → P_{⋆→𝓛₀Q} 𝓛₀Q`
(`TauCeti.basedConstContractibleMoorePathsInclusion`). -/
@[reassoc]
theorem homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n) ≫
        (N.constContractibleLoopFibrationSingularHomologyIso Q x n).hom =
      (M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom ≫
        homologyMap ((singularChains R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n := by
  -- Compose both sides with the isomorphism induced by the map from the contractible space
  -- `P_{⋆→𝓛₀Q} 𝓛₀Q` to a point. Both sides then end with a map from `P_{⋆→Q} 𝓛₀Q` to a point,
  -- through cubical homology on the left and singular homology on the right.
  have : IsIso (homologyMap ((singularChains R).map (TopCat.ofHom (ContinuousMap.const
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) ()))) n) := by
    rw [← singularHomologyFunctor_obj_map_eq_homologyMap]
    exact isIso_singularHomologyFunctor_map_of_contractibleSpace (ModuleCat.of R R) _ n
  rw [← cancel_mono (homologyMap ((singularChains R).map (TopCat.ofHom (ContinuousMap.const
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) ()))) n),
    Category.assoc, constContractibleLoopFibrationSingularHomologyIso_hom_comp,
    reassoc_of% homologyMap_directMap_constContractibleLoop Q x M N ν hk_mem hk n]
  -- Both composites `P_{⋆→Q} 𝓛₀Q → pt` are the constant map, and what remains is the
  -- naturality of the comparison of cubical and singular homology.
  simp only [constContractibleLoopPullbackDoubleLoopHomologyIso_hom,
    constContractibleLoopPullbackSingularHomologyIso_hom, Category.assoc, ← homologyMap_comp,
    ← homologyMap_comp_assoc, ← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp,
    ContinuousMap.const_comp, cancel_epi, Iso.eq_inv_comp,
    ← singularCubicalHomologyIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The kernel of `i_{Q*}` is the reduced homology of the double loop space.** Let `Q` be a
path-connected space, `x` a point of `Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion
of the constant loop `⋆` at `x` into `𝓛₀Q`, `M` and `N` Brown models at `x` and `⋆`, and `ν` a
continuation cocycle lifting the constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`. The kernel
of the direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` in degree `-n` is isomorphic to the reduced
singular homology `H~ₙ(Ω²Q)` of `Ω²Q = Ω (Ω Q x) (Path.refl x)`. -/
def kernelHomologyMapDirectMapConstContractibleLoopIso (n : ℕ) :
    kernel (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
        (TopCat.of (Ω (Ω Q x) (Path.refl x))) :=
  kernel.mapIso _ (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x)))
      (M.constContractibleLoopPullbackSingularHomologyIso Q x n)
      (N.constContractibleLoopFibrationSingularHomologyIso Q x n)
      (by
        rw [singularHomologyFunctor_obj_map_eq_homologyMap]
        exact homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom
          ν hk_mem hk n) ≪≫
    kernelBasedConstContractibleMoorePathsInclusionIso (ModuleCat.of R R) Q x n

/-- The inverse of `TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`,
followed by the inclusion of the kernel of `i_{Q*}`, is the map induced on reduced homology by the
homotopy inverse `Ω²Q → P_{⋆→Q} 𝓛₀Q`, followed by the inclusion of reduced homology and by the
inverse of `TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`. -/
@[reassoc (attr := simp)]
theorem kernelHomologyMapDirectMapConstContractibleLoopIso_inv_ι (n : ℕ) :
    (kernelHomologyMapDirectMapConstContractibleLoopIso ν hk_mem hk n).inv ≫ kernel.ι _ =
      (reducedSingularHomologyFunctor (ModuleCat.of R R) n).map
          (TopCat.ofHom (basedConstContractibleMoorePathsHomotopyEquiv Q x).invFun) ≫
        (reducedSingularHomologyι (ModuleCat.of R R) n).app
          (TopCat.of (BasedConstContractibleMoorePaths Q x)) ≫
        (M.constContractibleLoopPullbackSingularHomologyIso Q x n).inv := by
  simp only [kernelHomologyMapDirectMapConstContractibleLoopIso, Iso.trans_inv, Category.assoc,
    kernel.mapIso, kernel.lift_ι]
  rw [kernelBasedConstContractibleMoorePathsInclusionIso_inv_ι_assoc]

/-- A class of `H(Q; i_Q^* 𝓕)` lies in the kernel of `i_{Q*}` exactly when its image in
`H_n(P_{⋆→Q} 𝓛₀Q)` (`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`) lies in
the kernel of the map induced by the inclusion `P_{⋆→Q} 𝓛₀Q → P_{⋆→𝓛₀Q} 𝓛₀Q`. -/
theorem homologyMap_directMap_constContractibleLoop_eq_zero_iff (n : ℕ)
    (z : (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n)) :
    homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-n) z = 0 ↔
      homologyMap ((singularChains R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n
        ((M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom z) = 0 := by
  rw [← ModuleCat.comp_apply,
    ← homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom ν hk_mem hk n,
    ModuleCat.comp_apply]
  exact (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective
    (N.constContractibleLoopFibrationSingularHomologyIso Q x n).hom).1 inferInstance)).symm

/-- The inverse of `TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso` sends a
class of `H_n(P_{⋆→Q} 𝓛₀Q)` in the kernel of the map induced by the inclusion
`P_{⋆→Q} 𝓛₀Q → P_{⋆→𝓛₀Q} 𝓛₀Q` to a class in the kernel of `i_{Q*}`. The class is given in the
singular homology functor, whose value is the homology of the singular chains by definition
(`TauCeti.singularHomologyFunctor_obj_obj`). -/
theorem homologyMap_directMap_constContractibleLoopPullbackSingularHomologyIso_inv_apply_eq_zero
    (n : ℕ) (w : ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (BasedConstContractibleMoorePaths Q x)))
    (hw : (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))).hom w = 0) :
    homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)
      ((M.constContractibleLoopPullbackSingularHomologyIso Q x n).inv w) = 0 := by
  rw [homologyMap_directMap_constContractibleLoop_eq_zero_iff ν hk_mem hk,
    (M.constContractibleLoopPullbackSingularHomologyIso Q x n).inv_hom_id_apply w,
    ← singularHomologyFunctor_obj_map_eq_homologyMap]
  exact hw

/-- The direct map `i_{Q*}` is injective in degree `-n` exactly when the map induced on `Hₙ` by the
inclusion `P_{⋆→Q} 𝓛₀Q → P_{⋆→𝓛₀Q} 𝓛₀Q` is. -/
theorem injective_homologyMap_directMap_constContractibleLoop_iff (n : ℕ) :
    Function.Injective (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)) ↔
      Function.Injective (homologyMap ((singularChains R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n) := by
  rw [← ModuleCat.mono_iff_injective, ← ModuleCat.mono_iff_injective,
    ← mono_comp_iff_of_mono (homologyMap (ν.directMap (fibrationLocalSystem R
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n))
      (N.constContractibleLoopFibrationSingularHomologyIso Q x n).hom,
    homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom ν hk_mem hk n,
    mono_comp_iff_of_isIso (M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom]

/-- **Proposition 5.11 of Barraud–Damian–Humilière–Oancea, case `k = 2`.** If `π₂(Q, x)` is
nontrivial, the kernel of the direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` of the constant
loops in degree `0`, for the DG local system `𝓕 = C_*(Ω𝓛₀Q)`, contains a copy of the coefficient
ring `R`; for `R = ℤ` this is an infinite cyclic subgroup. -/
theorem exists_injective_homologyMap_directMap_constContractibleLoop_zero
    [Nontrivial (π_ 2 Q x)] :
    ∃ f : R →ₗ[R] (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology 0,
      Function.Injective f ∧ ∀ r, homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
          0 (f r) = 0 := by
  obtain ⟨g, hg, hg0⟩ := exists_injective_singularHomology_basedConstContractibleMoorePaths_zero
    (R := R) x
  let e := (M.constContractibleLoopPullbackSingularHomologyIso Q x 0).symm.toLinearEquiv
  exact ⟨e.toLinearMap ∘ₗ g, e.injective.comp hg, fun r ↦
    homologyMap_directMap_constContractibleLoopPullbackSingularHomologyIso_inv_apply_eq_zero
      ν hk_mem hk 0 (g r) (hg0 r)⟩

/-- **The direct map of the constant loops vanishes in negative cohomological degrees.** For the
DG local system `𝓕 = C_*(Ω𝓛₀Q)`, the homology of `𝓛₀Q` with coefficients in `𝓕` is that of a
point, so `i_{Q*}` is zero in degree `-(n + 1)` and its kernel there is all of
`H(Q; i_Q^* 𝓕)`. -/
theorem homologyMap_directMap_constContractibleLoop_succ_eq_zero (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
      (-(n + 1 : ℕ)) = 0 := by
  have h0 : homologyMap ((singularChains R).map
      (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) (n + 1) = 0 :=
    singularHomologyMap_basedConstContractibleMoorePathsInclusion_succ_eq_zero
      (ModuleCat.of R R) Q x n
  rw [← cancel_mono (N.constContractibleLoopFibrationSingularHomologyIso Q x (n + 1)).hom,
    homologyMap_directMap_constContractibleLoopFibrationSingularHomologyIso_hom ν hk_mem hk, h0,
    comp_zero, zero_comp]

end Kernel

end BrownModel

namespace BrownModel

open scoped Topology

variable {Q x} [PathConnectedSpace Q] {H : Type*} {P S : Type} {ind : P → ℤ} {indS : S → ℤ}

section Integral

open Limits

variable {M : BrownModel Q x H ℤ P ind}
  {N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H ℤ S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (k y) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) ℤ) k
        ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ) N.comparison (ν.ν y))

include hk_mem hk

/-- **Proposition 5.11 of Barraud–Damian–Humilière–Oancea, case `k > 2`.** Let `Q` be a
path-connected space, `x` a point of `Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion
of the constant loop `⋆` at `x` into `𝓛₀Q`, `M` and `N` Brown models at `x` and `⋆` over `ℤ`, and
`ν` a continuation cocycle lifting the constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`. If
`π_{j+2}(Q, x)` vanishes for `j ≤ n`, the first possibly nontrivial higher homotopy group being
`π_{n+3}(Q, x)`, then the kernel of the direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` in degree
`-(n + 1)`, which is the whole group `H(Q; i_Q^* 𝓕)` there
(`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop_succ_eq_zero`), is isomorphic to
`π_{n+3}(Q, x)`. -/
def kernelHomologyMapDirectMapConstContractibleLoopAddEquiv (n : ℕ)
    (hQ : ∀ j ≤ n, Subsingleton (π_ (j + 2) Q x)) :
    Additive (π_ (n + 3) Q x) ≃+ ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ) :=
  (basedConstContractibleMoorePathsHomologyAddEquiv x n hQ).trans
    (kernelIsoOfEq (homologyMap_directMap_constContractibleLoop_succ_eq_zero ν hk_mem hk n) ≪≫
      kernelZeroIsoSource ≪≫
      M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).symm.toLinearEquiv.toAddEquiv

/-- `TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`, followed by the
inclusion of the kernel of `i_{Q*}`, is the Hurewicz isomorphism
`TauCeti.basedConstContractibleMoorePathsHomologyAddEquiv` of the path space `P_{⋆→Q} 𝓛₀Q`,
followed by the inverse of `TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`. -/
theorem kernel_ι_kernelHomologyMapDirectMapConstContractibleLoopAddEquiv_apply (n : ℕ)
    (hQ : ∀ j ≤ n, Subsingleton (π_ (j + 2) Q x)) (a : Additive (π_ (n + 3) Q x)) :
    kernel.ι (homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ)))
        (kernelHomologyMapDirectMapConstContractibleLoopAddEquiv ν hk_mem hk n hQ a) =
      (M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).inv
        (basedConstContractibleMoorePathsHomologyAddEquiv x n hQ a) := by
  have h : (kernelIsoOfEq
      (homologyMap_directMap_constContractibleLoop_succ_eq_zero ν hk_mem hk n) ≪≫
      kernelZeroIsoSource ≪≫ M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).inv ≫
        kernel.ι _ = (M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).inv := by
    simp [kernelZeroIsoSource_inv]
  exact ConcreteCategory.congr_hom h _

/-- **Proposition 5.11 of Barraud–Damian–Humilière–Oancea.** Let `Q` be a path-connected space,
`x` a point of `Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion of the constant loop `⋆`
at `x` into `𝓛₀Q`, `M` and `N` Brown models at `x` and `⋆` over `ℤ`, and `ν` a continuation cocycle
lifting the constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`. If the higher homotopy groups of
`Q` detect the degree `d` (`TauCeti.HomotopyGroupsDetectDegree`: `π₂(Q, x)` is nontrivial and
`d ≠ 0`, or the first nontrivial group above `π₂` has an element not killed by `d`, or some
`π_{ℓ+3}(Q, x)` is annihilated by no power `dᵐ`), then some class in the kernel of the direct map
`i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` is not killed by `d`. -/
theorem exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop {d : ℤ}
    (h : HomotopyGroupsDetectDegree Q x d) :
    ∃ (n : ℕ) (z : _), homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-n) z = 0 ∧ d • z ≠ 0 := by
  obtain ⟨n, w, hw, hdw⟩ :=
    h.exists_smul_ne_zero_singularHomology_basedConstContractibleMoorePaths x
  let e := M.constContractibleLoopPullbackSingularHomologyIso Q x n
  refine ⟨n, e.inv w,
    homologyMap_directMap_constContractibleLoopPullbackSingularHomologyIso_inv_apply_eq_zero
      ν hk_mem hk n w hw, fun h0 ↦ hdw ?_⟩
  have := congrArg e.hom h0
  rwa [map_zsmul, e.inv_hom_id_apply w, map_zero] at this

/-- **Asphericity is the injectivity of `i_{Q*}`** (Lemma 3.41 of Barraud–Damian–Humilière–Oancea,
read through the direct map of the constant loops). Let `Q` be a path-connected space, `x` a point
of `Q`, `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion of the constant loop `⋆` at `x` into
`𝓛₀Q`, `M` and `N` Brown models at `x` and `⋆` over `ℤ`, and `ν` a continuation cocycle lifting
the constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`. Then `Q` is aspherical exactly when the
direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)` is injective in every degree. -/
theorem isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop :
    IsAspherical Q x ↔ ∀ n : ℕ, Function.Injective (homologyMap (ν.directMap
      (fibrationLocalSystem ℤ (ContinuousMap.const Unit (constContractibleLoop x))
        (constContractibleLoop x))) (-n)) := by
  rw [
    isAspherical_iff_forall_injective_singularHomologyMap_basedConstContractibleMoorePathsInclusion]
  exact forall_congr' fun n ↦
    (injective_homologyMap_directMap_constContractibleLoop_iff ν hk_mem hk n).symm

end Integral

section ZModTwo

variable {M : BrownModel Q x H (ZMod 2) P ind}
  {N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H (ZMod 2) S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap (ZMod 2) constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H
    (ZMod 2)}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H (ZMod 2) (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H (ZMod 2) (k y) +
      rowFiniteSignedMap (R := ZMod 2)
        (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) (ZMod 2))
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) (ZMod 2)) k
        ((M.cocycle.map (loopChainMap (ZMod 2) constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) (ZMod 2)) N.comparison
          (ν.ν y))

include hk_mem hk

/-- **The mod-two kernel of `i_{Q*}` is nonzero** (the input to Theorem 5.15 of
Barraud–Damian–Humilière–Oancea). Let `Q` be a path-connected space, `x` a point of `Q`,
`𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion of the constant loop `⋆` at `x` into `𝓛₀Q`,
`M` and `N` Brown models at `x` and `⋆` over `ℤ/2`, and `ν` a continuation cocycle lifting the
constant loops `i_Q : Q → 𝓛₀Q` up to a homotopy `k`. If `π₂(Q, x)` is nontrivial, or squaring is
not surjective on some `π_{ℓ+3}(Q, x)`, then the direct map `i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)`
has a nonzero kernel in some degree. -/
theorem exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two
    (h : Nontrivial (π_ 2 Q x) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) Q x ↦ a ^ 2) :
    ∃ (n : ℕ) (z : _), homologyMap (ν.directMap (fibrationLocalSystem (ZMod 2)
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-n) z = 0 ∧ z ≠ 0 := by
  obtain ⟨n, w, hw, hw0⟩ :=
    exists_ne_zero_singularHomology_zmod_two_basedConstContractibleMoorePaths x h
  let e := M.constContractibleLoopPullbackSingularHomologyIso Q x n
  refine ⟨n, e.inv w,
    homologyMap_directMap_constContractibleLoopPullbackSingularHomologyIso_inv_apply_eq_zero
      ν hk_mem hk n w hw, fun h0 ↦ hw0 ?_⟩
  have := congrArg e.hom h0
  rwa [e.inv_hom_id_apply w, map_zero] at this

end ZModTwo

end BrownModel

end TauCeti
