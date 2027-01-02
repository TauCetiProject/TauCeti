/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal
public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.Algebra.Homology.DG.Twisted.Shift
public import TauCeti.Algebra.Homology.DG.Twisted.Transpose
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum

/-!
# DG Morse cochains and relative chains of a region

Let `D` be a DG Morse datum of a region `W` of a closed manifold `M` of dimension `n`, for a map
`φ : W → Y` to a based space, and let `𝓕` be a DG local system on `Y`. This file defines two
complexes dual to the DG Morse complex of `D`, the cochains and the relative chains, and the
algebraic form of Lefschetz duality between them. The constructions are algebraic operations on the
Barraud–Cornea cocycle of `D`, and apply to every datum. Their topological meaning needs hypotheses
on `D`, stated below.

**Cochains.** The transpose of the Barraud–Cornea cocycle `m` of `D` has the entry
`± m x y` from `y` to `x`, and runs up the Morse function. It takes values in the opposite of the
algebra `C_*(Ω_{y₀} Y)`, and the reversal of loops carries it back to `C_*(Ω_{y₀} Y)`. The twisted
complexes of this **cochain cocycle** (`TauCeti.DGMorseRegionDatum.cochainCocycle`) are the DG Morse
cochains of `D` (`TauCeti.DGMorseRegionDatum.cochainComplexFunctor`). A critical point of index `i`
is a generator of cohomological degree `i`.

**Relative chains.** A critical point of `f` of index `i` is a critical point of `-f` of index
`n - i`, and a trajectory of `-f` is one of `f` read backwards. The **relative cocycle**
(`TauCeti.DGMorseRegionDatum.relativeCocycle`) is the cochain cocycle with its generators graded by
`n - i` instead of `-i`, where `n` is always the dimension of `M`. Its twisted complexes are the
relative complexes of `D` (`TauCeti.DGMorseRegionDatum.relativeComplexFunctor`). For the region
`univ` they are the DG Morse complexes of the opposite datum, whose chain system is read backwards
in the same way (`TauCeti.DGMorseDatum.negDGMorseComplexFunctorIsoRelative`, in
`TauCeti.Geometry.Manifold.Morse.DG.Datum.Relative`).

**Duality.** The two complexes differ only by the grading of their generators, so the relative
complex is the cochain complex shifted by `n`
(`TauCeti.DGMorseRegionDatum.relativeComplexFunctorIso`). In homology this identifies the homology
of the relative complex in degree `i` with that of the cochains in degree `n + i`, naturally in `𝓕`
(`TauCeti.DGMorseRegionDatum.lefschetzDualityIso`).

## Topological meaning

Assume that

* the chain system of `D` extends to the Latour cells
  (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`), and
* `W` is a sublevel region (`TauCeti.DGMorseRegionDatum.IsSublevelRegion`), that is, a union of path
  components of a strict sublevel `{f < b}`.

Then the DG Morse cochains are a model of the cohomology `H^*(W; φ^* 𝓕)`. For `c < b` such that `f`
has no critical value in `[c, b)`, the set `W_c = W ∩ {f ≤ c}` is a compact manifold of dimension
`n` with boundary `∂W_c = W ∩ {f = c}`, and its inclusion in `W` is a homotopy equivalence. The
function `-f` is smallest on `∂W_c`, and the relative complex is a model of the homology
`H_*(W_c, ∂W_c; φ^* 𝓕 ⊗ or)`, where `or` is the orientation local system of `W_c`. The factor `or`
appears because the signs in the relative cocycle come from orientations of the unstable manifolds
of `f`, and not of `-f`; an orientation of `W_c` trivialises it, and it disappears when `1` is the
only unit of the coefficients. With these identifications, the duality above is Lefschetz duality
`H_k(W_c, ∂W_c; φ^* 𝓕 ⊗ or) ≅ H^{n - k}(W_c; φ^* 𝓕)`, where `H_k` is the cohomology in degree `-k`.
These two identifications with topological invariants motivate the names in this file. They are not
formalised here, and no declaration of this file asserts them.

Neither hypothesis can be omitted.

* A datum only requires the chain system to represent fundamental classes of the trajectory spaces.
  Over `ℤ`, take a Morse function on the circle with one minimum and one maximum. The signs of the
  two trajectories can be chosen independently. If they are opposite, the cochains with constant
  coefficients compute the cohomology of the circle. If they are equal, the cochains compute its
  cohomology with coefficients in the nontrivial local system of rank one, and the chain system does
  not extend to the Latour cells.
* The region `W = {x}` for a minimum `x` of `f` is saturated, so a datum may have this region. If
  `n > 0`, it is not a sublevel region, and its relative complex has its generator in homological
  degree `n`, unlike the homology of a point.

## Continuation cocycles

A continuation cocycle `D₀.cocycle → D₁.cocycle` induces a morphism of
DG Morse complexes (`TauCeti.DGMorseRegionDatum.cocycleHom`). Its transpose induces a morphism of
cochains in the opposite direction (`TauCeti.DGMorseRegionDatum.cochainCocycleHom`),
contravariantly functorial, and cocycles joined by a parametrized cocycle induce the same map in
cohomology (`TauCeti.DGMorseRegionDatum.homologyMap_cochainCocycleHom_app_eq`).

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum`:

* `cochainCocycle`, `cochainComplexFunctor`: the DG Morse cochains of a datum.
* `relativeCocycle`, `relativeComplexFunctor`: the relative complexes of a datum, the cochains
  regraded by the dimension of the manifold.
* `relativeComplexFunctorIso`, `lefschetzDualityIso`: the algebraic form of Lefschetz duality, on
  complexes and in homology.
* `cochainCocycleHom`: the morphism of cochains induced by a continuation cocycle.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum`:

* `quasiIso_cochainComplexFunctor_map`, `quasiIso_relativeComplexFunctor_map`: invariance under
  quasi-isomorphisms of DG local systems.
* `cochainCocycleHom_refl`, `cochainCocycleHom_comp`: contravariant functoriality.
* `homologyMap_cochainCocycleHom_app_eq`: invariance under parametrized cocycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W : Set M} [DecidablePred (· ∈ W)]
  {Y : Type*} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y} {k : Type} [CommRing k]

/-! ### Cochains -/

section Cochain

variable (D : DGMorseRegionDatum E φ y₀ k)

/-- **The cochain cocycle of a DG Morse datum**: the transpose of its Barraud–Cornea cocycle, read
through the reversal of loops. A critical point of index `i` is a generator of degree `-i`. The body
is exposed so that the morphisms of cochains can be stated as continuation maps of the
transpose. -/
@[expose] def cochainCocycle :
    TwistingCocycle (R := k) (A := loopChainAlgebra Y y₀ k)
      (cubicalChainGrading (MooreLoopSpace Y y₀) k)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) k)
      (criticalPointsIn 𝓘(ℝ, E) D.morseFunction W)
      fun x ↦ -(manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ) :=
  (D.cocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)).map
    (loopChainOpReversal Y y₀ k)

/-- The cochain cocycle is the transposed Barraud–Cornea cocycle, read through the reversal of
loops. -/
theorem cochainCocycle_def :
    D.cochainCocycle =
      (D.cocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)).map
        (loopChainOpReversal Y y₀ k) :=
  (rfl)

/-- **The entries of the cochain cocycle**: the entry from `y` to `x` is
`-(-1) ^ ((ind x - ind y) choose 2)` times the reversal of the entry of the Barraud–Cornea cocycle
from `x` to `y`. -/
@[simp]
theorem cochainCocycle_m (y x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W) :
    D.cochainCocycle.m y x =
      -((InternalGrading.quadraticExponent ((manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ)
          - manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (y : M))).negOnePow •
        GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)
          (loopChainReversal Y y₀ k (D.cocycle.m x y))) := by
  rw [cochainCocycle_def, TwistingCocycle.map_m, TwistingCocycle.transpose_m, map_neg,
    map_zsmul_unit, loopChainOpReversal_op]

/-- **The DG Morse cochains of a DG Morse datum**, as a functor of the DG local system: the twisted
complexes of the cochain cocycle. They are defined for every datum. They are a model of the
cohomology of the region when the chain system extends to the Latour cells and the region is a
sublevel region; see the module docstring. -/
@[expose] def cochainComplexFunctor :
    DGLocalSystem.{uM} Y y₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  D.cochainCocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k)

/-- The DG Morse cochains are the twisted complexes of the cochain cocycle. -/
theorem cochainComplexFunctor_def :
    D.cochainComplexFunctor.{uM} =
      D.cochainCocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k) :=
  (rfl)

/-- The DG Morse cochains at a DG local system are a twisted complex of the cochain cocycle. -/
@[simp]
theorem cochainComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.cochainComplexFunctor.obj 𝓕 =
      D.cochainCocycle.twistedCochainComplex 𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- A morphism of DG local systems acts on the DG Morse cochains through the coefficients. -/
@[simp]
theorem cochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} (ψ : 𝓕 ⟶ 𝓖) :
    D.cochainComplexFunctor.map ψ =
      D.cochainCocycle.twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- A quasi-isomorphism of DG local systems induces a quasi-isomorphism of DG Morse cochains. -/
theorem quasiIso_cochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} {ψ : 𝓕 ⟶ 𝓖}
    (hψ : DGRightModuleCat.IsQuasiIso ψ) : QuasiIso (D.cochainComplexFunctor.map ψ) :=
  D.cochainCocycle.quasiIso_twistedCochainComplexMap _ _ hψ

/-! ### Relative chains -/

/-- **The relative cocycle of a DG Morse datum** of a region of a manifold `M` of dimension `n`: the
cochain cocycle, with a critical point of index `i` in degree `n - i`, its index for the opposite
Morse function on `M`. The body is exposed so that Lefschetz duality can be stated as the
isomorphism of a regrading. -/
@[expose] def relativeCocycle :
    TwistingCocycle (R := k) (A := loopChainAlgebra Y y₀ k)
      (cubicalChainGrading (MooreLoopSpace Y y₀) k)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) k)
      (criticalPointsIn 𝓘(ℝ, E) D.morseFunction W)
      fun x ↦ -(manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ) + Module.finrank ℝ E :=
  D.cochainCocycle.regrade (Module.finrank ℝ E) fun _ ↦ rfl

/-- The relative cocycle is the cochain cocycle with its generators regraded by the dimension. -/
theorem relativeCocycle_def :
    D.relativeCocycle = D.cochainCocycle.regrade (Module.finrank ℝ E) fun _ ↦ rfl :=
  (rfl)

/-- The relative cocycle has the entries of the cochain cocycle. -/
@[simp]
theorem relativeCocycle_m : D.relativeCocycle.m = D.cochainCocycle.m := by
  rw [relativeCocycle_def, TwistingCocycle.regrade_m]

/-- **The relative complexes of a DG Morse datum**, as a functor of the DG local system: the twisted
complexes of the relative cocycle. They are defined for every datum, by regrading the cochains with
the dimension of the ambient manifold. They are a model of the homology of a compact sublevel
relative to its boundary, twisted by the orientation local system, when the chain system extends to
the Latour cells and the region is a sublevel region; see the module docstring. -/
@[expose] def relativeComplexFunctor :
    DGLocalSystem.{uM} Y y₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  D.relativeCocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k)

/-- The relative complexes are the twisted complexes of the relative cocycle. -/
theorem relativeComplexFunctor_def :
    D.relativeComplexFunctor.{uM} =
      D.relativeCocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k) :=
  (rfl)

/-- The relative complex at a DG local system is a twisted complex of the relative cocycle. -/
@[simp]
theorem relativeComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.relativeComplexFunctor.obj 𝓕 =
      D.relativeCocycle.twistedCochainComplex 𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- A morphism of DG local systems acts on the relative complexes through the coefficients. -/
@[simp]
theorem relativeComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} (ψ : 𝓕 ⟶ 𝓖) :
    D.relativeComplexFunctor.map ψ =
      D.relativeCocycle.twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- A quasi-isomorphism of DG local systems induces a quasi-isomorphism of relative complexes. -/
theorem quasiIso_relativeComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} {ψ : 𝓕 ⟶ 𝓖}
    (hψ : DGRightModuleCat.IsQuasiIso ψ) : QuasiIso (D.relativeComplexFunctor.map ψ) :=
  D.relativeCocycle.quasiIso_twistedCochainComplexMap _ _ hψ

/-! ### Lefschetz duality -/

/-- **The algebraic form of Lefschetz duality for DG Morse complexes**: the relative complex of a DG
Morse datum on a manifold of dimension `n` is its complex of DG Morse cochains shifted by `n`,
naturally in the DG local system. In degree `i` the isomorphism is the identity of the
coefficients times `(-1)^(n i)`. -/
def relativeComplexFunctorIso :
    D.relativeComplexFunctor.{uM} ≅
      D.cochainComplexFunctor ⋙ CategoryTheory.shiftFunctor _ (Module.finrank ℝ E : ℤ) :=
  D.cochainCocycle.twistedCochainComplexRegradeNatIso (loopChain_isDGAlgebra Y y₀ k) _ _

/-- At a DG local system, the duality of complexes is the isomorphism of a regrading of the
generators. -/
@[simp]
theorem relativeComplexFunctorIso_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.relativeComplexFunctorIso.app 𝓕 =
      D.cochainCocycle.twistedCochainComplexRegradeIso 𝓕 (Module.finrank ℝ E) fun _ ↦ rfl :=
  D.cochainCocycle.twistedCochainComplexRegradeNatIso_app 𝓕 _ _

/-- At a DG local system, the forward map of the duality of complexes is that of the isomorphism of
a regrading of the generators. -/
@[simp]
theorem relativeComplexFunctorIso_hom_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.relativeComplexFunctorIso.hom.app 𝓕 =
      (D.cochainCocycle.twistedCochainComplexRegradeIso 𝓕 (Module.finrank ℝ E) fun _ ↦ rfl).hom :=
  D.cochainCocycle.twistedCochainComplexRegradeNatIso_hom_app 𝓕 _ _

/-- At a DG local system, the inverse map of the duality of complexes is that of the isomorphism of
a regrading of the generators. -/
@[simp]
theorem relativeComplexFunctorIso_inv_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.relativeComplexFunctorIso.inv.app 𝓕 =
      (D.cochainCocycle.twistedCochainComplexRegradeIso 𝓕 (Module.finrank ℝ E) fun _ ↦ rfl).inv :=
  D.cochainCocycle.twistedCochainComplexRegradeNatIso_inv_app 𝓕 _ _

/-- **The algebraic form of Lefschetz duality in DG Morse homology**: for a DG Morse datum on a
manifold of dimension `n`, the homology of the relative complex in degree `i` is that of the DG
Morse cochains in degree `l = n + i`, naturally in the DG local system. The module docstring says
for which data this is the duality between the homology of a compact manifold relative to its
boundary and its cohomology. -/
def lefschetzDualityIso (i l : ℤ) (h : Module.finrank ℝ E + i = l) :
    D.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i ≅
      D.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l :=
  Functor.isoWhiskerRight D.relativeComplexFunctorIso _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (CochainComplex.ShiftSequence.shiftIso _ _ i l h)

/-- At a DG local system, the duality in homology is the duality of complexes followed by the
identification of the homology of a shifted complex. -/
theorem lefschetzDualityIso_hom_app (i l : ℤ) (h : Module.finrank ℝ E + i = l)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.lefschetzDualityIso i l h).hom.app 𝓕 =
      HomologicalComplex.homologyMap (D.relativeComplexFunctorIso.hom.app 𝓕) i ≫
        (CochainComplex.ShiftSequence.shiftIso _ _ i l h).hom.app
          (D.cochainComplexFunctor.obj 𝓕) := by
  simp [lefschetzDualityIso, -relativeComplexFunctorIso_hom_app]

/-- At a DG local system, the inverse of the duality in homology is the identification of the
homology of a shifted complex followed by the inverse of the duality of complexes. -/
theorem lefschetzDualityIso_inv_app (i l : ℤ) (h : Module.finrank ℝ E + i = l)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.lefschetzDualityIso i l h).inv.app 𝓕 =
      (CochainComplex.ShiftSequence.shiftIso _ _ i l h).inv.app (D.cochainComplexFunctor.obj 𝓕) ≫
        HomologicalComplex.homologyMap (D.relativeComplexFunctorIso.inv.app 𝓕) i := by
  simp [lefschetzDualityIso, -relativeComplexFunctorIso_inv_app]

end Cochain

/-! ### Morphisms of cochains induced by continuation cocycles -/

section CochainCocycleHom

variable {W₀ : Set M} [DecidablePred (· ∈ W₀)] {φ₀ : C(W₀, Y)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'} [DecidablePred (· ∈ W₁)] {φ₁ : C(W₁, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}

/-- **The morphism of DG Morse cochains induced by a continuation cocycle** between the
Barraud–Cornea cocycles of two data: the natural transformation of twisted complexes of the
transposed cocycle, read through the reversal of loops. It runs against the cocycle. -/
def cochainCocycleHom (ν : ContinuationCocycle D₀.cocycle D₁.cocycle) :
    D₁.cochainComplexFunctor.{uM} ⟶ D₀.cochainComplexFunctor.{uM} :=
  ((ν.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)).map
    (loopChainOpReversal Y y₀ k)).continuationNatTrans (loopChain_isDGAlgebra Y y₀ k)

/-- At a DG local system, the morphism of cochains induced by a continuation cocycle is the
continuation map of its transpose. -/
@[simp]
theorem cochainCocycleHom_app (ν : ContinuationCocycle D₀.cocycle D₁.cocycle)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (cochainCocycleHom ν).app 𝓕 =
      ((ν.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)).map
        (loopChainOpReversal Y y₀ k)).continuationHom 𝓕.isDGRightModule :=
  ContinuationCocycle.continuationNatTrans_app _ 𝓕

/-- The identity cocycle induces the identity of the cochains. -/
@[simp]
theorem cochainCocycleHom_refl [DecidableEq (criticalPointsIn 𝓘(ℝ, E) D₀.morseFunction W₀)] :
    cochainCocycleHom.{uM} (.refl (loopChain_isDGAlgebra Y y₀ k).map_one_eq_zero D₀.cocycle) =
      𝟙 _ := by
  rw [cochainCocycleHom, ContinuationCocycle.transpose_refl, ContinuationCocycle.map_refl]
  -- The identity of `D₀.cochainComplexFunctor` is that of the twisted complex functor of
  -- `D₀.cochainCocycle`, by `cochainComplexFunctor_def`, proved by `rfl`.
  exact ContinuationCocycle.continuationNatTrans_refl

/-- A composite of continuation cocycles induces the composite in the opposite order. -/
@[simp, reassoc]
theorem cochainCocycleHom_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M'']
    [IsManifold 𝓘(ℝ, E'') ∞ M''] [CompactSpace M''] [T2Space M''] {W₂ : Set M''}
    [DecidablePred (· ∈ W₂)] {φ₂ : C(W₂, Y)} {D₂ : DGMorseRegionDatum E'' φ₂ y₀ k}
    (ν : ContinuationCocycle D₀.cocycle D₁.cocycle)
    (μ : ContinuationCocycle D₁.cocycle D₂.cocycle) :
    cochainCocycleHom.{uM} (ν.comp (loopChain_isDGAlgebra Y y₀ k) μ) =
      cochainCocycleHom μ ≫ cochainCocycleHom ν := by
  rw [cochainCocycleHom, ContinuationCocycle.transpose_comp
    (cubicalChainInternalGrading_isDGAlgebra (MooreLoopSpace Y y₀) k), ContinuationCocycle.map_comp]
  -- The composite of morphisms of DG Morse cochains is that of morphisms of twisted complexes, by
  -- `cochainComplexFunctor_def`, proved by `rfl`.
  exact ContinuationCocycle.continuationNatTrans_comp _ _

/-- Continuation cocycles related by a parametrized cocycle induce the same map in DG Morse
cohomology. -/
theorem homologyMap_cochainCocycleHom_app_eq {ν ν' : ContinuationCocycle D₀.cocycle D₁.cocycle}
    (η : ParametrizedCocycle ν ν') (𝓕 : DGLocalSystem.{uM} Y y₀ k) (l : ℤ) :
    HomologicalComplex.homologyMap ((cochainCocycleHom ν).app 𝓕) l =
      HomologicalComplex.homologyMap ((cochainCocycleHom ν').app 𝓕) l := by
  rw [cochainCocycleHom_app, cochainCocycleHom_app]
  -- The complexes of DG Morse cochains are the twisted complexes of the transposed cocycles, by
  -- `cochainComplexFunctor_obj` and `cochainCocycle_def`, both proved by `rfl`.
  exact (((η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)).map
    (loopChainOpReversal Y y₀ k)).homotopy 𝓕.isDGRightModule).homologyMap_eq l |>.symm

end CochainCocycleHom

end TauCeti.DGMorseRegionDatum
