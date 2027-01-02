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
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap

/-!
# DG Morse cochains and relative chains of a region

Let `D` be a DG Morse datum of a region `W` of a closed manifold `M` of dimension `n`, for a map
`φ : W → Y` to a based space, and let `𝓕` be a DG local system on `Y`. The DG Morse complex of `D`
computes the homology of `W` with coefficients in `φ^* 𝓕`. This file defines the two complexes which
compute the cohomology of `W` and the homology of `W` relative to its boundary, and the duality
between them.

**Cochains.** The transpose of the Barraud–Cornea cocycle `m` of `D` has the entry
`± m x y` from `y` to `x`, and runs up the Morse function. It takes values in the opposite of the
algebra `C_*(Ω_{y₀} Y)`, and the reversal of loops carries it back to `C_*(Ω_{y₀} Y)`. The twisted
complexes of this **cochain cocycle** (`TauCeti.DGMorseRegionDatum.cochainCocycle`) are the DG Morse
cochains of `W` (`TauCeti.DGMorseRegionDatum.cochainComplexFunctor`). A critical point of index `i`
is a generator of cohomological degree `i`.

**Relative chains.** The critical points of `f` in `W` are also those of `-f`, with the index
`n - i`, and a trajectory of `-f` is one of `f` read backwards. So the cochain cocycle, with its
generators graded by `n - i` instead of `-i`, is the cocycle of `-f` on `W`
(`TauCeti.DGMorseRegionDatum.relativeCocycle`). On a sublevel
`W` of `f` the function `-f` is smallest on the boundary, so the twisted complexes of this cocycle
are DG Morse chains of `W` relative to its boundary
(`TauCeti.DGMorseRegionDatum.relativeComplexFunctor`).

**Orientations.** The signs in the relative cocycle come from the trajectory spaces of `f`, whose
orientations are given by orientations of the unstable manifolds of `f`. The chains of `-f` with the
coefficients `φ^* 𝓕` need orientations of the unstable manifolds of `-f`, and the two differ by the
orientation of `W`. So the relative complex computes the homology `H_*(W, ∂W; φ^* 𝓕 ⊗ or_W)`, where
`or_W` is the orientation local system of `W`. An orientation of `W` trivialises the factor `or_W`,
and it disappears when `1` is the only unit of the coefficients. Here the relative complex is always
the one with this factor, no orientation of `W` is assumed, and the splitting of the factor `or_W`
from the coefficients is not formalised.

**Lefschetz duality.** The two complexes differ only by the grading of their generators, so the
relative chains are the cochains shifted by `n`
(`TauCeti.DGMorseRegionDatum.relativeComplexFunctorIso`). In homology this is
`H_k(W, ∂W; φ^* 𝓕 ⊗ or_W) ≅ H^{n - k}(W; φ^* 𝓕)`
(`TauCeti.DGMorseRegionDatum.lefschetzDualityIso`), natural in `𝓕`, where `H_k` is the cohomology in
degree `-k`. For the region `univ` of a closed manifold, the relative complex is the DG Morse
complex of the opposite datum, whose chain system is read backwards in the same way
(`TauCeti.DGMorseDatum.relativeComplexFunctorIsoNeg`, in
`TauCeti.Geometry.Manifold.Morse.DG.Datum.Relative`).

**Continuation cocycles.** A continuation cocycle `D₀.cocycle → D₁.cocycle` induces a morphism of
DG Morse complexes (`TauCeti.DGMorseRegionDatum.cocycleHom`). Its transpose induces a morphism of
cochains in the opposite direction (`TauCeti.DGMorseRegionDatum.cochainCocycleHom`),
contravariantly functorial, and cocycles joined by a parametrized cocycle induce the same map in
cohomology (`TauCeti.DGMorseRegionDatum.homologyMap_cochainCocycleHom_app_eq`).

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum`:

* `cochainCocycle`, `cochainComplexFunctor`: the DG Morse cochains of a region.
* `relativeCocycle`, `relativeComplexFunctor`: the DG Morse chains of a region relative to its
  boundary, twisted by the orientation local system.
* `relativeComplexFunctorIso`, `lefschetzDualityIso`: Lefschetz duality, on complexes and in
  homology.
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
theorem cochainCocycle_m (y x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W) :
    D.cochainCocycle.m y x =
      -((InternalGrading.quadraticExponent ((manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ)
          - manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (y : M))).negOnePow •
        GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)
          (loopChainReversal Y y₀ k (D.cocycle.m x y))) := by
  rw [cochainCocycle_def, TwistingCocycle.map_m, TwistingCocycle.transpose_m, map_neg,
    map_zsmul_unit, loopChainOpReversal_op]

/-- **The DG Morse cochains of a DG Morse datum**, as a functor of the DG local system: the twisted
complexes of the cochain cocycle. Their cohomology is that of the region. -/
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

/-! ### Chains relative to the boundary -/

/-- **The relative cocycle of a DG Morse datum** of a region of a manifold of dimension `n`: the
cochain cocycle, with a critical point of index `i` in degree `n - i`, its index for the opposite
Morse function. The body is exposed so that Lefschetz duality can be stated as the isomorphism of a
regrading. -/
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

/-- **The DG Morse chains of a region relative to its boundary**, as a functor of the DG local
system: the twisted complexes of the relative cocycle, that is, of the cocycle of the opposite Morse
function on the critical points in the region, with the signs of the trajectories of the Morse
function. Their homology is that of the region relative to its boundary, with coefficients twisted
by the orientation local system of the region. -/
@[expose] def relativeComplexFunctor :
    DGLocalSystem.{uM} Y y₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  D.relativeCocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k)

/-- The relative DG Morse chains are the twisted complexes of the relative cocycle. -/
theorem relativeComplexFunctor_def :
    D.relativeComplexFunctor.{uM} =
      D.relativeCocycle.twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ k) :=
  (rfl)

/-- The relative DG Morse chains at a DG local system are a twisted complex of the relative
cocycle. -/
@[simp]
theorem relativeComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.relativeComplexFunctor.obj 𝓕 =
      D.relativeCocycle.twistedCochainComplex 𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- A morphism of DG local systems acts on the relative DG Morse chains through the
coefficients. -/
@[simp]
theorem relativeComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} (ψ : 𝓕 ⟶ 𝓖) :
    D.relativeComplexFunctor.map ψ =
      D.relativeCocycle.twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- A quasi-isomorphism of DG local systems induces a quasi-isomorphism of relative DG Morse
chains. -/
theorem quasiIso_relativeComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} {ψ : 𝓕 ⟶ 𝓖}
    (hψ : DGRightModuleCat.IsQuasiIso ψ) : QuasiIso (D.relativeComplexFunctor.map ψ) :=
  D.relativeCocycle.quasiIso_twistedCochainComplexMap _ _ hψ

/-! ### Lefschetz duality -/

/-- **Lefschetz duality for DG Morse complexes**: the relative DG Morse chains of a region of a
manifold of dimension `n` are its DG Morse cochains shifted by `n`, naturally in the DG local
system. In degree `i` the isomorphism is the identity of the coefficients times `(-1)^(n i)`. -/
def relativeComplexFunctorIso :
    D.relativeComplexFunctor.{uM} ≅
      D.cochainComplexFunctor ⋙ CategoryTheory.shiftFunctor _ (Module.finrank ℝ E : ℤ) :=
  D.cochainCocycle.twistedCochainComplexRegradeNatIso (loopChain_isDGAlgebra Y y₀ k) _ _

/-- At a DG local system, Lefschetz duality is the isomorphism of a regrading of the generators. -/
@[simp]
theorem relativeComplexFunctorIso_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.relativeComplexFunctorIso.app 𝓕 =
      D.cochainCocycle.twistedCochainComplexRegradeIso 𝓕 (Module.finrank ℝ E) fun _ ↦ rfl :=
  D.cochainCocycle.twistedCochainComplexRegradeNatIso_app 𝓕 _ _

/-- **Lefschetz duality in DG Morse homology**, `H_{-i}(W, ∂W; 𝓕 ⊗ or_W) ≅ H^{n + i}(W; 𝓕)` for a
region `W` of a manifold of dimension `n`, naturally in the DG local system `𝓕`. The orientation
local system `or_W` is part of the relative complex. -/
def lefschetzDualityIso (i l : ℤ) (h : Module.finrank ℝ E + i = l) :
    D.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i ≅
      D.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l :=
  Functor.isoWhiskerRight D.relativeComplexFunctorIso _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (CochainComplex.ShiftSequence.shiftIso _ _ i l h)

/-- At a DG local system, Lefschetz duality in homology is the duality of complexes followed by the
identification of the homology of a shifted complex. -/
theorem lefschetzDualityIso_hom_app (i l : ℤ) (h : Module.finrank ℝ E + i = l)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.lefschetzDualityIso i l h).hom.app 𝓕 =
      HomologicalComplex.homologyMap (D.relativeComplexFunctorIso.hom.app 𝓕) i ≫
        (CochainComplex.ShiftSequence.shiftIso _ _ i l h).hom.app
          (D.cochainComplexFunctor.obj 𝓕) := by
  simp [lefschetzDualityIso]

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
  exact (((η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) k)).map
    (loopChainOpReversal Y y₀ k)).homotopy 𝓕.isDGRightModule).homologyMap_eq l |>.symm

end CochainCocycleHom

end TauCeti.DGMorseRegionDatum
