/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Restrict
public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized
public import TauCeti.Geometry.Manifold.Morse.Stable.SublevelRegion

/-!
# DG Morse complexes of sublevels with coefficients on the sublevel

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient.
The strict sublevel DG Morse complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplex`) restricts the Barraud–Cornea
cocycle of `M` to the critical points below a level. Its trajectories are evaluated into the Moore
loops of a space `Y` through a map `M → Y`, so its coefficients are DG local systems defined on all
of `M`. This file constructs the DG Morse complex of a sublevel, or of a union of path components
of one, with coefficients defined on that region only.

Let `W` be a region of `M` saturated for the sublevels of `f` (`TauCeti.IsSublevelSaturated`), and
`θ : W → Y` a continuous map sending the critical points in `W` to `y₀`. A broken trajectory
starting in `W` stays in `W`. So a twisting chain system on the trajectory spaces of `f` restricts
to the critical points in `W` (`TauCeti.IsAdaptedPseudoGradient.regionChainSystem`), and the
trajectories in `W` are evaluated through `θ` into the Moore loops of `Y` at `y₀`. This gives the
**Barraud–Cornea cocycle of the region**
(`TauCeti.IsAdaptedPseudoGradient.regionBarraudCorneaCocycle`) and, for a DG local system `𝓕` on
`(Y, y₀)`, its **DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ W⟩`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplex`), functorial in `𝓕`.

When `θ` is the restriction of a map of `M` sending every critical point to `y₀`, the cocycle is the
restriction of the Barraud–Cornea cocycle of `M`, and for `W = {f < b}` the complex is the strict
sublevel DG Morse complex (`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplex_setOf_lt`).

A homotopy on `W` between two evaluation maps `θ₀` and `θ₁` gives a quasi-isomorphism between the
two DG Morse complexes under the Morse–Smale condition
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseRegionComplexCollapseHom`). The marked homotopies
from which it is built exist for every twisting chain system
(`TauCeti.IsAdaptedPseudoGradient.nonempty_regionChainSystem_markedHomotopy`).

Let the saturated region `W` be open as well. Every continuous map `W → Y` whose values at the
finitely many critical points in `W` are joined to `y₀` is homotopic to an evaluation map
(`IsOpen.exists_homotopic_apply_eq_of_joined`), and under the Morse–Smale condition homotopic
evaluation maps have quasi-isomorphic complexes
(`TauCeti.IsAdaptedPseudoGradient.exists_quasiIso_dgMorseRegionComplex_of_homotopic`). So, under
the Morse–Smale condition, the DG Morse homology of `W` with coefficients pulled back along any such
map is defined up to isomorphism.

Such coefficients occur for the finite-dimensional approximations of a free loop space `𝓛M`: the
broken geodesic through a tuple of points of `M` is defined on an energy sublevel of a power of `M`,
not on the whole power. The part of this sublevel over a union of path components of `𝓛M` is again a
saturated region (`TauCeti.IsSublevelSaturated.image_preimage`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionChainSystem`: the twisting chain system of the region.
* `regionContinuationChainSystem`: the restriction of a continuation chain system along a map of
  saturated regions.
* `regionParametrizedChainSystem`: the restriction of a parametrized chain system along a family of
  maps of saturated regions.
* `regionBarraudCorneaCocycle`: the Barraud–Cornea cocycle of the region.
* `dgMorseRegionComplex`, `dgMorseRegionComplexFunctor`: the DG Morse complex of the region, as a
  functor of the DG local system.
* `regionCollapseCocycle`, `dgMorseRegionComplexCollapseHom`: the continuation cocycle and the
  continuation map of a homotopy of evaluation maps.
* `dgMorseRegionHomologyCollapseIso`: the induced isomorphism of DG Morse homology.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionBarraudCorneaCocycle_eq_restrict`, `dgMorseRegionComplex_setOf_lt`: comparison with the
  Barraud–Cornea cocycle of `M` and with the strict sublevel DG Morse complex.
* `map_loopChainMap_regionBarraudCorneaCocycle`: the cocycle is natural in the target `Y`.
* `quasiIso_dgMorseRegionComplexFunctor_map`: a quasi-isomorphism of DG local systems induces a
  quasi-isomorphism.
* `quasiIso_dgMorseRegionComplexCollapseHom`, `exists_quasiIso_dgMorseRegionComplex_of_homotopic`:
  homotopic evaluation maps give quasi-isomorphic complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe u uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### The Barraud–Cornea cocycle of a saturated region -/

section Cocycle

variable {Y : Type*} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The twisting chain system of a saturated region**: the restriction of a twisting chain system
`S` on the trajectory spaces of `f` to the critical points in `W`, which broken trajectories never
leave. -/
@[expose] def regionChainSystem :
    TwistingChainSystem (P := criticalPointsIn 𝓘(ℝ, E) f W) (fun x ↦ ind x)
      (fun x y z ↦ hX.morseBrokenTrajectorySpaceComp hc x y z) R :=
  S.restrict (criticalPointsIn 𝓘(ℝ, E) f W)
    (hX.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf hdense hW)

/-- The chains of the twisting chain system of a saturated region are those of the given system. -/
@[simp]
theorem regionChainSystem_chain (x y : criticalPointsIn 𝓘(ℝ, E) f W) :
    (hX.regionChainSystem hf hdense hW hc S).chain x y = S.chain x y :=
  S.restrict_chain _ _ x y

/-- **The Barraud–Cornea cocycle of a saturated region** `W`, for a map `θ : W → Y` sending the
critical points in `W` to `y₀`: the push-forwards of the chains of `S` between critical points in
`W` along the evaluation of the broken trajectories, which stay in `W`, into the Moore loops of `Y`
at `y₀`. -/
@[expose] def regionBarraudCorneaCocycle :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) (criticalPointsIn 𝓘(ℝ, E) f W)
      fun x ↦ ind x :=
  (hX.regionChainSystem hf hdense hW hc S).mooreTwistingCocycle
    (hX.source_regionLevelPath hf hdense hW) (hX.target_regionLevelPath hf hdense hW) hθ
    (hX.regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc)

/-- The entry at `(x, y)` of the Barraud–Cornea cocycle of a saturated region is the push-forward
of the chain of the trajectory space from `x` to `y` along its evaluation into Moore loops. -/
@[simp]
theorem regionBarraudCorneaCocycle_m (x y : criticalPointsIn 𝓘(ℝ, E) f W) :
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).m x y =
      cubicalChainSumMap R (mooreLoopEvaluation (hX.source_regionLevelPath hf hdense hW)
        (hX.target_regionLevelPath hf hdense hW) hθ x y) (S.chain x y) := by
  rw [regionBarraudCorneaCocycle, TwistingChainSystem.mooreTwistingCocycle_m,
    regionChainSystem_chain]

/-- The Barraud–Cornea cocycle of a saturated region lowers the value of the Morse function. -/
theorem regionBarraudCorneaCocycle_m_eq_zero_of_le {x y : criticalPointsIn 𝓘(ℝ, E) f W}
    (hxy : f x ≤ f y) : (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).m x y = 0 := by
  have : IsEmpty (hX.morseBrokenTrajectorySpace c x y) := by
    rw [hX.morseBrokenTrajectorySpace_eq_empty_of_value_le hxy]
    infer_instance
  rw [regionBarraudCorneaCocycle_m, Subsingleton.elim (S.chain x y) 0, map_zero]

/-- **Compatibility with restriction**: when the evaluation map `θ` of `W` is the restriction of a
map `θ'` of the whole manifold sending every critical point to `y₀`, the Barraud–Cornea cocycle of
`W` is the restriction of the Barraud–Cornea cocycle of the manifold to the critical points in
`W`. -/
theorem regionBarraudCorneaCocycle_eq_restrict {θ' : C(M, Y)}
    (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ' x = y₀) (h : ∀ m : W, θ m = θ' m) :
    hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S =
      (hX.barraudCorneaCocycle hf hdense hθ' hc S).restrict (criticalPointsIn 𝓘(ℝ, E) f W)
        ((hX.barraudCorneaCocycle hf hdense hθ' hc S).mul_eq_zero_of_forall_eq_zero
          fun x y hx hy ↦ by
            rw [barraudCorneaCocycle_eq_twistingCocycle]
            exact S.twistingCocycle_m_eq_zero_of_isEmpty _
              (hX.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf hdense hW x y hx hy)) := by
  obtain rfl : θ = θ'.comp (.subtypeVal W) := ContinuousMap.ext h
  -- Included in `M`, the Moore paths in `W` are those of `M`, so the evaluation maps agree.
  have hq : mooreLoopEvaluation (hX.source_regionLevelPath hf hdense hW)
      (hX.target_regionLevelPath hf hdense hW) hθ =
        fun x y : criticalPointsIn 𝓘(ℝ, E) f W ↦ (hX.morseLoopEvaluation hf hdense hθ' x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) := by
    refine funext₂ fun x y ↦ ContinuousMap.ext fun w ↦ MooreLoopSpace.ext ?_
    rw [toMoorePath_mooreLoopEvaluation, ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      ← MoorePath.map_map, map_subtypeVal_regionLevelPath]
    -- `ContinuousMap.inclusion` is `Set.inclusion` as a function.
    rfl
  simp only [barraudCorneaCocycle_eq_twistingCocycle]
  rw [← S.twistingCocycle_restrict _
    (hX.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf hdense hW)]
  simp only [regionBarraudCorneaCocycle, TwistingChainSystem.mooreTwistingCocycle, hq,
    regionChainSystem]

/-- **The Barraud–Cornea cocycle of a saturated region is natural in the target**: the cocycle for
`g ∘ θ` is the image of the cocycle for `θ` under the morphism `C_*(Ωg)` of chain algebras. -/
theorem map_loopChainMap_regionBarraudCorneaCocycle {Y' : Type*} [TopologicalSpace Y'] {y₁ : Y'}
    (g : C(Y, Y')) (hg : g y₀ = y₁)
    (hgθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, g.comp θ ⟨x, x.property⟩ = y₁) :
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).map (loopChainMap R g hg) =
      hX.regionBarraudCorneaCocycle hf hdense hW hc hgθ S :=
  TwistingChainSystem.map_loopChainMap_mooreTwistingCocycle _ _ hθ g hg hgθ _ _

end Cocycle

/-! ### The DG Morse complex of a saturated region -/

section Complex

variable {Y : Type*} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The DG Morse complex of a saturated region** `W`, with coefficients in a DG local system `𝓕`
on `(Y, y₀)` pulled back by a map `θ : W → Y` defined on `W` only: the twisted complex
`𝓕 ⊗ ⟨Crit f ∩ W⟩` of the Barraud–Cornea cocycle of `W`. -/
@[expose] def dgMorseRegionComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twistedCochainComplex 𝓕.differential
    𝓕.isDGRightModule

/-- The DG Morse complex of a saturated region is the twisted complex of its Barraud–Cornea
cocycle. -/
theorem dgMorseRegionComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseRegionComplex hf hdense hW hc hθ S 𝓕 =
      (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule :=
  (rfl)

/-- **The DG Morse complex of a saturated region as a functor of the coefficients**: a morphism of
DG local systems acts on the coefficient of every critical point in `W`. -/
@[expose] def dgMorseRegionComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twistedCochainComplexFunctor
    (loopChain_isDGAlgebra Y y₀ R)

@[simp]
theorem dgMorseRegionComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ S).obj 𝓕 =
      hX.dgMorseRegionComplex hf hdense hW hc hθ S 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the DG Morse complexes of a saturated region through the
morphism of twisted complexes of its Barraud–Cornea cocycle. -/
@[simp]
theorem dgMorseRegionComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ S).map ψ =
      (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twistedCochainComplexMap
        𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- **DG Morse homology of a saturated region is invariant under quasi-isomorphisms of DG local
systems**: a quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of DG Morse complexes. -/
theorem quasiIso_dgMorseRegionComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    {ψ : 𝓕 ⟶ 𝓖} (hψ : DGRightModuleCat.IsQuasiIso ψ) :
    QuasiIso ((hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ S).map ψ) :=
  TwistingCocycle.quasiIso_twistedCochainComplexMap _ _ _ hψ

/-- **The DG Morse complex of a strict sublevel with coefficients defined on the whole manifold.**
When the evaluation map `θ` of `{f < b}` is the restriction of a map `θ'` of the whole manifold
sending every critical point to `y₀`, the DG Morse complex of the region `{f < b}` is the strict
sublevel DG Morse complex. -/
theorem dgMorseRegionComplex_setOf_lt {b : ℝ} {θ : C({m | f m < b}, Y)}
    (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f {m | f m < b}, θ ⟨x, x.property⟩ = y₀) {θ' : C(M, Y)}
    (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ' x = y₀) (h : ∀ m : {m | f m < b}, θ m = θ' m)
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseRegionComplex hf hdense (isSublevelSaturated_setOf_lt b) hc hθ S 𝓕 =
      hX.dgMorseStrictSublevelComplex hf hdense hθ' hc S b 𝓕 := by
  rw [dgMorseRegionComplex_def, regionBarraudCorneaCocycle_eq_restrict (hθ' := hθ') (h := h),
    dgMorseStrictSublevelComplex_def]

end Complex

/-! ### Changing the evaluation map -/

section Collapse

variable {Y : Type*} [TopologicalSpace Y] {θ₀ θ₁ : C(W, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ₀ ⟨x, x.property⟩ = y₀)
  (hθ₁ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ₁ ⟨x, x.property⟩ = y₀) (H : θ₀.Homotopy θ₁)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]

section Cocycle

variable {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **Marked homotopies of the chain system of a saturated region exist.** They are the input of the
comparison of two evaluation maps, `TauCeti.IsAdaptedPseudoGradient.regionCollapseCocycle`. -/
theorem nonempty_regionChainSystem_markedHomotopy :
    Nonempty ((hX.regionChainSystem hf hdense hW hc S).MarkedHomotopy
      (hX.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc)) :=
  TwistingChainSystem.nonempty_markedHomotopy _ _
    fun x w z y ↦ hX.morseBrokenTrajectorySpaceComp_assoc hc x w z y

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  (T : (hX.regionChainSystem hf hdense hW hc S).MarkedHomotopy
    (hX.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc))

/-- **The continuation cocycle of a homotopy of evaluation maps of a saturated region**, from the
Barraud–Cornea cocycle of `W` for `θ₀` to the one for `θ₁`, given by a homotopy `H` from `θ₀` to
`θ₁` on `W` and a marked homotopy `T` of the chain system of `W`. -/
def regionCollapseCocycle :
    ContinuationCocycle (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ₀ S)
      (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ₁ S) :=
  T.mooreHomotopyCocycle (hX.source_regionLevelPath hf hdense hW)
    (hX.target_regionLevelPath hf hdense hW)
    (hX.regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc) hθ₀ hθ₁ H

/-- The continuation cocycle of a homotopy of evaluation maps of a saturated region is that of the
marked homotopy of the chain system of the region. -/
theorem regionCollapseCocycle_def :
    hX.regionCollapseCocycle hf hdense hW hc hθ₀ hθ₁ H T =
      T.mooreHomotopyCocycle (hX.source_regionLevelPath hf hdense hW)
        (hX.target_regionLevelPath hf hdense hW)
        (hX.regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc) hθ₀ hθ₁ H :=
  (rfl)

/-- The entries of the continuation cocycle of a homotopy of evaluation maps of a saturated region:
the point chain of the track of `H` at `x` on the diagonal, plus the push-forward of the chain of
the marked homotopy along the evaluation of the marked trajectory space into Moore loops. -/
@[simp]
theorem regionCollapseCocycle_ν (x y : criticalPointsIn 𝓘(ℝ, E) f W) :
    (hX.regionCollapseCocycle hf hdense hW hc hθ₀ hθ₁ H T).ν x y =
      Matrix.diagonal (fun x ↦ cubicalChainPoint _ R (H.mooreTrackLoop (hθ₀ x) (hθ₁ x))) x y +
        cubicalChainSumMap R (markedLoopEvaluation (hX.source_regionLevelPath hf hdense hW)
          (hX.target_regionLevelPath hf hdense hW) hθ₀ hθ₁ H x y) (T.chain x y) := by
  rw [regionCollapseCocycle, TwistingChainSystem.MarkedHomotopy.mooreHomotopyCocycle_ν]

end Cocycle

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : (hX.regionChainSystem hf hdense hW hc S).MarkedHomotopy
    (hX.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc))

/-- **The comparison of the DG Morse complexes of a saturated region for two homotopic evaluation
maps** `θ₀` and `θ₁`, with coefficients in a DG local system `𝓕`: the continuation map of
`TauCeti.IsAdaptedPseudoGradient.regionCollapseCocycle`. -/
def dgMorseRegionComplexCollapseHom (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseRegionComplex hf hdense hW hc hθ₀ S 𝓕 ⟶
      hX.dgMorseRegionComplex hf hdense hW hc hθ₁ S 𝓕 :=
  (hX.regionCollapseCocycle hf hdense hW hc hθ₀ hθ₁ H T).continuationHom 𝓕.isDGRightModule

/-- The comparison of two homotopic evaluation maps is the continuation map of its continuation
cocycle. -/
@[simp]
theorem dgMorseRegionComplexCollapseHom_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T 𝓕 =
      (hX.regionCollapseCocycle hf hdense hW hc hθ₀ hθ₁ H T).continuationHom 𝓕.isDGRightModule :=
  (rfl)

/-- **The comparison of two evaluation maps is natural in the coefficients.** -/
@[reassoc]
theorem dgMorseRegionComplexCollapseHom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ₀ S).map ψ ≫
        hX.dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T 𝓖 =
      hX.dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T 𝓕 ≫
        (hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ₁ S).map ψ := by
  rw [dgMorseRegionComplexFunctor_map, dgMorseRegionComplexFunctor_map,
    dgMorseRegionComplexCollapseHom_def, dgMorseRegionComplexCollapseHom_def]
  exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm

end Collapse

/-! ### Homotopy invariance -/

section Invariance

variable {Y : Type u} [TopologicalSpace Y] {θ₀ θ₁ : C(W, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ₀ ⟨x, x.property⟩ = y₀)
  (hθ₁ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ₁ ⟨x, x.property⟩ = y₀) (H : θ₀.Homotopy θ₁)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : (hX.regionChainSystem hf hdense hW hc S).MarkedHomotopy
    (hX.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense hW hc))

/-- **The DG Morse complex of a saturated region does not depend on the evaluation map up to
homotopy**: under the Morse–Smale condition, the comparison of two homotopic evaluation maps is a
quasi-isomorphism, for every DG local system. -/
theorem quasiIso_dgMorseRegionComplexCollapseHom (hMS : hX.IsMorseSmale)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    QuasiIso (hX.dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T 𝓕) := by
  rw [dgMorseRegionComplexCollapseHom_def, regionCollapseCocycle]
  exact TwistingChainSystem.MarkedHomotopy.quasiIso_continuationHom_mooreHomotopyCocycle hθ₀ hθ₁ H
    (fun _ _ hxy ↦ hMS.isEmpty_morseBrokenTrajectorySpace_of_le hf (by exact_mod_cast hxy.le))
    T 𝓕.isDGRightModule

/-- **The isomorphism of DG Morse homology of a saturated region given by a homotopy of evaluation
maps**, under the Morse–Smale condition. -/
def dgMorseRegionHomologyCollapseIso (hMS : hX.IsMorseSmale)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    (hX.dgMorseRegionComplex hf hdense hW hc hθ₀ S 𝓕).homology n ≅
      (hX.dgMorseRegionComplex hf hdense hW hc hθ₁ S 𝓕).homology n :=
  have := hX.quasiIso_dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T hMS 𝓕
  asIso (HomologicalComplex.homologyMap
    (hX.dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T 𝓕) n)

@[simp]
theorem dgMorseRegionHomologyCollapseIso_hom (hMS : hX.IsMorseSmale)
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ) :
    (hX.dgMorseRegionHomologyCollapseIso hf hdense hW hc hθ₀ hθ₁ H T hMS 𝓕 n).hom =
      HomologicalComplex.homologyMap
        (hX.dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T 𝓕) n :=
  (rfl)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **Homotopic evaluation maps give quasi-isomorphic DG Morse complexes of a saturated region**,
under the Morse–Smale condition: if two maps `θ₀`, `θ₁ : W → Y` sending the critical points in `W`
to `y₀` are homotopic, by a homotopy which need not fix the critical points, then some morphism from
the DG Morse complex of `W` for `θ₀` to the one for `θ₁` is a quasi-isomorphism, for every DG local
system. -/
theorem exists_quasiIso_dgMorseRegionComplex_of_homotopic (hMS : hX.IsMorseSmale)
    (hθ : θ₀.Homotopic θ₁) (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    ∃ φ : hX.dgMorseRegionComplex hf hdense hW hc hθ₀ S 𝓕 ⟶
        hX.dgMorseRegionComplex hf hdense hW hc hθ₁ S 𝓕, QuasiIso φ :=
  have ⟨H⟩ := hθ
  have ⟨T⟩ := hX.nonempty_regionChainSystem_markedHomotopy hf hdense hW hc (S := S)
  by classical exact
    ⟨_, hX.quasiIso_dgMorseRegionComplexCollapseHom hf hdense hW hc hθ₀ hθ₁ H T hMS 𝓕⟩

end Invariance

/-! ### Continuation chain systems between saturated regions -/

section Continuation

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {f₀ : M → ℝ} {f₁ : M' → ℝ}
  {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ} {W₀ : Set M} {W₁ : Set M'}
  (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁) (hφ : MapsTo φ W₀ W₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ} {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

include hW₀ hW₁ hφ h₀ h₁ hf₀ hdense₀ hdense₁ in
/-- **The continuation chain system between saturated regions**: a continuation chain system `T`
along a map `φ` sending `W₀` into `W₁`, restricted to the critical points in `W₀` and in `W₁`. No
broken trajectory and no continuation configuration leaves the regions. -/
def regionContinuationChainSystem : ContinuationChainSystem
    (N := fun (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r)
    (fun (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (y z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z)
    (hX₀.regionChainSystem hf₀ hdense₀ hW₀ hc₀ S₀) (hX₁.regionChainSystem hf₁ hdense₁ hW₁ hc₁ S₁) :=
  T.restrict (criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (hX₀.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₀ hdense₀ hW₀)
    (hX₁.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₁ hdense₁ hW₁)
    (hX₀.isEmpty_morseContinuationSpace_of_mem_of_notMem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁)

/-- The chains of the continuation chain system between saturated regions are those of the given
system. -/
@[simp]
theorem regionContinuationChainSystem_chain (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    (hX₀.regionContinuationChainSystem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
      T).chain x r = T.chain x r :=
  ContinuationChainSystem.restrict_chain ..

end Continuation

section Parametrized

open unitInterval

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {f₀ : M → ℝ} {f₁ : M' → ℝ}
  {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ} {W₀ : Set M} {W₁ : Set M'}
  (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (hΦ : ∀ t, MapsTo (Φ.curry t) W₀ W₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ} {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {T₀ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  {T₁ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
    (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
    (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y) T₀ T₁)

/-- **The parametrized chain system between saturated regions**: a parametrized chain system `η`
along a family `Φ` of maps sending `W₀` into `W₁` at every time, restricted to the critical points
in `W₀` and in `W₁`. It goes between the restrictions of the continuation chain systems of the two
ends of `Φ`. -/
def regionParametrizedChainSystem : ParametrizedChainSystem
    (H := fun (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)
    (fun (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (y z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
    (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
    (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y)
    (hX₀.regionContinuationChainSystem (Φ.curry 0) hX₁ hf₁ hW₀ hW₁ (hΦ 0) h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ T₀)
    (hX₀.regionContinuationChainSystem (Φ.curry 1) hX₁ hf₁ hW₀ hW₁ (hΦ 1) h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ T₁) :=
  η.restrict (criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (hX₀.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₀ hdense₀ hW₀)
    (hX₁.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₁ hdense₁ hW₁)
    fun p r hp hr ↦ ⟨fun w ↦ (hX₀.isEmpty_morseContinuationSpace_of_mem_of_notMem
      (Φ.curry w.val.1) hX₁ hf₁ hW₀ hW₁ (hΦ _) h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r hp hr).false
        ⟨w.val.2, mem_morseContinuationSpace.2
          ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩⟩

/-- The chains of the parametrized chain system between saturated regions are those of the given
system. -/
@[simp]
theorem regionParametrizedChainSystem_chain (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    (hX₀.regionParametrizedChainSystem Φ hX₁ hf₁ hW₀ hW₁ hΦ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
      η).chain x r = η.chain x r :=
  ParametrizedChainSystem.restrict_chain ..

end Parametrized

end IsAdaptedPseudoGradient

end TauCeti
