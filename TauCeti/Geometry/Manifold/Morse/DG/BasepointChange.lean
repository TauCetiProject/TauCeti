/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.TopComponent
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.MarkedEvaluation
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Monodromy
public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn

/-!
# Naturality of the DG Morse complex in the basepoint

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X`, and let `S` be a twisting chain system on the trajectory spaces of `f`. The
Barraud–Cornea cocycle (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) evaluates the chains
of `S` into the Moore loops of a space `Y` at a basepoint `y₀`, through a map `θ : M → Y` sending
every critical point to `y₀`, and the DG Morse complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) takes coefficients in DG local systems at `y₀`.
This file compares the DG Morse complexes for two such maps with different basepoints.

Let `θ₀` send every critical point to `y₀` and `θ₁` every critical point to `y₁`, and let `H` be a
homotopy from `θ₀` to `θ₁`, such as the collapses of two trees through the critical points onto two
different points, which are homotopic to the identity of `M`. Its tracks `t ↦ H (t, x)` at the
critical points are Moore paths from `y₀` to `y₁`. A marked homotopy `T` of `S`
(`TauCeti.TwistingChainSystem.MarkedHomotopy`), which always exists, gives a continuation cocycle
through the chain bimodule `C_*(P_{y₀→y₁} Y)` of Moore paths
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaBasepointCocycle`): its diagonal entries are the
point chains of the tracks. For a DG local system `𝓕` at `y₀`, its continuation map
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom`) goes from the DG Morse complex for
`θ₀` with coefficients in `𝓕` to the DG Morse complex for `θ₁` with coefficients in the basepoint
change `𝓕 ⊗ C_*(P_{y₀→y₁} Y)` of `𝓕` (`TauCeti.DGLocalSystem.basepointChange`).

Under the Morse–Smale condition this morphism is a quasi-isomorphism
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexBasepointHom`): the trajectory spaces
between critical points of equal index are empty, so the cocycle vanishes between distinct critical
points of equal index, and tensoring with the point chain of a Moore path is a homotopy equivalence
(`TauCeti.isHomotopyEquivTmul_pathChainPoint`). So the DG Morse homology at `y₀` with coefficients
in `𝓕` is identified with the DG Morse homology at `y₁` with coefficients in the basepoint change of
`𝓕` (`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyBasepointIso`). For `y₀ = y₁` the comparison
of `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom` keeps the same coefficients instead.

The comparison is compatible with the component at the maximum
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`), the Morse model of the shriek map of the
inclusion of a point that Barraud–Damian–Humilière–Oancea use to say when a class lives over the
fundamental class (their Proposition 2.5). Under the Morse–Smale condition no other critical point
of index `n` has an entry into `x_max`, so the component at the maximum of the image of a class
with component `a ∈ H(𝓕)` is `a ⊗ [γ]`, for the point chain `[γ]` of the track
`γ = (t ↦ H (t, x_max))`, a Moore path from `y₀` to `y₁`, which is the image of `a` under the
change of basepoint isomorphism `TauCeti.tensorPathChainPointCohomologyEquiv`
(`coe_dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). So whether the component at the maximum vanishes does not
depend on the basepoint (`dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom_eq_zero_iff`,
in the same namespace).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaBasepointCocycle`: the continuation cocycle through
  the path chains between the Barraud–Cornea cocycles of two collapse maps onto different points.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom`: its continuation map of DG Morse
  complexes, into the DG Morse complex with coefficients in the basepoint change.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyBasepointIso`: the induced isomorphism of DG
  Morse homology, under the Morse–Smale condition.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexBasepointHom`: under the Morse–Smale
  condition, the continuation map of a homotopy of collapse maps onto different points is a
  quasi-isomorphism.
* `TauCeti.IsAdaptedPseudoGradient.exists_quasiIso_dgMorseComplex_basepointChange_of_homotopic`:
  homotopic collapse maps onto `y₀` and `y₁` give quasi-isomorphic DG Morse complexes, with
  coefficients in a DG local system at `y₀` and in its basepoint change to `y₁`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom`: changing the basepoint
  tensors the component at the maximum with the point chain of the track at `x_max`.
* `dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom_eq_zero_iff`: whether the
  component at the maximum vanishes does not depend on the basepoint.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.5.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ₀ θ₁ : C(M, Y)} {y₀ y₁ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (H : θ₀.Homotopy θ₁)

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-! ### The continuation cocycle of a homotopy of collapse maps onto different points -/

section Cocycle

variable {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **The continuation cocycle of a homotopy of collapse maps onto different points**, through the
chain bimodule `C_*(P_{y₀→y₁} Y)`, between the Barraud–Cornea cocycles of `S` for `θ₀` and for
`θ₁`, given by a homotopy `H` from `θ₀` to `θ₁` and a marked homotopy `T` of `S`: the point chains
of the track paths of `H` at the critical points on the diagonal, plus the push-forwards of the
chains of `T` along the evaluation of the marked trajectory spaces into Moore paths, which switches
from `θ₀` to `θ₁` at the mark through `H`
(`TauCeti.TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle`). -/
def barraudCorneaBasepointCocycle
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc)) :
    BimoduleContinuationCocycle (hX.barraudCorneaCocycle hf hdense hθ₀ hc S)
      (hX.barraudCorneaCocycle hf hdense hθ₁ hc S) (pathChainBimodule Y y₀ y₁ R) :=
  let ν := TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle (S := S)
    (c := ((↑) : criticalPoints 𝓘(ℝ, E) f → M))
    (e := fun x y ↦ (hX.morseLevelPath hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))).comp
        (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))
    (fun _ _ _ ↦ hX.source_morseLevelPath ..) (fun _ _ _ ↦ hX.target_morseLevelPath ..)
    (hX.morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc) hθ₀ hθ₁ H T
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := fun x y ↦ by
      simpa only [barraudCorneaCocycle_eq_mooreTwistingCocycle] using ν.continuation x y }

/-- The entries of the continuation cocycle of a homotopy of collapse maps onto different points:
the point chain of the track path of `H` at `x` on the diagonal, plus the push-forward of the chain
of the marked homotopy along the evaluation of the marked trajectory space into Moore paths. -/
@[simp]
theorem barraudCorneaBasepointCocycle_ν
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).ν x y =
      Matrix.diagonal (fun x ↦ pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x))) x y +
        (cubicalChainModuleEquiv (MoorePathBetween Y y₀ y₁) (MooreLoopSpace Y y₁) R).symm
          (cubicalChainSumMap R (markedPathEvaluation (c := ((↑) : criticalPoints 𝓘(ℝ, E) f → M))
            (e := fun x y ↦ (hX.morseLevelPath hf
              (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))).comp
                (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))
            (fun _ _ _ ↦ hX.source_morseLevelPath ..) (fun _ _ _ ↦ hX.target_morseLevelPath ..)
            hθ₀ hθ₁ H x y) (T.chain x y)) :=
  TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle_ν ..

/-- The entries of the continuation cocycle of a homotopy of collapse maps onto different points
are those of the continuation cocycle
`TauCeti.TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle` of `H` for the evaluations of
the trajectory spaces into Moore paths. -/
theorem barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).ν x y =
      (TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle (S := S)
        (c := ((↑) : criticalPoints 𝓘(ℝ, E) f → M))
        (e := fun x y ↦ (hX.morseLevelPath hf
          (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))).comp
            (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))
        (fun _ _ _ ↦ hX.source_morseLevelPath ..) (fun _ _ _ ↦ hX.target_morseLevelPath ..)
        (hX.morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc) hθ₀ hθ₁ H
        T).ν x y :=
  (rfl)

end Cocycle

/-! ### Changing the basepoint -/

section BasepointChange

variable {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
  (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **The continuation map of a homotopy of collapse maps onto different points** from the DG Morse
complex of `S` for `θ₀` with coefficients in a DG local system `𝓕` at `y₀` to the DG Morse complex
of `S` for `θ₁` with coefficients in the basepoint change `𝓕 ⊗ C_*(P_{y₀→y₁} Y)` of `𝓕`: the
continuation map of `barraudCorneaBasepointCocycle`. -/
def dgMorseComplexBasepointHom
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕 ⟶
      hX.dgMorseComplex hf hdense hθ₁ hc S ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕) :=
  (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).continuationHom 𝓕

/-- The continuation map of a homotopy of collapse maps onto different points is the continuation
map of its continuation cocycle. -/
@[simp]
theorem dgMorseComplexBasepointHom_def
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕 =
      (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).continuationHom 𝓕 :=
  (rfl)

/-- **Changing the basepoint gives a quasi-isomorphism of DG Morse complexes**, under the
Morse–Smale condition: the continuation map of a homotopy `H` from a collapse map onto `y₀` to a
collapse map onto `y₁` is a quasi-isomorphism from the DG Morse complex with coefficients in `𝓕` to
the one with coefficients in the basepoint change of `𝓕`. The diagonal entries of its cocycle are
the point chains of the track paths of `H`, along which tensoring is a homotopy equivalence, and the
trajectory spaces between critical points of equal index are empty. -/
theorem quasiIso_dgMorseComplexBasepointHom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    QuasiIso (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕) :=
  have hM {x y : criticalPoints 𝓘(ℝ, E) f} (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x =
      manifoldMorseIndex 𝓘(ℝ, E) f y) : IsEmpty (hX.morseBrokenTrajectorySpace c x y) := by
    rw [hMS.morseBrokenTrajectorySpace_eq_empty_of_le hf hxy.le]
    infer_instance
  (BimoduleContinuationCocycle.quasiIso_continuationHom_iff_of_eq 𝓕
    (hX.barraudCorneaCocycle_eq_mooreTwistingCocycle hf hdense hθ₀ hc S)
    (hX.barraudCorneaCocycle_eq_mooreTwistingCocycle hf hdense hθ₁ hc S) _ _
    (hX.barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν hf hdense hθ₀ hθ₁ hc H T)).mpr
    (TwistingChainSystem.MarkedHomotopy.quasiIso_continuationHom_moorePathHomotopyCocycle _ _ _
      hθ₀ hθ₁ H (fun _ _ hxy ↦ hM (by exact_mod_cast hxy)) T 𝓕)

/-- **The isomorphism of DG Morse homology given by a homotopy of collapse maps onto different
points**, under the Morse–Smale condition: the map induced in each degree by the quasi-isomorphism
`dgMorseComplexBasepointHom`, from the DG Morse homology at `y₀` with coefficients in `𝓕` to the
DG Morse homology at `y₁` with coefficients in the basepoint change of `𝓕`. -/
def dgMorseHomologyBasepointIso (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕).homology n ≅
      (hX.dgMorseComplex hf hdense hθ₁ hc S
        ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)).homology n :=
  have := hX.quasiIso_dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H hMS T 𝓕
  asIso (HomologicalComplex.homologyMap
    (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕) n)

/-- The isomorphism of DG Morse homology given by a homotopy of collapse maps onto different points
is the map induced by the continuation map. -/
@[simp]
theorem dgMorseHomologyBasepointIso_hom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) (n : ℤ) :
    (hX.dgMorseHomologyBasepointIso hf hdense hθ₀ hθ₁ hc H hMS T 𝓕 n).hom =
      HomologicalComplex.homologyMap
        (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕) n :=
  (rfl)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- **Homotopic collapse maps onto different points give quasi-isomorphic DG Morse complexes**,
under the Morse–Smale condition: if a map `θ₀ : M → Y` sending all critical points to `y₀` is
homotopic to a map `θ₁` sending all critical points to `y₁`, then for every DG local system `𝓕` at
`y₀` some morphism from the DG Morse complex of `S` for `θ₀` with coefficients in `𝓕` to the one
for `θ₁` with coefficients in the basepoint change of `𝓕` is a quasi-isomorphism. Marked homotopies
of `S` exist (`TauCeti.TwistingChainSystem.nonempty_markedHomotopy`), since the composition maps of
the trajectory spaces are associative. -/
theorem exists_quasiIso_dgMorseComplex_basepointChange_of_homotopic (hMS : hX.IsMorseSmale)
    (hθ : θ₀.Homotopic θ₁) (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    ∃ φ : hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕 ⟶
        hX.dgMorseComplex hf hdense hθ₁ hc S ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕),
      QuasiIso φ :=
  have ⟨H⟩ := hθ
  have ⟨T⟩ := TwistingChainSystem.nonempty_markedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc) S
    (hX.morseBrokenTrajectorySpaceComp_assoc hc)
  by classical exact ⟨_, hX.quasiIso_dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H hMS T 𝓕⟩

end BasepointChange

/-! ### The component at the maximum -/

section MaxComponent

variable {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
  (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (𝓕 : DGLocalSystem.{max u v} Y y₀ R) {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = Module.finrank ℝ E)

-- `open ... in` shortens the name of the general bimodule statement applied in the proof.
open BimoduleContinuationCocycle in
/-- **The component at the maximum under a change of basepoint.** Under the Morse–Smale
condition, let `H` be a homotopy from a collapse map `θ₀` onto `y₀` to a collapse map `θ₁` onto
`y₁`. The continuation map `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom` of `H`, from
the DG Morse complex with coefficients in `𝓕` to the one with coefficients in the basepoint change
`𝓕 ⊗ C_*(P_{y₀→y₁} Y)`, sends a class with component `a ∈ H(𝓕)` at the maximum to a class with
component `a ⊗ [γ]` at the maximum: the image of `a` under the change of basepoint isomorphism
`TauCeti.tensorPathChainPointCohomologyEquiv` along the track `γ = (t ↦ H (t, x_max))` of the
homotopy at `x_max`, a Moore path from `y₀` to `y₁`. -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom
    (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕).homology k) :
    (hX.dgMorseMaxComponent hf hdense hθ₁ hc S ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)
        hmax k ((HomologicalComplex.homologyMap
          (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕) k).hom α) :
        ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕).isDGRightModule.Cohomology) =
      tensorPathChainPointCohomologyEquiv 𝓕 (H.mooreTrackPath (hθ₀ xmax) (hθ₁ xmax))
        (hX.dgMorseMaxComponent hf hdense hθ₀ hc S 𝓕 hmax k α) := by
  have hempty {x : criticalPoints 𝓘(ℝ, E) f}
      (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f xmax) :
      IsEmpty (hX.morseBrokenTrajectorySpace c x xmax) := by
    rw [hMS.morseBrokenTrajectorySpace_eq_empty_of_le hf hx.le]
    infer_instance
  -- The diagonal entry at `x_max` is the point chain of the track of `H`.
  have hdiag : (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).ν xmax xmax =
      pathChainPoint R (H.mooreTrackPath (hθ₀ xmax) (hθ₁ xmax)) := by
    rw [barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν]
    exact TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle_ν_self _ _ _ hθ₀ hθ₁ H T
      (hempty rfl)
  -- Compare the two classes in the homology of the differential of `𝓕 ⊗ C_*(P_{y₀→y₁} Y)`, the
  -- form in which the bimodule statement and `tensorPathChainPointCohomologyEquiv` are stated.
  apply (DGRightModuleCat.tensorBimoduleObj 𝓕
    (pathChainBimodule Y y₀ y₁ R)).isDGRightModule.cohomologyEquivHomology.injective
  rw [coe_dgMorseMaxComponent, coe_dgMorseMaxComponent, dgMorseComplexBasepointHom_def]
  -- The other critical points of index `n` have no entry into `x_max`.
  refine (cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one
      (f := f) (x : M))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one
      (f := f) (x : M))
    (fun _ _ hxy ↦ ν_eq_zero_of_lt_of_nonpos _
      (fun _ hn ↦ cubicalChainModuleGrading_eq_bot hn) hxy) 𝓕
    ⟨xmax, by rw [sub_add_cancel, hmax]⟩ ⟨xmax, by rw [sub_add_cancel, hmax]⟩
    (fun x hne ↦ ?_) α).trans ?_
  · rw [barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν]
    refine TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle_ν_eq_zero_of_ne _ _ _
      hθ₀ hθ₁ H T (hempty ?_) fun h ↦ hne (Subtype.ext h)
    have hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = Module.finrank ℝ E :=
      x.property.trans (sub_add_cancel _ _)
    rw [hmax]
    exact_mod_cast hx
  · -- On the class of a cycle `z`, both sides are the class of `z ⊗ [γ]`.
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      ((hX.barraudCorneaCocycle hf hdense hθ₀ hc S).topComponentCohomology 𝓕.differential
        𝓕.isDGRightModule (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x)
        ⟨xmax, by rw [sub_add_cancel, hmax]⟩ k α : 𝓕.isDGRightModule.Cohomology)
    rw [← hz, IsDGRightModule.cohomologyEquivHomology_mk, LinearMap.homologyMap_mk,
      tensorPathChainPointCohomologyEquiv_mk, IsDGRightModule.cohomologyEquivHomology_mk]
    congr 2
    simp only [LinearMap.flip_apply, BalancedTensorProduct.mk_apply, hdiag]
    exact (tensorPathChainPoint_apply _ _ _).symm

/-- **Whether the component at the maximum vanishes does not depend on the basepoint.** Under the
Morse–Smale condition, the continuation map of a homotopy from a collapse map onto `y₀` to a
collapse map onto `y₁` sends a class with zero component at the maximum to one with zero component
at the maximum, and conversely: it carries the component along the change of basepoint isomorphism
`TauCeti.tensorPathChainPointCohomologyEquiv`. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom_eq_zero_iff
    (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {k : ℤ} (α : (hX.dgMorseComplex hf hdense hθ₀ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ₁ hc S ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)
        hmax k ((HomologicalComplex.homologyMap
          (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕) k).hom α) = 0 ↔
      hX.dgMorseMaxComponent hf hdense hθ₀ hc S 𝓕 hmax k α = 0 := by
  rw [← Submodule.coe_eq_zero,
    ← Submodule.coe_eq_zero (x := hX.dgMorseMaxComponent hf hdense hθ₀ hc S 𝓕 hmax k α),
    ← LinearEquiv.map_eq_zero_iff
      (tensorPathChainPointCohomologyEquiv 𝓕 (H.mooreTrackPath (hθ₀ xmax) (hθ₁ xmax)))
      (x := hX.dgMorseMaxComponent hf hdense hθ₀ hc S 𝓕 hmax k α)]
  exact Iff.of_eq (congrArg (· = 0)
    (hX.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H 𝓕
      hmax hMS T α))

end MaxComponent

end IsAdaptedPseudoGradient

end TauCeti
