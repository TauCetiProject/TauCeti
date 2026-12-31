/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Gauge
public import TauCeti.Geometry.Manifold.Morse.DG.Representing

/-!
# The DG Morse complex under a gauge transformation of the chain system

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
and `S` a twisting chain system on its spaces of broken trajectories, graded by the Morse index,
with coefficients in a commutative ring `R`. Multiplying the chain of every pair `(x, y)` of
critical points by `(u x)⁻¹ * u y`, for units `u x` of `R`, gives the gauge transformation
`S.gauge u` (`TauCeti.TwistingChainSystem.gauge`). Its Barraud–Cornea cocycle is the conjugate of
that of `S` by the diagonal matrix of the images of `u` in the chains on the Moore loops
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_gauge_m`), so the two DG Morse complexes
are isomorphic, by `α ⊗ x ↦ u x • α ⊗ x`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`).

Chain systems representing classes `μ x y` and `((u x)⁻¹ * u y) • μ x y` give isomorphic DG Morse
complexes
(`IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso_of_isRepresenting_gauge`). The
intended application is the independence of the DG Morse complex from the orientations of the
unstable manifolds. With integral coefficients, reversing the orientations of the unstable manifolds
of some critical points multiplies the sign of a rigid trajectory from `x` to `y` by `ε x * ε y`,
for signs `ε`, so the gauge transformation by `ε` turns an integral representing chain system for
one choice of orientations into one for the other, with an isomorphic DG Morse complex
(`IsMorseSmale.exists_isRepresenting_and_nonempty_dgMorseComplex_iso`, in
`TauCeti.Geometry.Manifold.Morse.DG.Orientation`). Conversely, over any commutative ring, two
chain systems over which cell chain systems represent fundamental classes of the compactified
unstable manifolds represent classes that differ by such a gauge
(`IsMorseSmale.exists_units_smul_eq_of_cellChainSystem`, in
`TauCeti.Geometry.Manifold.Morse.DG.Cell.Uniqueness`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`: the isomorphism of DG Morse complexes
  of a gauge transformation of the chain system.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_gauge_m`: the Barraud–Cornea cocycle of a
  gauge transformation is the conjugate of the cocycle by the diagonal matrix of the units.
* `IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homotopy_gauge_of_isRepresenting`: a chain system
  representing classes that differ by a gauge from those of `S` is homotopic to the gauge
  transformation of `S`.
* `IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso_of_isRepresenting_gauge`:
  chain systems representing classes that differ by a gauge give isomorphic DG Morse complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces, relation (5.11)) and Chapter 6 (independence of the choices).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}

/-- **The Barraud–Cornea cocycle of a gauge transformation** of the chain system by units `u x` of
the ground ring is the conjugate of the Barraud–Cornea cocycle of the chain system by the diagonal
matrix of the images of `u` in the chains on the Moore loops. -/
theorem barraudCorneaCocycle_gauge_m
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (u : criticalPoints 𝓘(ℝ, E) f → Rˣ) (x y : criticalPoints 𝓘(ℝ, E) f) :
    (hX.barraudCorneaCocycle hf hdense hθ hc (S.gauge u)).m x y =
      (((Units.map (algebraMap R (loopChainAlgebra Y y₀ R)).toMonoidHom (u x))⁻¹ :
          (loopChainAlgebra Y y₀ R)ˣ) : loopChainAlgebra Y y₀ R) *
        (hX.barraudCorneaCocycle hf hdense hθ hc S).m x y *
          (Units.map (algebraMap R (loopChainAlgebra Y y₀ R)).toMonoidHom (u y) :
            loopChainAlgebra Y y₀ R) := by
  rw [barraudCorneaCocycle_eq_twistingCocycle, barraudCorneaCocycle_eq_twistingCocycle,
    TwistingChainSystem.twistingCocycle_gauge, TwistingCocycle.gauge_m]

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The isomorphism of DG Morse complexes of a gauge transformation** of the chain system by
units `u x` of the ground ring: `α ⊗ x ↦ u x • α ⊗ x`, the continuation map of the diagonal matrix
of the images of `u` in the chains on the Moore loops. -/
noncomputable def dgMorseComplexIsoOfGauge
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (u : criticalPoints 𝓘(ℝ, E) f → Rˣ) (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅ hX.dgMorseComplex hf hdense hθ hc (S.gauge u) 𝓕 :=
  TwistingCocycle.twistedCochainComplexIsoOfUnits
    (fun x ↦ Units.map (algebraMap R (loopChainAlgebra Y y₀ R)).toMonoidHom (u x))
    (fun x ↦ (u x).val_map_algebraMap_mem_graded (A := loopChainAlgebra Y y₀ R) _)
    (fun x ↦ (loopChain_isDGAlgebra Y y₀ R).map_val_unitsMap_algebraMap (u x))
    (hX.barraudCorneaCocycle_gauge_m hf hdense hθ hc S u) 𝓕.isDGRightModule

/-- The isomorphism of DG Morse complexes of a gauge transformation by `u` is the continuation map
of the diagonal matrix of the images of `u`. -/
@[simp]
theorem dgMorseComplexIsoOfGauge_hom
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (u : criticalPoints 𝓘(ℝ, E) f → Rˣ) (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseComplexIsoOfGauge hf hdense hθ hc S u 𝓕).hom =
      (ContinuationCocycle.ofUnits
        (fun x ↦ Units.map (algebraMap R (loopChainAlgebra Y y₀ R)).toMonoidHom (u x))
        (fun x ↦ (u x).val_map_algebraMap_mem_graded (A := loopChainAlgebra Y y₀ R) _)
        (fun x ↦ (loopChain_isDGAlgebra Y y₀ R).map_val_unitsMap_algebraMap (u x))
        (hX.barraudCorneaCocycle_gauge_m hf hdense hθ hc S u)).continuationHom
        𝓕.isDGRightModule :=
  TwistingCocycle.twistedCochainComplexIsoOfUnits_hom ..

/-- The inverse of the isomorphism of DG Morse complexes of a gauge transformation by `u` is the
continuation map of the diagonal matrix of the images of the inverses `(u x)⁻¹`. -/
@[simp]
theorem dgMorseComplexIsoOfGauge_inv
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (u : criticalPoints 𝓘(ℝ, E) f → Rˣ) (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseComplexIsoOfGauge hf hdense hθ hc S u 𝓕).inv =
      (ContinuationCocycle.ofUnits
        (fun x ↦ Units.map (algebraMap R (loopChainAlgebra Y y₀ R)).toMonoidHom (u x)⁻¹)
        (fun x ↦ (u x)⁻¹.val_map_algebraMap_mem_graded (A := loopChainAlgebra Y y₀ R) _)
        (fun x ↦ (loopChain_isDGAlgebra Y y₀ R).map_val_unitsMap_algebraMap (u x)⁻¹)
        (fun x y ↦ by
          rw [hX.barraudCorneaCocycle_gauge_m hf hdense hθ hc S u x y]
          simp only [map_inv, inv_inv, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
            mul_one])).continuationHom
        𝓕.isDGRightModule :=
  (TwistingCocycle.twistedCochainComplexIsoOfUnits_inv ..).trans <|
    congrArg (ContinuationCocycle.continuationHom · 𝓕.isDGRightModule) <|
      ContinuationCocycle.ext fun x y ↦ by simp

end Gauge

namespace IsMorseSmale

section Representing

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type v} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hc hdense

variable [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type (max u v)} [CommRing k]
  {μ μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
  (u : criticalPoints 𝓘(ℝ, E) f → kˣ)
  (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
      μ' x y = (((u x)⁻¹ : kˣ) * u y : k) • μ x y)
  {S S' : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k}
  (hS : TwistingChainSystem.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (ι := hX.morseBrokenTrajectorySpaceComp hc)
    (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
  (hS' : TwistingChainSystem.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (ι := hX.morseBrokenTrajectorySpaceComp hc)
    (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ')
include hμ hS hS'

/-- **Chain systems representing classes that differ by a gauge are homotopic up to that gauge**,
in every index difference. Let `S` represent the classes `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` and `S'` the classes `((u x)⁻¹ * u y) • μ x y`, for
units `u x` of `k`. Then the gauge transformation of `S` by `u` is homotopic to `S'`. -/
theorem nonempty_homotopy_gauge_of_isRepresenting : Nonempty ((S.gauge u).Homotopy S') := by
  refine h.nonempty_homotopy_of_isRepresenting hf hc hdense (hS.gauge u) ?_
  -- `S'` represents the rescaled classes, on the pairs where representing is a condition.
  refine (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hxy ↦ ?_
  rw [← hμ x y (Nat.cast_lt.1 hxy)]
  exact (TwistingChainSystem.isRepresenting_iff _ _).1 hS' x y hxy

/-- **Chain systems representing classes that differ by a gauge give isomorphic DG Morse
complexes**, in every index difference. Let `S` represent the classes `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` and `S'` the classes `((u x)⁻¹ * u y) • μ x y`, for
units `u x` of `k`. Then for every DG local system `𝓕` the DG Morse complexes of `S` and `S'` are
isomorphic. -/
theorem nonempty_dgMorseComplex_iso_of_isRepresenting_gauge
    {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅ hX.dgMorseComplex hf hdense hθ hc S' 𝓕) := by
  classical
  exact (h.nonempty_homotopy_gauge_of_isRepresenting hf hc hdense u hμ hS hS').map fun T ↦
    hX.dgMorseComplexIsoOfGauge hf hdense hθ hc S u 𝓕 ≪≫
      hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc h T 𝓕

end Representing

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
