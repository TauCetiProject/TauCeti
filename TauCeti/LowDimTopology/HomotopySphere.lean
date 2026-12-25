/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.LowDimTopology.SimplyConnectedThreeManifold
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.AbelianSpace
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.PoincareConjecture
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.CWComplex.Classical.ULift

/-!
# The homotopy type of a closed simply connected three-manifold

A map from the three-sphere to a closed simply connected topological three-manifold
is a weak homotopy equivalence exactly when it represents a generator of the third
homotopy group. For a manifold of CW type, the generator with coordinate one at a
chosen reference chart can therefore be realized by a homotopy equivalence sending
the north pole to any prescribed point.

For closed smooth manifolds, the Morse theory result `TauCeti.FiniteCWType.of_isManifold`
supplies the CW hypothesis. Together with compactness detection by top homology this gives
`TauCeti.nonempty_homotopyEquiv_sphere_three_iff` on the original, unlifted unit sphere.

The argument uses the homological Whitehead theorem for simply connected spaces
(Hatcher, *Algebraic Topology*, Corollary 4.33), in the form for abelian spaces
`ContinuousMap.isWeakHomotopyEquivalence_iff_isIso_singularHomologyMap`.
-/

public section

open CategoryTheory Module
open scoped ContinuousMap ContDiff Manifold

universe u

namespace TauCeti

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

section Closed

variable [CompactSpace M] [SimplyConnectedSpace M]

/-- A map from the three-sphere to a closed simply connected three-manifold is a weak
homotopy equivalence exactly when its class has coordinate `±1` in the chart at `z`. -/
theorem isWeakHomotopyEquivalence_sphere_three_iff_isUnit (hd : finrank ℝ E = 3)
    (z : M) {x : M} (f : TopCat.sphere 3 ⟶ TopCat.of M) (hf : f (diskBoundaryNorthPole 3) = x) :
    f.hom.IsWeakHomotopyEquivalence ↔
      IsUnit (homotopyGroupThreeManifoldAddEquiv hd z x
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop 3⟧))) := by
  let e : TopCat.sphere.{u} 3 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Homeomorph.ulift
  have : SimplyConnectedSpace (TopCat.sphere.{u} 3) :=
    e.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace (n := 3) (by decide)
  rw [← forall_isIso_singularHomologyMap_sphere_three_iff_isUnit hd z f hf,
    ContinuousMap.isWeakHomotopyEquivalence_iff_isIso_singularHomologyMap
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ), TopCat.ofHom_hom]
  -- Whitehead uses the lifted ring, whereas the coordinate calculation lifts only
  -- the coefficient module. Restriction of scalars reflects isomorphisms.
  refine forall_congr' fun n ↦ ?_
  have h := congrArg IsIso (TopCat.singularHomologyUliftIso_hom_naturality ℤ f n)
  rw [isIso_comp_right_iff, isIso_comp_left_iff,
    isIso_iff_of_reflects_iso _ (ModuleCat.restrictScalars _)] at h
  exact iff_of_eq h.symm

/-- At any point of a closed simply connected three-manifold of CW type, the generator of
`π₃` with coordinate one at `z` is realized by the forward map of a homotopy equivalence.
The sphere here is lifted to the universe of the manifold. -/
theorem exists_sphere_three_homotopyEquiv [CWType M] (hd : finrank ℝ E = 3) (z x : M) :
    ∃ (e : TopCat.sphere.{u} 3 ≃ₕ M) (he : e.toFun (diskBoundaryNorthPole 3) = x),
      homotopyGroupThreeManifoldAddEquiv hd z x
        (Additive.ofMul (HomotopyGroup.map e.toFun he ⟦diskBoundaryGenLoop 3⟧)) = 1 := by
  obtain ⟨f, hf, hgen, -⟩ := exists_sphere_three_isIso_singularHomologyMap hd z x
  have hw := (isWeakHomotopyEquivalence_sphere_three_iff_isUnit hd z f hf).2
    (hgen.symm ▸ isUnit_one)
  have : FiniteCWType (TopCat.sphere.{u} 3) :=
    inferInstanceAs (FiniteCWType (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  refine ⟨hw.homotopyEquiv, ?_⟩
  rw [hw.homotopyEquiv_toFun]
  exact ⟨hf, hgen⟩

end Closed

/-- A Hausdorff smooth three-manifold without boundary has the homotopy type of the
unit three-sphere if and only if it is compact and simply connected. -/
theorem nonempty_homotopyEquiv_sphere_three_iff [IsManifold 𝓘(ℝ, E) ∞ M]
    (hd : finrank ℝ E = 3) :
    Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      CompactSpace M ∧ SimplyConnectedSpace M := by
  constructor
  · rintro ⟨e⟩
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    exact ⟨e.compactSpace_of_sphere_euclideanSpace hd,
      e.simplyConnectedSpace_of_sphere_euclideanSpace (n := 3) (by decide)⟩
  · rintro ⟨hcompact, hsc⟩
    have := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨e, -⟩ := exists_sphere_three_homotopyEquiv hd x x
    exact ⟨e.symm.trans Homeomorph.ulift.toHomotopyEquiv⟩

end TauCeti
