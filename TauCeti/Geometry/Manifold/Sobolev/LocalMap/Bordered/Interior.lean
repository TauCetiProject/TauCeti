/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Bordered.Atlas
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Sobolev.ChartTransition

/-!
# Restriction of bordered local Sobolev maps to the interior

On an open subset of the interior of a bordered Riemann surface, the local Sobolev class
computed in bordered charts agrees with the local Sobolev class of the induced Riemann
surface. The comparison holds for all orders and for all exponents `1 ≤ p ≤ ∞` when the
target is modelled on a finite-dimensional real normed space.

The preferred chart comparison reduces to restricting a bordered coordinate expression to
the open upper half-plane. Arbitrary holomorphic charts of the interior are then handled by
smooth changes of coordinates. For the reverse direction we use the restriction of a bordered
chart to the interior. Both directions compare classes on the same interior subset.
-/

public section

open Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ClosedUpperHalfPlane X]
  [HasGroupoid X borderedHolomorphicGroupoid]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {p : ℝ≥0∞} {k : ℕ} {u : X → M}

/-- A local Sobolev map up to the boundary restricts to a local Sobolev map of the interior,
with the same order and exponent, if the portion of its domain in the interior is open and
`1 ≤ p`. -/
theorem MemWkpLocMapOnBordered.memWkpLocMapOn_preimage_of_one_le {s : Set X}
    (hu : MemWkpLocMapOnBordered I p k u s) (hp : 1 ≤ p)
    (hs : IsOpen ((↑) ⁻¹' s : Set (borderedInterior X))) :
    MemWkpLocMapOn I p k (u ∘ (↑)) ((↑) ⁻¹' s : Set (borderedInterior X)) := by
  have hc : ContinuousOn (u ∘ (↑)) ((↑) ⁻¹' s : Set (borderedInterior X)) :=
    hu.continuousOn.comp continuous_subtypeVal.continuousOn (mapsTo_preimage _ _)
  refine memWkpLocMapOn_iff.2 ⟨hc, fun φ hφ ψ hψ ↦ ?_⟩
  have hopen (x : borderedInterior X) :
      IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹'
        ((↑) ⁻¹' s ∩ (u ∘ (↑)) ⁻¹' ψ.source)) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm (hc.isOpen_inter_preimage hs ψ.open_source)
  refine memWkpLoc_iff_locally.2 fun z hz ↦ ?_
  let x := φ.symm z
  have hN : IsOpen (φ.target ∩ φ.symm ⁻¹' (chartAt ℂ x).source) :=
    φ.isOpen_inter_preimage_symm (chartAt ℂ x).open_source
  refine ⟨_, inter_mem_nhdsWithin _ (hN.mem_nhds ⟨hz.1, mem_chart_source ℂ x⟩), ?_⟩
  have hφR := IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero ∞ one_ne_zero hφ
  have hxR := IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero ∞ one_ne_zero
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x)
  refine (((hu.memWkpLoc_chartAt_borderedInterior x hψ).comp_symm_trans_of_mem_maximalAtlas_of_le
    hφR hxR (hopen x) (Or.inr hp) (by simp) (by exact_mod_cast le_top)).mono ?_).congr
    fun w hw ↦ ?_
  · intro w hw
    refine ⟨hw.2, (chartAt ℂ x).map_source hw.2.2, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      (chartAt ℂ x).left_inv hw.2.2]
    exact hw.1.2
  · simp only [Function.comp_apply, (chartAt ℂ x).left_inv hw.2.2]

/-- On an open subset of the interior, the bordered and interior local Sobolev classes agree
for every order and every `1 ≤ p`. -/
theorem memWkpLocMapOnBordered_image_iff_of_one_le {s : Set (borderedInterior X)}
    (hp : 1 ≤ p) (hs : IsOpen s) :
    MemWkpLocMapOnBordered I p k u ((↑) '' s) ↔ MemWkpLocMapOn I p k (u ∘ (↑)) s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.memWkpLocMapOnBordered_image hs⟩
  have hopen : IsOpen ((Subtype.val : borderedInterior X → X) ⁻¹' (Subtype.val '' s)) := by
    simpa only [Subtype.val_injective.preimage_image] using hs
  simpa only [Subtype.val_injective.preimage_image] using
    h.memWkpLocMapOn_preimage_of_one_le hp hopen

/-- On the whole interior, the bordered and interior local Sobolev classes agree for every
order and every `1 ≤ p`. -/
theorem memWkpLocMapOnBordered_borderedInterior_iff_of_one_le (hp : 1 ≤ p) :
    MemWkpLocMapOnBordered I p k u (borderedInterior X) ↔
      MemWkpLocMap I p k (u ∘ ((↑) : borderedInterior X → X)) := by
  simpa using memWkpLocMapOnBordered_image_iff_of_one_le (I := I) (u := u) (k := k) hp
    (isOpen_univ : IsOpen (univ : Set (borderedInterior X)))

/-- A local Sobolev map on the bordered surface restricts to a local Sobolev map of its
interior, for every order and every `1 ≤ p`. -/
theorem MemWkpLocMapBordered.memWkpLocMap_of_one_le
    (hu : MemWkpLocMapBordered I p k u) (hp : 1 ≤ p) :
    MemWkpLocMap I p k (u ∘ ((↑) : borderedInterior X → X)) :=
  (memWkpLocMapOnBordered_borderedInterior_iff_of_one_le hp).1 hu.memWkpLocMapOnGroupoid

end TauCeti
