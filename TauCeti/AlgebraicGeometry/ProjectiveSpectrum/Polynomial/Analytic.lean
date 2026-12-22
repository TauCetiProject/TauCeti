/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.ZeroSet.Interior
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Connected.Clopen

/-!
# Zariski closure of an analytic projective image

On a connected source, every nonempty open patch of a map with local analytic
homogeneous coordinates has the same vanishing ideal as the full image. Neither global
coordinates nor analytic transition functions between a specified family of lifts are
required. A homogeneous form cuts out the same zero set in all local frames.

For a map to a space with topology induced by projective coordinates, this gives the
orbit inclusion of Lawrence and Venkatesh, *Diophantine problems and p-adic period
mappings*, §3.4, Lemma 3.1. On the connected covering space the translates of the
base point by monodromy lie in the image. Continuity of the orbit map for the Zariski
topologies then puts the orbit of the closure of monodromy in the closure of each patch.
-/

public section

open MvPolynomial Filter Set Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSpectrum

variable {R σ X Y G : Type*} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G]
  {𝕜 E B : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedCommRing B] [NormedAlgebra 𝕜 B] [Algebra R B]

variable (𝕜 E B) in
/-- Each source point admits a chart and analytic coordinate germs representing the map
there. A tuple represents a projective point when the homogeneous forms vanishing on
the tuple are exactly those in the point's homogeneous prime. The coefficient ring `R`
may differ from the analytic field `𝕜` and the ring `B` of coordinate values. -/
def HasAnalyticCoordinates (Φ : X → ProjectiveSpectrum (homogeneousSubmodule σ R)) : Prop :=
  ∀ x, ∃ (e : OpenPartialHomeomorph X E) (v : E → σ → B), x ∈ e.source ∧
    (∀ i, AnalyticAt 𝕜 (v · i) (e x)) ∧ ∀ᶠ z in 𝓝 (e x),
      ∀ n (p : MvPolynomial σ R), p.IsHomogeneous n →
        (p ∈ (Φ (e.symm z)).asHomogeneousIdeal ↔ aeval (v z) p = 0)

variable {Φ : X → ProjectiveSpectrum (homogeneousSubmodule σ R)}

/-- Local chart criterion for analytic homogeneous coordinates. -/
theorem hasAnalyticCoordinates_iff :
    HasAnalyticCoordinates 𝕜 E B Φ ↔
      ∀ x, ∃ (e : OpenPartialHomeomorph X E) (v : E → σ → B), x ∈ e.source ∧
        (∀ i, AnalyticAt 𝕜 (v · i) (e x)) ∧ ∀ᶠ z in 𝓝 (e x),
          ∀ n (p : MvPolynomial σ R), p.IsHomogeneous n →
            (p ∈ (Φ (e.symm z)).asHomogeneousIdeal ↔ aeval (v z) p = 0) :=
  Iff.rfl

namespace HasAnalyticCoordinates

/-- The pullback of a projective zero locus defined by one polynomial has clopen
interior. For an inhomogeneous polynomial its homogeneous components must all vanish. -/
theorem isClopen_interior_preimage_zeroLocus (h : HasAnalyticCoordinates 𝕜 E B Φ)
    (p : MvPolynomial σ R) :
    IsClopen (interior (Φ ⁻¹' zeroLocus (homogeneousSubmodule σ R) {p})) := by
  apply Set.isClopen_interior_of_locally_analytic_zero_set (𝕜 := 𝕜) (E := E)
    (F := Fin (p.totalDegree + 1) → B)
  intro x
  obtain ⟨e, v, he, hv, heq⟩ := hasAnalyticCoordinates_iff.mp h x
  let f := fun (i : Fin (p.totalDegree + 1)) z ↦ aeval (v z) (homogeneousComponent i p)
  refine ⟨e, fun z ↦ (f · z), he, AnalyticAt.pi (fun i ↦
    AnalyticAt.aeval_mvPolynomial hv (homogeneousComponent i p)), ?_⟩
  filter_upwards [heq] with z hz
  rw [mem_preimage, mem_zeroLocus, singleton_subset_iff, SetLike.mem_coe,
    ← HomogeneousIdeal.mem_iff,
    mem_iff_homogeneousComponent_mem (Φ (e.symm z)).asHomogeneousIdeal.isHomogeneous]
  constructor
  · intro hm
    funext i
    exact (hz _ _ (homogeneousComponent_isHomogeneous i p)).mp
      (HomogeneousIdeal.mem_iff.mp (hm i))
  · intro hm n
    by_cases hn : n < p.totalDegree + 1
    · exact HomogeneousIdeal.mem_iff.mpr ((hz _ _ (homogeneousComponent_isHomogeneous n p)).mpr
        (congrFun hm ⟨n, hn⟩))
    rw [homogeneousComponent_eq_zero n p (Nat.lt_of_succ_le (not_lt.mp hn))]
    exact Ideal.zero_mem _

variable [PreconnectedSpace X] {U : Set X}

/-- Every homogeneous equation valid on a patch with nonempty interior is valid on
the full image. This determines all components of the projective vanishing ideal. -/
theorem vanishingIdeal_image_eq_vanishingIdeal_range (h : HasAnalyticCoordinates 𝕜 E B Φ)
    (hU : (interior U).Nonempty) :
    vanishingIdeal (Φ '' U) = vanishingIdeal (range Φ) := by
  refine le_antisymm ?_ (vanishingIdeal_anti_mono _ (image_subset_range _ _))
  intro p hp
  rw [mem_vanishingIdeal, forall_mem_image] at hp
  let Z := zeroLocus (homogeneousSubmodule σ R) {p}
  have hs : U ⊆ Φ ⁻¹' Z := by
    intro x hx
    rw [mem_preimage, mem_zeroLocus, singleton_subset_iff]
    exact hp hx
  have hc := h.isClopen_interior_preimage_zeroLocus p
  have he : Φ ⁻¹' Z = univ := eq_univ_of_subset interior_subset
    (hc.eq_univ (hU.mono (interior_mono hs)))
  rw [mem_vanishingIdeal, forall_mem_range]
  intro x
  have hx : x ∈ Φ ⁻¹' Z := he.symm ▸ mem_univ x
  rw [mem_preimage, mem_zeroLocus, singleton_subset_iff] at hx
  exact hx

variable {j : Y → ProjectiveSpectrum (homogeneousSubmodule σ R)} {φ : X → Y}

/-- For a projectively embedded target the Zariski closure is unchanged by restricting
the source to any set with nonempty interior. -/
theorem closure_image_eq_closure_range (h : HasAnalyticCoordinates 𝕜 E B (j ∘ φ))
    (hj : IsInducing j) (hU : (interior U).Nonempty) :
    closure (φ '' U) = closure (range φ) := by
  rw [hj.closure_eq_preimage_closure_image, hj.closure_eq_preimage_closure_image,
    ← image_comp, ← range_comp, ← zeroLocus_vanishingIdeal_eq_closure,
    ← zeroLocus_vanishingIdeal_eq_closure, h.vanishingIdeal_image_eq_vanishingIdeal_range hU]

variable {A : Set G} {ρ : G → Y}

/-- If an orbit map sends the monodromy elements into the image, the orbit of their
closure lies in the closure of every nonempty open patch. Continuity is only needed
along the given elements, at points of their closure. -/
theorem image_closure_subset_closure_image (h : HasAnalyticCoordinates 𝕜 E B (j ∘ φ))
    (hj : IsInducing j) (hU : (interior U).Nonempty) (hA : MapsTo ρ A (range φ))
    (hρ : ∀ g ∈ closure A, ContinuousWithinAt ρ A g) :
    ρ '' closure A ⊆ closure (φ '' U) := by
  rw [h.closure_image_eq_closure_range hj hU]
  exact (hA.closure_of_continuousWithinAt hρ).image_subset

/-- A dense orbit of the closure makes every nonempty open patch Zariski dense. -/
theorem dense_image (h : HasAnalyticCoordinates 𝕜 E B (j ∘ φ)) (hj : IsInducing j)
    (hU : (interior U).Nonempty) (hA : MapsTo ρ A (range φ))
    (hρ : ∀ g ∈ closure A, ContinuousWithinAt ρ A g)
    (hd : Dense (ρ '' closure A)) : Dense (φ '' U) :=
  fun y ↦ closure_minimal (h.image_closure_subset_closure_image hj hU hA hρ)
    isClosed_closure (hd y)

end HasAnalyticCoordinates
end ProjectiveSpectrum
