/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The moduli space of Floer pairs of pants with prescribed actions

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, consider the solutions
`u : S → V` of the Floer equation `(du - X_K)^{0,1} = 0` in a symplectic vector space `(V, ω)`, with
values in a set `B`, energy at most `E`, and fixed actions `a_q` at the ends
(`TauCeti.SymplecticForm.floerPairsOfPants`). This file defines the moduli space of these solutions,
as a subspace of `C(S, V)` with the compact-open topology. The pair of pants has no automorphisms
preserving its ends, so nothing is divided out.

It is the analogue, for a vector space and with prescribed actions, of the space
`TauCeti.SmoothTwoForm.floerPairOfPantsSpace` of the solutions in a symplectic manifold with
prescribed loops at the ends. As a subspace of `C(S, V)` it is Hausdorff and second countable.

## Main definitions

* `TauCeti.SymplecticForm.floerPairsOfPantsSpace`: the moduli space, a set in `C(S, V)`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

open Set TauCeti.ThricePuncturedSphere TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {E : ℝ} {a : Puncture → ℝ}

/-- The **moduli space of Floer pairs of pants with prescribed actions at the ends**, in a
symplectic vector space: the set of continuous maps on the pair of pants `S = ℂ ∖ {0, 1}` which are
restrictions of the maps in `TauCeti.SymplecticForm.floerPairsOfPants`, with the compact-open
topology of `C(S, V)`. -/
def floerPairsOfPantsSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ) (B : Set V) (E : ℝ)
    (a : Puncture → ℝ) : Set C(thricePuncturedSphereReal, V) :=
  {f | ∃ u ∈ ω.floerPairsOfPants K J H B E a, ∀ z, f z = u z}

@[simp]
theorem mem_floerPairsOfPantsSpace {f : C(thricePuncturedSphereReal, V)} :
    f ∈ ω.floerPairsOfPantsSpace K J H B E a ↔
      ∃ u ∈ ω.floerPairsOfPants K J H B E a, ∀ z, f z = u z :=
  Iff.rfl

/-- A map `f : C(S, V)` lies in the moduli space exactly when an extension `u` of `f` to the plane,
no matter which, is a Floer pair of pants. -/
theorem mem_floerPairsOfPantsSpace_iff_of_forall_apply_eq {f : C(thricePuncturedSphereReal, V)}
    {u : ℝ × ℝ → V} (h : ∀ z, f z = u z) :
    f ∈ ω.floerPairsOfPantsSpace K J H B E a ↔ u ∈ ω.floerPairsOfPants K J H B E a :=
  ⟨fun ⟨_, hv, hfv⟩ ↦ (mem_floerPairsOfPants_congr fun z hz ↦
    (hfv ⟨z, hz⟩).symm.trans (h ⟨z, hz⟩)).1 hv, fun hu ↦ ⟨u, hu, h⟩⟩

/-- The restriction to `S` of a Floer pair of pants is a point of the moduli space. -/
theorem domRestrict_mem_floerPairsOfPantsSpace {u : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a) :
    (⟨thricePuncturedSphereReal.domRestrict u,
      (contDiffOn_one_of_mem_floerPairsOfPants hu).continuousOn.domRestrict⟩ :
        C(thricePuncturedSphereReal, V)) ∈ ω.floerPairsOfPantsSpace K J H B E a :=
  ⟨u, hu, fun _ ↦ rfl⟩

/-- The moduli space of Floer pairs of pants is second countable. -/
instance : SecondCountableTopology (ω.floerPairsOfPantsSpace K J H B E a) := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  infer_instance

end TauCeti.SymplecticForm
