/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Components
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Morse.Generic.Strong
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import TauCeti.Topology.Connected.CompactExhaustion

/-!
# Exhaustion by connected regular sublevels

A connected, Hausdorff, sigma-compact finite-dimensional smooth manifold without boundary
admits a compact exhaustion by connected smooth domains with connected interiors. Every stage
contains a chosen point in its interior and is the zero sublevel of a smooth real-valued
function at a regular value. In positive dimension it carries the atlas
`TauCeti.scalarRegularSublevelChartedSpace`.

The construction takes the connected components of a regular Morse exhaustion containing the
chosen point, using `TauCeti.exists_isMorse_isProperMap_bddBelow` and
`TauCeti.IsMorse.exists_regular_sublevel_exhaustion`. A component is relatively clopen.
Removing the other components leaves an open neighbourhood defining just that component;
the regular defining function is globalized by
`IsRegularValue.exists_contMDiffMap_regular_definingFunction_connectedComponentIn`.
`CompactExhaustion.iUnion_connectedComponentIn_interior_eq_univ`
supplies coverage, and `ModelWithCorners.isPreconnected_interior_of_finiteDimensional` gives
preconnected interiors. In dimension zero the connected manifold is a singleton.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Proposition 5.47
  (regular sublevels are regular domains).
-/

public section

open Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {d : ℕ} {f : M → ℝ} {a : ℝ}

/-- A connected, Hausdorff, sigma-compact, positive-dimensional smooth manifold without boundary
has a compact exhaustion by smooth regular domains, each with connected interior containing
the chosen basepoint. Every stage is given as a zero sublevel at a regular value, allowing
the use of the native smooth atlas and its boundary identification. -/
private theorem exists_compactExhaustion_isConnected_scalarRegularSublevel_pos
    [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] (hd : finrank ℝ E = d + 1) (p : M) :
    ∃ (K : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯), ∀ n,
      IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨f, hf, hproper, hbounded⟩ := exists_isMorse_isProperMap_bddBelow (M := M) (I := I)
  obtain ⟨a, A, ha, -, hreg, hAeq, -, -⟩ :=
    hf.exists_regular_sublevel_exhaustion hproper hbounded
  have hA (n : ℕ) : A n = {x | f x ≤ a n} := by
    simpa only [preimage, mem_Iic] using hAeq n
  have hAmem {n : ℕ} {x : M} : x ∈ A n ↔ f x ≤ a n := by
    rw [hA n, mem_ofPred_eq]
  obtain ⟨m, hm⟩ := A.exists_mem p
  let k := fun n : ℕ ↦ n + m + 1
  have hpA (n : ℕ) : f p < a (k n) :=
    (hAmem.mp hm).trans_lt (ha (by dsimp [k]; omega))
  let C := fun n ↦ connectedComponentIn (A (k n)) p
  have hC (n : ℕ) : IsConnected (C n) :=
    isConnected_connectedComponentIn_iff.mpr (hAmem.mpr (hpA n).le)
  have hdef (n : ℕ) : ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsRegularValue I 𝓘(ℝ) g 0 ∧
      {x | g x ≤ 0} = C n ∧ {x | g x < 0} = C n ∩ {x | f x < a (k n)} := by
    simpa only [C, hA] using
      (hreg (k n)).exists_contMDiffMap_regular_definingFunction_connectedComponentIn
        hf.contMDiff (by simp) p
  choose g hgreg hgle hglt using hdef
  have hCi (n : ℕ) : interior (C n) = C n ∩ {x | f x < a (k n)} :=
    calc
      interior (C n) = interior {x | g n x ≤ 0} := congrArg interior (hgle n).symm
      _ = {x | g n x < 0} := (hgreg n).interior_setOfPred_le (g n).contMDiff.continuous
      _ = _ := hglt n
  have hpCi (n : ℕ) : p ∈ interior (C n) := by
    rw [hCi]
    exact ⟨mem_connectedComponentIn (hAmem.mpr (hpA n).le), hpA n⟩
  obtain ⟨K, hK⟩ := A.exists_eq_connectedComponentIn p k (by dsimp [k]; omega) (fun n ↦ by
    have hsub : C n ⊆ C (n + 1) :=
      connectedComponentIn_mono p (A.subset (by dsimp [k]; omega))
    rw [hCi]
    exact fun x hx ↦ ⟨hsub hx, (hAmem.mp (connectedComponentIn_subset _ _ hx)).trans_lt
      (ha (by dsimp [k]; omega))⟩)
  refine ⟨K, g, fun n ↦ ?_⟩
  rw [hK n]
  have hpre : IsPreconnected (interior (C n)) := by
    rw [← hgle n]
    exact (hgreg n).isPreconnected_interior_setOfPred_le
      ((g n).contMDiff.of_le (by simp)) ((hgle n).symm ▸ (hC n).isPreconnected)
  exact ⟨hgreg n, (hgle n).symm, hpCi n, hC n, ⟨⟨p, hpCi n⟩, hpre⟩⟩

/-- A connected, Hausdorff, sigma-compact, finite-dimensional smooth manifold without boundary
has a compact exhaustion by connected regular zero sublevels, with connected interiors containing
a prescribed basepoint. In positive dimension the stages carry the native regular sublevel atlas;
in dimension zero they are the whole singleton manifold. -/
theorem exists_compactExhaustion_isConnected_scalarRegularSublevel
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] (p : M) :
    ∃ (K : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯), ∀ n,
      IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton H := I.injective.subsingleton
    have : DiscreteTopology M := ChartedSpace.discreteTopology H M
    have : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    let K : CompactExhaustion M :=
      { toFun := fun _ ↦ univ
        isCompact' := fun _ ↦ Set.Subsingleton.isCompact (Set.subsingleton_univ)
        subset_interior_succ' := fun _ ↦ by simp
        iUnion_eq' := iUnion_eq_univ_iff.2 fun x ↦ ⟨0, mem_univ x⟩ }
    refine ⟨K, fun _ ↦ ContMDiffMap.const (-1), fun n ↦ ?_⟩
    have hK (n : ℕ) : K n = univ := rfl
    rw [hK n]
    have hconn : IsConnected (univ : Set M) := ⟨⟨p, mem_univ p⟩, isPreconnected_univ⟩
    exact ⟨isRegularValue_of_notMem_range (by simp [ContMDiffMap.const]),
      by simp [ContMDiffMap.const], by simp, hconn, by simpa using hconn⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
      (ne_of_gt (finrank_pos (R := ℝ) (M := E)))
    exact exists_compactExhaustion_isConnected_scalarRegularSublevel_pos hd p

end TauCeti
