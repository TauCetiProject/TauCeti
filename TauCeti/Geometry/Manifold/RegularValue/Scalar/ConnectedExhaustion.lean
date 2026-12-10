/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Morse.Generic.Strong
import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningFunction
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Connected.CompactExhaustion

/-!
# Exhaustion by connected regular sublevels

A connected, Hausdorff, sigma-compact smooth manifold of positive dimension without boundary
admits a compact exhaustion by connected smooth domains with connected interiors. Every stage
contains a chosen point in its interior and is the zero sublevel of a smooth real-valued
function at a regular value, so it carries the atlas `TauCeti.scalarRegularSublevelChartedSpace`.

The construction takes the connected components of a regular Morse exhaustion containing the
chosen point. A component of a regular sublevel is relatively clopen. Removing the other
components gives an open neighbourhood on which the original function defines just that
component, and the local defining function globalizes without changing the domain.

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

private theorem isClosed_connectedComponentIn_and_sdiff {D : Set M} (hD : IsClosed D)
    [LocallyConnectedSpace D] {p : M} (hp : p ∈ D) :
    IsClosed (connectedComponentIn D p) ∧ IsClosed (D \ connectedComponentIn D p) := by
  let pD : D := ⟨p, hp⟩
  have hc := (connectedComponentIn_eq_image hp).symm
  refine ⟨hc ▸ hD.isClosedMap_subtypeVal _ isClosed_connectedComponent, ?_⟩
  have himage := image_compl_eq_range_sdiff_image Subtype.val_injective (connectedComponent pD)
  rw [Subtype.range_coe, hc] at himage
  rw [← himage]
  exact hD.isClosedMap_subtypeVal _ isOpen_connectedComponent.isClosed_compl

/-- Every connected component of a smooth regular sublevel in a positive-dimensional manifold
is itself a smooth regular zero sublevel. Its interior consists of its points where the original
function is strictly below the original regular value. -/
theorem IsRegularValue.exists_contMDiffMap_connectedComponentIn_setOfPred_le
    [T2Space M] [SigmaCompactSpace M] (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hd : finrank ℝ E = d + 1) (p : M) :
    ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsRegularValue I 𝓘(ℝ) g 0 ∧
      {x | g x ≤ 0} = connectedComponentIn {x | f x ≤ a} p ∧
      {x | g x < 0} = connectedComponentIn {x | f x ≤ a} p ∩ {x | f x < a} := by
  by_cases hp : f p ≤ a
  swap
  · have hc : connectedComponentIn {x | f x ≤ a} p = ∅ := connectedComponentIn_eq_empty hp
    refine ⟨ContMDiffMap.const 1, ?_, ?_, ?_⟩
    · rw [isRegularValue_iff]
      intro _ h
      exact False.elim (one_ne_zero (show (1 : ℝ) = 0 from h))
    · rw [hc]
      exact Set.eq_empty_iff_forall_notMem.2 fun _ h ↦
        (not_le.mpr (zero_lt_one : (0 : ℝ) < 1)) (mem_ofPred_eq.mp h)
    · rw [hc, empty_inter]
      exact Set.eq_empty_iff_forall_notMem.2 fun _ h ↦
        (not_lt.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (mem_ofPred_eq.mp h)
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let D := {x | f x ≤ a}
  let C := connectedComponentIn D p
  let : ChartedSpace (EuclideanHalfSpace (d + 1)) D :=
    scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hd
  have : LocallyConnectedSpace D :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (d + 1)) D
  have hD : IsClosed D := isClosed_le hf.continuous continuous_const
  obtain ⟨hCclosed, hother⟩ := isClosed_connectedComponentIn_and_sdiff hD (show p ∈ D from hp)
  have hlocal : {x | x ∈ (D \ C)ᶜ ∧ f x - a ≤ 0} = C := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_sdiff, sub_nonpos]
    exact ⟨fun ⟨hx, hle⟩ ↦ not_not.mp (fun h ↦ hx ⟨hle, h⟩),
      fun hx ↦ ⟨fun h ↦ h.2 hx, connectedComponentIn_subset D p hx⟩⟩
  have hshift : ∀ x : M, f x - a = 0 →
      IsRegularPoint I 𝓘(ℝ) (fun y ↦ f y - a) x := by
    intro x hx
    have htrans : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ ↦ y - a) (f x) := by
      rw [isRegularPoint_iff_surjective_fderiv, fderiv_sub_const, fderiv_fun_id]
      exact Function.surjective_id
    exact htrans.comp (hreg.isRegularPoint (sub_eq_zero.mp hx))
  have hclosedLocal : IsClosed {x | x ∈ (D \ C)ᶜ ∧ f x - a ≤ 0} := by
    rw [hlocal]
    exact hCclosed
  obtain ⟨g, hg, -, hgle, hglt, -⟩ :=
    exists_contMDiffMap_regular_definingFunction (I := I) hother.isOpen_compl
      (hf.sub contMDiff_const).contMDiffOn hclosedLocal
      (fun x _ hx ↦ hshift x hx)
  refine ⟨g, hg, (Set.ext hgle).trans hlocal, ?_⟩
  ext x
  have hless : f x - a < 0 ↔ f x < a := sub_neg
  rw [mem_ofPred_eq, hglt, hless, mem_inter_iff]
  exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨(Set.ext_iff.mp hlocal x).mp ⟨hx, sub_nonpos.mpr hlt.le⟩, hlt⟩,
    fun ⟨hx, hlt⟩ ↦ ⟨fun h ↦ h.2 hx, hlt⟩⟩

private theorem isPreconnected_interior_regularSublevel
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hd : finrank ℝ E = d + 1) (hD : IsPreconnected {x | f x ≤ a}) :
    IsPreconnected (interior {x | f x ≤ a}) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let D := {x | f x ≤ a}
  let : ChartedSpace (EuclideanHalfSpace (d + 1)) D :=
    scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hd
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  have hi := (𝓡∂ (d + 1)).isPreconnected_interior_of_finiteDimensional (M := D)
  have himage : (Subtype.val : D → M) '' (𝓡∂ (d + 1)).interior D = {x | f x < a} := by
    rw [interior_scalarRegularSublevel hreg hd (by simp) hf]
    ext x
    exact ⟨fun ⟨_y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, (show f x < a from hx).le⟩, hx, rfl⟩⟩
  rw [hreg.interior_setOfPred_le hf.continuous, ← himage]
  exact hi.image _ continuous_subtypeVal.continuousOn

private theorem iUnion_connectedComponentIn_eq_univ (A L : CompactExhaustion M)
    {p : M} (hp : ∀ i, p ∈ interior (L i))
    (hL : ∀ i, IsPreconnected (interior (L i))) (k : ℕ → ℕ) (hk : ∀ i, i ≤ k i) :
    ⋃ n, connectedComponentIn (A (k n)) p = univ := by
  refine iUnion_eq_univ_iff.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := L.exists_mem x
  obtain ⟨j, hj⟩ := A.exists_superset_of_isCompact (L.isCompact (i + 1))
  refine ⟨j, (hL (i + 1)).subset_connectedComponentIn (hp (i + 1)) ?_
    (L.subset_interior_succ i hi)⟩
  exact interior_subset.trans (hj.trans (A.subset (hk j)))

/-- A connected, Hausdorff, sigma-compact, finite-dimensional smooth manifold without boundary
has a compact exhaustion by smooth regular domains, each with connected interior containing
the chosen basepoint. Every stage is given as a zero sublevel at a regular value, allowing
the use of the native smooth atlas and its boundary identification. -/
theorem exists_compactExhaustion_connected_regularSublevel [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] (hd : finrank ℝ E = d + 1) (p : M) :
    ∃ (K : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯), ∀ n,
      IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hpL, hL⟩ := exists_compactExhaustion_isPreconnected_interior p
  obtain ⟨f, hf, hproper, hbounded⟩ := exists_isMorse_isProperMap_bddBelow (M := M) (I := I)
  obtain ⟨a, A, ha, -, hreg, hAeq, -, -⟩ := hf.exists_regular_sublevel_exhaustion hproper hbounded
  have hA (n : ℕ) : A n = {x | f x ≤ a n} := hAeq n
  have hAmem {n : ℕ} {x : M} : x ∈ A n ↔ f x ≤ a n := by rw [hA n]; rfl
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
      (hreg (k n)).exists_contMDiffMap_connectedComponentIn_setOfPred_le hf.contMDiff hd p
  choose g hgreg hgle hglt using hdef
  have hCi (n : ℕ) : interior (C n) = C n ∩ {x | f x < a (k n)} :=
    calc
      interior (C n) = interior {x | g n x ≤ 0} := congrArg interior (hgle n).symm
      _ = {x | g n x < 0} := (hgreg n).interior_setOfPred_le (g n).contMDiff.continuous
      _ = _ := hglt n
  have hpCi (n : ℕ) : p ∈ interior (C n) := by
    rw [hCi]
    exact ⟨mem_connectedComponentIn (hAmem.mpr (hpA n).le), hpA n⟩
  let K : CompactExhaustion M :=
    { toFun := C
      isCompact' := fun n ↦ (A.isCompact (k n)).of_isClosed_subset
        (hgle n ▸ isClosed_le (g n).contMDiff.continuous continuous_const)
        (connectedComponentIn_subset _ _)
      subset_interior_succ' := fun n ↦ by
        have hsub : C n ⊆ C (n + 1) :=
          connectedComponentIn_mono p (A.subset (by dsimp [k]; omega))
        rw [hCi]
        exact fun x hx ↦ ⟨hsub hx,
          (hAmem.mp (connectedComponentIn_subset _ _ hx)).trans_lt
            (ha (by dsimp [k]; omega))⟩
      iUnion_eq' := iUnion_connectedComponentIn_eq_univ A L hpL hL k (by dsimp [k]; omega) }
  refine ⟨K, g, fun n ↦ ⟨hgreg n, (hgle n).symm, hpCi n, hC n, ?_⟩⟩
  refine ⟨⟨p, hpCi n⟩, ?_⟩
  have hpre : IsPreconnected {x | g n x ≤ 0} := (hgle n).symm ▸ (hC n).isPreconnected
  change IsPreconnected (interior (C n))
  rw [← hgle n]
  exact isPreconnected_interior_regularSublevel (hgreg n) (g n).contMDiff hd hpre

end TauCeti
