/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Smooth proper exhaustion functions

A finite-dimensional, sigma-compact Hausdorff smooth manifold admits a nonnegative smooth
proper real-valued function. Thus its closed sublevels are compact, and its strict sublevels
exhaust the manifold. No compactness or boundaryless-model hypothesis is needed.

The construction can be controlled by any specified `CompactExhaustion K`: the function
dominates the first index at which a point enters `K`. Consequently its sublevel at height
`n : ℕ` is contained in `K n`. This control is useful when choosing perturbations on successive
compact sets. Composing with a smooth truncation, the function can moreover be chosen to vanish on
a prescribed compact set (`TauCeti.exists_contMDiffMap_isProperMap_nonneg_eqOn_zero`), so that
adding it to a function changes nothing there while making the sublevel sets compact.

The construction uses Mathlib's
`exists_contMDiffMap_forall_mem_convex_of_local_const`, which glues locally constant upper
bounds by a smooth partition of unity. It is the usual compact-exhaustion construction of a
smooth exhaustion function; see J. M. Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 2, on smooth partitions of unity and smooth exhaustion functions.

Finite-dimensionality is necessary: a nonempty manifold admitting a proper map to a weakly locally
compact space, such as a proper real-valued function, is locally compact, so its model vector space
is finite-dimensional (`IsProperMap.finiteDimensional_of_manifold`).
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

/-- A nonempty manifold admitting a proper map to a weakly locally compact space, for instance a
proper real-valued function, is modelled on a finite-dimensional space: properness makes the
manifold locally compact, and Riesz's theorem applies. -/
theorem IsProperMap.finiteDimensional_of_manifold {𝕜 E H M Y : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [R1Space M] [Nonempty M] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Y] {f : M → Y} (hf : IsProperMap f) (I : ModelWithCorners 𝕜 E H) :
    FiniteDimensional 𝕜 E := by
  -- The preimage of a compact neighbourhood of `f x` is a compact neighbourhood of `x`.
  have : WeaklyLocallyCompactSpace M := ⟨fun x ↦
    let ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (f x)
    ⟨f ⁻¹' K, hf.isCompact_preimage hK, hf.continuous.continuousAt.preimage_mem_nhds hKx⟩⟩
  exact .of_locallyCompact_manifold M I

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

/-- A prescribed compact exhaustion admits a smooth proper real-valued function dominating
its first-entry index. In particular, the function is nonnegative, and its sublevel at any
natural height `n` lies in `K n`. -/
theorem _root_.CompactExhaustion.exists_contMDiffMap_isProperMap (K : CompactExhaustion M)
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsProperMap f ∧ ∀ x, (K.find x : ℝ) ≤ f x := by
  have : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  -- The first-entry index is locally bounded above: a compact stage is a neighbourhood
  -- of each point in the interior of that stage.
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I
    (n := (⊤ : ℕ∞)) (t := fun x ↦ Ici (K.find x : ℝ)) (fun _ ↦ convex_Ici _) (fun x ↦ by
      obtain ⟨n, hn⟩ := K.exists_mem_nhds x
      refine ⟨(n : ℝ), ?_⟩
      filter_upwards [hn] with y hy
      exact mem_Ici.mpr (Nat.cast_le.mpr (K.mem_iff_find_le.mp hy)))
  refine ⟨f, isProperMap_iff_isCompact_preimage.mpr ⟨f.contMDiff.continuous, fun A hA ↦ ?_⟩, hf⟩
  -- A compact set of values is bounded above, so its inverse image is a closed subset
  -- of one compact stage. No lower bound on that set of values is required.
  obtain ⟨b, hb⟩ := hA.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine (K.isCompact n).of_isClosed_subset (hA.isClosed.preimage f.contMDiff.continuous) ?_
  intro x hx
  exact K.mem_iff_find_le.mpr (by exact_mod_cast (hf x).trans ((hb hx).trans hn))

/-- A finite-dimensional sigma-compact Hausdorff smooth manifold has a nonnegative smooth
proper exhaustion function. This also applies to the empty manifold and to manifolds with
boundary or corners. -/
theorem exists_contMDiffMap_isProperMap_nonneg (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [SigmaCompactSpace M] :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsProperMap f ∧ ∀ x, 0 ≤ f x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨f, hp, hf⟩ := (CompactExhaustion.choice M).exists_contMDiffMap_isProperMap I
  exact ⟨f, hp, fun x ↦ (Nat.cast_nonneg _).trans (hf x)⟩

/-- A finite-dimensional sigma-compact Hausdorff smooth manifold has a nonnegative smooth proper
function vanishing on a prescribed compact set `K`. -/
theorem exists_contMDiffMap_isProperMap_nonneg_eqOn_zero (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [SigmaCompactSpace M] {K : Set M} (hK : IsCompact K) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsProperMap f ∧ (∀ x, 0 ≤ f x) ∧ EqOn f 0 K := by
  obtain ⟨P, hP, hP₀⟩ := exists_contMDiffMap_isProperMap_nonneg I (M := M)
  obtain ⟨p, hp⟩ := (hK.image P.contMDiff.continuous).bddAbove
  -- `ψ(y) = τ(y - p) (y - p)` vanishes on `(-∞, p]` and is `y - p` on `[p + 1, ∞)`.
  set ψ : ℝ → ℝ := fun y ↦ Real.smoothTransition (y - p) * (y - p)
  have hψ : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)
  have hψ₀ (y : ℝ) : 0 ≤ ψ y := by
    rcases le_or_gt y p with hy | hy
    · simp [ψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hy)]
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hy.le)
  have hψP (y : ℝ) : y - p - 1 ≤ ψ y := by
    rcases le_or_gt (p + 1) y with hy | hy
    · simp only [ψ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - p), one_mul]
      linarith
    · linarith [hψ₀ y]
  have hψP' : ContMDiff I 𝓘(ℝ) ∞ (ψ ∘ P) := hψ.comp_contMDiff P.contMDiff
  refine ⟨⟨ψ ∘ P, hψP'⟩, isProperMap_iff_isCompact_preimage.mpr ⟨hψP'.continuous, fun A hA ↦ ?_⟩,
    fun x ↦ hψ₀ (P x), fun x hx ↦ ?_⟩
  · -- A compact set of values is bounded above by some `r`, and `ψ (P x) ≤ r` bounds `P x`.
    obtain ⟨r, hr⟩ := hA.bddAbove
    refine (hP.isCompact_preimage (isCompact_Icc (a := 0) (b := r + p + 1))).of_isClosed_subset
      (hA.isClosed.preimage hψP'.continuous) fun x hx ↦ ⟨hP₀ x, ?_⟩
    have hx' : ψ (P x) ≤ r := hr hx
    linarith [hψP (P x)]
  · simp [ψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (hp (mem_image_of_mem P hx)))]

end TauCeti
