/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.OrbitPatch
import TauCeti.Topology.Compactness.Compact

/-!
# Convergence of exponential patches

Suppose the representation induces the topology. On a fixed compact parameter set,
assume that the frames eventually take only tangent values. When the frames and
base points converge, every open neighborhood of the limiting patch contains
all sufficiently late patches. This permits comparison of their masses under
vague convergence.
-/

public section

open Set Filter Topology TauCeti Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {G R X ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} [TopologicalSpace G]
  {l : Filter ι} {F : ι → E →L[ℝ] R} {B : E →L[ℝ] R}

variable [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {y : ι → X} {x : X}

/-- Exponential patches over a compact parameter set eventually lie
in every open neighborhood of the limiting patch. -/
theorem Topology.IsInducing.eventually_expPatch_subset (hρ : IsInducing ρ)
    (ht : Tendsto F l (𝓝 B)) (hy : Tendsto y l (𝓝 x))
    {A : Set E} (hm : ∀ᶠ i in l, ∀ z ∈ A, F i z ∈ linearTangent ρ ⊤)
    (ha : IsCompact A) {U : Set X} (hu : IsOpen U)
    (hs : ρ.expPatch B x A ⊆ U) : ∀ᶠ i in l, ρ.expPatch (F i) (y i) A ⊆ U := by
  have hconv (z : E) : Tendsto (fun p : ι × E ↦ linearExp ρ (F p.1 p.2) • y p.1)
      (l ×ˢ 𝓝[A] z) (𝓝 (linearExp ρ (B z) • x)) := by
    have hF : Tendsto (fun p : ι × E ↦ F p.1 p.2) (l ×ˢ 𝓝[A] z) (𝓝 (B z)) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (B, z)).comp
        ((ht.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds))
    have hE := hρ.tendsto_linearExp (H := ⊤) hF (by
      filter_upwards [tendsto_fst.eventually hm, tendsto_snd.eventually eventually_mem_nhdsWithin]
        with p hp hz
      exact hp p.2 hz)
    exact hE.smul (hy.comp tendsto_fst)
  have h := ha.eventually_forall_mem_of_tendsto_prod_nhdsWithin (l := l)
    (f := fun i z ↦ linearExp ρ (F i z) • y i) (g := fun z ↦ linearExp ρ (B z) • x)
    hu (fun z _ ↦ hconv z) (fun z hz ↦ hs (MonoidHom.mem_expPatch_iff.mpr ⟨z, hz, rfl⟩))
  filter_upwards [h] with i hi
  rw [MonoidHom.expPatch_def]
  exact image_subset_iff.mpr (fun z hz ↦ hi z hz)
