/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.Separation.Hausdorff

/-!
# Meromorphic operator families

Pointwise composition preserves meromorphy (`MeromorphicAt.clm_comp`).
If a continuous family is invertible on a punctured neighbourhood of a point and its
inverse is meromorphic at the centre, the inverse has a pole at the centre
exactly when the operator there is singular
(`MeromorphicAt.meromorphicOrderAt_inverse_neg_iff`).
-/

public section

open Filter Topology Set ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {A : 𝕜 → E →L[𝕜] F} {z : 𝕜}

/-- Pointwise composition of two meromorphic operator families is meromorphic. -/
@[fun_prop]
theorem MeromorphicAt.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {B : 𝕜 → F →L[𝕜] G} (hb : MeromorphicAt B z) (ha : MeromorphicAt A z) :
    MeromorphicAt (fun w ↦ (B w).comp (A w)) z := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨n, hn⟩ := ha
  exact ⟨n + m, by simpa only [pow_add, smul_comp, comp_smul, smul_smul] using hm.clm_comp hn⟩

/-- If a continuous family is invertible on a punctured neighbourhood and its inverse
is meromorphic, the inverse has a pole exactly when the central operator is singular. -/
theorem MeromorphicAt.meromorphicOrderAt_inverse_neg_iff
    (hm : MeromorphicAt (fun w ↦ (A w).inverse) z) (ha : ContinuousAt A z)
    (he : ∀ᶠ w in 𝓝[≠] z, (A w).IsInvertible) :
    meromorphicOrderAt (fun w ↦ (A w).inverse) z < 0 ↔ ¬ (A z).IsInvertible := by
  rw [lt_iff_not_ge, not_iff_not, ← tendsto_nhds_iff_meromorphicOrderAt_nonneg hm]
  refine ⟨?_, fun h ↦
    ⟨_, (ha.continuousWithinAt.clm_inverse_of_eventually_isInvertible h he).tendsto⟩⟩
  rintro ⟨c, hc⟩
  have ht := ha.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  refine IsInvertible.of_inverse (g := c) ?_ ?_
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (ht.prodMk_nhds hc))
      tendsto_const_nhds (he.mono fun _ hw ↦ hw.self_comp_inverse)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (hc.prodMk_nhds ht))
      tendsto_const_nhds (he.mono fun _ hw ↦ hw.inverse_comp_self)
