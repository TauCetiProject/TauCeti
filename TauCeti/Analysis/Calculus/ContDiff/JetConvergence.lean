/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Compactness
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-! # Locally uniform jet convergence from eventual derivative bounds

Pointwise identification of a locally smooth limit upgrades compact derivative bounds
to locally uniform convergence of the jets.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincare Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology
open scoped ContDiff Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_smooth
    {Ω : Set E} (hΩ : IsOpen Ω) {f : ℕ → E → F} {g : E → F}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hs : ∀ k, ContDiffOn ℝ ∞ (f k) Ω)
    (hb : ∀ K, IsCompact K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun k ↦ iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m g) atTop Ω := by
  apply TauCeti.tendstoLocallyUniformlyOn_of_forall_exists_subseq hΩ.isLocallyClosed
  intro u hu
  obtain ⟨_, v, hv, hq⟩ := hΩ.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_of_tendsto
    (f := fun k ↦ f (u k)) (fun x hx ↦ (hpoint x hx).comp hu.tendsto_atTop)
    (fun k ↦ hs (u k)) (fun K hK hKΩ j ↦ by
      obtain ⟨B, hB⟩ := hb K hK hKΩ j
      exact ⟨B, hu.tendsto_atTop.eventually hB⟩)
  exact ⟨v, hv, (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr
    fun K hKΩ hK ↦ hq m K hK hKΩ⟩

/-- Eventual smoothness near each point and compact bounds on all jets upgrade pointwise
convergence to locally uniform convergence of every jet of the original sequence. -/
public theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_tendsto
    {Ω : Set E} {f : ℕ → E → F} {g : E → F}
    (hpoint : ∀ x ∈ Ω, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hs : ∀ x ∈ Ω, ∃ U ⊆ Ω, IsOpen U ∧ x ∈ U ∧ ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) U)
    (hb : ∀ K, IsCompact K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun k ↦ iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m g) atTop Ω := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  obtain ⟨U, hUΩ, hU, hxU, hsm⟩ := hs x hx
  obtain ⟨K, hKn, hKU, hK⟩ := local_compact_nhds (hU.mem_nhds hxU)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsm
  have ht := tendstoLocallyUniformlyOn_iteratedFDeriv_of_smooth hU
    (f := fun k ↦ f (k + N)) (fun y hy ↦ (hpoint y (hUΩ hy)).comp (tendsto_add_atTop_nat N))
    (fun k ↦ hN _ (Nat.le_add_left _ _)) (fun A hA hAU j ↦ by
      obtain ⟨B, hB⟩ := hb A hA (hAU.trans hUΩ) j
      exact ⟨B, (tendsto_add_atTop_nat N).eventually hB⟩) m
  refine ⟨K, mem_nhdsWithin_of_mem_nhds hKn, fun W hW ↦ ?_⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht K hKU hK) W hW

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- First jets converge in the norm of continuous linear maps, not just when evaluated
at each fixed vector. -/
public theorem _root_.TendstoLocallyUniformlyOn.fderiv_of_iteratedFDeriv_one
    {ι : Type*} {l : Filter ι} {Ω : Set E} {f : ι → E → F} {g : E → F}
    (h : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ 1 (f n))
      (iteratedFDeriv ℝ 1 g) l Ω) :
    TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (f n)) (fderiv ℝ g) l Ω := by
  simpa only [Function.comp_def, TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one] using
    (continuousMultilinearCurryFin1 ℝ E F).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
      h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Joint convergence of values and first derivatives is `C¹` convergence at the point. -/
public theorem TendstoContDiffAt.one_of_tendsto_fderiv
    {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F} {x : E}
    (hv : Tendsto (fun p : ι × E ↦ f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)))
    (hd : Tendsto (fun p : ι × E ↦ fderiv ℝ (f p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x))) :
    TendstoContDiffAt ℝ 1 f g l x := by
  refine tendstoContDiffAt_iff.mpr fun k hk ↦ ?_
  have hk' : k ≤ 1 := by exact_mod_cast hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk' with rfl | rfl
  · exact (tendstoContDiffAt_zero_iff.mpr hv).tendsto_iteratedFDeriv (k := 0) zero_le
  · have he (u : E → F) (z : E) :
        (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ u z) = iteratedFDeriv ℝ 1 u z := by
      rw [← continuousMultilinearCurryFin1_iteratedFDeriv_one, LinearIsometryEquiv.symm_apply_apply]
    simpa only [Function.comp_def, he] using
      ((continuousMultilinearCurryFin1 ℝ E F).symm.continuous.tendsto _).comp hd

end TauCeti
