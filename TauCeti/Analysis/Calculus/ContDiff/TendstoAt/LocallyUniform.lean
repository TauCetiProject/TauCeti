/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# Restricting and reindexing finite-order smooth convergence

Locally uniform convergence of derivatives on an open set to the derivatives of a smooth
map gives finite-order convergence at each point. Reindexing by a map tending to the
original filter preserves this convergence.
-/

public section

open Filter Set
open scoped ContDiff Topology

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : ι → E → F} {g : E → F} {l : Filter ι} {s : Set E}

/-- Smooth convergence through order `m` at every point of an open set follows from locally
uniform convergence of its derivatives to those of a `Cᵐ` map there. -/
theorem ContDiffOn.tendstoContDiffAt_of_tendstoLocallyUniformlyOn_iteratedFDeriv
    {m : ℕ} (hg : ContDiffOn 𝕜 m g s) (hs : IsOpen s)
    (hf : ∀ k ≤ m, TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 k (f i))
      (iteratedFDeriv 𝕜 k g) l s) :
    ∀ x ∈ s, TauCeti.TendstoContDiffAt 𝕜 m f g l x := by
  have hcont (k : ℕ) (hk : (k : ℕ∞) ≤ (m : ℕ∞)) :
      ContinuousOn (iteratedFDeriv 𝕜 k g) s := fun x hx ↦
    ((hg.contDiffAt (hs.mem_nhds hx)).continuousAt_iteratedFDeriv
      (by exact_mod_cast hk)).continuousWithinAt
  exact (TauCeti.tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hs hcont).2
    (fun k hk ↦ hf k (by exact_mod_cast hk))

/-- Finite-order smooth convergence is preserved by any convergent change of parameter. -/
theorem TauCeti.TendstoContDiffAt.comp_index {k : ℕ} {x : E} {σ : κ → ι} {l' : Filter κ}
    (hf : TendstoContDiffAt 𝕜 k f g l x) (hσ : Tendsto σ l' l) :
    TendstoContDiffAt 𝕜 k (f ∘ σ) g l' x :=
  tendstoContDiffAt_iff.2 fun _ hj ↦ (hf.tendsto_iteratedFDeriv hj).comp (hσ.prodMap tendsto_id)
