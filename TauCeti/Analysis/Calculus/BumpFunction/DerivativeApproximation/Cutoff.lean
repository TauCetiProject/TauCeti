/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Displacement

/-!
# Smooth approximation under a cutoff

Let `f` be a `C^m` map on an open subset `U` of a real normed space, for a finite `m`, and `χ` a
compactly supported `C^m` cutoff with support in `U`. There is a smooth compactly supported map `g`
for which `χ • (g - f)` is as `C^m`-small as desired. So `f + χ • (g - f)` is a `C^m`-small change
of `f`, supported in the support of `χ`, which is equal to the smooth map `g` where `χ` is one. A
nonzero cutoff exists only on a finite-dimensional space, where `g` comes from the mollification of
`TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation`.

## Main results

* `ContDiffOn.exists_contDiff_hasCompactSupport_norm_iteratedFDeriv_smul_sub_le`: the approximation.
-/

public section

open Set
open scoped ContDiff

/-- A map which is `C^m` on an open set containing the support of a `C^m` cutoff `χ` is replaced,
where `χ` is one, by a smooth compactly supported map, with an error which is `C^m`-small, for a
finite `m`. -/
theorem ContDiffOn.exists_contDiff_hasCompactSupport_norm_iteratedFDeriv_smul_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {f : E → F}
    {U : Set E} (hf : ContDiffOn ℝ m f U) (hU : IsOpen U) {χ : E → ℝ} (hχ : ContDiff ℝ m χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ χ x • (g x - f x)) x‖ ≤ ε := by
  -- In infinite dimension a continuous compactly supported cutoff is zero.
  obtain rfl | _ := hχc.eq_zero_or_finiteDimensional ℝ hχ.continuous
  · exact ⟨0, contDiff_const, .zero, fun k _ x ↦ by simpa using hε.le⟩
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_comp_le (G := F) hχ hχc hU
    contDiffOn_id hU (mapsTo_id U) hχU
  have hδ : 0 < ε / (C + 1) := by positivity
  obtain ⟨g, L, hL, -, hg, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv (N := m)
      hU hχc hχU
  obtain ⟨i, hi⟩ : ∃ i, ∀ k ∈ Finset.range (m + 1), ∀ x ∈ tsupport χ,
      ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k (g i) x‖ < ε / (C + 1) :=
    ((Finset.eventually_all _).2 fun k hk ↦ by
      simpa only [dist_eq_norm] using Metric.tendstoUniformlyOn_iff.1
        (hlim k (by exact_mod_cast Finset.mem_range_succ_iff.1 hk)) _ hδ).exists
  have hgm : ContDiff ℝ m (g i) := (hg i).1.of_le (by exact_mod_cast le_top)
  refine ⟨g i, (hg i).1, hL.of_isClosed_subset (isClosed_tsupport _) (hg i).2, fun k hk x ↦ ?_⟩
  refine (hC (fun x ↦ g i x - f x) (hgm.contDiffOn.sub hf) (ε / (C + 1))
    (fun j hj x hx ↦ ?_) k hk x).trans ?_
  · rw [image_id] at hx
    have hj' : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
    rw [fun_iteratedFDeriv_sub_apply (hgm.contDiffAt.of_le hj')
      ((hf.contDiffAt (hU.mem_nhds (hχU hx))).of_le hj'), norm_sub_rev]
    exact (hi j (Finset.mem_range_succ_iff.2 hj) x hx).le
  · rw [max_eq_left hδ.le, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
