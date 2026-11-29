/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear

/-!
# Uniform convergence of derivatives of bilinear expressions on compact patches

On a common domain with unique derivatives, the within-domain derivatives of a
bilinear expression are controlled by the Leibniz estimate. Applying it to the
difference of two bilinear expressions gives uniform derivative convergence on
compact subsets of the domain. The application to `dv ∘ J` keeps the derivatives
on the original domain, including at a flat boundary.
-/

public section

open Filter Function Set
open scoped ContDiff

variable {𝕜 E X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Uniform convergence of the derivatives of two families through order `n` on a compact
subset of a domain with unique derivatives implies uniform convergence of the order-`n`
derivatives of their pointwise bilinear composition. -/
theorem ContinuousLinearMap.tendstoUniformlyOn_iteratedFDerivWithin_bilinear_of_isCompact
    (B : X →L[𝕜] Y →L[𝕜] Z)
    {D K : Set E} (hD : UniqueDiffOn 𝕜 D) (hK : IsCompact K) (hKD : K ⊆ D)
    {ι : Type*} {l : Filter ι} {f : ι → E → X} {f₀ : E → X} {g : ι → E → Y} {g₀ : E → Y}
    {n : ℕ} (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) D) (hf₀ : ContDiffOn 𝕜 n f₀ D)
    (hg : ∀ᶠ i in l, ContDiffOn 𝕜 n (g i) D) (hg₀ : ContDiffOn 𝕜 n g₀ D)
    (hF : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (f i) D)
      (iteratedFDerivWithin 𝕜 j f₀ D) l K)
    (hG : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (g i) D)
      (iteratedFDerivWithin 𝕜 j g₀ D) l K) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 n (fun y => B (f i y) (g i y)) D)
      (iteratedFDerivWithin 𝕜 n (fun y => B (f₀ y) (g₀ y)) D) l K := by
  obtain ⟨M, hM⟩ := hg₀.exists_bound_iteratedFDerivWithin hD hK hKD
  obtain ⟨N, hN⟩ := hf₀.exists_bound_iteratedFDerivWithin hD hK hKD
  let C := ‖B‖ * 2 ^ n * (|M| + 1 + |N|) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := min 1 (ε / (2 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδC : δ ≤ ε / (2 * C) := min_le_right ..
  have hFe := TendstoUniformlyOn.eventually_norm_iteratedFDerivWithin_sub_le hD hKD hf hf₀ hF hδ
  have hGe := TendstoUniformlyOn.eventually_norm_iteratedFDerivWithin_sub_le hD hKD hg hg₀ hG hδ
  filter_upwards [hf, hg, hFe, hGe] with i hfi hgi hF' hG' x hx
  have hxD := hKD hx
  have hδF (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin 𝕜 j (f i) D x - iteratedFDerivWithin 𝕜 j f₀ D x‖ ≤ δ := by
    rw [← iteratedFDerivWithin_sub_apply ((hfi.of_le (by exact_mod_cast hj)) x hxD)
      ((hf₀.of_le (by exact_mod_cast hj)) x hxD) hD hxD]
    exact hF' j hj x hx
  have hδG (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin 𝕜 j (g i) D x - iteratedFDerivWithin 𝕜 j g₀ D x‖ ≤ δ := by
    rw [← iteratedFDerivWithin_sub_apply ((hgi.of_le (by exact_mod_cast hj)) x hxD)
      ((hg₀.of_le (by exact_mod_cast hj)) x hxD) hD hxD]
    exact hG' j hj x hx
  have hMi (j : ℕ) (hj : j ≤ n) : ‖iteratedFDerivWithin 𝕜 j (g i) D x‖ ≤ |M| + 1 :=
    (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add ((hM j hj x hx).trans (le_abs_self _)) ((hδG j hj).trans hδ₁))
  rw [dist_comm, dist_eq_norm]
  refine (B.norm_iteratedFDerivWithin_sub_le_of_bilinear hD hxD hfi hf₀ hgi hg₀ hδF hMi
    (fun j hj ↦ (hN j hj x hx).trans (le_abs_self _)) hδG).trans_lt ?_
  calc
    _ = (C - 1) * δ := by dsimp [C]; ring
    _ ≤ C * δ := by gcongr; linarith
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hδC hC.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

namespace TauCeti

/-- Uniform derivatives of `v` through order `n+1` and of `J` through order `n` on a compact
patch give uniform order-`n` convergence of the pointwise continuous-linear compositions
`(fderivWithin 𝕜 v D).comp J`. Derivatives are taken within the common domain. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin_clm_comp_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {D K : Set E} (hD : UniqueDiffOn 𝕜 D) (hK : IsCompact K) (hKD : K ⊆ D)
    {ι : Type*} {l : Filter ι} {v : ι → E → F} {v₀ : E → F}
    {J : ι → E → E →L[𝕜] E} {J₀ : E → E →L[𝕜] E} {n : ℕ}
    (hv : ∀ᶠ i in l, ContDiffOn 𝕜 (n + 1 : ℕ) (v i) D)
    (hv₀ : ContDiffOn 𝕜 (n + 1 : ℕ) v₀ D)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 n (J i) D) (hJ₀ : ContDiffOn 𝕜 n J₀ D)
    (hvj : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 (j + 1) (v i) D)
      (iteratedFDerivWithin 𝕜 (j + 1) v₀ D) l K)
    (hJj : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (J i) D)
      (iteratedFDerivWithin 𝕜 j J₀ D) l K) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin 𝕜 n (fun y => (fderivWithin 𝕜 (v i) D y).comp (J i y)) D)
      (iteratedFDerivWithin 𝕜 n (fun y => (fderivWithin 𝕜 v₀ D y).comp (J₀ y)) D) l K := by
  have hle : (n : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast le_rfl
  refine (ContinuousLinearMap.compL 𝕜 E E F)
    |>.tendstoUniformlyOn_iteratedFDerivWithin_bilinear_of_isCompact hD hK hKD
    (hv.mono fun _ hi => hi.fderivWithin hD hle) (hv₀.fderivWithin hD hle) hJ hJ₀ ?_ hJj
  intro j hj
  let e := continuousMultilinearCurryRightEquiv' 𝕜 j E F
  have himage := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hvj j hj)
  have he (w : E → F) (x : E) (hx : x ∈ K) :
      e (iteratedFDerivWithin 𝕜 (j + 1) w D x) =
        iteratedFDerivWithin 𝕜 j (fderivWithin 𝕜 w D) D x := by
    simp only [iteratedFDerivWithin_succ_eq_comp_right hD (hKD hx), Function.comp_apply, e,
      LinearIsometryEquiv.apply_symm_apply]
  rw [Metric.tendstoUniformlyOn_iff] at himage ⊢
  intro ε hε
  filter_upwards [himage ε hε] with i hi x hx
  simpa only [Function.comp_apply, he _ _ hx] using hi x hx

end TauCeti
