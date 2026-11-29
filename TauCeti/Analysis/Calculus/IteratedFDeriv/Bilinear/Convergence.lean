/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Bounds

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

private theorem bilinear_jet_bound (B : X →L[𝕜] Y →L[𝕜] Z)
    {D : Set E} (hD : UniqueDiffOn 𝕜 D) {x : E} (hx : x ∈ D)
    {f : E → X} {g : E → Y} {n : ℕ} (hf : ContDiffOn 𝕜 n f D) (hg : ContDiffOn 𝕜 n g D)
    {M N : ℝ} (hM : ∀ j ≤ n, ‖iteratedFDerivWithin 𝕜 j f D x‖ ≤ M)
    (hN : ∀ j ≤ n, ‖iteratedFDerivWithin 𝕜 j g D x‖ ≤ N) :
    ‖iteratedFDerivWithin 𝕜 n (fun y => B (f y) (g y)) D x‖ ≤ ‖B‖ * 2 ^ n * M * N := by
  have hM₀ := (norm_nonneg _).trans (hM 0 (Nat.zero_le _))
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDerivWithin 𝕜 i f D x‖ * ‖iteratedFDerivWithin 𝕜 (n - i) g D x‖ :=
      B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hD hx le_rfl
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M * N := by
      gcongr with i hi
      · exact hM _ (Finset.mem_range_succ_iff.1 hi)
      · exact hN _ (Nat.sub_le _ _)
    _ = ‖B‖ * 2 ^ n * M * N := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat]
      ring

private theorem bilinear_within_difference (B : X →L[𝕜] Y →L[𝕜] Z)
    {D : Set E} (hD : UniqueDiffOn 𝕜 D) {x : E} (hx : x ∈ D)
    {f f₀ : E → X} {g g₀ : E → Y} {n : ℕ}
    (hf : ContDiffOn 𝕜 n f D) (hf₀ : ContDiffOn 𝕜 n f₀ D)
    (hg : ContDiffOn 𝕜 n g D) (hg₀ : ContDiffOn 𝕜 n g₀ D)
    {M N δ₁ δ₂ : ℝ}
    (hM : ∀ j ≤ n, ‖iteratedFDerivWithin 𝕜 j g D x‖ ≤ M)
    (hN : ∀ j ≤ n, ‖iteratedFDerivWithin 𝕜 j f₀ D x‖ ≤ N)
    (hδ₁ : ∀ j ≤ n, ‖iteratedFDerivWithin 𝕜 j (f - f₀) D x‖ ≤ δ₁)
    (hδ₂ : ∀ j ≤ n, ‖iteratedFDerivWithin 𝕜 j (g - g₀) D x‖ ≤ δ₂) :
    ‖iteratedFDerivWithin 𝕜 n (fun y => B (f y) (g y)) D x -
      iteratedFDerivWithin 𝕜 n (fun y => B (f₀ y) (g₀ y)) D x‖ ≤
      ‖B‖ * 2 ^ n * (δ₁ * M + N * δ₂) := by
  have smooth {v : E → X} {w : E → Y} (hv : ContDiffOn 𝕜 n v D) (hw : ContDiffOn 𝕜 n w D) :
      ContDiffOn 𝕜 n (fun y => B (v y) (w y)) D :=
    (B.contDiff.comp_contDiffOn hv).clm_apply hw
  have hsplit : ((fun y => B (f y) (g y)) - fun y => B (f₀ y) (g₀ y)) =
      (fun y => B ((f - f₀) y) (g y)) + fun y => B (f₀ y) ((g - g₀) y) := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, map_sub, sub_apply]
    abel
  rw [← iteratedFDerivWithin_sub_apply (smooth hf hg x hx) (smooth hf₀ hg₀ x hx) hD hx,
    hsplit, iteratedFDerivWithin_add_apply
      (f := fun y => B ((f - f₀) y) (g y)) (g := fun y => B (f₀ y) ((g - g₀) y))
      (smooth (hf.sub hf₀) hg x hx) (smooth hf₀ (hg.sub hg₀) x hx) hD hx]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ‖B‖ * 2 ^ n * δ₁ * M + ‖B‖ * 2 ^ n * N * δ₂ :=
      add_le_add (bilinear_jet_bound B hD hx (hf.sub hf₀) hg hδ₁ hM)
        (bilinear_jet_bound B hD hx hf₀ (hg.sub hg₀) hN hδ₂)
    _ = _ := by ring

private theorem eventually_norm_iteratedFDerivWithin_sub_le {ι : Type*}
    {l : Filter ι} {D K : Set E} (hD : UniqueDiffOn 𝕜 D) (hKD : K ⊆ D)
    {f : ι → E → X} {f₀ : E → X} {n : ℕ} (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) D)
    (hf₀ : ContDiffOn 𝕜 n f₀ D)
    (hF : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (f i) D)
      (iteratedFDerivWithin 𝕜 j f₀ D) l K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDerivWithin 𝕜 j (f i - f₀) D x‖ ≤ δ := by
  have hFe : ∀ᶠ i in l, ∀ j ∈ Finset.range (n + 1), ∀ x ∈ K,
      dist (iteratedFDerivWithin 𝕜 j f₀ D x) (iteratedFDerivWithin 𝕜 j (f i) D x) < δ :=
    (Filter.eventually_all_finset _).2 fun j hj =>
      Metric.tendstoUniformlyOn_iff.1 (hF j (Finset.mem_range_succ_iff.1 hj)) δ hδ
  filter_upwards [hf, hFe] with i hfi hi j hj x hx
  have hxD := hKD hx
  rw [iteratedFDerivWithin_sub_apply ((hfi.of_le (by exact_mod_cast hj)) x hxD)
    ((hf₀.of_le (by exact_mod_cast hj)) x hxD) hD hxD, ← dist_eq_norm, dist_comm]
  exact (hi j (Finset.mem_range_succ_iff.2 hj) x hx).le

/-- Uniform convergence of the derivatives of two families through order `n` on a compact
subset of a domain with unique derivatives implies uniform convergence of the order-`n`
derivatives of their pointwise bilinear composition. -/
theorem ContinuousLinearMap.tendstoUniformlyOn_iteratedFDerivWithin_bilinear_on_compact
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
  have hFe := eventually_norm_iteratedFDerivWithin_sub_le hD hKD hf hf₀ hF hδ
  have hGe := eventually_norm_iteratedFDerivWithin_sub_le hD hKD hg hg₀ hG hδ
  filter_upwards [hf, hg, hFe, hGe] with i hfi hgi hF' hG' x hx
  have hxD := hKD hx
  have hMi (j : ℕ) (hj : j ≤ n) : ‖iteratedFDerivWithin 𝕜 j (g i) D x‖ ≤ |M| + 1 := by
    have hgSub := hG' j hj x hx
    rw [iteratedFDerivWithin_sub_apply ((hgi.of_le (by exact_mod_cast hj)) x hxD)
      ((hg₀.of_le (by exact_mod_cast hj)) x hxD) hD hxD] at hgSub
    exact (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add ((hM j hj x hx).trans (le_abs_self _)) (hgSub.trans hδ₁))
  rw [dist_comm, dist_eq_norm]
  refine (bilinear_within_difference B hD hxD hfi hf₀ hgi hg₀ hMi
    (fun j hj => (hN j hj x hx).trans (le_abs_self _)) (fun j hj => hF' j hj x hx)
    (fun j hj => hG' j hj x hx)).trans_lt ?_
  calc
    _ = (C - 1) * δ := by dsimp [C]; ring
    _ ≤ C * δ := by gcongr; linarith
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hδC hC.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

namespace TauCeti

/-- Uniform height jets through order `n+1` and endomorphism jets through order `n` on a compact
patch give uniform order-`n` convergence of the covectors `dv ∘ J` on that patch. The derivatives
are taken within the common domain, which may include boundary points. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_fderiv_comp_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D K : Set E} (hD : UniqueDiffOn ℝ D) (hK : IsCompact K) (hKD : K ⊆ D)
    {ι : Type*} {l : Filter ι} {v : ι → E → ℝ} {v₀ : E → ℝ}
    {J : ι → E → E →L[ℝ] E} {J₀ : E → E →L[ℝ] E} {n : ℕ}
    (hv : ∀ᶠ i in l, ContDiffOn ℝ (n + 1 : ℕ) (v i) D)
    (hv₀ : ContDiffOn ℝ (n + 1 : ℕ) v₀ D)
    (hJ : ∀ᶠ i in l, ContDiffOn ℝ n (J i) D) (hJ₀ : ContDiffOn ℝ n J₀ D)
    (hvj : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ (j + 1) (v i) D)
      (iteratedFDerivWithin ℝ (j + 1) v₀ D) l K)
    (hJj : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ j (J i) D)
      (iteratedFDerivWithin ℝ j J₀ D) l K) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ n (fun y => (fderivWithin ℝ (v i) D y).comp (J i y)) D)
      (iteratedFDerivWithin ℝ n (fun y => (fderivWithin ℝ v₀ D y).comp (J₀ y)) D) l K := by
  have hle : (n : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast le_rfl
  refine (ContinuousLinearMap.compL ℝ E E ℝ)
    |>.tendstoUniformlyOn_iteratedFDerivWithin_bilinear_on_compact hD hK hKD
    (hv.mono fun _ hi => hi.fderivWithin hD hle) (hv₀.fderivWithin hD hle) hJ hJ₀ ?_ hJj
  intro j hj
  let e := continuousMultilinearCurryRightEquiv' ℝ j E ℝ
  have himage := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hvj j hj)
  have he (w : E → ℝ) (x : E) (hx : x ∈ K) :
      e (iteratedFDerivWithin ℝ (j + 1) w D x) =
        iteratedFDerivWithin ℝ j (fderivWithin ℝ w D) D x := by
    simp only [iteratedFDerivWithin_succ_eq_comp_right hD (hKD hx), Function.comp_apply, e,
      LinearIsometryEquiv.apply_symm_apply]
  rw [Metric.tendstoUniformlyOn_iff] at himage ⊢
  intro ε hε
  filter_upwards [himage ε hε] with i hi x hx
  simpa only [Function.comp_apply, he _ _ hx] using hi x hx

end TauCeti
