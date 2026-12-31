/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Smooth approximation with a prescribed regular value

A `C^n` map `E → F` between finite-dimensional real vector spaces need not have any regular value
near a given one: Sard's theorem requires `n ≥ max 1 (dim E - dim F + 1)`, and when
`dim E > dim F` this can fail for smaller `n`. For instance Whitney constructed a `C¹` function on
the plane whose critical values contain an interval. But every `C^n` map is `C^n`-close, on
compact sets, to a smooth map with a prescribed regular value
(`ContDiffOn.exists_contDiff_norm_iteratedFDeriv_sub_le_and_surjective_fderiv`): first smooth the
map, then translate the smoothing by a small vector given by Sard's theorem. So arguments which
only need to change a map a little can use Sard's theorem at every order of differentiability.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §§1–2.
* H. Whitney, *A function not constant on a connected set of critical points*, Duke Math. J. 1
  (1935), 514–517.
-/

public section

open Filter Function Metric Module Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smooth approximation with a prescribed regular value.** Let `f` be `C^n` on an open set `U`
and let `K ⊆ U` be compact. For every `ε > 0` and every `y` there is a smooth map `g` having `y` as
a regular value, whose derivatives of order at most `n` are within `ε` of those of `f` on `K`. -/
theorem ContDiffOn.exists_contDiff_norm_iteratedFDeriv_sub_le_and_surjective_fderiv {n : ℕ}
    {f : E → F} {U K : Set E} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) (y : F) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ k ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k f x‖ ≤ ε) ∧
      ∀ x, g x = y → Surjective (fderiv ℝ g x) := by
  obtain ⟨φ, _, -, -, hφ, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hKU
  -- One of the smooth approximants is within `ε / 2` in all the derivatives.
  obtain ⟨i, hi⟩ : ∃ i, ∀ k ∈ Finset.range (n + 1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k (φ i) x‖ < ε / 2 :=
    ((Finset.eventually_all _).2 fun k hk ↦ by
      simpa only [dist_eq_norm] using Metric.tendstoUniformlyOn_iff.1
        (hlim k (by exact_mod_cast Finset.mem_range_succ_iff.1 hk)) _ (half_pos hε)).exists
  -- Translate it by the difference of `y` and a regular value close to `y`.
  obtain ⟨c, hc, hcy⟩ := ((hφ i).1.dense_compl_image_criticalPoints
    (WithTop.coe_le_coe.2 le_top)).exists_dist_lt y (half_pos hε)
  refine ⟨fun x ↦ φ i x + (y - c), (hφ i).1.add contDiff_const, fun k hk x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have h1 := (hi k (Finset.mem_range_succ_iff.2 hk) x hx).le
    rw [norm_sub_rev] at h1
    have h2 : ‖iteratedFDeriv ℝ k (fun x ↦ φ i x + (y - c)) x - iteratedFDeriv ℝ k (φ i) x‖ ≤
        ε / 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [fun_iteratedFDeriv_add_apply ((hφ i).1.of_le (by exact_mod_cast le_top)).contDiffAt
          contDiff_const.contDiffAt, add_sub_cancel_left, norm_iteratedFDeriv_zero, ← dist_eq_norm]
        exact hcy.le
      · rw [iteratedFDeriv_add_const_apply (Nat.one_le_iff_ne_zero.2 hk0), sub_self, norm_zero]
        exact (half_pos hε).le
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ k (φ i) x) _
      _ ≤ ε := by linarith
  · rw [fderiv_add_const]
    by_contra hns
    have hx' : φ i x + (y - c) = y := hx
    exact hc ⟨x, hns, (eq_sub_of_add_eq hx').trans (sub_sub_cancel y c)⟩
