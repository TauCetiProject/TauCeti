/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.Parameter.MixedDeriv
import TauCeti.Analysis.Complex.Runge.Operator
import TauCeti.Analysis.Complex.Runge.Parameter
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.Wirtinger.Potential
import TauCeti.Analysis.Normed.Module.Exhaustion
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Global solutions of `bar∂ u = f` on arbitrary open plane domains with parameters

Let `Ω ⊆ ℂ` be an arbitrary open set, let `P` be a proper real normed space, let `Q` be a proper
complex normed space, let `s ⊆ P × Q` be open, and let `f : P × Q → ℂ → F` be a `C^n` map (`1 ≤ n`)
into a complex Banach space `F` on `s ×ˢ Ω` that is holomorphic in the complex parameter `q ∈ Q`.
This file constructs a `C^n` map `u : P × Q → ℂ → F` on `s ×ˢ Ω`, holomorphic in `q`, satisfying
`bar∂_z u = f` on all of `s ×ˢ Ω`, without shrinking either `s` or `Ω` and without assuming `Ω` is
a disc or `s` is a product.

This flat-space non-shrinking parameter solver feeds the manifold-parameter solver
(`TauCeti/Geometry/Manifold/Complex/DolbeaultParameter.lean`) and supports eliminating one complex
variable at a time on whole product domains.

## Main results

* `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_holomorphic_param`: global `C^n`
  solution (`1 ≤ n`) of `bar∂_z u = f` on `s ×ˢ Ω`, preserving holomorphy in `q`.
* `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_param`: specialization to purely
  `C^n` parameters `s ⊆ P`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Theorem 1.4.4.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §3.
-/

public noncomputable section

open Complex Filter Metric Set Topology
open scoped ContDiff

universe uP uQ uF

namespace TauCeti

/-! ### Finite-sampling Runge correction of a single shell -/

section RungeCorrection

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : Type uQ} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Bound on the `k`-th parameter derivative of a Runge-corrected Cauchy potential at sharp
regularity `(k : ℕ∞) ≤ n`, using holomorphy of parameter derivatives at order `k ≤ n`. -/
private theorem norm_iteratedFDeriv_sub_sum_smul_shell_le {N : ℕ} {s : Set (P × Q)} {U L K : Set ℂ}
    {v : P × Q → ℂ → F} {ζ : Fin N → ℂ} {g : Fin N → ℂ → ℂ} {n : ℕ∞} {k : ℕ} {ε : ℝ}
    (hs : IsOpen s) (hU : IsOpen U) (hv_cd : ContDiffOn ℝ n ↿v (s ×ˢ univ))
    (hv_hol : ∀ x ∈ s, DifferentiableOn ℂ (v x) U) (hkn : (k : ℕ∞) ≤ n) {x : P × Q} (hx : x ∈ s)
    {B : ℝ} (hB : ∀ y ∈ L, ‖iteratedFDeriv ℝ k (fun x' ↦ v x' y) x‖ ≤ B) {w : ℂ} (hw : w ∈ K)
    (happrox : ∀ f : ℂ → ((P × Q) [×k]→L[ℝ] F),
      ∀ B' : ℝ, DifferentiableOn ℂ f U → (∀ y ∈ L, ‖f y‖ ≤ B') →
        ∀ z ∈ K, ‖f z - ∑ j, g j z • f (ζ j)‖ ≤ ε * B') :
    ‖iteratedFDeriv ℝ k (fun x' ↦ v x' w - ∑ j, g j w • v x' (ζ j)) x‖ ≤ ε * B := by
  have hslice (y : ℂ) : ContDiffAt ℝ k (fun x' ↦ v x' y) x :=
    ((hv_cd.contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hx, mem_univ y⟩)).of_le
      (by exact_mod_cast hkn)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hhol_k : DifferentiableOn ℂ (fun z ↦ iteratedFDeriv ℝ k (fun x' ↦ v x' z) x) U :=
    (hv_cd.mono (prod_mono Subset.rfl (subset_univ _))).differentiableOn_iteratedFDeriv_partial
      hs hU (fun x' hx' ↦ hv_hol x' hx') (by exact_mod_cast hkn) hx
  rw [fun_iteratedFDeriv_sub_apply (hslice w)
      (ContDiffAt.sum fun i _ ↦ (hslice (ζ i)).const_smul _),
    iteratedFDeriv_fun_sum_apply fun i _ ↦ (hslice (ζ i)).const_smul _]
  simp_rw [iteratedFDeriv_const_smul_apply' (hslice (ζ _))]
  exact happrox _ B hhol_k hB w hw

/-- For any shell cutoff `χ` supported in `Ω` and vanishing near a filled compact `K ⊆ Ω`,
subtracting a finite-sampling Runge approximant (finite-rank for scalar inputs, at a relative
tolerance set using the parameter-derivative bound of the cut-off Cauchy transform) from the
cut-off Cauchy transform yields a `C^n` `q`-holomorphic solution of `bar∂_z u = χ f` on `s ×ˢ Ω`
which is holomorphic in `z` on `(tsupport χ)ᶜ ∩ Ω` and has all parameter derivatives up to order
`min j n` bounded by `ε` on `D ×ˢ K`. -/
private theorem exists_runge_corrected_shell {s : Set (P × Q)} {Ω K : Set ℂ} {D : Set (P × Q)}
    {f : P × Q → ℂ → F} {χ : ℂ → ℝ} {n : ℕ∞} (hn : 1 ≤ n) (hs : IsOpen s) (hΩ : IsOpen Ω)
    (hD : IsCompact D) (hDs : D ⊆ s) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hKχ : K ⊆ (tsupport χ)ᶜ) (hf : ContDiffOn ℝ n ↿f (s ×ˢ Ω))
    (hfq : ∀ x ∈ s, ∀ z ∈ Ω, DifferentiableAt ℂ (fun q ↦ f (x.1, q) z) x.2)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : P × Q → ℂ → F,
      ContDiffOn ℝ n ↿u (s ×ˢ Ω) ∧
      (∀ x ∈ s, ∀ w ∈ Ω, DifferentiableAt ℂ (fun q ↦ u (x.1, q) w) x.2) ∧
      (∀ x ∈ s, ∀ w ∈ Ω, conjWirtingerDeriv (u x) w 1 = (χ w : ℂ) • f x w) ∧
      (∀ x ∈ s, DifferentiableOn ℂ (u x) ((tsupport χ)ᶜ ∩ Ω)) ∧
      ∀ k : ℕ, k ≤ j → (k : ℕ∞) ≤ n →
        ∀ x ∈ D, ∀ w ∈ K, ‖iteratedFDeriv ℝ k (fun x' ↦ u x' w) x‖ ≤ ε := by
  obtain ⟨v, hv_cd, hv_dbar, hv_hol, hv_q⟩ :=
    exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_smul_with_holomorphic_param
      hn hs hΩ (hχ.of_le (by exact_mod_cast le_top)) hχc hχΩ hf hfq
  obtain ⟨L, hL, _, -, hA⟩ := hfill.exists_differentiableOn_norm_sub_sum_smul_le.{max uP uQ uF}
    hK hKΩ (isClosed_tsupport χ).isOpen_compl hKχ
  have hmin_ne : min (j : ℕ∞) n ≠ ⊤ := fun h ↦ absurd (h ▸ min_le_left (j : ℕ∞) n) (by simp)
  obtain ⟨j', hj'⟩ := WithTop.ne_top_iff_exists.1 hmin_ne
  have hj'n : (j' : WithTop ℕ∞) ≤ n := by
    have : (j' : ℕ∞) ≤ n := (le_of_eq hj').trans (min_le_right _ _)
    exact_mod_cast this
  obtain ⟨A, hA0, hA_bd⟩ :=
    ((hv_cd.of_le hj'n).comp
      (ContinuousLinearEquiv.prodComm ℝ ℂ (P × Q)).contDiff.contDiffOn (s := univ ×ˢ s)
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩).exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen
      (f := fun y x ↦ v x y) (isOpen_univ.prod hs) hL hD (prod_mono (subset_univ L) hDs)
  let M : ℝ := A + 1
  have hM0 : 0 < M := by positivity
  obtain ⟨N, ζ, g, -, hg, happrox⟩ := hA (div_pos hε hM0)
  let a : P × Q → ℂ → F := fun x w ↦ ∑ i : Fin N, g i w • v x (ζ i)
  let u : P × Q → ℂ → F := fun x w ↦ v x w - a x w
  have ha_hol (x : P × Q) : DifferentiableOn ℂ (a x) Ω :=
    DifferentiableOn.fun_sum fun i _ ↦ (hg i).smul_const (v x (ζ i))
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · have ha_cd : ContDiffOn ℝ n ↿a (s ×ˢ Ω) :=
      contDiffOn_sum_smul_apply (ζ := ζ) (h := ↿v) hΩ hg fun i ↦
        hv_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ mk_mem_prod hx (mem_univ _)
    exact (hv_cd.mono (prod_mono Subset.rfl (subset_univ Ω))).sub ha_cd
  · exact fun x hx w _ ↦
      (hv_q x hx w).sub (DifferentiableAt.fun_sum fun i _ ↦ (hv_q x hx (ζ i)).const_smul _)
  · intro x hx w hw
    have had : DifferentiableAt ℂ (a x) w := (ha_hol x).differentiableAt (hΩ.mem_nhds hw)
    have hu_eq : u x = fun w' ↦ (-a x) w' + v x w' := by ext w'; simp [u, sub_eq_neg_add]
    rw [hu_eq, had.neg.conjWirtingerDeriv_add_left, hv_dbar x hx w]
  · exact fun x hx ↦ ((hv_hol x hx).mono inter_subset_left).sub ((ha_hol x).mono inter_subset_right)
  · intro k hk hkn x hx w hw
    have hkj' : k ≤ j' := Nat.cast_le.1 ((le_min (Nat.cast_le.2 hk) hkn).trans (ge_of_eq hj'))
    have hle := norm_iteratedFDeriv_sub_sum_smul_shell_le hs (isClosed_tsupport χ).isOpen_compl
      hv_cd hv_hol hkn (hDs hx)
      (fun y hy ↦ ((hA_bd y hy x hx).2 k hkj').trans (le_add_of_nonneg_right zero_le_one))
      hw fun f B hf hB z hz ↦ happrox f B hf hB z hz
    rwa [div_mul_cancel₀ _ hM0.ne'] at hle

/-- Assemble the full sequence `u j` of shell solutions along compact exhaustions `D` of `s` and
filled `C` of `Ω`: `u 0` is the raw cut-off Cauchy transform, while `u (m + 1)` is Runge-corrected
so that all parameter derivatives through order `min (m + 1) n` are bounded by `(1 / 2) ^ (m + 1)`
on `D (m + 1) ×ˢ C (m + 1)`. -/
private theorem exists_shell_sequence {s : Set (P × Q)} {Ω : Set ℂ} {D : ℕ → Set (P × Q)}
    {C : ℕ → Set ℂ} {χ : ℕ → ℂ → ℝ} {f : P × Q → ℂ → F} {n : ℕ∞} (hn : 1 ≤ n)
    (hs : IsOpen s) (hΩ : IsOpen Ω)
    (hD_cpt : ∀ j, IsCompact (D j)) (hD_sub : ∀ j, D j ⊆ s)
    (hC_cpt : ∀ j, IsCompact (C j)) (hC_sub : ∀ j, C j ⊆ Ω) (hC_fill : ∀ j, IsFilledIn (C j) Ω)
    (hχ_cd : ∀ j, ContDiff ℝ ∞ (χ j)) (hχ_cpt : ∀ j, HasCompactSupport (χ j))
    (hχ_Ω : ∀ j, tsupport (χ j) ⊆ Ω) (hχ_disj : ∀ j, 1 ≤ j → C j ⊆ (tsupport (χ j))ᶜ)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ Ω))
    (hfq : ∀ x ∈ s, ∀ z ∈ Ω, DifferentiableAt ℂ (fun q ↦ f (x.1, q) z) x.2) :
    ∃ u : ℕ → P × Q → ℂ → F,
      (∀ j, ContDiffOn ℝ n ↿(u j) (s ×ˢ Ω)) ∧
      (∀ j, ∀ x ∈ s, ∀ z ∈ Ω, DifferentiableAt ℂ (fun q ↦ u j (x.1, q) z) x.2) ∧
      (∀ j, ∀ x ∈ s, ∀ z ∈ Ω, conjWirtingerDeriv (u j x) z 1 = (χ j z : ℂ) • f x z) ∧
      (∀ j, 1 ≤ j → ∀ x ∈ s, DifferentiableOn ℂ (u j x) (interior (C j))) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, k ≤ j → (k : ℕ∞) ≤ n → ∀ x ∈ D j, ∀ w ∈ C j,
        ‖iteratedFDeriv ℝ k (fun x' ↦ u j x' w) x‖ ≤ (1 / 2 : ℝ) ^ j := by
  obtain ⟨u₀, hu₀_cd, hu₀_dbar, -, hu₀_q⟩ :=
    exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_smul_with_holomorphic_param
      hn hs hΩ ((hχ_cd 0).of_le (by exact_mod_cast le_top)) (hχ_cpt 0) (hχ_Ω 0) hf hfq
  have hstep (m : ℕ) := exists_runge_corrected_shell hn hs hΩ (hD_cpt (m + 1)) (hD_sub (m + 1))
    (hC_cpt (m + 1)) (hC_sub (m + 1)) (hC_fill (m + 1)) (hχ_cd (m + 1)) (hχ_cpt (m + 1))
    (hχ_Ω (m + 1)) (hχ_disj (m + 1) (Nat.succ_pos m)) hf hfq (m + 1)
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1))
  choose uS huS_cd huS_q huS_dbar huS_hol huS_bd using hstep
  refine ⟨fun j ↦ match j with | 0 => u₀ | m + 1 => uS m,
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · cases j with
    | zero => exact hu₀_cd.mono (prod_mono Subset.rfl (subset_univ Ω))
    | succ m => exact huS_cd m
  · cases j with
    | zero => exact fun _ hx z _ ↦ hu₀_q _ hx z
    | succ m => exact huS_q m
  · cases j with
    | zero => exact fun _ hx z _ ↦ hu₀_dbar _ hx z
    | succ m => exact huS_dbar m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact fun x hx ↦ (huS_hol m x hx).mono
      (subset_inter (interior_subset.trans (hχ_disj (m + 1) hj))
        (interior_subset.trans (hC_sub (m + 1))))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact huS_bd m

end RungeCorrection

/-! ### Local convergence lemmas for the shell series -/

section SeriesConvergence

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : Type uQ} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Local `C^n` regularity of the shell series `U x w = ∑' j, u j x w` on a box
`ball x₀ ρ ×ˢ ball z₀ r` when `ball x₀ ρ ⊆ D (m + 1)` and
`ball z₀ (2 * r) ⊆ interior (C (m + 1))`. -/
private theorem contDiffOn_shell_series_box {s : Set (P × Q)} {Ω : Set ℂ}
    {D : ℕ → Set (P × Q)} {C : ℕ → Set ℂ} {u : ℕ → P × Q → ℂ → F} {n : ℕ∞}
    (hD_mono : Monotone D) (hC_mono : Monotone C)
    (hD_sub : ∀ j, D j ⊆ s) (hC_sub : ∀ j, C j ⊆ Ω)
    (hu_cd : ∀ j, ContDiffOn ℝ n ↿(u j) (s ×ˢ Ω))
    (hu_hol : ∀ j, 1 ≤ j → ∀ x ∈ s, DifferentiableOn ℂ (u j x) (interior (C j)))
    (hu_bd : ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, k ≤ j → (k : ℕ∞) ≤ n → ∀ x ∈ D j, ∀ w ∈ C j,
      ‖iteratedFDeriv ℝ k (fun x' ↦ u j x' w) x‖ ≤ (1 / 2 : ℝ) ^ j)
    {m : ℕ} {x₀ : P × Q} {z₀ : ℂ} {ρ r : ℝ} (hr : 0 < r)
    (hball_x : ball x₀ ρ ⊆ D (m + 1)) (hball_z : ball z₀ (2 * r) ⊆ interior (C (m + 1))) :
    ContDiffOn ℝ n (fun p : (P × Q) × ℂ ↦ ∑' j, u j p.1 p.2) (ball x₀ ρ ×ˢ ball z₀ r) := by
  have hCD : ball x₀ ρ ×ˢ ball z₀ (2 * r) ⊆ s ×ˢ Ω :=
    prod_mono (hball_x.trans (hD_sub (m + 1)))
      (hball_z.trans (interior_subset.trans (hC_sub (m + 1))))
  refine contDiffOn_tsum_of_eventually_norm_iteratedFDeriv_partial_le
    isOpen_ball hr (fun j ↦ (hu_cd j).mono hCD) ?_
    (fun _ _ ↦ summable_geometric_two) fun k hk ↦ ?_
  · rw [Nat.cofinite_eq_atTop, eventually_atTop]
    exact ⟨m + 1, fun j hj x hx ↦ ((hu_hol j (by omega) x (hD_sub (m + 1) (hball_x hx))).mono
      (interior_mono (hC_mono hj))).mono hball_z⟩
  · rw [Nat.cofinite_eq_atTop, eventually_atTop]
    exact ⟨max (m + 1) k, fun j hj x hx w hw ↦
      hu_bd j (by omega) k ((le_max_right _ _).trans hj) hk x
        (hD_mono ((le_max_left _ _).trans hj) (hball_x hx)) w
        (hC_mono ((le_max_left _ _).trans hj) (interior_subset (hball_z hw)))⟩

/-- Pointwise `bar∂_z` identity for the shell series `U x w = ∑' j, u j x w`: splitting at
`m + 1` yields a finite sum whose `bar∂_z` is `f` plus a uniformly convergent holomorphic tail. -/
private theorem conjWirtingerDeriv_shell_series {s : Set (P × Q)} {Ω : Set ℂ}
    {D : ℕ → Set (P × Q)} {C : ℕ → Set ℂ} {χ : ℕ → ℂ → ℝ} {f : P × Q → ℂ → F}
    {u : ℕ → P × Q → ℂ → F} {n : ℕ∞} (hn : 1 ≤ n) (hs : IsOpen s) (hΩ : IsOpen Ω)
    (hD_mono : Monotone D) (hC_mono : Monotone C)
    (hχ_sum : ∀ m, ∀ z ∈ C (m + 1), ∑ j ∈ Finset.range (m + 1), χ j z = 1)
    (hu_cd : ∀ j, ContDiffOn ℝ n ↿(u j) (s ×ˢ Ω))
    (hu_dbar : ∀ j, ∀ x ∈ s, ∀ z ∈ Ω, conjWirtingerDeriv (u j x) z 1 = (χ j z : ℂ) • f x z)
    (hu_hol : ∀ j, 1 ≤ j → ∀ x ∈ s, DifferentiableOn ℂ (u j x) (interior (C j)))
    (hu_bd : ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, k ≤ j → (k : ℕ∞) ≤ n → ∀ x ∈ D j, ∀ w ∈ C j,
      ‖iteratedFDeriv ℝ k (fun x' ↦ u j x' w) x‖ ≤ (1 / 2 : ℝ) ^ j)
    {m : ℕ} {x₀ : P × Q} (hx₀ : x₀ ∈ s) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hxD : x₀ ∈ D (m + 1)) (hball_C : ball z₀ r ⊆ interior (C (m + 1))) :
    conjWirtingerDeriv (fun w ↦ ∑' j, u j x₀ w) z₀ 1 = f x₀ z₀ := by
  have hbd (j : ℕ) {w : ℂ} (hw : w ∈ ball z₀ r) :
      ‖u (j + (m + 1)) x₀ w‖ ≤ (1 / 2 : ℝ) ^ (j + (m + 1)) := by
    simpa only [norm_iteratedFDeriv_zero] using hu_bd (j + (m + 1)) (by omega) 0 (Nat.zero_le _)
      (by simp) x₀ (hD_mono (Nat.le_add_left _ _) hxD) w
      (hC_mono (Nat.le_add_left _ _) (interior_subset (hball_C hw)))
  have hsumm : Summable fun j ↦ (1 / 2 : ℝ) ^ (j + (m + 1)) :=
    (summable_nat_add_iff (m + 1)).2 summable_geometric_two
  have htail_hol : DifferentiableOn ℂ (fun w ↦ ∑' j, u (j + (m + 1)) x₀ w) (ball z₀ r) :=
    differentiableOn_tsum_of_eventually isOpen_ball hsumm
      (fun j ↦ (hu_hol (j + (m + 1)) (by omega) x₀ hx₀).mono
        (hball_C.trans (interior_mono (hC_mono (Nat.le_add_left _ _)))))
      (.of_forall fun j w hw ↦ hbd j hw)
  have hsplit : (fun w ↦ ∑' j, u j x₀ w) =ᶠ[𝓝 z₀]
      fun w ↦ (∑' j, u (j + (m + 1)) x₀ w) + ∑ j ∈ Finset.range (m + 1), u j x₀ w :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds z₀ hr) fun w hw ↦ by
      have hs_w : Summable fun j ↦ u j x₀ w :=
        (summable_nat_add_iff (m + 1)).1 (.of_norm_bounded hsumm fun j ↦ hbd j hw)
      exact (hs_w.sum_add_tsum_nat_add (m + 1)).symm.trans (add_comm _ _)
  have hfin_diff (j : ℕ) : DifferentiableAt ℝ (u j x₀) z₀ :=
    ((hu_cd j).contDiffAt ((hs.prod hΩ).mem_nhds ⟨hx₀, hz₀⟩)).uncurry_left.differentiableAt
      (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  have hfin_dbar : conjWirtingerDeriv (fun w ↦ ∑ j ∈ Finset.range (m + 1), u j x₀ w) z₀ 1 =
      f x₀ z₀ := by
    rw [conjWirtingerDeriv_fun_sum fun j _ ↦ hfin_diff j, sum_apply]
    simp_rw [hu_dbar _ x₀ hx₀ z₀ hz₀, ← Finset.sum_smul, ← Complex.ofReal_sum,
      hχ_sum m z₀ (interior_subset (hball_C (mem_ball_self hr))), Complex.ofReal_one, one_smul]
  have htail_at : DifferentiableAt ℂ (fun w ↦ ∑' j, u (j + (m + 1)) x₀ w) z₀ :=
    htail_hol.differentiableAt (ball_mem_nhds z₀ hr)
  rw [hsplit.conjWirtingerDeriv_eq, htail_at.conjWirtingerDeriv_add_left, hfin_dbar]

/-- Holomorphy in `q ∈ Q` for the shell series `U x w = ∑' j, u j x w`: applying
`differentiableOn_tsum_of_eventually` on the frozen slice `ball x₀.2 ρ`. -/
private theorem differentiableAt_shell_series_param {s : Set (P × Q)} {Ω : Set ℂ}
    {D : ℕ → Set (P × Q)} {C : ℕ → Set ℂ} {u : ℕ → P × Q → ℂ → F} {n : ℕ∞}
    (hD_mono : Monotone D) (hC_mono : Monotone C) (hD_sub : ∀ j, D j ⊆ s)
    (hu_q : ∀ j, ∀ x ∈ s, ∀ z ∈ Ω, DifferentiableAt ℂ (fun q ↦ u j (x.1, q) z) x.2)
    (hu_bd : ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, k ≤ j → (k : ℕ∞) ≤ n → ∀ x ∈ D j, ∀ w ∈ C j,
      ‖iteratedFDeriv ℝ k (fun x' ↦ u j x' w) x‖ ≤ (1 / 2 : ℝ) ^ j)
    {m : ℕ} {x₀ : P × Q} {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hball_x : ball x₀ ρ ⊆ D (m + 1)) (hz_C : z₀ ∈ C (m + 1)) :
    DifferentiableAt ℂ (fun q ↦ ∑' j, u j (x₀.1, q) z₀) x₀.2 := by
  have hq_mem {q : Q} (hq : q ∈ ball x₀.2 ρ) : (x₀.1, q) ∈ D (m + 1) := by
    apply hball_x
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hq
  refine (differentiableOn_tsum_of_eventually isOpen_ball (r := fun j ↦ (1 / 2 : ℝ) ^ j)
    summable_geometric_two
    (fun j q hq ↦ (hu_q j (x₀.1, q) (hD_sub (m + 1) (hq_mem hq)) z₀ hz₀).differentiableWithinAt)
    ?_).differentiableAt (ball_mem_nhds x₀.2 hρ)
  rw [Nat.cofinite_eq_atTop, eventually_atTop]
  refine ⟨m + 1, fun j hj q hq ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using hu_bd j (by omega) 0 (Nat.zero_le _) (by simp)
    (x₀.1, q) (hD_mono hj (hq_mem hq)) z₀ (hC_mono hj hz_C)

end SeriesConvergence

/-! ### Global mixed-parameter solver on arbitrary open domains -/

section GlobalSolver

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  {Q : Type uQ} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [ProperSpace Q]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Global `bar∂` solver on arbitrary open plane domains with `C^n` and holomorphic
parameters.** Let `s ⊆ P × Q` be an open subset of the product of a proper real normed space `P`
and a proper complex normed space `Q`, let `Ω ⊆ ℂ` be open, and let `f : P × Q → ℂ → F` be `C^n`
(`1 ≤ n`) on `s ×ˢ Ω` with values in a complex Banach space `F` and holomorphic in `q ∈ Q`. Then
there exists `u : P × Q → ℂ → F`, `C^n` on `s ×ˢ Ω` and holomorphic in `q ∈ Q`, such that
`conjWirtingerDeriv (u x) z 1 = f x z` for all `x ∈ s` and `z ∈ Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_holomorphic_param
    {s : Set (P × Q)} {Ω : Set ℂ} {f : P × Q → ℂ → F} {n : ℕ∞}
    (hn : 1 ≤ n) (hs : IsOpen s) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ Ω))
    (hfq : ∀ x ∈ s, ∀ z ∈ Ω, DifferentiableAt ℂ (fun q ↦ f (x.1, q) z) x.2) :
    ∃ u : P × Q → ℂ → F,
      ContDiffOn ℝ n ↿u (s ×ˢ Ω) ∧
      (∀ x ∈ s, ∀ z ∈ Ω, conjWirtingerDeriv (u x) z 1 = f x z) ∧
      ∀ x ∈ s, ∀ z ∈ Ω, DifferentiableAt ℂ (fun q ↦ u (x.1, q) z) x.2 := by
  obtain ⟨D, hD_cpt, hD_step, hD_uni, -⟩ := hs.exists_isFilledIn_compact_exhaustion
  obtain ⟨C, hC_cpt, hC_step, hC_uni, hC_fill⟩ := hΩ.exists_isFilledIn_compact_exhaustion
  have hD_mono : Monotone D := monotone_nat_of_le_succ fun j ↦ (hD_step j).trans interior_subset
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun j ↦ (hC_step j).trans interior_subset
  have hD_sub (j : ℕ) : D j ⊆ s := hD_uni ▸ subset_iUnion D j
  have hC_sub (j : ℕ) : C j ⊆ Ω := hC_uni ▸ subset_iUnion C j
  obtain ⟨χ, hχ_cd, hχ_cpt, -, hχ_ts, hχ_disj', hχ_sum⟩ :=
    exists_contDiff_shell_cutoffs (C := fun j ↦ C (j + 1)) (fun j ↦ hC_cpt (j + 1))
      (fun j ↦ hC_step (j + 1))
  have hχ_Ω (j : ℕ) : tsupport (χ j) ⊆ Ω := (hχ_ts j).trans (interior_subset.trans (hC_sub (j + 2)))
  have hχ_disj (j : ℕ) (hj : 1 ≤ j) : C j ⊆ (tsupport (χ j))ᶜ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hχ_disj' k
  obtain ⟨u, hu_cd, hu_q, hu_dbar, hu_hol, hu_bd⟩ :=
    exists_shell_sequence hn hs hΩ hD_cpt hD_sub hC_cpt hC_sub hC_fill hχ_cd hχ_cpt hχ_Ω hχ_disj
      hf hfq
  have hexh {x₀ : P × Q} (hx₀ : x₀ ∈ s) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
      ∃ (m : ℕ) (ρ R : ℝ), 0 < ρ ∧ 0 < R ∧
        ball x₀ ρ ⊆ interior (D (m + 1)) ∧ ball z₀ R ⊆ interior (C (m + 1)) := by
    obtain ⟨m, hx', hy'⟩ :=
      exists_mem_interior_exhaustion_pair hD_step hD_uni hC_step hC_uni hx₀ hz₀
    obtain ⟨ρ, hρ, hbx⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx'
    obtain ⟨R, hR, hbz⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hy'
    exact ⟨m, ρ, R, hρ, hR, hbx, hbz⟩
  refine ⟨fun x w ↦ ∑' j, u j x w, ?_, ?_, ?_⟩
  · rintro ⟨x₀, z₀⟩ ⟨hx₀, hz₀⟩
    obtain ⟨m, ρ, R, hρ, hR, hball_x, hball_z⟩ := hexh hx₀ hz₀
    let r := R / 4
    have hr : 0 < r := by positivity
    exact (contDiffOn_shell_series_box hD_mono hC_mono hD_sub hC_sub hu_cd hu_hol hu_bd hr
      (hball_x.trans interior_subset)
      ((ball_subset_ball (by dsimp [r]; linarith)).trans hball_z)).contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hρ, mem_ball_self hr⟩)
      |>.contDiffWithinAt
  · intro x₀ hx₀ z₀ hz₀
    obtain ⟨m, ρ, R, hρ, hR, hball_x, hball_z⟩ := hexh hx₀ hz₀
    exact conjWirtingerDeriv_shell_series hn hs hΩ hD_mono hC_mono hχ_sum hu_cd hu_dbar hu_hol
      hu_bd hx₀ hz₀ hR (interior_subset (hball_x (mem_ball_self hρ))) hball_z
  · intro x₀ hx₀ z₀ hz₀
    obtain ⟨m, ρ, R, hρ, hR, hball_x, hball_z⟩ := hexh hx₀ hz₀
    exact differentiableAt_shell_series_param hD_mono hC_mono hD_sub hu_q hu_bd hz₀ hρ
      (hball_x.trans interior_subset) (interior_subset (hball_z (mem_ball_self hR)))

/-- **Global `bar∂` solver on arbitrary open plane domains with `C^n` parameters.** Let `s ⊆ P`
be an open subset of a proper real normed space, let `Ω ⊆ ℂ` be open, and let `f : P → ℂ → F` be
`C^n` (`1 ≤ n`) on `s ×ˢ Ω` with values in a complex Banach space `F`. Then some `C^n`
`u : P → ℂ → F` on `s ×ˢ Ω` satisfies `conjWirtingerDeriv (u p) z 1 = f p z` for all `p ∈ s` and
`z ∈ Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_param
    {s : Set P} {Ω : Set ℂ} {f : P → ℂ → F} {n : ℕ∞}
    (hn : 1 ≤ n) (hs : IsOpen s) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ Ω)) :
    ∃ u : P → ℂ → F,
      ContDiffOn ℝ n ↿u (s ×ˢ Ω) ∧
      ∀ p ∈ s, ∀ z ∈ Ω, conjWirtingerDeriv (u p) z 1 = f p z := by
  let f' : P × (Fin 0 → ℂ) → ℂ → F := fun x z ↦ f x.1 z
  have hf' : ContDiffOn ℝ n ↿f' ((s ×ˢ (univ : Set (Fin 0 → ℂ))) ×ˢ Ω) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  obtain ⟨u', hu'_cd, hu'_dbar, -⟩ :=
    exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_with_holomorphic_param
      hn (hs.prod isOpen_univ) hΩ hf' fun _ _ _ _ ↦ by simp [f']
  refine ⟨fun p z ↦ u' (p, 0) z, ?_, fun p hp z hz ↦ hu'_dbar (p, 0) ⟨hp, mem_univ _⟩ z hz⟩
  exact hu'_cd.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
    fun _ hp ↦ ⟨⟨hp.1, mem_univ _⟩, hp.2⟩

end GlobalSolver

end TauCeti
