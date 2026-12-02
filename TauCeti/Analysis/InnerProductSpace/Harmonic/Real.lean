/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Topology.FilledIn
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Harmonic.Linear

/-!
# One-dimensional harmonic functions

On the real line `ℝ`, harmonic functions are precisely the locally affine functions: on every
connected open subset `V ⊆ ℝ`, a harmonic function agrees with `y ↦ a * y + b`
(`InnerProductSpace.exists_affine_eqOn_of_harmonicOnNhd_real`), and every affine function is
globally harmonic (`InnerProductSpace.harmonicOnNhd_affine_real`). When `K ⊆ Ω ⊆ ℝ` is filled in
`Ω`, `K` intersects each connected component of `Ω` in a preconnected set
(`TauCeti.IsFilledIn.isPreconnected_inter_connectedComponentIn`), so every function harmonic near
`K` extends to a function harmonic on all of `Ω` that agrees with it on a neighbourhood of `K`
(`InnerProductSpace.exists_harmonicOnNhd_real_of_isFilledIn`).

## Main declarations

* `InnerProductSpace.exists_affine_eqOn_of_harmonicOnNhd_real`: every harmonic function on a
  preconnected open subset of `ℝ` is affine.
* `InnerProductSpace.harmonicOnNhd_affine_real`: every affine function on `ℝ` is harmonic.
* `InnerProductSpace.exists_harmonicOnNhd_real_of_isFilledIn`: exact harmonic extension from a
  filled-in subset `K ⊆ Ω ⊆ ℝ` to all of `Ω`.
-/

public section

noncomputable section

open Filter Set TauCeti TopologicalSpace Topology

namespace InnerProductSpace

/-- On an open connected subset of `ℝ`, every real-valued harmonic function is affine. -/
theorem exists_affine_eqOn_of_harmonicOnNhd_real {V : Set ℝ} (hVo : IsOpen V)
    (hVc : IsPreconnected V) {h : ℝ → ℝ} (hh : HarmonicOnNhd h V) :
    ∃ a b : ℝ, ∀ y ∈ V, h y = a * y + b := by
  have hc2 : ContDiffOn ℝ 2 h V := hh.contDiffOn
  have hderiv_diff : DifferentiableOn ℝ (deriv h) V :=
    (hc2.deriv_of_isOpen hVo (by norm_num)).differentiableOn one_ne_zero
  have hderiv2 : ∀ y ∈ V, deriv (deriv h) y = 0 := fun y hy ↦ by
    have hΔ := (hh y hy).2.self_of_nhds
    simpa [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one] using hΔ
  obtain ⟨a, ha⟩ := hVo.exists_is_const_of_deriv_eq_zero hVc hderiv_diff hderiv2
  have hg_diff : DifferentiableOn ℝ (fun y ↦ h y - a * y) V :=
    (hc2.differentiableOn (by norm_num)).sub (differentiableOn_const a |>.mul differentiableOn_id)
  have hg_deriv : ∀ y ∈ V, deriv (fun z ↦ h z - a * z) y = 0 := fun y hy ↦ by
    have hhd : DifferentiableAt ℝ h y :=
      ((hc2.differentiableOn (by norm_num)).differentiableAt (hVo.mem_nhds hy))
    have hlin : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    rw [deriv_fun_sub hhd hlin.differentiableAt, hlin.deriv, ha y hy, sub_self]
  obtain ⟨b, hb⟩ := hVo.exists_is_const_of_deriv_eq_zero hVc hg_diff hg_deriv
  exact ⟨a, b, fun y hy ↦ by linarith [hb y hy]⟩

/-- Every affine function on `ℝ` is harmonic everywhere. -/
theorem harmonicOnNhd_affine_real (a b : ℝ) :
    HarmonicOnNhd (fun y : ℝ ↦ a * y + b) univ := by
  simpa [Pi.add_def, smul_eq_mul] using
    ((a • ContinuousLinearMap.id ℝ ℝ).harmonicOnNhd univ).add (harmonicOnNhd_const b)

private theorem exists_affine_eqOn_connectedComponentIn (h : ℝ → ℝ) (x : ℝ) :
    ∃ a b : ℝ, ∀ y ∈ connectedComponentIn {z | HarmonicAt h z} x, h y = a * y + b :=
  exists_affine_eqOn_of_harmonicOnNhd_real
    (isOpen_setOfPred_harmonicAt (f := h)).connectedComponentIn
    isPreconnected_connectedComponentIn fun _ hy ↦
      connectedComponentIn_subset {z | HarmonicAt h z} x hy

open Classical in
/-- Piecewise-affine extension of `h` to `Ω`: on each connected component `C` of `Ω` meeting `K`,
choose the affine function agreeing with `h` near a point of `K ∩ C`; otherwise `0`. -/
private def harmonicExtensionReal (Ω K : Set ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  if hne : (K ∩ connectedComponentIn Ω y).Nonempty then
    let x₀ := hne.choose
    (exists_affine_eqOn_connectedComponentIn h x₀).choose * y +
      (exists_affine_eqOn_connectedComponentIn h x₀).choose_spec.choose
  else 0

open Classical in
private theorem harmonicExtensionReal_eqOn_connectedComponentIn (Ω K : Set ℝ) (h : ℝ → ℝ)
    (y : ℝ) :
    ∃ a b : ℝ,
      (∀ z ∈ connectedComponentIn Ω y, harmonicExtensionReal Ω K h z = a * z + b) ∧
      (∀ hne : (K ∩ connectedComponentIn Ω y).Nonempty,
        ∀ z ∈ connectedComponentIn {w | HarmonicAt h w} hne.choose, h z = a * z + b) := by
  by_cases hne : (K ∩ connectedComponentIn Ω y).Nonempty
  · let x₀ := hne.choose
    let a := (exists_affine_eqOn_connectedComponentIn h x₀).choose
    let b := (exists_affine_eqOn_connectedComponentIn h x₀).choose_spec.choose
    refine ⟨a, b, fun z hz ↦ ?_, fun hne' ↦ ?_⟩
    · simp only [harmonicExtensionReal, (connectedComponentIn_eq hz).symm, hne, ↓reduceDIte,
        x₀, a, b]
    · exact (exists_affine_eqOn_connectedComponentIn h hne'.choose).choose_spec.choose_spec
  · refine ⟨0, 0, fun z hz ↦ ?_, fun hne' ↦ absurd hne' hne⟩
    simp only [harmonicExtensionReal, (connectedComponentIn_eq hz).symm, hne, ↓reduceDIte,
      zero_mul, add_zero]

/-- In dimension `1`, every function harmonic near a filled-in set `K ⊆ Ω` extends to a
function harmonic on all of `Ω` that agrees with `h` on a neighbourhood of `K`. -/
theorem exists_harmonicOnNhd_real_of_isFilledIn {Ω K : Set ℝ} (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω) {h : ℝ → ℝ} (hh : HarmonicOnNhd h K) :
    ∃ H : ℝ → ℝ, HarmonicOnNhd H Ω ∧ H =ᶠ[𝓝ˢ K] h := by
  refine ⟨harmonicExtensionReal Ω K h, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨a, b, hEq, -⟩ := harmonicExtensionReal_eqOn_connectedComponentIn Ω K h y
    have hev : harmonicExtensionReal Ω K h =ᶠ[𝓝 y] fun z ↦ a * z + b := by
      filter_upwards [hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)] with z hz
      exact hEq z hz
    exact (harmonicAt_congr_nhds hev).2 (harmonicOnNhd_affine_real a b y (mem_univ y))
  · rw [EventuallyEq, eventually_nhdsSet_iff_forall]
    intro x hx
    obtain ⟨a, b, hEqΩ, hEqU⟩ := harmonicExtensionReal_eqOn_connectedComponentIn Ω K h x
    have hxC : x ∈ connectedComponentIn Ω x := mem_connectedComponentIn (hKΩ hx)
    have hne : (K ∩ connectedComponentIn Ω x).Nonempty := ⟨x, hx, hxC⟩
    have hKC_sub : K ∩ connectedComponentIn Ω x ⊆
        connectedComponentIn {w | HarmonicAt h w} hne.choose :=
      (hfill.isPreconnected_inter_connectedComponentIn x).subset_connectedComponentIn
        hne.choose_spec (inter_subset_left.trans hh)
    have hUo : IsOpen (connectedComponentIn {w | HarmonicAt h w} hne.choose) :=
      (isOpen_setOfPred_harmonicAt (f := h)).connectedComponentIn
    filter_upwards [(hΩ.connectedComponentIn.inter hUo).mem_nhds ⟨hxC, hKC_sub ⟨hx, hxC⟩⟩]
      with y ⟨hyC, hyV⟩
    rw [hEqΩ y hyC, hEqU hne y hyV]

end InnerProductSpace
