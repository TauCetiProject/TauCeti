/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ModulusMajorant

/-!
# `C¹` test functions for Fréchet superdifferentials

On a finite-dimensional real normed space `V`, an element `p` of the Fréchet superdifferential
`D⁺u(x)` is the derivative at `x` of a `C¹` function `φ` on all of `V` that touches `u` from above
at `x` strictly: `φ x = u x` and `u y < φ y` for `y ≠ x` near `x`. Conversely, if `u - φ` has a
local maximum at `x` for a function `φ` differentiable at `x`, then `fderiv ℝ φ x ∈ D⁺u(x)`
(`TauCeti.mem_frechetSuperdifferential_iff_exists_isLocalMax`). No regularity of `u` is assumed.

This is the form of the test-function characterization in which the viscosity predicates of
first-order equations can be tested by `C¹` functions only (Evans, §10.1.2, Lemma;
Crandall–Evans–Lions, Proposition 1.1).

The construction works in coordinates `w : Fin n → ℝ` with the sup norm, where the defect
`G w = u (x + w) - u x - p w` satisfies `G w ≤ ‖w‖ ρ(‖w‖)` for the monotone modulus
`ρ r = sup {G w / ‖w‖ | 0 < ‖w‖ ≤ r}`, which tends to `0` at `0`. Averaging twice,
`ρ₁ r = r⁻¹ ∫_r^{2r} ρ` is continuous with `ρ ≤ ρ₁`, and `σ r = ∫_r^{2r} ρ₁` is `C¹` with
`r ρ(r) ≤ σ r`. The test function adds `∑ i, (σ (w i) + σ (-w i) + w i ^ 2)`, which is `C¹`
because every summand is, and which dominates `σ ‖w‖ + ‖w‖ ^ 2` at a coordinate of maximal
modulus.

## Main statements

* `TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff` — `p ∈ D⁺u(x)` exactly when some
  `C¹` function `φ` on `V` with `fderiv ℝ φ x = p` touches `u` strictly from above at `x`;
* `TauCeti.mem_frechetSubdifferential_iff_exists_contDiff` — the same for `D⁻u(x)`, touching from
  below.
* `TauCeti.isLocalMax_sub_of_eventually_lt` and `TauCeti.isLocalMin_sub_of_eventually_lt` — a
  function that touches `u` strictly from above (below) at `x` makes `u - φ` have a local maximum
  (minimum) at `x`.

The refinement in which `φ` is also `C^∞` on `V \ {x}` is not in this file.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.2, Lemma.
* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Proposition 1.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter Set
open scoped Topology

section Touching

variable {X : Type*} [TopologicalSpace X] {u φ : X → ℝ} {x : X}

/-- A non-strict upper contact makes `u - φ` locally maximal. -/
theorem isLocalMax_sub_of_eventuallyLE (hφu : φ x = u x) (hle : u ≤ᶠ[𝓝 x] φ) :
    IsLocalMax (fun y ↦ u y - φ y) x := by
  filter_upwards [hle] with y hy
  simpa only [hφu, sub_self, sub_nonpos] using hy

/-- A non-strict lower contact makes `u - φ` locally minimal. -/
theorem isLocalMin_sub_of_eventuallyLE (hφu : φ x = u x) (hle : φ ≤ᶠ[𝓝 x] u) :
    IsLocalMin (fun y ↦ u y - φ y) x := by
  filter_upwards [hle] with y hy
  simpa only [hφu, sub_self, sub_nonneg] using hy

/-- A strict punctured upper contact gives a local maximum on the full neighbourhood. -/
theorem isLocalMax_sub_of_eventually_lt (hφu : φ x = u x) (hlt : ∀ᶠ y in 𝓝[≠] x, u y < φ y) :
    IsLocalMax (fun y ↦ u y - φ y) x := by
  apply isLocalMax_sub_of_eventuallyLE hφu
  rw [← nhdsNE_sup_pure x]
  exact eventually_sup.2 ⟨hlt.mono fun _ h ↦ h.le, eventually_pure.2 hφu.ge⟩

/-- A strict punctured lower contact gives a local minimum on the full neighbourhood. -/
theorem isLocalMin_sub_of_eventually_lt (hφu : φ x = u x) (hlt : ∀ᶠ y in 𝓝[≠] x, φ y < u y) :
    IsLocalMin (fun y ↦ u y - φ y) x := by
  apply isLocalMin_sub_of_eventuallyLE hφu
  rw [← nhdsNE_sup_pure x]
  exact eventually_sup.2 ⟨hlt.mono fun _ h ↦ h.le, eventually_pure.2 hφu.le⟩

end Touching

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {u : V → ℝ} {x : V} {p : V →L[ℝ] ℝ}

/-- **Test-function characterization by `C¹` functions**: on a finite-dimensional space, `p` lies
in the Fréchet superdifferential of `u` at `x` exactly when it is the derivative at `x` of a `C¹`
function `φ` on `V` that touches `u` strictly from above at `x`: `φ x = u x` and `u y < φ y` for
every `y ≠ x` near `x`. In particular `u - φ` has a strict local maximum at `x`. -/
theorem mem_frechetSuperdifferential_iff_exists_contDiff :
    p ∈ frechetSuperdifferential u x ↔
      ∃ φ : V → ℝ, ContDiff ℝ 1 φ ∧ fderiv ℝ φ x = p ∧ φ x = u x ∧
        ∀ᶠ y in 𝓝[≠] x, u y < φ y := by
  refine ⟨fun hp ↦ ?_, fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ?_⟩
  · set e := (Module.finBasis ℝ V).equivFunL
    set G : (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun w ↦ u (x + e.symm w) - u x - p (e.symm w)
      with hG
    have hGε : ∀ ε > 0, ∀ᶠ w in 𝓝 0, G w ≤ ε * ‖w‖ := by
      intro ε hε
      set C := ‖(e.symm : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] V)‖ + 1
      have hC : 0 < C := by positivity
      have ht : Tendsto (fun w ↦ x + e.symm w) (𝓝 0) (𝓝 x) :=
        (continuous_const.add e.symm.continuous).tendsto' 0 x (by simp)
      filter_upwards [ht.eventually ((mem_frechetSuperdifferential_iff.1 hp) (ε / C)
        (by positivity))] with w hw
      simp only [add_sub_cancel_left] at hw
      have hn : ‖e.symm w‖ ≤ C * ‖w‖ :=
        ((e.symm : (Fin _ → ℝ) →L[ℝ] V).le_opNorm w).trans (by gcongr; linarith)
      calc G w ≤ ε / C * ‖e.symm w‖ := by simp only [hG]; linarith
        _ ≤ ε / C * (C * ‖w‖) := by gcongr
        _ = ε * ‖w‖ := by field_simp
    obtain ⟨Ψ, hΨ, hΨ0, hΨnn, hΨG⟩ :=
      exists_contDiff_strict_majorant_of_eventually_le_mul_norm fun ε hε ↦
        nhdsWithin_le_nhds (hGε ε hε)
    have hΨd : HasFDerivAt Ψ (0 : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℝ) (e (x - x)) := by
      have hmin : IsLocalMin Ψ 0 := Eventually.of_forall fun w ↦ hΨ0 ▸ hΨnn w
      have hd := (hΨ.differentiable one_ne_zero 0).hasFDerivAt
      rw [hmin.hasFDerivAt_eq_zero hd] at hd
      simpa using hd
    have h₁ : HasFDerivAt (fun y : V ↦ y - x) (ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).sub_const x
    refine ⟨fun y ↦ u x + p (y - x) + Ψ (e (y - x)), (contDiff_const.add
      (p.contDiff.comp (contDiff_id.sub contDiff_const))).add
        (hΨ.comp (e.contDiff.comp (contDiff_id.sub contDiff_const))), ?_, by simp [hΨ0], ?_⟩
    · have h : HasFDerivAt (fun y ↦ u x + p (y - x) + Ψ (e (y - x))) p x :=
        (((hasFDerivAt_const (u x) x).add (p.hasFDerivAt.comp x h₁)).add
          (hΨd.comp x (e.hasFDerivAt.comp x h₁))).congr_fderiv (by ext; simp)
      exact h.fderiv
    · have ht : Tendsto (fun y ↦ e (y - x)) (𝓝[≠] x) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((e.continuous.comp (continuous_id.sub continuous_const)).tendsto' x 0
            (by simp)).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun y hy ↦ by simpa [sub_eq_zero] using hy)
      filter_upwards [ht.eventually hΨG] with y hy
      simp only [hG, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel] at hy
      linarith
  · rw [← hφx]
    exact (isLocalMax_sub_of_eventually_lt hφu hlt).mem_frechetSuperdifferential
      ((hφ.differentiable one_ne_zero) x).hasFDerivAt

/-- **Test-function characterization by `C¹` functions**: on a finite-dimensional space, `p` lies
in the Fréchet subdifferential of `u` at `x` exactly when it is the derivative at `x` of a `C¹`
function `φ` on `V` that touches `u` strictly from below at `x`. -/
theorem mem_frechetSubdifferential_iff_exists_contDiff :
    p ∈ frechetSubdifferential u x ↔
      ∃ φ : V → ℝ, ContDiff ℝ 1 φ ∧ fderiv ℝ φ x = p ∧ φ x = u x ∧
        ∀ᶠ y in 𝓝[≠] x, φ y < u y := by
  rw [← Set.neg_mem_neg, ← frechetSuperdifferential_neg,
    mem_frechetSuperdifferential_iff_exists_contDiff]
  refine ⟨fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg, ?_, by simp [hφu],
    hlt.mono fun y hy ↦ by linarith⟩, fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg,
    by rw [fderiv_fun_neg, hφx], by simp [hφu], hlt.mono fun y hy ↦ by linarith⟩⟩
  rw [fderiv_fun_neg, hφx, neg_neg]

end TauCeti
