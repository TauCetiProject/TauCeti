/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.PivotData
public import TauCeti.Analysis.PDE.Regularity.DirichletShift.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sobolev smoothing for the heat equation with square-integrable data

Let `Ω` be a bounded open set of positive dimension whose Dirichlet problem for `-Δ` has
regularity of order `r` (`TauCeti.PDE.HasDirichletRegularity`), and let `u` solve the homogeneous
heat equation in `Ω` with zero boundary values and `u(t) → v` in `L²(Ω)` as `t → 0⁺`. For
positive `t` every time derivative of `u` lies in `H^s(Ω)`, `s ≤ r`, with

`‖∂ₜˡ u(t)‖_{H^s(Ω)} ≤ K t^{-s/2-l} ‖v‖_{L²(Ω)}`.

For `s = 0` and `s = 1` this is contractivity and the energy bound `‖∇u(t)‖² ≤ ‖v‖² / t`. A time
derivative costs a factor `t⁻¹`, by a restart at time `t / 2`, and the equation
`-Δu(t) = -u'(t)` turns it into two spatial derivatives by elliptic regularity.

## Main results

* `TauCeti.PDE.HasDirichletRegularity.exists_norm_iteratedDeriv_le`

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2, pp. 39–40.
-/

public section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The smoothing bound of order `s` for the `l`th time derivative, with constant `K`. -/
private def SmoothingBound (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (s l : ℕ)
    (K : ℝ) : Prop :=
  ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (u : ℝ → W1p0 volume Ω 2),
    IsStrongSolution (dirichletLaplacianFormPair hΩ).inclusion (dirichletLaplacianFormPair hΩ).form
      0 (Ioi 0) u →
    Tendsto ((dirichletLaplacianFormPair hΩ).inclusion ∘ u) (𝓝[>] 0) (𝓝 v) →
    ∀ t > 0, ∃ w : Wkp volume Ω 2 s,
      Wkp.value s w = W1p.value ((iteratedDeriv l u t : W1p0 volume Ω 2) : W1p volume Ω 2) ∧
        ‖w‖ ≤ K * t ^ (-(s / 2 + l : ℝ)) * ‖v‖

variable {hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}

/-- A further time derivative costs a factor `t⁻¹`: restart at time `t / 2`. -/
private theorem SmoothingBound.succ {s l : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : SmoothingBound hΩ s l K) :
    SmoothingBound hΩ s (l + 1) (2 ^ (s / 2 + l + 1 : ℝ) * K) := by
  intro v u hu hv t ht
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨hy, hyv⟩ := hu.deriv.restart ht2
  obtain ⟨w, hw, hwn⟩ := h _ _ hy hyv (t / 2) ht2
  refine ⟨w, ?_, hwn.trans ?_⟩
  · simp only [hw, iteratedDeriv_comp_const_add, add_halves, iteratedDeriv_succ']
  · have hd := hu.norm_inclusion_deriv_le
      (by simpa only [dirichletLaplacianFormPair_form] using dirichletFormH1L0_comm)
      (by simpa only [dirichletLaplacianFormPair_form] using dirichletFormH1L0_self_nonneg) hv ht2
    have hpow : (t / 2) ^ (-(s / 2 + l : ℝ)) / (t / 2) =
        2 ^ (s / 2 + l + 1 : ℝ) * t ^ (-(s / 2 + (l + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_sub_one ht2.ne', Real.div_rpow ht.le two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le, mul_comm]
      push_cast
      congr 2 <;> ring
    calc
      _ ≤ K * (t / 2) ^ (-(s / 2 + l : ℝ)) * (‖v‖ / (t / 2)) := by gcongr
      _ = K * ((t / 2) ^ (-(s / 2 + l : ℝ)) / (t / 2)) * ‖v‖ := by ring
      _ = _ := by rw [hpow]; ring

variable [NeZero d]

/-- The smoothing bounds of orders zero and one are contractivity and the energy bound. -/
private theorem exists_smoothingBound_zero_one
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (∃ K, 0 ≤ K ∧ SmoothingBound hΩ 0 0 K) ∧ ∃ K, 0 ≤ K ∧ SmoothingBound hΩ 1 0 K := by
  have hpos (z : W1p0 volume Ω 2) : 0 ≤ (dirichletLaplacianFormPair hΩ).form z z := by
    simpa only [dirichletLaplacianFormPair_form] using dirichletFormH1L0_self_nonneg z
  obtain ⟨α, hα, hcoer⟩ := isCoercive_dirichletFormH1L0 hΩ
  refine ⟨⟨1, zero_le_one, fun v u hu hv t ht ↦ ?_⟩,
    ⟨(√α)⁻¹, by positivity, fun v u hu hv t ht ↦ ?_⟩⟩
  · refine ⟨W1p.value (u t : W1p volume Ω 2), by simp, ?_⟩
    simpa using hu.norm_inclusion_le hpos hv ht
  · refine ⟨(u t : W1p volume Ω 2), (Wkp.value_one _).trans (by rw [iteratedDeriv_zero]), ?_⟩
    have h := (hu.apply_self_le
      (by simpa only [dirichletLaplacianFormPair_form] using dirichletFormH1L0_comm) hpos hv
        ht).trans (div_le_div_of_nonneg_left (sq_nonneg _) ht (le_mul_of_one_le_left ht.le
          one_le_two))
    rw [dirichletLaplacianFormPair_form] at h
    have h' : ‖u t‖ ^ 2 ≤ ((√α)⁻¹ * (√t)⁻¹ * ‖v‖) ^ 2 := by
      simp only [mul_pow, inv_pow, Real.sq_sqrt hα.le, Real.sq_sqrt ht.le]
      calc
        ‖u t‖ ^ 2 = α⁻¹ * (α * ‖u t‖ * ‖u t‖) := by field_simp
        _ ≤ α⁻¹ * (‖v‖ ^ 2 / t) := by gcongr; exact (hcoer (u t)).trans h
        _ = _ := by ring
    have hsqrt : t ^ (-((1 : ℕ) / 2 + (0 : ℕ) : ℝ)) = (√t)⁻¹ := by
      rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
      norm_num
    rw [hsqrt]
    exact (abs_le_of_sq_le_sq' h' (by positivity)).2

/-- Elliptic regularity turns a time derivative into two spatial derivatives. -/
private theorem SmoothingBound.add_two {r s : ℕ} {C K : ℝ}
    (hreg : HasDirichletRegularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) r C)
    (hs : s + 2 ≤ r) (h : SmoothingBound hΩ s 1 K) :
    ∃ K', 0 ≤ K' ∧ SmoothingBound hΩ (s + 2) 0 K' := by
  have hcoercive := isCoercive_dirichletFormH1L0 hΩ
  rw [dirichletFormH1L0_def] at hcoercive
  obtain ⟨M, hM, hMb⟩ := hreg.exists_norm_le hcoercive
  refine ⟨M * max K 0, by positivity, fun v u hu hv t ht ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := h v u hu hv t ht
  -- The elliptic equation at time `t` has the right-hand side `-u'(t)`.
  have hz : IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (Wkp.value s (-g)) (u t) := (isWeakSolutionDirichlet_iff_inner _ _).2 fun z ↦ by
    have he := hu.equation t ht z
    simp only [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 ht), dirichletLaplacianFormPair_form,
      dirichletFormH1L0_apply, dirichletLaplacianFormPair_inclusion, W1p0.valueL_apply,
      Pi.zero_apply, inner_zero_left] at he
    simp only [Wkp.value_neg, hg, iteratedDeriv_one, inner_neg_left]
    exact eq_neg_of_add_eq_zero_right he
  obtain ⟨w, hw, hwn⟩ := hMb s hs (-g) (u t) hz
  refine ⟨w, by rw [← Wkp.value_firstOrder, hw, iteratedDeriv_zero], hwn.trans ?_⟩
  rw [norm_neg]
  have hexp : (-(((s + 2 : ℕ) : ℝ) / 2 + (0 : ℕ)) : ℝ) = -(s / 2 + (1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp]
  calc
    _ ≤ M * (max K 0 * t ^ (-(s / 2 + (1 : ℕ) : ℝ)) * ‖v‖) := by
      gcongr
      exact hgn.trans (by gcongr; exact le_max_left _ _)
    _ = _ := by ring

/-- **Sobolev smoothing for the heat equation.** Let the Dirichlet problem for `-Δ` on a bounded
open set of positive dimension have regularity of order `r`. For `s ≤ r` and every `l` there is
`K` such that the solution `u` of the homogeneous heat equation with initial value `v ∈ L²(Ω)`
satisfies `‖∂ₜˡ u(t)‖_{H^s} ≤ K t^{-s/2-l} ‖v‖` for `t > 0`. Thomée, Lemma 3.2. -/
theorem HasDirichletRegularity.exists_norm_iteratedDeriv_le {r : ℕ} {C : ℝ}
    (hreg : HasDirichletRegularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) r C)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {s : ℕ} (hs : s ≤ r) (l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 v) →
      ∀ t > 0, ∃ w : Wkp volume Ω 2 s,
        Wkp.value s w = W1p.value ((iteratedDeriv l u t : W1p0 volume Ω 2) : W1p volume Ω 2) ∧
          ‖w‖ ≤ K * t ^ (-(s / 2 + l : ℝ)) * ‖v‖ := by
  suffices h : ∃ K, 0 ≤ K ∧ SmoothingBound hΩ s l K by
    simpa only [SmoothingBound, dirichletLaplacianFormPair_inclusion,
      dirichletLaplacianFormPair_form] using h
  induction l with
  | succ l ih =>
    obtain ⟨K, hK, h⟩ := ih
    exact ⟨_, by positivity, h.succ hK⟩
  | zero =>
    induction s using Nat.twoStepInduction with
    | zero => exact (exists_smoothingBound_zero_one hΩ).1
    | one => exact (exists_smoothingBound_zero_one hΩ).2
    | more s ih _ =>
      obtain ⟨K, hK, h⟩ := ih (by omega)
      exact (h.succ hK).add_two hreg hs

end TauCeti.PDE
