/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Checks for the Leray quadratic form

Checks on the Leray form of a triple of Lagrangians (`LinearMap.BilinForm.lerayForm`):

* If `L₀ = L₁`, the Leray form is zero.
* On `W = K²` with `ω(e₀, e₁) = 1`, and `L₀ = K e₀`, `L₁ = K e₁`, `L₂ = K (e₀ + e₁)`, the Leray
  form is `q (y e₁) = -y²/2`.
* If `L₀ = L₁` is transverse to `L₂`, the Leray radical is `R = L₀`, which is not contained in
  `L₂` unless `L₀ = 0`: the reduction must use `L₂ ∩ R^⊥`, not `L₂`, before passing to `R^⊥ ⧸ R`.
-/

public section

open Submodule
open LinearMap (BilinForm)

namespace TauCeti.LerayFormExamples

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **Check: `L₀ = L₁`.** The Leray form of a triple `(L, L, L₂)` is zero. -/
theorem lerayForm_self_eq_zero [FiniteDimensional K W] [Invertible (2 : K)] {B : BilinForm K W}
    {L L₂ : Submodule K W} (hB : LinearMap.IsRefl B)
    (hnd : B.Nondegenerate) (h : B.orthogonal L = L) (h₂ : B.orthogonal L₂ = L₂) :
    BilinForm.lerayForm hB hnd h h.ge h₂ = 0 :=
  BilinForm.lerayForm_eq_zero_of_le le_rfl

/-- **Check: the Leray radical of `(L, L, L₂)`** is `L` when `L` and `L₂` are disjoint, and it is
not contained in `L₂` unless `L = 0`. -/
theorem lerayRadical_self_eq_and_not_le {L L₂ : Submodule K W} (h : Disjoint L L₂) :
    lerayRadical L L L₂ = L ∧ (lerayRadical L L L₂ ≤ L₂ → L = ⊥) := by
  have hR : lerayRadical L L L₂ = L := by
    rw [lerayRadical_def, inf_idem, h.eq_bot, h.symm.eq_bot, sup_bot_eq, sup_bot_eq]
  exact ⟨hR, fun hle ↦ h.eq_bot_of_le (hR ▸ hle)⟩

/-- The standard symplectic form `ω(x, y) = x₀ y₁ - x₁ y₀` on `K²`. -/
noncomputable def ω (K : Type*) [Field K] : BilinForm K (Fin 2 → K) :=
  Matrix.toBilin' !![0, 1; -1, 0]

/-- The value `ω(x, y) = x₀ y₁ - x₁ y₀`. -/
theorem ω_apply (x y : Fin 2 → K) : ω K x y = x 0 * y 1 - x 1 * y 0 := by
  simp [ω, Matrix.toBilin'_apply, Fin.sum_univ_two]
  ring

/-- `ω` is alternating. -/
theorem isAlt_ω : (ω K).IsAlt := fun x ↦ by
  rw [ω_apply]
  ring

/-- `ω` is reflexive. -/
theorem isRefl_ω : LinearMap.IsRefl (ω K) := fun x y h ↦ by
  rw [ω_apply] at h ⊢
  rw [← neg_eq_zero, ← h]
  ring

/-- `ω` is nondegenerate. -/
theorem nondegenerate_ω : (ω K).Nondegenerate :=
  BilinForm.nondegenerate_toBilin'_of_det_ne_zero' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K)
    (by simp [Matrix.det_fin_two])

/-- Every line of `K²` is Lagrangian for `ω`. -/
theorem orthogonal_ω_span_singleton {v : Fin 2 → K} (hv : v ≠ 0) :
    (ω K).orthogonal (K ∙ v) = K ∙ v := by
  have hle : K ∙ v ≤ (ω K).orthogonal (K ∙ v) := by
    rw [span_singleton_le_iff_mem, BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hn
    rw [map_smul, LinearMap.smul_apply, isAlt_ω.self_eq_zero, smul_zero]
  refine (eq_of_le_of_finrank_le hle ?_).symm
  rw [BilinForm.finrank_orthogonal nondegenerate_ω, finrank_span_singleton hv]
  simp

/-- The basis vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` of `K²`. -/
abbrev e₀ (K : Type*) [Field K] : Fin 2 → K := ![1, 0]

@[inherit_doc e₀]
abbrev e₁ (K : Type*) [Field K] : Fin 2 → K := ![0, 1]

/-- Two lines of `K²` spanned by `v` and by `w ∉ K v` are complementary. -/
theorem isCompl_span_singleton {v w : Fin 2 → K} (hv : v ≠ 0) (hw : w ≠ 0) (h : w ∉ K ∙ v) :
    IsCompl (K ∙ v) (K ∙ w) := by
  have hd : Disjoint (K ∙ v) (K ∙ w) := (disjoint_span_singleton' hw).mpr h
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) (K ∙ w)
  rw [hd.eq_bot, finrank_bot, finrank_span_singleton hv, finrank_span_singleton hw] at this
  simp only [Module.finrank_fin_fun]
  lia

/-- `e₀ + e₁ ∉ K e₀`. -/
theorem e₀_add_e₁_notMem : e₀ K + e₁ K ∉ K ∙ e₀ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha 1

/-- `e₁ ∉ K e₀`. -/
theorem e₁_notMem : e₁ K ∉ K ∙ e₀ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha 1

/-- `e₀ + e₁ ∉ K e₁`. -/
theorem e₀_add_e₁_notMem_e₁ : e₀ K + e₁ K ∉ K ∙ e₁ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha 0

/-- The lines `K e₀` and `K (e₀ + e₁)` are complementary. -/
theorem isCompl_e₀_add : IsCompl (K ∙ e₀ K) (K ∙ (e₀ K + e₁ K)) :=
  isCompl_span_singleton (by simp) (by simp [funext_iff]) e₀_add_e₁_notMem

/-- The triple `(K e₀, K e₁, K (e₀ + e₁))` is pairwise transverse, so its Leray radical is zero
and every vector is orthogonal to it. -/
theorem mem_orthogonal_lerayRadical (x : Fin 2 → K) :
    x ∈ (ω K).orthogonal (lerayRadical (K ∙ e₀ K) (K ∙ e₁ K) (K ∙ (e₀ K + e₁ K))) := by
  rw [lerayRadical_eq_bot (isCompl_span_singleton (by simp) (by simp) e₁_notMem).disjoint
    (isCompl_span_singleton (by simp) (by simp [funext_iff]) e₀_add_e₁_notMem_e₁).disjoint
    isCompl_e₀_add.symm.disjoint]
  exact (ω K).orthogonal_bot.ge trivial

/-- **Check: `q (y e₁) = -y²/2`.** For `ω(e₀, e₁) = 1` and `L₀ = K e₀`, `L₁ = K e₁`,
`L₂ = K (e₀ + e₁)`, the Leray form at the class of `y e₁` is `-y²/2`. -/
theorem lerayForm_smul_e₁ [Invertible (2 : K)] (y : K) :
    BilinForm.lerayForm isRefl_ω nondegenerate_ω (orthogonal_ω_span_singleton (by simp))
        (orthogonal_ω_span_singleton (v := e₁ K) (by simp)).ge
        (orthogonal_ω_span_singleton (by simp [funext_iff]))
        ⟨Submodule.Quotient.mk ⟨y • e₁ K, mem_orthogonal_lerayRadical _⟩,
          LinearMap.mk_mem_symplecticNormalSubmodule (mem_span_singleton.mpr ⟨y, rfl⟩)⟩ =
      -(⅟2 * y ^ 2) := by
  rw [BilinForm.lerayForm_mk_eq_lerayGraphForm isCompl_e₀_add]
  exact BilinForm.lerayGraphForm_smul_of_apply_eq_one isAlt_ω (by simp [ω_apply])
    isCompl_e₀_add y

end TauCeti.LerayFormExamples
