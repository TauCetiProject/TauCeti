/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic

/-!
# Checks for the Leray quadratic form

Checks on the Leray form of a triple of Lagrangians (`LinearMap.BilinForm.lerayForm`):

* If `L₀ = L₁`, the Leray form is zero.
* On `W = K²` (as `Fin 1 ⊕ Fin 1 → K`) with the standard symplectic form `ω`
  (`TauCeti.stdSymplecticBilinForm K 1`), basis vectors with `ω(e₀, e₁) = 1`, and `L₀ = K e₀`,
  `L₁ = K e₁`, `L₂ = K (e₀ + e₁)`, the Leray form is `q (y e₁) = -y²/2`.
* If `L₀ = L₁` is transverse to `L₂`, the Leray radical is `R = L₀`
  (`Submodule.lerayRadical_self_left`), which is not contained in `L₂` unless `L₀ = 0`: the
  reduction must use `L₂ ∩ R^⊥`, not `L₂`, before passing to `R^⊥ ⧸ R`.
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

/-- **Check: the Leray radical of `(L, L, L₂)`** is `L` (`Submodule.lerayRadical_self_left`),
and when `L` and `L₂` are disjoint it is not contained in `L₂` unless `L = 0`. -/
theorem eq_bot_of_lerayRadical_self_left_le {L L₂ : Submodule K W} (h : Disjoint L L₂)
    (hle : lerayRadical L L L₂ ≤ L₂) : L = ⊥ :=
  h.eq_bot_of_le (lerayRadical_self_left L L₂ ▸ hle)

/-- Every line of `K²` is Lagrangian for the standard symplectic form. -/
theorem orthogonal_stdSymplecticBilinForm_span_singleton {v : Fin 1 ⊕ Fin 1 → K} (hv : v ≠ 0) :
    (stdSymplecticBilinForm K 1).orthogonal (K ∙ v) = K ∙ v := by
  have hle : K ∙ v ≤ (stdSymplecticBilinForm K 1).orthogonal (K ∙ v) := by
    rw [span_singleton_le_iff_mem, BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hn
    rw [map_smul, LinearMap.smul_apply, (isAlt_stdSymplecticBilinForm K 1).self_eq_zero, smul_zero]
  refine (eq_of_le_of_finrank_le hle ?_).symm
  rw [BilinForm.finrank_orthogonal (stdSymplecticBilinForm_nondegenerate K 1),
    finrank_span_singleton hv]
  simp

/-- The basis vectors `e₀` and `e₁` of `K² = Fin 1 ⊕ Fin 1 → K`, ordered so that the standard
symplectic form sends `(e₀, e₁)` to `1`. -/
abbrev e₀ (K : Type*) [Field K] : Fin 1 ⊕ Fin 1 → K := Pi.single (Sum.inr 0) 1

@[inherit_doc e₀]
abbrev e₁ (K : Type*) [Field K] : Fin 1 ⊕ Fin 1 → K := Pi.single (Sum.inl 0) 1

/-- `e₀ + e₁ ∉ K e₀`. -/
theorem e₀_add_e₁_notMem_span_e₀ : e₀ K + e₁ K ∉ K ∙ e₀ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha (Sum.inl 0)

/-- `e₁ ∉ K e₀`. -/
theorem e₁_notMem_span_e₀ : e₁ K ∉ K ∙ e₀ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha (Sum.inl 0)

/-- `e₀ + e₁ ∉ K e₁`. -/
theorem e₀_add_e₁_notMem_span_e₁ : e₀ K + e₁ K ∉ K ∙ e₁ K := by
  rw [mem_span_singleton]
  rintro ⟨a, ha⟩
  simpa using congrFun ha (Sum.inr 0)

/-- `e₀ + e₁ ≠ 0`. -/
theorem e₀_add_e₁_ne_zero : e₀ K + e₁ K ≠ 0 := fun h ↦ e₀_add_e₁_notMem_span_e₀ (h ▸ zero_mem _)

/-- The lines `K e₀` and `K (e₀ + e₁)` are complementary. -/
theorem isCompl_span_e₀_span_e₀_add_e₁ : IsCompl (K ∙ e₀ K) (K ∙ (e₀ K + e₁ K)) := by
  refine (isCompl_iff_disjoint _ _ ?_).mpr
    ((disjoint_span_singleton' e₀_add_e₁_ne_zero).mpr e₀_add_e₁_notMem_span_e₀)
  rw [finrank_span_singleton (by simp), finrank_span_singleton e₀_add_e₁_ne_zero]
  simp

/-- The triple `(K e₀, K e₁, K (e₀ + e₁))` is pairwise transverse, so its Leray radical is zero
and every vector is orthogonal to it. -/
theorem mem_orthogonal_lerayRadical (x : Fin 1 ⊕ Fin 1 → K) :
    x ∈ (stdSymplecticBilinForm K 1).orthogonal
      (lerayRadical (K ∙ e₀ K) (K ∙ e₁ K) (K ∙ (e₀ K + e₁ K))) := by
  rw [lerayRadical_eq_bot ((disjoint_span_singleton' (by simp)).mpr e₁_notMem_span_e₀)
    ((disjoint_span_singleton' e₀_add_e₁_ne_zero).mpr e₀_add_e₁_notMem_span_e₁)
    isCompl_span_e₀_span_e₀_add_e₁.symm.disjoint]
  exact (stdSymplecticBilinForm K 1).orthogonal_bot.ge mem_top

/-- **Check: `q (y e₁) = -y²/2`.** For the standard symplectic form, with `ω(e₀, e₁) = 1` and
`L₀ = K e₀`, `L₁ = K e₁`, `L₂ = K (e₀ + e₁)`, the Leray form at the class of `y e₁` is
`-y²/2`. -/
theorem lerayForm_smul_e₁ [Invertible (2 : K)] (y : K) :
    BilinForm.lerayForm (LinearMap.IsAlt.isRefl (isAlt_stdSymplecticBilinForm K 1))
        (stdSymplecticBilinForm_nondegenerate K 1)
        (orthogonal_stdSymplecticBilinForm_span_singleton (by simp))
        (orthogonal_stdSymplecticBilinForm_span_singleton (v := e₁ K) (by simp)).ge
        (orthogonal_stdSymplecticBilinForm_span_singleton e₀_add_e₁_ne_zero)
        ⟨Submodule.Quotient.mk ⟨y • e₁ K, mem_orthogonal_lerayRadical _⟩,
          LinearMap.mk_mem_symplecticNormalSubmodule (mem_span_singleton.mpr ⟨y, rfl⟩)⟩ =
      -(⅟2 * y ^ 2) := by
  rw [BilinForm.lerayForm_mk_eq_lerayGraphForm isCompl_span_e₀_span_e₀_add_e₁]
  exact BilinForm.lerayGraphForm_smul_of_apply_eq_one
    (isAlt_stdSymplecticBilinForm K 1) (by simp [Matrix.J]) isCompl_span_e₀_span_e₀_add_e₁ y

end TauCeti.LerayFormExamples
