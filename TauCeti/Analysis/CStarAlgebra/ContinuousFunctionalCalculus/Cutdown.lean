/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Norm estimates for cutdowns and compressions in the functional calculus

For a positive element `a` of a (possibly nonunital) C⋆-algebra and `ε ≥ 0`, the cutdown
`(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` lies within `ε` of `a`
(`TauCeti.norm_sub_cfcₙ_max_sub_zero_le`).

For a positive `b` and a function `μ` with `μ 0 = 0`, `0 ≤ μ ≤ 1` on the quasispectrum of `b` and
`μ = 1` on `[η, ∞)`, the element `m = cfcₙ μ b` acts as a unit on `b` up to `η`:
`‖b - m b - b m + m b m‖ ≤ η` (`TauCeti.norm_sub_cfcₙ_mul_sub_mul_cfcₙ_le`). Its proof uses the
identity `cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a` (`TauCeti.cfcₙ_mul_id_mul`),
valid for any nonunital continuous functional calculus.
-/

public section

namespace TauCeti

section Algebra

variable {R A : Type*} {p : A → Prop} [CommSemiring R] [Nontrivial R] [StarRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A]
  [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalContinuousFunctionalCalculus R A p]

/-- The compression of `a` by `cfcₙ g a` is given by the functional calculus:
`cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a`. -/
theorem cfcₙ_mul_id_mul (g : R → R) (a : A)
    (hg : ContinuousOn g (quasispectrum R a) := by cfc_cont_tac)
    (hg0 : g 0 = 0 := by cfc_zero_tac) (ha : p a := by cfc_tac) :
    cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a := by
  rw [cfcₙ_mul (fun t ↦ g t * t) g a (hf0 := by simp [hg0]), cfcₙ_mul g (fun t ↦ t) a,
    cfcₙ_id' R a]

end Algebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For positive `a` and `ε ≥ 0`, the cutdown `(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` lies
within `ε` of `a`. -/
theorem norm_sub_cfcₙ_max_sub_zero_le {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖a - cfcₙ (fun t : ℝ ↦ max (t - ε) 0) a‖ ≤ ε := by
  nth_rw 1 [← cfcₙ_id' ℝ a]
  rw [← cfcₙ_sub (fun t ↦ t) (fun t ↦ max (t - ε) 0) a (hg0 := max_eq_right (by linarith))]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := NonnegSpectrumClass.nonneg_of_mem_quasispectrum ha ht
  have h1 := le_max_left (t - ε) 0
  have h2 : max (t - ε) 0 ≤ t := max_le (by linarith) ht0
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Let `b` be positive and let `μ` satisfy `μ 0 = 0`, be continuous with `0 ≤ μ ≤ 1` on the
quasispectrum of `b`, and equal `1` on the part of the quasispectrum in `[η, ∞)`, where `η ≥ 0`.
Then `m = cfcₙ μ b` satisfies `‖b - m b - b m + m b m‖ ≤ η`. -/
theorem norm_sub_cfcₙ_mul_sub_mul_cfcₙ_le {b : A} (hb : 0 ≤ b) {μ : ℝ → ℝ}
    (hμc : ContinuousOn μ (quasispectrum ℝ b)) (hμ0 : μ 0 = 0)
    (hμnn : ∀ t ∈ quasispectrum ℝ b, 0 ≤ μ t) (hμ1 : ∀ t ∈ quasispectrum ℝ b, μ t ≤ 1) {η : ℝ}
    (hη : 0 ≤ η) (hμη : ∀ t ∈ quasispectrum ℝ b, η ≤ t → μ t = 1) :
    ‖b - cfcₙ μ b * b - b * cfcₙ μ b + cfcₙ μ b * b * cfcₙ μ b‖ ≤ η := by
  have hmb : cfcₙ (fun t ↦ μ t * t) b = cfcₙ μ b * b := by
    rw [cfcₙ_mul μ (fun t ↦ t) b, cfcₙ_id' ℝ b]
  have hbm : cfcₙ (fun t ↦ t * μ t) b = b * cfcₙ μ b := by
    rw [cfcₙ_mul (fun t ↦ t) μ b, cfcₙ_id' ℝ b]
  have he : b - cfcₙ μ b * b - b * cfcₙ μ b + cfcₙ μ b * b * cfcₙ μ b =
      cfcₙ (fun t ↦ t - μ t * t - t * μ t + μ t * t * μ t) b := by
    rw [cfcₙ_add (fun t ↦ t - μ t * t - t * μ t) (fun t ↦ μ t * t * μ t) b,
      cfcₙ_sub (fun t ↦ t - μ t * t) (fun t ↦ t * μ t) b,
      cfcₙ_sub (fun t ↦ t) (fun t ↦ μ t * t) b, cfcₙ_id' ℝ b, hmb, hbm, cfcₙ_mul_id_mul μ b]
  rw [he]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := NonnegSpectrumClass.nonneg_of_mem_quasispectrum hb ht
  have hsq : t - μ t * t - t * μ t + μ t * t * μ t = t * (1 - μ t) ^ 2 := by ring
  rw [hsq, Real.norm_of_nonneg (by have := hμ1 t ht; positivity)]
  rcases le_or_gt η t with htη | htη
  · rw [hμη t ht htη, sub_self, zero_pow two_ne_zero, mul_zero]
    exact hη
  · have h1 : (1 - μ t) ^ 2 ≤ 1 := by nlinarith [hμnn t ht, hμ1 t ht]
    nlinarith

end TauCeti
