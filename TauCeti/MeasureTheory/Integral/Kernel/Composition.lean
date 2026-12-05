/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Composition of continuous integral kernels

Let `X` be a compact space with a finite measure `μ`. A continuous kernel `a : C(X × X, 𝕜)`,
`𝕜 = ℝ` or `ℂ`, acts on functions by `u ↦ ∫ a(x, y) u(y) dμ(y)`. The composition of two such
integral operators is the integral operator of the composed kernel

`(a ⋆ b)(x, y) = ∫ a(x, z) b(z, y) dμ(z)`

(`TauCeti.kernelComp`), which is again continuous. The integral operator of `a ⋆ b` is the
composite of those of `a` and `b` (`TauCeti.integral_mul_integral_eq_integral_kernelComp`, by
Fubini's theorem). This composition is bilinear and associative (`TauCeti.kernelComp_assoc`), and
`‖a ⋆ b‖ ≤ ‖a‖ ‖b‖ μ(X)` for the sup norm (`TauCeti.norm_kernelComp_le`).

**Neumann series of a small kernel.** If `‖k‖ μ(X) < 1`, then `t ↦ k + k ⋆ t` is a contraction of
the complete space `C(X × X, 𝕜)`, so the integral equation `s = k + k ⋆ s` has a continuous
solution `s`, the resolvent kernel of `k`. The same `s` solves `s = k + s ⋆ k`, since `k + s ⋆ k`
is again a fixed point, by associativity (`TauCeti.exists_eq_add_kernelComp`).

## References

* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, §§66–67 (Neumann series of
  integral equations with small kernels).
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {𝕜 : Type*} [RCLike 𝕜]

/-- The composition `(a ⋆ b)(x, y) = ∫ a(x, z) b(z, y) dμ(z)` of two continuous kernels. -/
def kernelComp (a b : C(X × X, 𝕜)) : C(X × X, 𝕜) where
  toFun p := ∫ z, a (p.1, z) * b (z, p.2) ∂μ
  continuous_toFun := continuous_integral_continuousMap.comp
    (ContinuousMap.curry ⟨fun q : (X × X) × X ↦ a (q.1.1, q.2) * b (q.2, q.1.2),
      by fun_prop⟩).continuous

/-- The value of a composed kernel at `(x, y)` is `∫ a(x, z) b(z, y) dμ(z)`. -/
@[simp]
theorem kernelComp_apply (a b : C(X × X, 𝕜)) (p : X × X) :
    kernelComp μ a b p = ∫ z, a (p.1, z) * b (z, p.2) ∂μ :=
  (rfl)

/-- Composing with the zero kernel on the left gives zero. -/
@[simp]
theorem kernelComp_zero_left (b : C(X × X, 𝕜)) : kernelComp μ 0 b = 0 := by
  ext p
  simp

/-- Composing with the zero kernel on the right gives zero. -/
@[simp]
theorem kernelComp_zero_right (a : C(X × X, 𝕜)) : kernelComp μ a 0 = 0 := by
  ext p
  simp

/-- Kernel composition commutes with negation of the left kernel. -/
@[simp]
theorem kernelComp_neg_left (a b : C(X × X, 𝕜)) :
    kernelComp μ (-a) b = -kernelComp μ a b := by
  ext p
  simp [integral_neg]

/-- Kernel composition commutes with negation of the right kernel. -/
@[simp]
theorem kernelComp_neg_right (a b : C(X × X, 𝕜)) :
    kernelComp μ a (-b) = -kernelComp μ a b := by
  ext p
  simp [integral_neg]

/-- Kernel composition commutes with scalar multiplication of the left kernel. -/
@[simp]
theorem kernelComp_smul_left (c : 𝕜) (a b : C(X × X, 𝕜)) :
    kernelComp μ (c • a) b = c • kernelComp μ a b := by
  ext p
  simp [mul_assoc, integral_const_mul]

/-- Kernel composition commutes with scalar multiplication of the right kernel. -/
@[simp]
theorem kernelComp_smul_right (c : 𝕜) (a b : C(X × X, 𝕜)) :
    kernelComp μ a (c • b) = c • kernelComp μ a b := by
  ext p
  simp [mul_left_comm _ c, integral_const_mul]

/-- Kernel composition is additive in the left kernel. -/
theorem kernelComp_add_left (a b c : C(X × X, 𝕜)) :
    kernelComp μ (a + b) c = kernelComp μ a c + kernelComp μ b c := by
  ext p
  simp only [kernelComp_apply, ContinuousMap.add_apply, add_mul]
  exact integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
    (Continuous.integrable_of_compactSpace (by fun_prop))

/-- Kernel composition is additive in the right kernel. -/
theorem kernelComp_add_right (a b c : C(X × X, 𝕜)) :
    kernelComp μ a (b + c) = kernelComp μ a b + kernelComp μ a c := by
  ext p
  simp only [kernelComp_apply, ContinuousMap.add_apply, mul_add]
  exact integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
    (Continuous.integrable_of_compactSpace (by fun_prop))

/-- Kernel composition commutes with subtraction in the left kernel. -/
theorem kernelComp_sub_left (a b c : C(X × X, 𝕜)) :
    kernelComp μ (a - b) c = kernelComp μ a c - kernelComp μ b c := by
  ext p
  simp only [kernelComp_apply, ContinuousMap.sub_apply, sub_mul]
  exact integral_sub (Continuous.integrable_of_compactSpace (by fun_prop))
    (Continuous.integrable_of_compactSpace (by fun_prop))

/-- Kernel composition commutes with subtraction in the right kernel. -/
theorem kernelComp_sub_right (a b c : C(X × X, 𝕜)) :
    kernelComp μ a (b - c) = kernelComp μ a b - kernelComp μ a c := by
  ext p
  simp only [kernelComp_apply, ContinuousMap.sub_apply, mul_sub]
  exact integral_sub (Continuous.integrable_of_compactSpace (by fun_prop))
    (Continuous.integrable_of_compactSpace (by fun_prop))

/-- The sup norm of a composed kernel is at most `‖a‖ ‖b‖ μ(X)`. -/
theorem norm_kernelComp_le (a b : C(X × X, 𝕜)) :
    ‖kernelComp μ a b‖ ≤ ‖a‖ * ‖b‖ * μ.real univ :=
  (ContinuousMap.norm_le _ (by positivity)).2 fun _ ↦ norm_integral_le_of_norm_le_const
    (.of_forall fun _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (a.norm_coe_le_norm _) (b.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _))

/-- **Fubini's theorem for a continuous kernel.** For continuous `v`, `b` and `u`,
`∫ v(x) (∫ b(x, y) u(y) dμ(y)) dμ(x) = ∫ (∫ v(x) b(x, y) dμ(x)) u(y) dμ(y)`. -/
theorem integral_mul_integral_mul_eq_integral_integral_mul_mul {v u : X → 𝕜} {b : X × X → 𝕜}
    (hv : Continuous v) (hb : Continuous b) (hu : Continuous u) :
    ∫ x, v x * ∫ y, b (x, y) * u y ∂μ ∂μ = ∫ y, (∫ x, v x * b (x, y) ∂μ) * u y ∂μ := by
  simp only [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport
    (f := fun x y ↦ v x * (b (x, y) * u y)) (by fun_prop) (.of_compactSpace _)]
  simp only [mul_assoc]

/-- Applying the integral operator of `b` and then that of `a` to a continuous function `u` is
applying the integral operator of `a ⋆ b`. -/
theorem integral_mul_integral_eq_integral_kernelComp (a b : C(X × X, 𝕜)) {u : X → 𝕜}
    (hu : Continuous u) (x : X) :
    ∫ z, a (x, z) * ∫ y, b (z, y) * u y ∂μ ∂μ = ∫ y, kernelComp μ a b (x, y) * u y ∂μ := by
  simp only [kernelComp_apply]
  exact integral_mul_integral_mul_eq_integral_integral_mul_mul μ (v := fun z ↦ a (x, z))
    (by fun_prop) b.continuous hu

/-- The composition of kernels is associative, by Fubini's theorem. -/
theorem kernelComp_assoc (a b c : C(X × X, 𝕜)) :
    kernelComp μ (kernelComp μ a b) c = kernelComp μ a (kernelComp μ b c) := by
  ext ⟨x, y⟩
  have h := integral_mul_integral_eq_integral_kernelComp μ a b (u := fun z ↦ c (z, y))
    (by fun_prop) x
  simp only [kernelComp_apply] at h ⊢
  exact h.symm

/-- **Neumann series of a small kernel.** If `‖k‖ μ(X) < 1`, the integral equations
`s = k + k ⋆ s` and `s = k + s ⋆ k` have a common continuous solution `s`. -/
theorem exists_eq_add_kernelComp (k : C(X × X, 𝕜)) (hk : ‖k‖ * μ.real univ < 1) :
    ∃ s : C(X × X, 𝕜), s = k + kernelComp μ k s ∧ s = k + kernelComp μ s k := by
  set Φ : C(X × X, 𝕜) → C(X × X, 𝕜) := fun t ↦ k + kernelComp μ k t
  -- `Φ` is a contraction with constant `‖k‖ μ(X)`.
  have hΦ : ContractingWith ⟨‖k‖ * μ.real univ, by positivity⟩ Φ := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun t t' ↦ ?_⟩
    simp only [Φ, dist_eq_norm, add_sub_add_left_eq_sub, ← kernelComp_sub_right]
    calc ‖kernelComp μ k (t - t')‖ ≤ ‖k‖ * ‖t - t'‖ * μ.real univ := norm_kernelComp_le μ _ _
      _ = ‖k‖ * μ.real univ * ‖t - t'‖ := by ring
  have : Nonempty C(X × X, 𝕜) := ⟨0⟩
  set s := ContractingWith.fixedPoint Φ hΦ
  have hs : s = k + kernelComp μ k s := hΦ.fixedPoint_isFixedPt.symm
  have hks : kernelComp μ k s = s - k := eq_sub_iff_add_eq'.2 hs.symm
  -- `k + s ⋆ k` is also a fixed point of `Φ`, hence equal to `s`.
  refine ⟨s, hs, (hΦ.fixedPoint_unique (x := k + kernelComp μ s k) ?_).symm⟩
  simp only [IsFixedPt, Φ, kernelComp_add_right, ← kernelComp_assoc, hks, kernelComp_sub_left]
  abel

end TauCeti
