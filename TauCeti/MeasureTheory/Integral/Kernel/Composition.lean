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

**Matrices of kernels.** A `κ × κ` matrix of kernels on `X`, for a finite discrete `κ`, is a single
kernel on `X × κ`. For the product of `μ` and the counting measure on `κ`, composing such kernels
is multiplying the matrices, with entries composed by `⋆` over `X`
(`TauCeti.kernelComp_prod_count_apply`). So the Neumann series of a small kernel also solves the
matrix integral equations.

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

/-- Kernel composition distributes over finite sums in the left kernel. -/
theorem kernelComp_sum_left {ι : Type*} (t : Finset ι) (a : ι → C(X × X, 𝕜)) (b : C(X × X, 𝕜)) :
    kernelComp μ (∑ i ∈ t, a i) b = ∑ i ∈ t, kernelComp μ (a i) b := by
  ext p
  simp only [kernelComp_apply, ContinuousMap.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ ↦ Continuous.integrable_of_compactSpace (by fun_prop)

/-- Kernel composition distributes over finite sums in the right kernel. -/
theorem kernelComp_sum_right {ι : Type*} (a : C(X × X, 𝕜)) (t : Finset ι) (b : ι → C(X × X, 𝕜)) :
    kernelComp μ a (∑ i ∈ t, b i) = ∑ i ∈ t, kernelComp μ a (b i) := by
  ext p
  simp only [kernelComp_apply, ContinuousMap.sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ ↦ Continuous.integrable_of_compactSpace (by fun_prop)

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

/-- **Composition of matrices of kernels.** On `X × κ`, for a finite discrete `κ` with the product
of `μ` and the counting measure, the composition of two kernels is the product of the matrices of
kernels on `X` they define, with entries composed over `X`:
`(a ⋆ b)((x, i), (y, j)) = ∑_c ∫ a((x, i), (z, c)) b((z, c), (y, j)) dμ(z)`. -/
theorem kernelComp_prod_count_apply {κ : Type*} [Fintype κ] [TopologicalSpace κ]
    [DiscreteTopology κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (a b : C((X × κ) × (X × κ), 𝕜)) (p q : X × κ) :
    kernelComp (μ.prod Measure.count) a b (p, q) =
      ∑ c, ∫ z, a (p, (z, c)) * b ((z, c), q) ∂μ := by
  rw [kernelComp_apply, integral_prod _ (Continuous.integrable_of_compactSpace (by fun_prop)),
    ← integral_finsetSum _ fun c _ ↦ Continuous.integrable_of_compactSpace (by fun_prop)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [integral_fintype]

/-- **Neumann series of a small matrix of kernels.** Let `a` be a `κ × κ` matrix of continuous
kernels, `κ` finite, with `‖a k l‖ ≤ c` and `c · #κ · μ(X) < 1`. The matrix integral equations
`s = a + a ⋆ s` and `s = a + s ⋆ a`, with entries `s k l = a k l + ∑ⱼ a k j ⋆ s j l` and
`s k l = a k l + ∑ⱼ s k j ⋆ a j l`, have a common continuous solution. It is the Neumann series
of the single kernel on `X × κ` defined by `a`, for the product of `μ` and the counting measure
(`TauCeti.exists_eq_add_kernelComp`, `TauCeti.kernelComp_prod_count_apply`). -/
theorem exists_eq_add_sum_kernelComp {κ : Type*} [Fintype κ] (a : κ → κ → C(X × X, 𝕜)) {c : ℝ}
    (hac : ∀ k l, ‖a k l‖ ≤ c) (hc : c * Fintype.card κ * μ.real univ < 1) :
    ∃ s : κ → κ → C(X × X, 𝕜), (∀ k l, s k l = a k l + ∑ j, kernelComp μ (a k j) (s j l)) ∧
      ∀ k l, s k l = a k l + ∑ j, kernelComp μ (s k j) (a j l) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · exact ⟨a, fun k ↦ isEmptyElim k, fun k ↦ isEmptyElim k⟩
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hac k₀ k₀)
  -- The matrix `a` is a single continuous kernel `k` on `X × κ`, for the discrete topology on `κ`.
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  let : MeasurableSpace κ := ⊤
  have : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  set ν : Measure (X × κ) := μ.prod Measure.count
  have hkc : Continuous fun p : (X × κ) × (X × κ) ↦ a p.1.2 p.2.2 (p.1.1, p.2.1) :=
    ((continuous_prod_of_discrete_right (f := fun q : (X × X) × (κ × κ) ↦ a q.2.1 q.2.2 q.1)).2
      fun ij ↦ (a ij.1 ij.2).continuous).comp (Homeomorph.prodProdProdComm X κ X κ).continuous
  let k : C((X × κ) × (X × κ), 𝕜) := ⟨_, hkc⟩
  have hk1 : ‖k‖ * ν.real univ < 1 := by
    have hν : ν.real univ = μ.real univ * Fintype.card κ := by
      simp [ν, measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    calc ‖k‖ * ν.real univ ≤ c * ν.real univ :=
          mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ hc0).2 fun p ↦
            ((a _ _).norm_coe_le_norm _).trans (hac _ _)) measureReal_nonneg
      _ < 1 := by rw [hν, ← mul_assoc, mul_right_comm]; exact hc
  obtain ⟨s, hs₁, hs₂⟩ := exists_eq_add_kernelComp ν k hk1
  -- The entries of `s`, and those of composed kernels on `X × κ`.
  let entry (b : C((X × κ) × (X × κ), 𝕜)) (i j : κ) : C(X × X, 𝕜) :=
    b.comp ⟨fun p ↦ ((p.1, i), (p.2, j)), by fun_prop⟩
  have hentry (b b' : C((X × κ) × (X × κ), 𝕜)) (i j : κ) :
      entry (kernelComp ν b b') i j = ∑ d, kernelComp μ (entry b i d) (entry b' d j) := by
    ext p
    simp only [entry, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ν]
    rw [kernelComp_prod_count_apply, ContinuousMap.sum_apply]
    simp only [kernelComp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  have hadd (b b' : C((X × κ) × (X × κ), 𝕜)) (i j : κ) :
      entry (b + b') i j = entry b i j + entry b' i j :=
    ContinuousMap.add_comp _ _ _
  have hka (i j : κ) : entry k i j = a i j := ContinuousMap.ext fun _ ↦ rfl
  refine ⟨entry s, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · conv_lhs => rw [hs₁]
    simp only [hadd, hentry, hka]
  · conv_lhs => rw [hs₂]
    simp only [hadd, hentry, hka]

end TauCeti
