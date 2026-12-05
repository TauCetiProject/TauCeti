/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.Analysis.InnerProductSpace.RankOne.FiniteRank
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection

/-!
# The kernel unitary `L²(μ ⊗ ν) ≅ S₂(L²(ν), L²(μ))`

Let `μ` and `ν` be σ-finite measures, with scalars `𝕜 = ℝ` or `ℂ`. The integral operator
`T_K = TauCeti.integralOperatorL2 μ ν K` of a kernel `K ∈ L²(μ ⊗ ν)` is Hilbert–Schmidt with
`‖T_K‖₂ = ‖K‖₂` (`TauCeti.hilbertSchmidtNorm_integralOperatorL2`). This file shows that every
Hilbert–Schmidt operator `L²(ν) → L²(μ)` arises this way, so `K ↦ T_K` is a unitary
`L²(μ ⊗ ν) ≃ₗᵢ S₂(L²(ν), L²(μ))` onto the Schatten class at `p = 2`
(`TauCeti.kernelUnitary`). The kernel `k_A` of `A ∈ S₂` is its inverse image
(`TauCeti.SchattenClass.kernel`).

The range of the isometry `K ↦ T_K` is closed, and it contains every finite-rank operator: such
an operator is a finite sum `Σᵢ wᵢ ⊗ uᵢ*` of rank-one operators
(`TauCeti.exists_eq_sum_rankOne_of_rank_le`), the integral operator of the kernel
`Σᵢ wᵢ(x) conj (uᵢ(y))` (`TauCeti.integralOperatorL2_prodMul_star`).
Finite-rank operators are dense in `S₂` (`TauCeti.SchattenClass.dense_setOf_rank_le`), so the
range is everything. No countable basis or separability is used.

## Main declarations

* `TauCeti.schattenGauge_two_integralOperatorL2`: `‖T_K‖₂ = ‖K‖₂` for the extended Schatten
  `2`-gauge.
* `TauCeti.integralOperatorL2S2`: `K ↦ T_K` as a linear isometry into `S₂(L²(ν), L²(μ))`.
* `TauCeti.exists_integralOperatorL2_eq_of_rank_le`: finite-rank operators are integral operators
  of square-integrable kernels.
* `TauCeti.kernelUnitary`: the kernel unitary `L²(μ ⊗ ν) ≃ₗᵢ[𝕜] S₂(L²(ν), L²(μ))`.
* `TauCeti.SchattenClass.kernel`, `TauCeti.SchattenClass.integralOperatorL2S2_kernel`,
  `TauCeti.SchattenClass.kernel_integralOperatorL2S2`, `TauCeti.SchattenClass.norm_kernel`: the
  kernel `k_A` of a Hilbert–Schmidt operator, with `T_{k_A} = A`, `k_{T_K} = K` and
  `‖k_A‖₂ = ‖A‖₂`.
* `TauCeti.SchattenClass.kernel_eq_iff`: `k_A` is the unique `K` with `T_K = A`.
* `TauCeti.SchattenClass.kernel_eq_adjointKernel`: the kernel of `A†` is the conjugate transpose
  `k_A⋆` of the kernel of `A`.
* `TauCeti.SchattenClass.inner_kernel`: `⟪k_A, k_B⟫ = Tr (A† B)`.
* `TauCeti.exists_integralOperatorL2_eq_iff`: a bounded operator `L²(ν) → L²(μ)` is the integral
  operator of a square-integrable kernel exactly when its Schatten `2`-gauge is finite, and the
  kernel is then unique (`TauCeti.integralOperatorL2_injective`).
* `TauCeti.not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional`: when `L²(μ)` is
  infinite dimensional, its identity is the integral operator of no square-integrable kernel.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, 2014, §6.3.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Theorem VI.23.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- The extended Schatten `2`-gauge of `T_K` is the extended `L²` norm of its kernel:
`‖T_K‖₂ = ‖K‖₂`. -/
@[simp]
theorem schattenGauge_two_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    schattenGauge 2 (integralOperatorL2 μ ν K) = ‖K‖ₑ := by
  rw [← ofReal_norm, ← hilbertSchmidtNorm_integralOperatorL2, ← toReal_schattenGauge_two,
    ENNReal.ofReal_toReal]
  have h := OperatorGauge.mem_finiteSubmodule.1
    (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt K)
  rw [OperatorIdealFamily.operatorGauge_apply] at h
  rw [schattenGauge_two]
  exact h.ne

variable (μ ν) in
/-- **The kernel-to-operator map into `S₂`**, a linear isometry from `L²(μ ⊗ ν)` into the
Schatten class `S₂(L²(ν), L²(μ))`. -/
def integralOperatorL2S2 : Lp 𝕜 2 (μ.prod ν) →ₗᵢ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) where
  toFun K := ⟨integralOperatorL2 μ ν K, by
    rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
      schattenGauge_two_integralOperatorL2]
    exact eNorm_lt_top⟩
  map_add' K L := by ext1; simp
  map_smul' c K := by ext1; simp
  norm_map' K := by
    simp only [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply, LinearMap.coe_mk,
      AddHom.coe_mk, schattenGauge_two_integralOperatorL2, toReal_eNorm]

@[simp]
theorem toContinuousLinearMap_integralOperatorL2S2 (K : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperatorL2S2 μ ν K).toContinuousLinearMap = integralOperatorL2 μ ν K :=
  (rfl)

omit [SigmaFinite μ] in
/-- **Finite-rank operators are integral operators** of square-integrable kernels. -/
theorem exists_integralOperatorL2_eq_of_rank_le {Y : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : ℕ}
    (hY : Y.rank ≤ k) : ∃ K : Lp 𝕜 2 (μ.prod ν), integralOperatorL2 μ ν K = Y := by
  obtain ⟨n, w, u, rfl⟩ := exists_eq_sum_rankOne_of_rank_le hY
  exact ⟨∑ i, prodMul (w i) (star (u i)), by simp [map_sum]⟩

/-- **Every Hilbert–Schmidt operator is an integral operator.** The isometry `K ↦ T_K` from
`L²(μ ⊗ ν)` onto `S₂(L²(ν), L²(μ))` is surjective. -/
theorem integralOperatorL2S2_surjective :
    Function.Surjective (integralOperatorL2S2 (𝕜 := 𝕜) μ ν) := by
  have hclosed : IsClosed (Set.range (integralOperatorL2S2 (𝕜 := 𝕜) μ ν)) :=
    (integralOperatorL2S2 μ ν).isometry.isClosedEmbedding.isClosed_range
  have hdense := (SchattenClass.dense_setOf_rank_le (𝕜 := 𝕜) 2 (E := Lp 𝕜 2 ν)
    (F := Lp 𝕜 2 μ)).mono (s₂ := Set.range (integralOperatorL2S2 (𝕜 := 𝕜) μ ν)) ?_
  · rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]
  rintro Y ⟨k, hk⟩
  obtain ⟨K, hK⟩ := exists_integralOperatorL2_eq_of_rank_le hk
  exact ⟨K, OperatorGauge.Carrier.ext hK⟩

variable (𝕜 μ ν) in
/-- **The kernel unitary** `K ↦ T_K : L²(μ ⊗ ν) ≃ₗᵢ S₂(L²(ν), L²(μ))`. It sends the kernel
`(x, y) ↦ w x * conj (u y)` to the rank-one operator `w ⊗ u*`
(`TauCeti.integralOperatorL2_prodMul_star`). -/
def kernelUnitary : Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  LinearIsometryEquiv.ofSurjective (integralOperatorL2S2 μ ν) integralOperatorL2S2_surjective

@[simp]
theorem kernelUnitary_apply (K : Lp 𝕜 2 (μ.prod ν)) :
    kernelUnitary 𝕜 μ ν K = integralOperatorL2S2 μ ν K := by
  rw [kernelUnitary, LinearIsometryEquiv.coe_ofSurjective]

namespace SchattenClass

/-- The **kernel** `k_A ∈ L²(μ ⊗ ν)` of a Hilbert–Schmidt operator `A ∈ S₂(L²(ν), L²(μ))`: the
unique class with `T_{k_A} = A`. -/
def kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : Lp 𝕜 2 (μ.prod ν) :=
  (kernelUnitary 𝕜 μ ν).symm A

@[simp]
theorem _root_.TauCeti.kernelUnitary_symm_apply (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (kernelUnitary 𝕜 μ ν).symm A = kernel A :=
  (rfl)

/-- `T_{k_A} = A` in `S₂`. -/
@[simp]
theorem integralOperatorL2S2_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    integralOperatorL2S2 μ ν (kernel A) = A := by
  simpa using (kernelUnitary 𝕜 μ ν).apply_symm_apply A

/-- `T_{k_A} = A`. -/
@[simp]
theorem integralOperatorL2_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    integralOperatorL2 μ ν (kernel A) = A.toContinuousLinearMap :=
  (toContinuousLinearMap_integralOperatorL2S2 (kernel A)).symm.trans
    (congrArg OperatorGauge.Carrier.toContinuousLinearMap (integralOperatorL2S2_kernel A))

/-- `k_{T_K} = K`. -/
@[simp]
theorem kernel_integralOperatorL2S2 (K : Lp 𝕜 2 (μ.prod ν)) :
    kernel (integralOperatorL2S2 μ ν K) = K := by
  simpa using (kernelUnitary 𝕜 μ ν).symm_apply_apply K

/-- **Uniqueness of the kernel.** `k_A` is the unique class `K` with `T_K = A`. -/
theorem kernel_eq_iff {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {K : Lp 𝕜 2 (μ.prod ν)} :
    kernel A = K ↔ integralOperatorL2 μ ν K = A.toContinuousLinearMap := by
  refine ⟨?_, fun h ↦ integralOperatorL2_injective ?_⟩
  · rintro rfl
    exact integralOperatorL2_kernel A
  · rw [integralOperatorL2_kernel, h]

/-- **The kernel of the adjoint.** If `B = A†` as operators, the kernel of `B` is the conjugate
transpose of the kernel of `A`: `k_B (y, x) = conj (k_A (x, y))`. -/
theorem kernel_eq_adjointKernel {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    {B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (h : B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    kernel B = adjointKernel (kernel A) := by
  rw [kernel_eq_iff, ← adjoint_integralOperatorL2, integralOperatorL2_kernel, h]

/-- `‖k_A‖₂ = ‖A‖₂`. -/
@[simp]
theorem norm_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : ‖kernel A‖ = ‖A‖ :=
  (kernelUnitary 𝕜 μ ν).symm.norm_map A

@[simp]
theorem kernel_zero : kernel (0 : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) = 0 :=
  map_zero (kernelUnitary 𝕜 μ ν).symm

/-- The kernel map is linear. -/
@[simp]
theorem kernel_add (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (A + B) = kernel A + kernel B :=
  map_add (kernelUnitary 𝕜 μ ν).symm A B

/-- The kernel map is linear. -/
@[simp]
theorem kernel_smul (c : 𝕜) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (c • A) = c • kernel A :=
  map_smul (kernelUnitary 𝕜 μ ν).symm c A

@[simp]
theorem kernel_neg (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : kernel (-A) = -kernel A :=
  map_neg (kernelUnitary 𝕜 μ ν).symm A

@[simp]
theorem kernel_sub (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (A - B) = kernel A - kernel B :=
  map_sub (kernelUnitary 𝕜 μ ν).symm A B

/-- **The kernel map is injective.** Hilbert–Schmidt operators with the same kernel are equal. -/
theorem kernel_injective :
    Function.Injective (kernel : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) → _) :=
  (kernelUnitary 𝕜 μ ν).symm.injective

@[simp]
theorem kernel_inj {A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} :
    kernel A = kernel B ↔ A = B :=
  kernel_injective.eq_iff

/-- **The Hilbert–Schmidt pairing as a kernel pairing.** `⟪k_A, k_B⟫ = Tr (A† B)`. -/
theorem inner_kernel (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ⟪kernel A, kernel B⟫_𝕜 =
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L B.toContinuousLinearMap).trace := by
  rw [← trace_adjoint_integralOperatorL2_comp, integralOperatorL2_kernel,
    integralOperatorL2_kernel]

end SchattenClass

/-- **Integral operators of square-integrable kernels are the Hilbert–Schmidt operators.** A
bounded operator `L²(ν) → L²(μ)` is `T_K` for some `K ∈ L²(μ ⊗ ν)` exactly when its Schatten
`2`-gauge is finite; the kernel is then unique (`TauCeti.integralOperatorL2_injective`). -/
theorem exists_integralOperatorL2_eq_iff {X : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} :
    (∃ K : Lp 𝕜 2 (μ.prod ν), integralOperatorL2 μ ν K = X) ↔ schattenGauge 2 X < ∞ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨K, rfl⟩
    rw [schattenGauge_two_integralOperatorL2]
    exact eNorm_lt_top
  · exact ⟨SchattenClass.kernel ⟨X, by rwa [OperatorGauge.mem_finiteSubmodule,
      schattenOperatorGauge_apply]⟩, SchattenClass.integralOperatorL2_kernel _⟩

/-- **The identity of an infinite-dimensional `L²` has no kernel.** When `L²(μ)` is infinite
dimensional, its identity has infinite Schatten `2`-gauge, so it is the integral operator of no
square-integrable kernel. -/
theorem not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional
    (h : ¬FiniteDimensional 𝕜 (Lp 𝕜 2 μ)) :
    ¬∃ K : Lp 𝕜 2 (μ.prod μ), integralOperatorL2 μ μ K = ContinuousLinearMap.id 𝕜 _ := by
  rw [exists_integralOperatorL2_eq_iff, schattenGauge_id_of_not_finiteDimensional 2 h]
  exact lt_irrefl ∞

end TauCeti
