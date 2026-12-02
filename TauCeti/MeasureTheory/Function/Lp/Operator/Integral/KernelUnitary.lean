/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density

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
an operator `Y` is `Σᵢ eᵢ ⊗ (Y† eᵢ)*` for an orthonormal basis `(eᵢ)` of its range, the integral
operator of the kernel `Σᵢ eᵢ(x) conj ((Y† eᵢ)(y))` (`TauCeti.integralOperatorL2_prodMul_star`).
Finite-rank operators are dense in `S₂` (`TauCeti.SchattenClass.dense_setOf_rank_le`), so the
range is everything. No countable basis or separability is used.

## Main declarations

* `TauCeti.schattenGauge_two`: the extended Schatten gauge at `p = 2` is the Hilbert–Schmidt
  gauge.
* `TauCeti.integralOperatorL2S2`: `K ↦ T_K` as a linear isometry into `S₂(L²(ν), L²(μ))`.
* `TauCeti.exists_integralOperatorL2_eq_of_rank_le`: finite-rank operators are integral operators
  of square-integrable kernels.
* `TauCeti.kernelUnitary`: the kernel unitary `L²(μ ⊗ ν) ≃ₗᵢ[𝕜] S₂(L²(ν), L²(μ))`.
* `TauCeti.SchattenClass.kernel`, `TauCeti.SchattenClass.integralOperatorL2_kernel`,
  `TauCeti.SchattenClass.kernel_integralOperatorL2`, `TauCeti.SchattenClass.norm_kernel`: the
  kernel `k_A` of a Hilbert–Schmidt operator, with `T_{k_A} = A`, `k_{T_K} = K` and
  `‖k_A‖₂ = ‖A‖₂`.
* `TauCeti.SchattenClass.inner_kernel`: `⟪k_A, k_B⟫ = Tr (A† B)`.
* `TauCeti.exists_integralOperatorL2_eq_iff`: a bounded operator `L²(ν) → L²(μ)` is the integral
  operator of a square-integrable kernel exactly when its Schatten `2`-gauge is finite, and the
  kernel is then unique (`TauCeti.integralOperatorL2_injective`).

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

section Gauge

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The Hilbert–Schmidt endpoint of the extended scale.** The extended Schatten gauge at
`p = 2` is the Hilbert–Schmidt gauge. -/
theorem schattenGauge_two (X : E →L[𝕜] F) :
    schattenGauge 2 X = (OperatorIdealFamily.hilbertSchmidt 𝕜).gauge X := by
  have key : ∀ (r : ℝ) (hr : 1 ≤ r), r = 2 →
      (OperatorIdealFamily.schatten 𝕜 r hr).gauge X =
        (OperatorIdealFamily.hilbertSchmidt 𝕜).gauge X := by
    rintro r hr rfl
    rw [OperatorIdealFamily.schatten_two]
  rw [schattenGauge_of_ne_top 2 ENNReal.ofNat_ne_top]
  exact key _ _ (ENNReal.toReal_ofNat 2)

/-- The real value of the extended Schatten gauge at `p = 2` is the Hilbert–Schmidt norm. -/
theorem toReal_schattenGauge_two (X : E →L[𝕜] F) :
    (schattenGauge 2 X).toReal = X.hilbertSchmidtNorm := by
  rw [schattenGauge_two, OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

/-- **Finite-rank operators are sums of rank-one operators.** If the range of `Y` is spanned by
the orthonormal basis `(eᵢ)`, then `Y = Σᵢ eᵢ ⊗ (Y† eᵢ)*`. -/
theorem exists_eq_sum_rankOne_of_rank_le {Y : E →L[𝕜] F} {k : ℕ} (hY : Y.rank ≤ k) :
    ∃ (n : ℕ) (w : Fin n → F) (u : Fin n → E),
      Y = ∑ i, InnerProductSpace.rankOne 𝕜 (w i) (u i) := by
  have : FiniteDimensional 𝕜 (LinearMap.range (Y : E →ₗ[𝕜] F)) :=
    Module.rank_lt_aleph0_iff.mp (hY.trans_lt Cardinal.natCast_lt_aleph0)
  let b := stdOrthonormalBasis 𝕜 (LinearMap.range (Y : E →ₗ[𝕜] F))
  refine ⟨_, fun i ↦ (b i : F), fun i ↦ ContinuousLinearMap.adjoint Y (b i), ?_⟩
  ext x
  have hx : Y x ∈ LinearMap.range (Y : E →ₗ[𝕜] F) := LinearMap.mem_range_self _ x
  calc Y x = ((⟨Y x, hx⟩ : LinearMap.range (Y : E →ₗ[𝕜] F)) : F) := rfl
    _ = ((∑ i, ⟪b i, ⟨Y x, hx⟩⟫_𝕜 • b i : LinearMap.range (Y : E →ₗ[𝕜] F)) : F) := by
        rw [b.sum_repr']
    _ = _ := by
        simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

end Gauge

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- The integral operator of a square-integrable kernel has finite Schatten `2`-gauge. -/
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
    rw [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply]
    change (schattenGauge 2 (integralOperatorL2 μ ν K)).toReal = ‖K‖
    rw [schattenGauge_two_integralOperatorL2, toReal_eNorm]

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
/-- **The kernel unitary** `K ↦ T_K : L²(μ ⊗ ν) ≃ₗᵢ S₂(L²(ν), L²(μ))`, sending the kernel
`(x, y) ↦ w x * conj (u y)` to the rank-one operator `w ⊗ u*`. -/
def kernelUnitary : Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  LinearIsometryEquiv.ofSurjective (integralOperatorL2S2 μ ν) integralOperatorL2S2_surjective

@[simp]
theorem toContinuousLinearMap_kernelUnitary (K : Lp 𝕜 2 (μ.prod ν)) :
    (kernelUnitary 𝕜 μ ν K).toContinuousLinearMap = integralOperatorL2 μ ν K :=
  (rfl)

/-- The kernel unitary sends a product kernel `w ⊗ conj u` to the rank-one operator `w ⊗ u*`. -/
theorem toContinuousLinearMap_kernelUnitary_prodMul_star (w : Lp 𝕜 2 μ) (u : Lp 𝕜 2 ν) :
    (kernelUnitary 𝕜 μ ν (prodMul w (star u))).toContinuousLinearMap =
      InnerProductSpace.rankOne 𝕜 w u := by
  simp

namespace SchattenClass

/-- The **kernel** `k_A ∈ L²(μ ⊗ ν)` of a Hilbert–Schmidt operator `A ∈ S₂(L²(ν), L²(μ))`: the
unique class with `T_{k_A} = A`. -/
def kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : Lp 𝕜 2 (μ.prod ν) :=
  (kernelUnitary 𝕜 μ ν).symm A

/-- `T_{k_A} = A`. -/
@[simp]
theorem integralOperatorL2_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    integralOperatorL2 μ ν (kernel A) = A.toContinuousLinearMap := by
  rw [← toContinuousLinearMap_kernelUnitary, kernel, LinearIsometryEquiv.apply_symm_apply]

/-- `k_{T_K} = K`. -/
@[simp]
theorem kernel_integralOperatorL2S2 (K : Lp 𝕜 2 (μ.prod ν)) :
    kernel (integralOperatorL2S2 μ ν K) = K :=
  (kernelUnitary 𝕜 μ ν).symm_apply_apply K

/-- `k_{T_K} = K`, for an operator given with its membership in `S₂`. -/
theorem kernel_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν))
    (h : integralOperatorL2 μ ν K ∈ (schattenOperatorGauge 2 _ _).finiteSubmodule) :
    kernel ⟨integralOperatorL2 μ ν K, h⟩ = K :=
  kernel_integralOperatorL2S2 K

/-- `‖k_A‖₂ = ‖A‖₂`. -/
@[simp]
theorem norm_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : ‖kernel A‖ = ‖A‖ :=
  (kernelUnitary 𝕜 μ ν).symm.norm_map A

/-- The kernel map is linear. -/
theorem kernel_add (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (A + B) = kernel A + kernel B :=
  map_add (kernelUnitary 𝕜 μ ν).symm A B

/-- The kernel map is linear. -/
theorem kernel_smul (c : 𝕜) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (c • A) = c • kernel A :=
  map_smul (kernelUnitary 𝕜 μ ν).symm c A

/-- **Kernels are almost-everywhere classes.** Operators with the same kernel are equal. -/
theorem kernel_injective :
    Function.Injective (kernel : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) → _) :=
  (kernelUnitary 𝕜 μ ν).symm.injective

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

end TauCeti
