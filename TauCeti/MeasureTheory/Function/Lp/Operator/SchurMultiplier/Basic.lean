/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Matrix

/-!
# Schur multipliers on Hilbert–Schmidt operators

Let `μ` and `ν` be σ-finite measures on `α` and `β`, with scalars `𝕜 = ℝ` or `ℂ`. Every
Hilbert–Schmidt operator `A ∈ S₂(L²(ν), L²(μ))` is the integral operator of a unique kernel
`k_A ∈ L²(μ ⊗ ν)` (`TauCeti.kernelUnitary`). The **Schur multiplier** with an essentially
bounded symbol `M ∈ L^∞(μ ⊗ ν)` is the operator `S_M` on `S₂(L²(ν), L²(μ))` that multiplies
kernels by `M`:

`S_M(A) = T_{M · k_A}`.

Through the kernel unitary it is the multiplication operator by `M` on `L²(μ ⊗ ν)`, so the
properties of multiplication operators transfer.

* `S_M` is a bounded linear operator on `S₂` with operator norm the essential supremum `‖M‖_∞`.
* `M ↦ S_M` is a unital algebra homomorphism from `L^∞(μ ⊗ ν)`, injective (indeed isometric):
  `S_{MN} = S_M S_N`, `S_{M + N} = S_M + S_N`, `S_{cM} = c S_M`, `S_1 = id` and `S_0 = 0`.
  In particular Schur multipliers commute: `S_M S_N = S_N S_M`.
  Since the symbol is a class in `L^∞`, `S_M` depends only on the almost-everywhere class of `M`.
* For the Hilbert–Schmidt pairing `⟪A, B⟫ = Tr (A† B)`, the adjoint of `S_M` is `S_{star M}`:
  `Tr ((S_M A)† B) = Tr (A† S_{star M} B)`.
* For counting measures `S_M` acts entrywise on matrices:
  `⟪δ_i, S_M(A) δ_j⟫ = M(i, j) ⟪δ_i, A δ_j⟫`.

## Main declarations

* `TauCeti.schurMultiplierOperator M`: the Schur multiplier `S_M`, a continuous linear operator on
  `S₂(L²(ν), L²(μ))`.
* `TauCeti.SchattenClass.kernel_schurMultiplierOperator`,
  `TauCeti.SchattenClass.kernel_schurMultiplierOperator_ae`: `k_{S_M A} = M · k_A`.
* `TauCeti.norm_schurMultiplierOperator`: `‖S_M‖ = ‖M‖_∞`.
* `TauCeti.schurMultiplierAlgHom`: `M ↦ S_M` as a unital algebra homomorphism, with
  `TauCeti.schurMultiplierOperator_mul`, `TauCeti.schurMultiplierOperator_one` and
  `TauCeti.schurMultiplierOperator_injective`.
* `TauCeti.commute_schurMultiplierOperator`: Schur multipliers commute, `S_M S_N = S_N S_M`.
* `TauCeti.trace_adjoint_schurMultiplierOperator_comp`: the adjoint of `S_M` for the Hilbert–Schmidt
  pairing is `S_{star M}`.
* `TauCeti.SchattenClass.inner_countHilbertBasis_schurMultiplierOperator`: `S_M` acts entrywise on
  matrices for counting measures.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for Schur multipliers on `S₂`
  defined through kernels and `‖S_M‖ = ‖M‖_∞`.
* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) **198** (2023), 1229–1260, for Schur
  multipliers on `S₂` and their algebra.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

variable (μ ν) in
/-- **Schur multipliers as an algebra homomorphism.** The symbol `M ∈ L^∞(μ ⊗ ν)` acts on
`S₂(L²(ν), L²(μ))` by `S_M(A) = T_{M · k_A}`: the multiplication operator by `M` on `L²(μ ⊗ ν)`,
transported along the kernel unitary. -/
def schurMultiplierAlgHom :
    Lp 𝕜 ∞ (μ.prod ν) →ₐ[𝕜]
      (SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :=
  (kernelUnitary 𝕜 μ ν).toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgHom.comp
    (multiplicationStarAlgHom (μ.prod ν) 𝕜).toAlgHom

/-- The **Schur multiplier** `S_M` with symbol `M ∈ L^∞(μ ⊗ ν)`: the bounded operator on
`S₂(L²(ν), L²(μ))` with `S_M(A) = T_{M · k_A}`. -/
def schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν)) :
    SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  schurMultiplierAlgHom μ ν M

@[simp]
theorem schurMultiplierAlgHom_apply (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierAlgHom μ ν M = schurMultiplierOperator M :=
  (rfl)

/-- `S_M(A) = T_{M · k_A}`. -/
theorem schurMultiplierOperator_apply (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    schurMultiplierOperator M A =
      kernelUnitary 𝕜 μ ν (multiplicationOperator M (SchattenClass.kernel A)) := by
  simp [← schurMultiplierAlgHom_apply, schurMultiplierAlgHom]

/-- `S_M` is the multiplication operator by `M` on `L²(μ ⊗ ν)`, conjugated by the kernel
unitary. -/
theorem schurMultiplierOperator_eq_comp (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator M =
      ((kernelUnitary 𝕜 μ ν : Lp 𝕜 2 (μ.prod ν) →L[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) ∘L
        multiplicationOperator M) ∘L
        ((kernelUnitary 𝕜 μ ν).symm :
          SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →L[𝕜] Lp 𝕜 2 (μ.prod ν)) := by
  ext1 A
  simp [schurMultiplierOperator_apply]

namespace SchattenClass

/-- **The kernel of `S_M A` is `M · k_A`**, as classes in `L²(μ ⊗ ν)`. -/
@[simp]
theorem kernel_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (schurMultiplierOperator M A) = multiplicationOperator M (kernel A) := by
  rw [schurMultiplierOperator_apply, ← kernelUnitary_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- **The kernel of `S_M A` is `M · k_A`** almost everywhere:
`k_{S_M A} (x, y) = M (x, y) k_A (x, y)` for `μ ⊗ ν`-almost every `(x, y)`. -/
theorem kernel_schurMultiplierOperator_ae (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (schurMultiplierOperator M A) =ᵐ[μ.prod ν] fun z ↦ M z * kernel A z := by
  rw [kernel_schurMultiplierOperator]
  exact multiplicationOperator_ae M (kernel A)

/-- `S_M A` is the integral operator of `M · k_A`. -/
theorem toContinuousLinearMap_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (schurMultiplierOperator M A).toContinuousLinearMap =
      integralOperatorL2 μ ν (multiplicationOperator M (kernel A)) := by
  rw [← kernel_schurMultiplierOperator, integralOperatorL2_kernel]

end SchattenClass

/-- **The operator norm of a Schur multiplier on `S₂` is the essential supremum of its symbol**:
`‖S_M‖ = ‖M‖_∞`. -/
@[simp]
theorem norm_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖schurMultiplierOperator M‖ = ‖M‖ := by
  rw [schurMultiplierOperator_eq_comp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp, norm_multiplicationOperator]

/-- `M ↦ S_M` is an isometry from `L^∞(μ ⊗ ν)` into the bounded operators on `S₂`. -/
theorem isometry_schurMultiplierOperator :
    Isometry (schurMultiplierOperator : Lp 𝕜 ∞ (μ.prod ν) → _) :=
  AddMonoidHomClass.isometry_of_norm (schurMultiplierAlgHom μ ν) norm_schurMultiplierOperator

/-- `M ↦ S_M` is injective on classes in `L^∞(μ ⊗ ν)`. -/
theorem schurMultiplierOperator_injective :
    Function.Injective (schurMultiplierOperator : Lp 𝕜 ∞ (μ.prod ν) → _) :=
  isometry_schurMultiplierOperator.injective

@[simp]
theorem schurMultiplierOperator_inj {M N : Lp 𝕜 ∞ (μ.prod ν)} :
    schurMultiplierOperator M = schurMultiplierOperator N ↔ M = N :=
  schurMultiplierOperator_injective.eq_iff

/-- The constant symbol `1` gives the identity: `S_1 = id`. -/
@[simp]
theorem schurMultiplierOperator_one :
    schurMultiplierOperator (1 : Lp 𝕜 ∞ (μ.prod ν)) = 1 :=
  map_one (schurMultiplierAlgHom μ ν)

/-- The zero symbol gives `0`. -/
@[simp]
theorem schurMultiplierOperator_zero :
    schurMultiplierOperator (0 : Lp 𝕜 ∞ (μ.prod ν)) = 0 :=
  map_zero (schurMultiplierAlgHom μ ν)

/-- `S_{M + N} = S_M + S_N`. -/
@[simp]
theorem schurMultiplierOperator_add (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (M + N) = schurMultiplierOperator M + schurMultiplierOperator N :=
  map_add (schurMultiplierAlgHom μ ν) M N

/-- `S_{-M} = -S_M`. -/
@[simp]
theorem schurMultiplierOperator_neg (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (-M) = -schurMultiplierOperator M :=
  map_neg (schurMultiplierAlgHom μ ν) M

/-- `S_{M - N} = S_M - S_N`. -/
@[simp]
theorem schurMultiplierOperator_sub (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (M - N) = schurMultiplierOperator M - schurMultiplierOperator N :=
  map_sub (schurMultiplierAlgHom μ ν) M N

/-- `S_{cM} = c S_M`. -/
@[simp]
theorem schurMultiplierOperator_smul (c : 𝕜) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (c • M) = c • schurMultiplierOperator M :=
  map_smul (schurMultiplierAlgHom μ ν) c M

/-- `S_{MN} = S_M S_N`. -/
@[simp]
theorem schurMultiplierOperator_mul (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierOperator (M * N) = schurMultiplierOperator M ∘L schurMultiplierOperator N :=
  map_mul (schurMultiplierAlgHom μ ν) M N

/-- **Schur multipliers commute**: `S_M S_N = S_N S_M`, since symbols multiply pointwise. -/
theorem commute_schurMultiplierOperator (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    Commute (schurMultiplierOperator M) (schurMultiplierOperator N) := by
  rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← schurMultiplierOperator_mul, ← schurMultiplierOperator_mul, mul_comm]

/-- **The adjoint of `S_M` is `S_{star M}`** for the Hilbert–Schmidt pairing, in kernel form:
`⟪k_{S_M A}, k_B⟫ = ⟪k_A, k_{S_{star M} B}⟫`. -/
theorem inner_kernel_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ⟪SchattenClass.kernel (schurMultiplierOperator M A), SchattenClass.kernel B⟫_𝕜 =
      ⟪SchattenClass.kernel A, SchattenClass.kernel (schurMultiplierOperator (star M) B)⟫_𝕜 := by
  rw [SchattenClass.kernel_schurMultiplierOperator, SchattenClass.kernel_schurMultiplierOperator,
    inner_multiplicationOperator_left]

/-- **The adjoint of `S_M` is `S_{star M}`** for the Hilbert–Schmidt pairing `⟪A, B⟫ = Tr (A† B)`:
`Tr ((S_M A)† B) = Tr (A† S_{star M} B)`. -/
theorem trace_adjoint_schurMultiplierOperator_comp (M : Lp 𝕜 ∞ (μ.prod ν))
    (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (ContinuousLinearMap.adjoint (schurMultiplierOperator M A).toContinuousLinearMap ∘L
        B.toContinuousLinearMap).trace =
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L
        (schurMultiplierOperator (star M) B).toContinuousLinearMap).trace := by
  rw [← SchattenClass.inner_kernel, ← SchattenClass.inner_kernel,
    inner_kernel_schurMultiplierOperator]

/-- **Schur multipliers act entrywise on matrices.** For counting measures,
`⟪δ_i, S_M(A) δ_j⟫ = M(i, j) ⟪δ_i, A δ_j⟫`. -/
theorem SchattenClass.inner_countHilbertBasis_schurMultiplierOperator {ι κ : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Countable κ]
    (M : Lp 𝕜 ∞ ((Measure.count : Measure ι).prod (Measure.count : Measure κ)))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i : ι) (j : κ) :
    ⟪L2.countHilbertBasis 𝕜 ι i,
        (schurMultiplierOperator M A).toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 =
      M (i, j) * ⟪L2.countHilbertBasis 𝕜 ι i,
        A.toContinuousLinearMap (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 := by
  rw [← kernel_apply_eq_inner, ← kernel_apply_eq_inner]
  exact ae_iff_of_countable.1 (kernel_schurMultiplierOperator_ae M A) (i, j) (by simp)

end TauCeti
