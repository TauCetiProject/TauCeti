/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Weyl.Kernel
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic
import TauCeti.Analysis.InnerProductSpace.L2.Star

/-!
# Weyl quantization and Hilbert–Schmidt Plancherel

The Weyl operator of an L² symbol is the integral operator of its midpoint kernel.
Testing against elementary kernels gives the weak Wigner pairing and identifies the
unitary correspondence with the Hilbert–Schmidt class. In particular Wigner symbols
give rank-one operators.

See Luef–Skrettingland, *Convolutions for localization operators*, §§2.6.1–2.6.3,
pp. 7–8. Here inner products are linear in the second argument, so both pairings
in the weak formula have the arguments reversed relative to the paper.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

open InnerProductSpace SchattenClass

/-- The weak Weyl formula, with the test signal first in the Wigner distribution. -/
def IsWeyl (a : K) (T : H →L[ℂ] H) : Prop :=
  ∀ k f, ⟪k, T f⟫_ℂ = ⟪wignerL2 k f, a⟫_ℂ

theorem isWeyl_iff {a : K} {T : H →L[ℂ] H} :
    IsWeyl a T ↔ ∀ k f, ⟪k, T f⟫_ℂ = ⟪wignerL2 k f, a⟫_ℂ := Iff.rfl

/-- The weak pairing determines the operator on all of L². -/
theorem IsWeyl.unique {a : K} {S T : H →L[ℂ] H} (hS : IsWeyl a S) (hT : IsWeyl a T) :
    S = T := by
  ext f : 1
  exact ext_inner_left ℂ fun k ↦ (hS k f).trans (hT k f).symm

/-- Weyl quantization as a bounded complex-linear map of the symbol. -/
def weyl : K →L[ℂ] H →L[ℂ] H :=
  integralOperatorL2 volume volume ∘L weylKernel.toLinearIsometry.toContinuousLinearMap

theorem weyl_apply (a : K) : weyl a = integralOperatorL2 volume volume (weylKernel a) :=
  (rfl)

/-- The Weyl operator acts by integration against its L² kernel. -/
theorem isKernelOperatorL2_weyl (a : K) : IsKernelOperatorL2 (weyl a) (weylKernel a) := by
  rw [weyl_apply]
  exact isKernelOperatorL2_integralOperatorL2 _

/-- The weak Weyl formula for arbitrary square-integrable symbols and signals. -/
theorem inner_weyl (a : K) (k f : H) : ⟪k, weyl a f⟫_ℂ = ⟪wignerL2 k f, a⟫_ℂ := by
  rw [weyl_apply, inner_integralOperatorL2, ← weylKernel_wignerL2,
    LinearIsometryEquiv.inner_map_map]

theorem isWeyl_weyl (a : K) : IsWeyl a (weyl a) := inner_weyl a

theorem isWeyl_iff_eq_weyl {a : K} {T : H →L[ℂ] H} : IsWeyl a T ↔ T = weyl a :=
  ⟨fun h ↦ h.unique (isWeyl_weyl a), fun h ↦ h.symm ▸ isWeyl_weyl a⟩

/-- Every square-integrable symbol has a unique bounded Weyl operator. -/
theorem exists_weyl (a : K) : ∃! T : H →L[ℂ] H, IsWeyl a T :=
  ⟨weyl a, isWeyl_weyl a, fun _ h ↦ isWeyl_iff_eq_weyl.mp h⟩

/-- The operator norm of a Weyl operator is at most the L² norm of its symbol. -/
theorem norm_weyl_le (a : K) : ‖weyl a‖ ≤ ‖a‖ := by
  rw [weyl_apply]
  exact (norm_integralOperatorL2_apply_le _).trans_eq (weylKernel.norm_map a)

/-- The scalar integral in the weak formula converges absolutely. -/
theorem integrable_mul_wigner (a : K) (f k : H) :
    Integrable fun z ↦ a z * wigner f k z :=
  (Lp.memLp a).integrable_mul (memLp_wigner f k)

/-- In the integral formula there is no conjugation on the symbol. -/
theorem inner_weyl_eq_integral (a : K) (k f : H) :
    ⟪k, weyl a f⟫_ℂ = ∫ z, a z * wigner f k z := by
  rw [inner_weyl, ← star_wignerL2, Lp.inner_star_eq_integral_mul]
  exact integral_congr_ae ((coeFn_wignerL2 f k).mono fun z hz ↦ by simp only [hz, mul_comm])

/-- Conjugating a symbol takes the adjoint of its Weyl operator. -/
@[simp] theorem adjoint_weyl (a : K) : (weyl a).adjoint = weyl (star a) := by
  ext f : 1
  refine ext_inner_left ℂ fun k ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_weyl, inner_weyl,
    ← star_wignerL2 f k, Lp.inner_star_star, inner_conj_symm]

/-- Quantizing a cross-Wigner distribution gives the rank-one operator with output
vector in the first slot and analysis vector in the second. -/
@[simp] theorem weyl_wignerL2 (u v : H) : weyl (wignerL2 u v) = rankOne ℂ u v := by
  rw [weyl_apply, weylKernel_wignerL2, integralOperatorL2_prodMul_star]

/-- Hilbert–Schmidt Plancherel for Weyl quantization. -/
def weylUnitary : K ≃ₗᵢ[ℂ] SchattenClass ℂ 2 H H :=
  weylKernel.trans (kernelUnitary ℂ volume volume)

@[simp] theorem toContinuousLinearMap_weylUnitary (a : K) :
    (weylUnitary a).toContinuousLinearMap = weyl a := by
  rw [weylUnitary, LinearIsometryEquiv.trans_apply, kernelUnitary_apply,
    toContinuousLinearMap_integralOperatorL2S2, weyl_apply]

/-- Weyl quantization is injective: a square-integrable symbol is determined by its operator. -/
theorem weyl_injective : Function.Injective (weyl (E := E)) := fun a b hab ↦
  weylUnitary.injective <| OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
    simpa only [toContinuousLinearMap_weylUnitary] using hab

@[simp] theorem weyl_inj {a b : K} : weyl a = weyl b ↔ a = b := weyl_injective.eq_iff

@[simp] theorem kernel_weylUnitary (a : K) : kernel (weylUnitary a) = weylKernel a := by
  rw [weylUnitary, LinearIsometryEquiv.trans_apply, kernelUnitary_apply,
    kernel_integralOperatorL2S2]

/-- Every Hilbert–Schmidt operator has a unique square-integrable Weyl symbol. -/
theorem existsUnique_isWeyl (T : SchattenClass ℂ 2 H H) :
    ∃! a : K, IsWeyl a T.toContinuousLinearMap := by
  obtain ⟨a, rfl⟩ := weylUnitary.surjective T
  simp only [toContinuousLinearMap_weylUnitary, isWeyl_iff_eq_weyl]
  refine ⟨a, rfl, fun b hb ↦ weylUnitary.injective ?_⟩
  apply OperatorGauge.Carrier.toContinuousLinearMap_injective
  simp [hb]

end TauCeti.TimeFrequencyAnalysis
