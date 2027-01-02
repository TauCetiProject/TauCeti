/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# Integral operators of functions

A bounded operator `T : L²(ν) → L²(μ)` is the *integral operator of a function*
`k : α × β → 𝕜` (`TauCeti.IsKernelOperatorL2 T k`) when `(T g)(x) = ∫ k(x, y) g(y) dν(y)` for
`μ`-almost every `x` and every `g ∈ L²(ν)`. The integral is a Bochner integral, which is `0`
wherever the integrand is not integrable; the predicate is meant for square-integrable `k`, for
which the integrand is integrable for almost every `x` (`TauCeti.ae_integrable_kernel_mul`).
The suffix `L2`, as in `TauCeti.integralOperatorL2`, distinguishes this predicate on `L²` from
integral operators on other function spaces, such as spaces of continuous functions.

For `k ∈ L²(μ ⊗ ν)` the predicate holds exactly for `T = T_k`, the operator
`TauCeti.integralOperatorL2 μ ν k`, by the integral formula and the uniqueness of the operator
with given values.

## Main declarations

* `TauCeti.IsKernelOperatorL2 T k`: `T` is the integral operator of `k`.
* `TauCeti.isKernelOperatorL2_zero`, `TauCeti.IsKernelOperatorL2.smul`,
  `TauCeti.IsKernelOperatorL2.neg`, `TauCeti.IsKernelOperatorL2.add`: the predicate is compatible
  with the linear operations, the last for square-integrable functions.
* `TauCeti.isKernelOperatorL2_integralOperatorL2_toLp_comp`: the composition of the integral
  operators of two square-integrable functions, with the composed kernel.
* `TauCeti.IsKernelOperatorL2.congr_kernel`: the predicate depends on `k` only up to
  `μ ⊗ ν`-null sets.
* `TauCeti.IsKernelOperatorL2.unique`: an operator is determined by a function of which it is the
  integral operator.
* `TauCeti.isKernelOperatorL2_iff_of_memLp`: for square-integrable `k`, `T` is the integral
  operator of `k` exactly when `T = T_k`.
* `TauCeti.IsKernelOperatorL2.ae_eq_of_memLp`: a square-integrable function of which `T` is the
  integral operator is unique up to null sets.
* `TauCeti.isKernelOperatorL2_zero_indicator_diagonal`: when `ν` vanishes on singletons the
  indicator of the diagonal is null, so a definition accepting it as the kernel of the identity
  would produce the zero operator.

The identification of these operators with the Hilbert–Schmidt operators is in
`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.HilbertSchmidt`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Theorem VI.23.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, 2014, §6.3.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-- A bounded operator `T : L²(ν) → L²(μ)` is the **integral operator of the function** `k` when
`(T g)(x) = ∫ k(x, y) g(y) dν(y)` for `μ`-almost every `x` and every `g ∈ L²(ν)`. The integral is
a Bochner integral, so the predicate is meant for square-integrable `k`. -/
def IsKernelOperatorL2 (T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (k : α × β → 𝕜) : Prop :=
  ∀ g : Lp 𝕜 2 ν, T g =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * g y ∂ν

theorem isKernelOperatorL2_def {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜} :
    IsKernelOperatorL2 T k ↔ ∀ g : Lp 𝕜 2 ν, T g =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * g y ∂ν :=
  Iff.rfl

/-- **Uniqueness of the operator.** Two integral operators of the same function are equal. -/
theorem IsKernelOperatorL2.unique {T S : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜}
    (hT : IsKernelOperatorL2 T k) (hS : IsKernelOperatorL2 S k) : T = S :=
  ContinuousLinearMap.ext fun g ↦ Lp.ext ((hT g).trans (hS g).symm)

/-- The zero operator is the integral operator of the zero function. -/
@[simp]
theorem isKernelOperatorL2_zero : IsKernelOperatorL2 (0 : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) 0 := by
  intro g
  filter_upwards [Lp.coeFn_zero 𝕜 2 μ] with x hx
  rw [zero_apply, hx]
  simp

/-- `c • T` is the integral operator of `c • k` when `T` is the integral operator of `k`. -/
theorem IsKernelOperatorL2.smul {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜} (c : 𝕜)
    (h : IsKernelOperatorL2 T k) : IsKernelOperatorL2 (c • T) (c • k) := by
  intro g
  rw [smul_apply]
  filter_upwards [Lp.coeFn_smul c (T g), h g] with x hx hx'
  rw [hx, Pi.smul_apply, hx', smul_eq_mul, ← integral_const_mul]
  simp [mul_assoc]

/-- `-T` is the integral operator of `-k` when `T` is the integral operator of `k`. -/
theorem IsKernelOperatorL2.neg {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜}
    (h : IsKernelOperatorL2 T k) : IsKernelOperatorL2 (-T) (-k) := by
  rw [← neg_one_smul 𝕜 T, ← neg_one_smul 𝕜 k]
  exact h.smul (-1)

section SFinite

variable [SFinite ν]

/-- Being an integral operator of `k` depends on `k` only up to `μ ⊗ ν`-null sets. -/
theorem IsKernelOperatorL2.congr_kernel {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k k' : α × β → 𝕜}
    (h : IsKernelOperatorL2 T k) (hkk' : k =ᵐ[μ.prod ν] k') : IsKernelOperatorL2 T k' := by
  intro g
  filter_upwards [h g, Measure.ae_ae_of_ae_prod hkk'] with x hx hx'
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hx'] with y hy
  rw [hy]

theorem isKernelOperatorL2_congr_kernel {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k k' : α × β → 𝕜}
    (hkk' : k =ᵐ[μ.prod ν] k') : IsKernelOperatorL2 T k ↔ IsKernelOperatorL2 T k' :=
  ⟨fun h ↦ h.congr_kernel hkk', fun h ↦ h.congr_kernel hkk'.symm⟩

/-- `T_K` is the integral operator of `K`: the integral formula. -/
theorem isKernelOperatorL2_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    IsKernelOperatorL2 (integralOperatorL2 μ ν K) K :=
  coeFn_integralOperatorL2 K

/-- For a kernel `K ∈ L²(μ ⊗ ν)`, `T` is the integral operator of `K` exactly when `T = T_K`. -/
theorem isKernelOperatorL2_iff_eq_integralOperatorL2 {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ}
    {K : Lp 𝕜 2 (μ.prod ν)} : IsKernelOperatorL2 T K ↔ T = integralOperatorL2 μ ν K :=
  ⟨fun h ↦ h.unique (isKernelOperatorL2_integralOperatorL2 K),
    fun h ↦ h ▸ isKernelOperatorL2_integralOperatorL2 K⟩

/-- For a square-integrable function `k`, `T` is the integral operator of `k` exactly when it is
the integral operator `T_k` of the class of `k`. -/
theorem isKernelOperatorL2_iff_of_memLp {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜}
    (hk : MemLp k 2 (μ.prod ν)) : IsKernelOperatorL2 T k ↔ T = integralOperatorL2 μ ν (hk.toLp k) :=
  (isKernelOperatorL2_congr_kernel hk.coeFn_toLp.symm).trans
    isKernelOperatorL2_iff_eq_integralOperatorL2

/-- A square-integrable function has an integral operator, `T_k`. -/
theorem isKernelOperatorL2_integralOperatorL2_toLp {k : α × β → 𝕜} (hk : MemLp k 2 (μ.prod ν)) :
    IsKernelOperatorL2 (integralOperatorL2 μ ν (hk.toLp k)) k :=
  (isKernelOperatorL2_iff_of_memLp hk).2 rfl

section Composition

variable {γ : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ} [SFinite ρ]

/-- The composition theorem below when the first space is a point. -/
private theorem isKernelOperatorL2_integralOperatorL2_toLp_comp_unit {k : Unit × β → 𝕜}
    {l : β × γ → 𝕜} (hk : MemLp k 2 ((Measure.dirac ()).prod ν)) (hl : MemLp l 2 (ν.prod ρ)) :
    IsKernelOperatorL2
      (integralOperatorL2 (Measure.dirac ()) ν (hk.toLp k) ∘L integralOperatorL2 ν ρ (hl.toLp l))
      fun p ↦ ∫ y, k (p.1, y) * l (y, p.2) ∂ν := by
  rw [← integralOperatorL2_compKernel]
  refine (isKernelOperatorL2_integralOperatorL2 _).congr_kernel ((coeFn_compKernel _ _).trans ?_)
  have h₁ := Measure.quasiMeasurePreserving_fst (μ := Measure.dirac ()) (ν := ρ) |>.ae
    (Measure.ae_ae_of_ae_prod hk.coeFn_toLp)
  have h₂ := Measure.quasiMeasurePreserving_snd (μ := Measure.dirac ()) (ν := ρ) |>.ae
    (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hl.coeFn_toLp))
  filter_upwards [h₁, h₂] with p hp hp'
  refine integral_congr_ae ?_
  filter_upwards [hp, hp'] with y hy hy'
  rw [Prod.swap_prod_mk] at hy'
  rw [hy, hy']

/-- **Composition.** For square-integrable functions `k` and `l` with integral operators `T_k` and
`T_l`, the composition `T_k ∘ T_l` is the integral operator of
`(x, z) ↦ ∫ k (x, y) * l (y, z) dν(y)`. -/
theorem isKernelOperatorL2_integralOperatorL2_toLp_comp {k : α × β → 𝕜} {l : β × γ → 𝕜}
    (hk : MemLp k 2 (μ.prod ν)) (hl : MemLp l 2 (ν.prod ρ)) :
    IsKernelOperatorL2 (integralOperatorL2 μ ν (hk.toLp k) ∘L integralOperatorL2 ν ρ (hl.toLp l))
      fun p ↦ ∫ y, k (p.1, y) * l (y, p.2) ∂ν := by
  intro g
  filter_upwards [isKernelOperatorL2_integralOperatorL2_toLp hk
    (integralOperatorL2 ν ρ (hl.toLp l) g), hk.ae_memLp_prod_right] with x hx hkx
  -- For fixed `x`, the section `k (x, ·)` is a square-integrable kernel over a one-point space.
  have hkx' : MemLp (fun p : Unit × β ↦ k (x, p.2)) 2 ((Measure.dirac ()).prod ν) :=
    hkx.comp_measurePreserving measurePreserving_snd
  have h₁ := isKernelOperatorL2_integralOperatorL2_toLp_comp_unit hkx' hl g
  have h₂ := isKernelOperatorL2_integralOperatorL2_toLp hkx'
    (integralOperatorL2 ν ρ (hl.toLp l) g)
  simp only [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure] at h₁ h₂
  rw [ContinuousLinearMap.comp_apply, hx, ← h₂, ← h₁, ContinuousLinearMap.comp_apply]

end Composition

/-- `T + S` is the integral operator of `k + k'` when `T` and `S` are the integral operators of
the square-integrable functions `k` and `k'`. -/
theorem IsKernelOperatorL2.add {T S : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k k' : α × β → 𝕜}
    (hT : IsKernelOperatorL2 T k) (hS : IsKernelOperatorL2 S k') (hk : MemLp k 2 (μ.prod ν))
    (hk' : MemLp k' 2 (μ.prod ν)) : IsKernelOperatorL2 (T + S) (k + k') := by
  rw [isKernelOperatorL2_iff_of_memLp hk] at hT
  rw [isKernelOperatorL2_iff_of_memLp hk'] at hS
  rw [isKernelOperatorL2_iff_of_memLp (hk.add hk'), MemLp.toLp_add, map_add, hT, hS]

end SFinite

section SigmaFinite

variable [SigmaFinite μ] [SigmaFinite ν]

/-- **Uniqueness of the kernel.** Two square-integrable functions with the same integral
operator agree `μ ⊗ ν`-almost everywhere. -/
theorem IsKernelOperatorL2.ae_eq_of_memLp {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k k' : α × β → 𝕜}
    (h : IsKernelOperatorL2 T k) (h' : IsKernelOperatorL2 T k') (hk : MemLp k 2 (μ.prod ν))
    (hk' : MemLp k' 2 (μ.prod ν)) : k =ᵐ[μ.prod ν] k' := by
  have heq : hk.toLp k = hk'.toLp k' := integralOperatorL2_injective
    (((isKernelOperatorL2_iff_of_memLp hk).1 h).symm.trans
      ((isKernelOperatorL2_iff_of_memLp hk').1 h'))
  exact (MemLp.toLp_eq_toLp_iff hk hk').1 heq

end SigmaFinite

/-- **The indicator of the diagonal has zero integral operator.** When `ν` vanishes on
singletons, the indicator of the diagonal vanishes almost everywhere, so the zero operator is its
integral operator. Consequently, by `IsKernelOperatorL2.unique`, the diagonal indicator is not a
kernel of the identity of `L²(ν)` unless `L²(ν) = 0`. -/
theorem isKernelOperatorL2_zero_indicator_diagonal [MeasurableEq α] {ν : Measure α} [SFinite ν]
    [NullSingletonClass ν] :
    IsKernelOperatorL2 (0 : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) ((Set.diagonal α).indicator 1) := by
  refine isKernelOperatorL2_zero.congr_kernel ?_
  filter_upwards [Measure.ae_fst_ne_snd_prod μ ν] with p hp
  simp [Set.indicator_of_notMem fun h : p ∈ Set.diagonal α ↦ hp h]

end TauCeti
