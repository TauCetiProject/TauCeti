/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.CauchyPotential
public import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction
import TauCeti.Analysis.PDE.HeatKernel.BoundedContinuous
import TauCeti.Analysis.PDE.HeatKernel.TraceExamples

/-!
# The heat flow of a Hölder datum at positive times

Let `g` be a bounded continuous datum on a finite-dimensional real inner product space `E`, with
values in a Banach space, bounded by `M` and `β`-Hölder with constant `H`, and let `0 ≤ α ≤ 1`.
Its heat flow `u(t) = K_t ⋆ g` (`TauCeti.heatCauchyPotential`) lies in the order-two parabolic
Hölder space `C_b^{2+α,1+α/2}` on every slab `E × [δ, T]` away from the initial time, with a norm
bounded by explicit powers of `δ`.

* Each time slice `u(τ)`, `τ > 0`, lies in `C_b^{2,α}(E)` with
  `‖u(τ)‖ ≤ M + C H (τ^((β - 1) / 2) + τ^((β - 2) / 2) + τ^((β - 2 - α) / 2))`
  (`TauCeti.exists_ckHolderSpace_heatCauchyPotential`).
* On the slab `E × [δ, T]`, `0 < δ < T`, the flow is an element `v` of `C_b^{2+α,1+α/2}` with
  `‖v‖ ≤ C (M + H (δ^((β - 1) / 2) + δ^((β - 2) / 2) + δ^((β - 2 - α) / 2)))`, where `C` depends
  only on `α`, `β` and the dimension (`TauCeti.exists_parabolicC2HolderSpace_heatCauchyPotential`).

For merely bounded data, `β = 0` and `H = 2 M`, the dominant power for small `δ` is
`δ^(-(1 + α/2))`, matching the weight `δ^(1 + α/2)` of the positive-time Schauder estimate
`TauCeti.ParabolicC2HolderSpace.exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL`.
For a Lipschitz datum, `β = 1`, it is `δ^(-(1 + α) / 2)`.

## The Lipschitz datum `min ‖x‖ 1`

For `g(x) = min ‖x‖ 1`, which is `1`-Lipschitz and bounded by `1`, the restriction `v` of the flow
to `E × [δ, T]` has `‖v‖ ≤ C δ^(-(1 + α) / 2)`
(`TauCeti.exists_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one`), so the weighted norm
`δ^(1 + α/2) ‖v‖` is at most `C √δ` and tends to `0`
(`TauCeti.exists_rpow_mul_norm_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one_le`).
On a nontrivial space these rates are attained: for small `δ` the parabolic Hölder seminorm
of the Hessian is `[D²v]_{α,par} ≥ c δ^(-(1 + α) / 2)`
(`TauCeti.exists_le_nnHolderNorm_spatialSecondFDerivL_heatCauchyPotential_min_norm_one`), since
already the Hessian of the time slice `u(δ)` has no smaller Hölder constant
(`TauCeti.exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one`), and so
`δ^(1 + α/2) ‖v‖ ≥ c √δ`
(`TauCeti.exists_le_rpow_mul_norm_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one`). The
weight `δ^(1 + α/2)` therefore leaves exactly the factor `√δ` for this datum.

## The argument

The derivative bounds at a fixed time are those of the heat kernel against the weight `‖z‖^β`
(`TauCeti.exists_norm_iteratedFDeriv_heatCauchyPotential_le`), and interpolating the second and
third derivatives at the parabolic scale `√τ` makes the Hessian `α`-Hölder
(`TauCeti.exists_holderWith_iteratedFDeriv_two_heatCauchyPotential`). On the slab, by the semigroup
law (`TauCeti.heatCauchyPotentialBCF_add`), the flow from `g` is the flow from the slice
`u(δ / 2) ∈ C_b^{2,α}` started at time `δ / 2`. That is the Cauchy potential
`TauCeti.heatCauchyPotentialL` of `u(δ / 2)` on `E × [δ / 2, T - δ / 2]`, moved forward in time by
two time reversals (`TauCeti.exists_parabolicC2HolderSpace_heatCauchyPotential_sub`), whose norm is
at most `(1 + dim E) (1 + M_α) ‖u(δ / 2)‖`.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, Chapter 3 (the heat semigroup in spaces of bounded Hölder functions).
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 1.
-/

public section

noncomputable section

namespace TauCeti

open BoundedContinuousFunction MeasureTheory Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ContDiff Convolution BoundedContinuousFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The time slices in `C_b^{2,α}` -/

/-- **The heat flow of a Hölder datum lies in `C_b^{2,α}` at positive times.** For a bounded
`β`-Hölder datum `g` with constants `M` and `H`, and `α ≤ 1`, the time slice `u(τ) = K_τ ⋆ g` at
`τ > 0` is an element of `C_b^{2,α}(E)` with
`‖u(τ)‖_{C^{2,α}} ≤ M + C H (τ^((β - 1) / 2) + τ^((β - 2) / 2) + τ^((β - 2 - α) / 2))`,
with `C` depending only on `α`, `β` and the dimension. -/
theorem exists_ckHolderSpace_heatCauchyPotential (α β : ℝ≥0) (hα : α ≤ 1) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {τ : ℝ}, 0 < τ → ∃ G : CkHolderSpace 2 α E F, ⇑G = heatCauchyPotential g τ ∧
        ‖G‖ ≤ M + C * H * (τ ^ (((β : ℝ) - 1) / 2) + τ ^ (((β : ℝ) - 2) / 2) +
          τ ^ (((β : ℝ) - 2 - α) / 2)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_iteratedFDeriv_heatCauchyPotential_le (E := E) (F := F) β
    one_ne_zero
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_iteratedFDeriv_heatCauchyPotential_le (E := E) (F := F) β
    two_ne_zero
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_holderWith_iteratedFDeriv_two_heatCauchyPotential (E := E) (F := F) α β hα
  refine ⟨C₁ + C₂ + C₃, by positivity, fun {g M H} hM hH {τ} hτ => ?_⟩
  have hM' : ∀ᵐ y, ‖g y‖ ≤ M := ae_of_all _ hM
  have hu := contDiff_heatCauchyPotential hM' hτ
  have h₀ (x : E) : ‖iteratedFDeriv ℝ 0 (heatCauchyPotential g τ) x‖ ≤ M := by
    rw [norm_iteratedFDeriv_zero]
    exact norm_heatCauchyPotential_le hM τ x
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (heatCauchyPotential g τ) x‖ ≤ C := by
    intro i hi
    interval_cases i
    · exact ⟨M, h₀⟩
    · exact ⟨_, h₁ hM' hH hτ⟩
    · exact ⟨_, h₂ hM' hH hτ⟩
  set G : CkHolderSpace 2 α E F :=
    CkHolderSpace.ofContDiff _ (hu.of_le (WithTop.coe_le_coe.2 le_top)) hbdd
      (h₃ hM' hH hτ).memHolder
  have hG : ⇑G = heatCauchyPotential g τ := CkHolderSpace.coe_ofContDiff _ _ _ _
  refine ⟨G, hG, ?_⟩
  -- Bound the three supremum norms and the Hölder seminorm of the Hessian separately.
  have hfield (i : Fin 3) {b : ℝ} (hb : 0 ≤ b)
      (h : ∀ x, ‖iteratedFDeriv ℝ i (heatCauchyPotential g τ) x‖ ≤ b) :
      ‖G.iteratedFDeriv i‖ ≤ b :=
    (BoundedContinuousFunction.norm_le hb).2 fun x => by
      rw [← CkHolderSpace.iteratedFDeriv_eq, hG]
      exact h x
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hH₀ : 0 ≤ (H : ℝ) := H.coe_nonneg
  set e₁ : ℝ := τ ^ (((β : ℝ) - 1) / 2)
  set e₂ : ℝ := τ ^ (((β : ℝ) - 2) / 2)
  set e₃ : ℝ := τ ^ (((β : ℝ) - 2 - α) / 2)
  have he₁ : 0 ≤ e₁ := by positivity
  have he₂ : 0 ≤ e₂ := by positivity
  have he₃ : 0 ≤ e₃ := by positivity
  have hS₀ := hfield 0 hM₀ h₀
  have hS₁ := hfield 1 (by positivity) (h₁ hM' hH hτ)
  have hS₂ := hfield 2 (by positivity) (h₂ hM' hH hτ)
  have hS₃ : (nnHolderNorm α (iteratedFDeriv ℝ 2 ⇑G) : ℝ) ≤ C₃ * H * e₃ := by
    rw [hG]
    exact (NNReal.coe_le_coe.2 (h₃ hM' hH hτ).nnholderNorm_le).trans_eq
      (Real.coe_toNNReal _ (by positivity))
  rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
  push_cast at hS₁ hS₂
  nlinarith [mul_nonneg (mul_nonneg hC₂ hH₀) he₁, mul_nonneg (mul_nonneg hC₃ hH₀) he₁,
    mul_nonneg (mul_nonneg hC₁ hH₀) he₂, mul_nonneg (mul_nonneg hC₃ hH₀) he₂,
    mul_nonneg (mul_nonneg hC₁ hH₀) he₃, mul_nonneg (mul_nonneg hC₂ hH₀) he₃]

/-! ### The heat flow on a slab away from the initial time -/

/-- **The Cauchy potential started at time `s`.** For `G ∈ C_b^{2,α}(E)` and `s ≤ δ < T`, the
map `(x, t) ↦ (K_{t - s} ⋆ G)(x)` on the slab `E × [δ, T]` is an element `v` of
`C_b^{2+α,1+α/2}(E × [δ, T])` with `‖v‖ ≤ (1 + dim E) (1 + M_α) ‖G‖`, where
`M_α = ∫ ‖y‖^α K_1(y) dy` is `TauCeti.heatKernelMoment`. It is the Cauchy potential
`TauCeti.heatCauchyPotentialL` on `E × [δ - s, T - s]`, moved forward in time by `s`. -/
theorem exists_parabolicC2HolderSpace_heatCauchyPotential_sub {α : ℝ≥0}
    (G : CkHolderSpace 2 α E F) {s δ T : ℝ} (hsδ : s ≤ δ) (hδT : δ < T) :
    ∃ v : ParabolicC2HolderSpace α E F hδT,
      (∀ p, v p = heatCauchyPotential G ((p : ParabolicSpaceTime E).time - s)
        (p : ParabolicSpaceTime E).space) ∧
      ‖v‖ ≤ (1 + Module.finrank ℝ E) * (1 + heatKernelMoment E α) * ‖G‖ := by
  have hab : δ - s < T - s := by linarith
  have ha : 0 ≤ δ - s := by linarith
  -- Two time reversals, about `T + δ - s` and about `T + δ`, move the slab `E × [δ - s, T - s]`
  -- forward by `s` onto `E × [δ, T]`.
  refine ⟨timeReverseLIE (T + δ) (a := δ) (b := T) (by ring) (by ring)
    (timeReverseLIE (T + δ - s) (a := δ - s) (b := T - s) (by ring) (by ring)
      (heatCauchyPotentialL hab ha G)), fun p => ?_, ?_⟩
  · simp only [timeReverseLIE_apply, heatCauchyPotentialL_apply, coe_slabTimeReverse,
      space_timeReverse, time_timeReverse]
    congr 1
    ring
  · -- `le_of_opNorm_le` uses `SeminormedAddCommGroup.toNorm`, while the goal uses
    -- `NormedAddCommGroup.toNorm`; `ParabolicC2HolderSpace`'s instance body is private across
    -- `module`, so `convert ... using 1` identifies the two norm projections.
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    convert (heatCauchyPotentialL hab ha).le_of_opNorm_le
      (norm_heatCauchyPotentialL_le hab ha) G using 1

/-- **The heat flow of a Hölder datum on `E × [δ, T]`.** For a bounded continuous `β`-Hölder datum
`g` with constants `M` and `H`, `α ≤ 1` and `0 < δ < T`, the heat flow `u(t) = K_t ⋆ g` restricted
to the slab `E × [δ, T]` is an element `v` of the order-two parabolic Hölder space
`C_b^{2+α,1+α/2}(E × [δ, T])` with

`‖v‖ ≤ C (M + H (δ^((β - 1) / 2) + δ^((β - 2) / 2) + δ^((β - 2 - α) / 2)))`,

with `C` depending only on `α`, `β` and the dimension, not on `T`. -/
theorem exists_parabolicC2HolderSpace_heatCauchyPotential [CompleteSpace F] (α β : ℝ≥0)
    (hα : α ≤ 1) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, Continuous g → (∀ y, ‖g y‖ ≤ M) →
      HolderWith H β g → ∀ {δ T : ℝ} (_ : 0 < δ) (hδT : δ < T),
        ∃ v : ParabolicC2HolderSpace α E F hδT,
          (∀ p, v p = heatCauchyPotential g (p : ParabolicSpaceTime E).time
            (p : ParabolicSpaceTime E).space) ∧
          ‖v‖ ≤ C * (M + H * (δ ^ (((β : ℝ) - 1) / 2) + δ ^ (((β : ℝ) - 2) / 2) +
            δ ^ (((β : ℝ) - 2 - α) / 2))) := by
  obtain ⟨C₀, hC₀, hG⟩ := exists_ckHolderSpace_heatCauchyPotential (E := E) (F := F) α β hα
  set e₁ : ℝ := ((β : ℝ) - 1) / 2
  set e₂ : ℝ := ((β : ℝ) - 2) / 2
  set e₃ : ℝ := ((β : ℝ) - 2 - α) / 2
  -- Passing from the slice at `δ / 2` to `δ` costs the factor `2 ^ (-e)` in each power.
  set c : ℝ := (2 : ℝ) ^ (-e₁) + (2 : ℝ) ^ (-e₂) + (2 : ℝ) ^ (-e₃)
  set K : ℝ := (1 + Module.finrank ℝ E) * (1 + heatKernelMoment E α)
  refine ⟨K * (1 + C₀ * c), by positivity, fun {g M H} hg hM hH {δ T} hδ hδT => ?_⟩
  -- The flow from the slice `G = u(δ / 2) ∈ C_b^{2,α}`, started at time `δ / 2`.
  obtain ⟨G, hGc, hGn⟩ := hG hM hH (half_pos hδ)
  obtain ⟨v, hv, hvn⟩ := exists_parabolicC2HolderSpace_heatCauchyPotential_sub G
    (half_lt_self hδ).le hδT
  refine ⟨v, fun p => ?_, hvn.trans ?_⟩
  · -- It is the flow from `g` by the semigroup law.
    set g' : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup g hg M hM
    have hfun : ⇑(heatCauchyPotentialBCF (δ / 2) g') = heatCauchyPotential g (δ / 2) :=
      funext fun y ↦ heatCauchyPotentialBCF_apply _ _ _
    have h := DFunLike.congr_fun (ContinuousLinearMap.ext_iff.1
      (heatCauchyPotentialBCF_add (E := E) (F := F) (s := (p : ParabolicSpaceTime E).time - δ / 2)
        (by linarith [(mem_slab.1 p.property).1]) (half_pos hδ).le) g')
      (p : ParabolicSpaceTime E).space
    rw [ContinuousLinearMap.comp_apply, heatCauchyPotentialBCF_apply, heatCauchyPotentialBCF_apply,
      hfun, sub_add_cancel, coe_ofNormedAddCommGroup] at h
    rw [hv, hGc, h]
  · have h2 (e : ℝ) : 0 ≤ (2 : ℝ) ^ (-e) := Real.rpow_nonneg zero_le_two _
    have hhalf (e : ℝ) : (δ / 2) ^ e = (2 : ℝ) ^ (-e) * δ ^ e := by
      rw [Real.div_rpow hδ.le zero_le_two, Real.rpow_neg zero_le_two]; ring
    set S : ℝ := δ ^ e₁ + δ ^ e₂ + δ ^ e₃
    have hS : (δ / 2) ^ e₁ + (δ / 2) ^ e₂ + (δ / 2) ^ e₃ ≤ c * S := by
      rw [hhalf, hhalf, hhalf]
      calc (2 : ℝ) ^ (-e₁) * δ ^ e₁ + (2 : ℝ) ^ (-e₂) * δ ^ e₂ + (2 : ℝ) ^ (-e₃) * δ ^ e₃
          ≤ c * δ ^ e₁ + c * δ ^ e₂ + c * δ ^ e₃ := by
            gcongr
            · linarith [h2 e₂, h2 e₃]
            · linarith [h2 e₁, h2 e₃]
            · linarith [h2 e₁, h2 e₂]
        _ = c * S := by ring
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    calc K * ‖G‖ ≤ K * (M + C₀ * H * ((δ / 2) ^ e₁ + (δ / 2) ^ e₂ + (δ / 2) ^ e₃)) := by gcongr
      _ ≤ K * (M + C₀ * H * (c * S)) := by gcongr
      _ ≤ K * (M + C₀ * H * (c * S)) + (K * C₀ * c * M + K * H * S) :=
        le_add_of_nonneg_right (by positivity)
      _ = K * (1 + C₀ * c) * (M + H * S) := by ring

/-! ### The Lipschitz datum `min ‖x‖ 1` -/

section MinNormOne

/-- **The heat flow of `min ‖x‖ 1` on `E × [δ, T]`.** For `α ≤ 1` and a horizon `T`, there is a
constant `C` such that for every `0 < δ < T` the heat flow `u(t) = K_t ⋆ min ‖·‖ 1` restricted to
`E × [δ, T]` is an element `v` of `C_b^{2+α,1+α/2}(E × [δ, T])` with
`‖v‖ ≤ C δ^(-(1 + α) / 2)`. -/
theorem exists_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one (α : ℝ≥0) (hα : α ≤ 1)
    (T : ℝ) :
    ∃ C ≥ 0, ∀ {δ : ℝ} (_ : 0 < δ) (hδT : δ < T), ∃ v : ParabolicC2HolderSpace α E ℝ hδT,
      (∀ p, v p = heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) (p : ParabolicSpaceTime E).time
        (p : ParabolicSpaceTime E).space) ∧
      ‖v‖ ≤ C * δ ^ (-(1 + (α : ℝ)) / 2) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_parabolicC2HolderSpace_heatCauchyPotential (E := E) (F := ℝ) α 1 hα
  refine ⟨C₀ * (2 * |T| ^ ((1 + (α : ℝ)) / 2) + |T| ^ ((α : ℝ) / 2) + 1), by positivity,
    fun {δ} hδ hδT => ?_⟩
  obtain ⟨v, hv, hn⟩ := h (continuous_norm.min continuous_const) norm_min_norm_one_le
    holderWith_min_norm_one hδ hδT
  refine ⟨v, hv, hn.trans ?_⟩
  push_cast
  rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num,
    show ((1 : ℝ) - 2) / 2 = -(1 / 2) by norm_num,
    show ((1 : ℝ) - 2 - α) / 2 = -(1 + (α : ℝ)) / 2 by ring, Real.rpow_zero, one_mul]
  -- Every power of `δ` on the right is at most a power of `|T|` times `δ^(-(1 + α) / 2)`.
  set D : ℝ := δ ^ (-(1 + (α : ℝ)) / 2)
  have hT : δ ≤ |T| := hδT.le.trans (le_abs_self T)
  have k₁ : δ ^ ((1 + (α : ℝ)) / 2) * D = 1 := by
    rw [← Real.rpow_add hδ]; ring_nf; exact Real.rpow_zero δ
  have k₂ : δ ^ (-(1 / 2 : ℝ)) = δ ^ ((α : ℝ) / 2) * D := by
    rw [← Real.rpow_add hδ]; ring_nf
  have m₁ : δ ^ ((1 + (α : ℝ)) / 2) ≤ |T| ^ ((1 + (α : ℝ)) / 2) :=
    Real.rpow_le_rpow hδ.le hT (by positivity)
  have m₂ : δ ^ ((α : ℝ) / 2) ≤ |T| ^ ((α : ℝ) / 2) := Real.rpow_le_rpow hδ.le hT (by positivity)
  calc C₀ * (1 + (1 + δ ^ (-(1 / 2 : ℝ)) + D))
      = C₀ * (2 * (δ ^ ((1 + (α : ℝ)) / 2) * D) + δ ^ ((α : ℝ) / 2) * D + D) := by
        rw [k₁, k₂]; ring
    _ ≤ C₀ * (2 * (|T| ^ ((1 + (α : ℝ)) / 2) * D) + |T| ^ ((α : ℝ) / 2) * D + D) := by
        gcongr
    _ = C₀ * (2 * |T| ^ ((1 + (α : ℝ)) / 2) + |T| ^ ((α : ℝ) / 2) + 1) * D := by ring

/-- **The weighted norm of the heat flow of `min ‖x‖ 1` vanishes as `δ → 0`.** With the weight
`δ^(1 + α/2)` of the positive-time Schauder estimate, the restriction `v` of the heat flow of
`min ‖x‖ 1` to `E × [δ, T]` satisfies `δ^(1 + α/2) ‖v‖ ≤ C √δ` for `0 < δ < T`. -/
theorem exists_rpow_mul_norm_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one_le
    (α : ℝ≥0) (hα : α ≤ 1) (T : ℝ) :
    ∃ C ≥ 0, ∀ {δ : ℝ} (_ : 0 < δ) (hδT : δ < T), ∃ v : ParabolicC2HolderSpace α E ℝ hδT,
      (∀ p, v p = heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) (p : ParabolicSpaceTime E).time
        (p : ParabolicSpaceTime E).space) ∧
      δ ^ (1 + (α : ℝ) / 2) * ‖v‖ ≤ C * √δ := by
  obtain ⟨C, hC, h⟩ :=
    exists_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one (E := E) α hα T
  refine ⟨C, hC, fun {δ} hδ hδT => ?_⟩
  obtain ⟨v, hv, hn⟩ := h hδ hδT
  refine ⟨v, hv, ?_⟩
  calc δ ^ (1 + (α : ℝ) / 2) * ‖v‖ ≤ δ ^ (1 + (α : ℝ) / 2) * (C * δ ^ (-(1 + (α : ℝ)) / 2)) := by
        gcongr
    _ = C * (δ ^ (1 + (α : ℝ) / 2) * δ ^ (-(1 + (α : ℝ)) / 2)) := by ring
    _ = C * √δ := by
        rw [← Real.rpow_add hδ, Real.sqrt_eq_rpow]; ring_nf

/-- **The Hessian seminorm of the heat flow of `min ‖x‖ 1` on `E × [δ, T]` is at least of order
`δ^(-(1 + α)/2)`.** On a nontrivial space, for small `δ > 0` and every `T > δ`, the restriction `v`
of the heat flow of `min ‖x‖ 1` to `E × [δ, T]` has parabolic `α`-Hölder seminorm of its spatial
Hessian `[D²v]_{α,par} ≥ c δ^(-(1 + α)/2)`. Together with
`TauCeti.exists_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one`, which bounds the whole
norm `‖v‖` by `C δ^(-(1 + α)/2)`, for `α ≤ 1` this seminorm is of order exactly
`δ^(-(1 + α)/2)`. -/
theorem exists_le_nnHolderNorm_spatialSecondFDerivL_heatCauchyPotential_min_norm_one
    [Nontrivial E] (α : ℝ≥0) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ {δ T : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ (hδT : δ < T)
      (v : ParabolicC2HolderSpace α E ℝ hδT),
      (∀ p, v p = heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) (p : ParabolicSpaceTime E).time
        (p : ParabolicSpaceTime E).space) →
      c * δ ^ (-(1 + (α : ℝ)) / 2) ≤
        nnHolderNorm α ((spatialSecondFDerivL v).toBoundedContinuousFunction : _ → _) := by
  obtain ⟨c, hc, t₀, ht₀, h⟩ :=
    exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one (E := E) α
  refine ⟨c, hc, t₀, ht₀, fun {δ T} hδ hδ₀ hδT v hv => h hδ hδ₀ ?_⟩
  -- The spatial slice of `v` at the time `δ` is the heat flow at time `δ`.
  set t : Icc δ T := ⟨δ, left_mem_Icc.2 hδT.le⟩
  have hslice : (fun x ↦ v (slabMk x t)) = heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) δ :=
    funext fun x ↦ by rw [hv, time_slabMk, space_slabMk]
  simpa only [hslice] using v.holderWith_iteratedFDeriv_two_spatialSlice t

/-- **The weighted norm of the heat flow of `min ‖x‖ 1` is at least of order `√δ`.** On a
nontrivial space, for small `δ > 0` and every `T > δ`, the restriction `v` of the heat flow of
`min ‖x‖ 1` to `E × [δ, T]` satisfies `δ^(1 + α/2) ‖v‖ ≥ c √δ`. Together with
`TauCeti.exists_rpow_mul_norm_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one_le`, for
`α ≤ 1` the weighted norm is bounded above and below by multiples of `√δ`. -/
theorem exists_le_rpow_mul_norm_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one
    [Nontrivial E] (α : ℝ≥0) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ {δ T : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ (hδT : δ < T)
      (v : ParabolicC2HolderSpace α E ℝ hδT),
      (∀ p, v p = heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) (p : ParabolicSpaceTime E).time
        (p : ParabolicSpaceTime E).space) →
      c * √δ ≤ δ ^ (1 + (α : ℝ) / 2) * ‖v‖ := by
  obtain ⟨c, hc, δ₀, hδ₀, h⟩ :=
    exists_le_nnHolderNorm_spatialSecondFDerivL_heatCauchyPotential_min_norm_one (E := E) α
  refine ⟨c, hc, δ₀, hδ₀, fun {δ T} hδ hδδ₀ hδT v hv => ?_⟩
  -- The Hessian seminorm is one of the terms of the norm.
  have hle : (nnHolderNorm α ((spatialSecondFDerivL v).toBoundedContinuousFunction : _ → _) : ℝ)
      ≤ ‖v‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
      norm_nonneg (spatialSecondFDerivL v).toBoundedContinuousFunction,
      norm_nonneg (timeDerivL v).toBoundedContinuousFunction,
      (nnHolderNorm α ((timeDerivL v).toBoundedContinuousFunction : _ → _)).coe_nonneg]
  have hw : δ ^ (1 + (α : ℝ) / 2) * δ ^ (-(1 + (α : ℝ)) / 2) = √δ := by
    rw [← Real.rpow_add hδ, Real.sqrt_eq_rpow]; ring_nf
  calc c * √δ = δ ^ (1 + (α : ℝ) / 2) * (c * δ ^ (-(1 + (α : ℝ)) / 2)) := by
        rw [← hw]; ring
    _ ≤ δ ^ (1 + (α : ℝ) / 2) * ‖v‖ := by
        gcongr
        exact (h hδ hδδ₀ hδT v hv).trans hle

end MinNormOne

end TauCeti
