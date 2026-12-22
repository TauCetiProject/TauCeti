/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.QuotientSchurBound
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Schur bounds for Bessel functions

Let `G` be a group with a measure `μ` and a second measure `μq`, standing for the measure of a
quotient read on a fundamental domain. A function `W : G → E` satisfies **Schur's inequality**
with constant `D` (`TauCeti.SchurLe μ μq W D`) if, for every integrable `φ` on `G`,
`∫⁻ ‖∫ φ(y) W(γ y) dμ(y)‖² dμq(γ) ≤ D · ∫⁻ |φ|² dμ`, with lower Lebesgue integrals outside. The
inner Bochner integral is `0` at every `γ` where `y ↦ φ(y) • W(γ y)` is not `μ`-integrable, and
the predicate does not make `γ ↦ ∫ φ(y) W(γ y) dμ(y)` measurable.

On the unitary group `G` of the split form of `diag(1_κ, -N)`, a function `W` has a **Schur bound**
`(B, D)` for the type `π` (`TauCeti.HasSchurBound`) if it is the first member `V []` of a family
`V w` of continuous Bessel functions of type `π`, indexed by words `w` in pairs of basis indices,
such that the derivative of `V w` along a curve with logarithmic derivative `X` is
`∑ X a c • V ((a, c) :: w)`, and every `V w` with `|w| ≤ 2 (ϱ + 1)²` satisfies Schur's inequality
with constant `B ^ (2 |w|) · D`. Only the words of length at most `2 (ϱ + 1)²` carry bounds; a
derivative of `W` along a right translation in the direction `X` is a combination of the `V w`
with coefficients the entries of `X`, so its bound also involves those coefficients.

## Main definitions

* `TauCeti.SchurLe μ μq W D`: Schur's inequality with constant `D`.
* `TauCeti.HasSchurBound ϱ N μ μq π W B D`: `W` has the Schur bound `(B, D)`.

## Main results

* `TauCeti.SchurLe.mono`: Schur's inequality persists for a larger constant.
* `TauCeti.HasSchurBound.isBesselFunction`, `TauCeti.HasSchurBound.continuous`: a function with a
  Schur bound is a continuous Bessel function.
* `TauCeti.HasSchurBound.schurLe`: it satisfies Schur's inequality with constant `D`.
* `TauCeti.HasSchurBound.mono`: a Schur bound `(B, D)` is a Schur bound `(B', D')` for `|B| ≤ |B'|`
  and `D ≤ D'`.
* `TauCeti.schurLe_def`, `TauCeti.hasSchurBound_def`: the defining formulas.
* `TauCeti.schurLe_zero`, `TauCeti.hasSchurBound_zero`: the zero function satisfies both.
* `TauCeti.IsBesselFunction.hasSchurBound_of_isIdempotentKernel`: a Bessel function reproduced by
  an idempotent kernel `ψ`, equipped with integrable right-derivative kernels `X w` whose `L²`
  norms are controlled by `B ^ (2 |w|) · ‖ψ 1‖`, has the Schur bound
  `(B, ‖ψ 1‖⁻¹ · ∫⁻ ‖F‖ₑ² ∂(ν.cutoffMeasure μ))`.

## Implementation notes

The source fixes the quotient measure of `U \ G`; here it is any measure `μq`, so that the cutoff
measures `ν.cutoffMeasure μ` used for Bessel functions in
`TauCeti.IsBesselFunction.integral_inner_basis_mul_inner_eq_ite` can be used. `TauCeti.SchurLe`
involves no Bessel structure and is stated for any group, as the hypothesis of a Schur bound.

## References

* Adapted from `New.SchurLe` and `New.RealPlace.HasSchurBound` in
  `grh/src/New/Spanning/Bessel/Basic.lean` ([Basic][short-proof]) and
  `New.IsBesselFunction.hasSchurBound_of_convolve_eq` in
  `grh/src/New/Spanning/Bessel/SchurBound.lean` ([SchurBound][short-proof-schur]) of
  lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC). There the values lie in `ℂ^I`,
  `N = 1`, the quotient measure is fixed, the idempotent kernel is the discrete-series kernel
  `deg · c_λ`, and the type takes values in unitary matrices; here the values lie in any complex
  normed (or inner product) space, `μ`, `μq`, `ψ`, and the derivative kernels `X` are parameters,
  and the type takes values in linear isometries.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
[short-proof-schur]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/SchurBound.lean
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

section SchurLe

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Schur's inequality** with constant `D`: for every `μ`-integrable `φ` on `G`, the lower
Lebesgue integral `∫⁻ ‖∫ φ(y) W(γ y) dμ(y)‖² dμq(γ)` is at most `D · ∫⁻ |φ|² dμ`. The inner
Bochner integral is `0` at every `γ` where `y ↦ φ(y) • W(γ y)` is not `μ`-integrable, and the
predicate does not make `γ ↦ ∫ φ(y) W(γ y) dμ(y)` measurable. If `E` is not complete, every
Bochner integral in `E` is `0` and the inequality holds for every `W`. -/
def SchurLe (μ μq : Measure G) (W : G → E) (D : ℝ≥0∞) : Prop :=
  ∀ φ : G → ℂ, Integrable φ μ →
    ∫⁻ γ, ‖∫ y, φ y • W (γ * y) ∂μ‖ₑ ^ 2 ∂μq ≤ D * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ

variable {μ μq : Measure G} {W : G → E} {D D' : ℝ≥0∞}

/-- The defining formula of `TauCeti.SchurLe`. -/
theorem schurLe_def : SchurLe μ μq W D ↔ ∀ φ : G → ℂ, Integrable φ μ →
    ∫⁻ γ, ‖∫ y, φ y • W (γ * y) ∂μ‖ₑ ^ 2 ∂μq ≤ D * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ :=
  Iff.rfl

/-- Schur's inequality persists for a larger constant. -/
theorem SchurLe.mono (h : SchurLe μ μq W D) (hD : D ≤ D') : SchurLe μ μq W D' :=
  fun φ hφ ↦ (h φ hφ).trans (by gcongr)

/-- The zero function satisfies Schur's inequality with every constant. -/
@[simp]
theorem schurLe_zero : SchurLe μ μq (0 : G → E) D := fun φ _ ↦ by simp

end SchurLe

section HasSchurBound

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (ϱ N) in
/-- `W` has the **Schur bound** `(B, D)` for the type `π`: there is a family `V w` of continuous
functions, `w` a word in pairs of basis indices, with `V [] = W`, such that for every word `w`
* `V w` is a Bessel function of type `π`;
* along every curve `γ` with `γ'(t) = γ(t) X`, the derivative of `V w ∘ γ` at `t` is
  `∑ a, ∑ c, X a c • V ((a, c) :: w) (γ t)`;
* if `|w| ≤ 2 (ϱ + 1)²`, then `V w` satisfies Schur's inequality with constant `B ^ (2 |w|) · D`.
-/
def HasSchurBound [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) (B : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ V : List (BesselIndex ϱ κ × BesselIndex ϱ κ) →
      C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), E),
    W = V [] ∧
    ∀ w : List (BesselIndex ϱ κ × BesselIndex ϱ κ),
      IsBesselFunction ϱ N π (V w) ∧
      (∀ (γ : ℝ → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
        (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (t : ℝ),
        HasDerivAt (fun s ↦ ((γ s : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
          (((γ t : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * X) t →
        HasDerivAt (V w ∘ γ) (∑ a, ∑ c, X a c • V ((a, c) :: w) (γ t)) t) ∧
      (w.length ≤ 2 * (ϱ + 1) ^ 2 →
        SchurLe μ μq (V w) (ENNReal.ofReal (B ^ (2 * w.length)) * D))

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
  {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E} {B B' : ℝ} {D D' : ℝ≥0∞}

/-- The defining formula of `TauCeti.HasSchurBound`. -/
theorem hasSchurBound_def : HasSchurBound ϱ N μ μq π W B D ↔
    ∃ V : List (BesselIndex ϱ κ × BesselIndex ϱ κ) →
        C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), E),
      W = V [] ∧
      ∀ w : List (BesselIndex ϱ κ × BesselIndex ϱ κ),
        IsBesselFunction ϱ N π (V w) ∧
        (∀ (γ : ℝ → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
          (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (t : ℝ),
          HasDerivAt (fun s ↦ ((γ s : GL (BesselIndex ϱ κ) ℂ) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
            (((γ t : GL (BesselIndex ϱ κ) ℂ) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * X) t →
          HasDerivAt (V w ∘ γ) (∑ a, ∑ c, X a c • V ((a, c) :: w) (γ t)) t) ∧
        (w.length ≤ 2 * (ϱ + 1) ^ 2 →
          SchurLe μ μq (V w) (ENNReal.ofReal (B ^ (2 * w.length)) * D)) :=
  Iff.rfl

/-- The zero function has every Schur bound: take the zero family. -/
@[simp]
theorem hasSchurBound_zero :
    HasSchurBound ϱ N μ μq π (0 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) B D :=
  ⟨fun _ ↦ 0, rfl, fun _ ↦ ⟨IsBesselFunction.zero, fun _ _ _ _ ↦ by simp, fun _ ↦ schurLe_zero⟩⟩

namespace HasSchurBound

/-- A function with a Schur bound is a Bessel function. -/
@[grind →]
theorem isBesselFunction (h : HasSchurBound ϱ N μ μq π W B D) : IsBesselFunction ϱ N π W := by
  obtain ⟨V, rfl, hV⟩ := h
  exact (hV []).1

/-- A function with a Schur bound is continuous. -/
@[grind →]
theorem continuous (h : HasSchurBound ϱ N μ μq π W B D) : Continuous W := by
  obtain ⟨V, rfl, -⟩ := h
  exact (V []).continuous

/-- A function with a Schur bound `(B, D)` satisfies Schur's inequality with constant `D`. -/
@[grind →]
theorem schurLe (h : HasSchurBound ϱ N μ μq π W B D) : SchurLe μ μq W D := by
  obtain ⟨V, rfl, hV⟩ := h
  simpa using (hV []).2.2 (Nat.zero_le _)

/-- A Schur bound `(B, D)` is also a Schur bound `(B', D')` for `|B| ≤ |B'|` and `D ≤ D'`. -/
theorem mono (h : HasSchurBound ϱ N μ μq π W B D) (hB : |B| ≤ |B'|) (hD : D ≤ D') :
    HasSchurBound ϱ N μ μq π W B' D' := by
  obtain ⟨V, hW, hV⟩ := h
  refine ⟨V, hW, fun w ↦ ⟨(hV w).1, (hV w).2.1, fun hw ↦ ((hV w).2.2 hw).mono ?_⟩⟩
  -- the exponent is even, so `B ^ (2 |w|) = |B| ^ (2 |w|)`, and likewise for `B'`
  rw [← (even_two_mul w.length).pow_abs B, ← (even_two_mul w.length).pow_abs B']
  gcongr

end HasSchurBound

/-- **Schur's bound for a Bessel function fixed by an idempotent kernel.** Let `ψ` be an idempotent
kernel for a left- and inversion-invariant locally finite inner-regular measure `μ` on
`G = U(splitGram ϱ (middleGram N))`, and let `ν` be an s-finite inversion-invariant measure on
`besselU ϱ (middleGram N)` with an orbit cutoff. Let `F` be a Bessel function of type `π` into a
complex inner product space `E`, integrable for `ν.cutoffMeasure μ` and reproduced by `ψ`. Given
integrable kernels `X w` with `X [] = ψ`, `ψ ⋆ X w = X w`,
`(∫ ‖X w‖² ∂μ) / ‖ψ 1‖ ≤ B ^ (2 * w.length)` for `w.length ≤ 2 * (ϱ + 1) ^ 2`, and whose right
convolutions with `F` satisfy the right-derivative chain rule, `F` has the Schur bound
`(B, ‖ψ 1‖⁻¹ · ∫⁻ ‖F‖ₑ² ∂(ν.cutoffMeasure μ))`. -/
theorem IsBesselFunction.hasSchurBound_of_isIdempotentKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
    [MeasurableInv (besselU ϱ (middleGram (κ := κ) N))]
    [MeasurableSMul₂ (besselU ϱ (middleGram (κ := κ) N))
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {ν : Measure (besselU ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsInvInvariant]
    [HasOrbitCutoff ν (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop]
    {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {F : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}
    (hF : IsBesselFunction ϱ N π F) (hFν : Integrable F (ν.cutoffMeasure μ))
    {ψ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ}
    (hψ : IsIdempotentKernel ψ μ)
    (hFψ : ∀ y, ∫ a, ψ a⁻¹ • F (y * a) ∂μ = F y)
    {X : List (BesselIndex ϱ κ × BesselIndex ϱ κ) →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ}
    (hX_nil : X [] = ψ) (hX_int : ∀ w, Integrable (X w) μ)
    (hX_conv : ∀ w, w.length ≤ 2 * (ϱ + 1) ^ 2 → ∀ y, ∫ a, X w a⁻¹ * ψ (y * a) ∂μ = X w y)
    {B : ℝ}
    (hX_norm : ∀ w, w.length ≤ 2 * (ϱ + 1) ^ 2 →
      (∫ g, ‖X w g‖ ^ 2 ∂μ) / ‖ψ 1‖ ≤ B ^ (2 * w.length))
    (hX_deriv : ∀ (w : List (BesselIndex ϱ κ × BesselIndex ϱ κ))
      (γ : ℝ → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
      (Z : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (t : ℝ),
      HasDerivAt (fun s ↦ ((γ s : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
        (((γ t : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * Z) t →
      HasDerivAt ((fun y ↦ ∫ a, X w a⁻¹ • F (y * a) ∂μ) ∘ γ)
        (∑ a, ∑ c, Z a c • ∫ u, X ((a, c) :: w) u⁻¹ • F (γ t * u) ∂μ) t) :
    HasSchurBound ϱ N μ (ν.cutoffMeasure μ) π F B
      (ENNReal.ofReal ‖ψ 1‖⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν.cutoffMeasure μ) := by
  by_cases hE : CompleteSpace E
  swap
  · have hF0 : F = 0 := funext fun y ↦ (hFψ y).symm.trans (integral_of_not_completeSpace hE)
    rw [hF0]
    exact hasSchurBound_zero
  obtain ⟨C, hC⟩ := hF.exists_norm_le
  have hFtop : MemLp F ∞ μ :=
    memLp_top_of_bound hF.stronglyMeasurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  refine ⟨fun w ↦ ⟨fun y ↦ ∫ a, X w a⁻¹ • F (y * a) ∂μ,
      continuous_integral_smul_apply_mul (hX_int w).comp_inv hFtop⟩,
    funext fun y ↦ by simp [hX_nil, hFψ],
    fun w ↦ ⟨hF.integral_smul_apply_mul (hX_int w).comp_inv, hX_deriv w, fun hw φ hφ ↦ ?_⟩⟩
  have hle := hψ.lintegral_cutoffMeasure_eNorm_sq_le (ρ := ν)
    (c := fun n ↦ (besselPhase n : ℂ)) (fun n ↦ Circle.norm_coe _)
    hF.stronglyMeasurable hFν hF.apply_smul hC hFψ (hX_int w) (hX_conv w hw) hφ
  exact hle.trans (by gcongr; exact hX_norm w hw)

end HasSchurBound

end TauCeti
