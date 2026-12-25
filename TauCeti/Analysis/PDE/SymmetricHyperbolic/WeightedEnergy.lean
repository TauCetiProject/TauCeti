/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Energy
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lens
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.FundamentalDomain
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Data.Matrix.DotProduct
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted energies of symmetric hyperbolic systems

Let `L W = A⁰ ∂ₜW + Σⱼ Aʲ ∂ⱼW + B W` be a linear symmetric hyperbolic system on `[t₁, t₂] × ℝⁿ`,
periodic under a discrete group `Λ` of translations of `ℝⁿ`, and let `χ ≥ 0` be a lens function: a
Lipschitz `Λ`-periodic weight whose positive set is relatively compact modulo `Λ`. The *weighted
energy* of a `Λ`-periodic field `W` is

    E_χ(t) = ∫_F χ ⟪A⁰W, W⟫ dx,

where `F` is a fundamental domain of `Λ`. The weight is *characteristic-monotone* when
`σ(dχ) = ∂ₜχ A⁰ + Σⱼ ∂ⱼχ Aʲ` is negative semidefinite at almost every point of `{χ > 0}`. Then
`E_χ` grows at most exponentially when `|L W| ≤ C₁ |W|`, so that `W` vanishes on `{χ > 0}` if it
vanishes on `{χ(t₁, ·) > 0}`. This is the localised form of the energy method; it gives local
uniqueness for quasilinear systems.

The coefficients and `W` need only be regular near the closure of `{χ > 0}`: they are assumed `C¹`
within the slab at each point of that closure, which means that they are `C¹` on a relatively open
neighbourhood of it. Regularity on `{χ > 0}` alone would not make the energy finite.

## Main declarations

* `TauCeti.IsLensFunction.ae_differentiableAt`: a lens function is differentiable at almost every
  point of its slab.
* `TauCeti.IsLensFunction.setIntegral_mul_sub_eq`: integration by parts over `[t₁, t₂] × F` against
  a lens function, for a scalar flux.
* `TauCeti.SymmetricHyperbolic.LinearSystem.IsCharacteristicMonotone`: characteristic-monotone
  weights.
* `TauCeti.SymmetricHyperbolic.LinearSystem.IsSymmetricHyperbolicOnLens`: the conditions on the
  coefficients.
* `TauCeti.SymmetricHyperbolic.LinearSystem.weightedEnergy`: the energy `E_χ`. It is finite and
  Lipschitz in time (`IsSymmetricHyperbolicOnLens.integrableOn_weightedEnergy`,
  `IsSymmetricHyperbolicOnLens.exists_lipschitzOnWith_weightedEnergy`).
* `IsSymmetricHyperbolicOnLens.weightedEnergy_sub_eq`: the weighted energy identity.
* `IsSymmetricHyperbolicOnLens.weightedEnergy_le_exp_mul` and
  `IsSymmetricHyperbolicOnLens.exists_weightedEnergy_le_exp_mul`: the bound
  `E_χ(t) ≤ exp(C (t - t₁)) E_χ(t₁)`, with an explicit constant and with a constant which depends
  only on the coefficients, the weight and `C₁`.
* `IsSymmetricHyperbolicOnLens.eq_zero_of_eq_zero_base`: vanishing on the base of the lens implies
  vanishing on the lens.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1, the energy method, whose localised form is proved
  here.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace TauCeti

variable {E : Type*}

/-! ### Integration by parts against a lens function -/

section Divergence

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : AddSubgroup E} {t₁ t₂ : ℝ}
  {φ : ℝ × E → ℝ}

namespace IsLensFunction

/-- At an interior time, where a nonnegative function `φ` is differentiable, the product rule holds
for `φ p` in every direction as soon as `p` is `C¹` within the slab at the points of the closure of
the lens. -/
private theorem lineDeriv_mul_eq (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    {q : ℝ × E} (hq : q.1 ∈ Ioo t₁ t₂) (hd : DifferentiableAt ℝ φ q) (w : ℝ × E) :
    lineDeriv ℝ (fun r ↦ φ r * p r) q w = φ q * fderiv ℝ p q w + fderiv ℝ φ q w * p q := by
  have hnhds : Icc t₁ t₂ ×ˢ univ ∈ 𝓝 q := prod_mem_nhds (Icc_mem_nhds hq.1 hq.2) univ_mem
  by_cases hqL : q ∈ closure (lens t₁ t₂ φ)
  · have hpd := ((hp q hqL).contDiffAt hnhds).differentiableAt one_ne_zero
    rw [(hd.fun_mul hpd).lineDeriv_eq_fderiv, fderiv_fun_mul hd hpd]
    simp [mul_comm]
  · have h0 : φ =ᶠ[𝓝 q] 0 := by
      simpa only [nhdsWithin_eq_nhds.2 hnhds] using
        eventuallyEq_zero_of_notMem_closure_lens hφ0 hqL
    have h1 : (fun r ↦ φ r * p r) =ᶠ[𝓝 q] fun _ ↦ 0 := h0.mono fun r hr ↦ by simp [hr]
    rw [h1.lineDeriv_eq, h0.fderiv_eq, h0.eq_of_nhds]
    simp [lineDeriv]

/-- At each time, the product of a nonnegative lens function and a function which is periodic on the
lens and `C¹` within the slab at the points of the closure of the lens is continuous in space. -/
theorem continuous_mul [ProperSpace E] (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    Continuous fun x ↦ φ (t, x) * p (t, x) := by
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith_mul hφ0 hp hper
  exact continuousOn_univ.1 (hC.continuousOn.comp (Continuous.prodMk_right t).continuousOn
    fun x _ ↦ ⟨ht, mem_univ x⟩)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- A lens function is differentiable at almost every point of its slab. -/
theorem ae_differentiableAt (hφ : IsLensFunction Λ t₁ t₂ φ) :
    ∀ᵐ q ∂(volume : Measure ℝ).prod μ, q.1 ∈ Icc t₁ t₂ → DifferentiableAt ℝ φ q := by
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
  filter_upwards [hC.ae_differentiableWithinAt_of_mem (μ := (volume : Measure ℝ).prod μ),
    ((convex_Icc t₁ t₂).prod (convex_univ (E := E))).ae_mem_interior] with q hq hqi hqt
  have hqs : q ∈ Icc t₁ t₂ ×ˢ (univ : Set E) := ⟨hqt, mem_univ _⟩
  exact (hq hqs).differentiableAt (mem_interior_iff_mem_nhds.1 (hqi hqs))

variable [Countable Λ] {F : Set E}

/-- The product of a nonnegative lens function `φ` and a function `p` which is periodic on the lens
and `C¹` within the slab at the points of the closure of the lens is integrable over a fundamental
domain of the periods at each time. -/
theorem integrableOn_mul (hφ : IsLensFunction Λ t₁ t₂ φ) (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x))
    (hF : IsAddFundamentalDomain Λ F μ) {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    IntegrableOn (fun x ↦ φ (t, x) * p (t, x)) F μ := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  exact hF.integrableOn_of_continuous_of_support_subset hK
    (hφ.continuous_mul hφ0 hp hper ht) (fun ℓ hℓ x ↦ hφ.mul_periodic hφ0 hper ℓ hℓ t ht x)
    fun x hx ↦ hφK t ht (left_ne_zero_of_mul hx)

/-- The integral of `φ p` over a fundamental domain of the periods is a Lipschitz function of time,
for a nonnegative lens function `φ` and a function `p` which is periodic on the lens and `C¹` within
the slab at the points of the closure of the lens. -/
theorem exists_lipschitzOnWith_setIntegral_mul (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) (hF : IsAddFundamentalDomain Λ F μ)
    {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) :
    ∃ C, LipschitzOnWith C (fun t ↦ ∫ x in F, φ (t, x) * p (t, x) ∂μ) (Icc t₁ t₂) := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith_mul hφ0 hp hper
  exact hF.exists_lipschitzOnWith_setIntegral hK hC
    (fun t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx))
    fun t ht ↦ hφ.integrableOn_mul hφ0 hF hp hper ht

/-- **Integration by parts against a lens function.** Let `φ` be a nonnegative lens function on
`[t₁, t₂] × E`, and let `p` and `rᵢ` be functions which are periodic on the lens and `C¹` within the
slab at the points of the closure of the lens. Then, for a fundamental domain `F` of the periods and
vectors `vᵢ` of `E`,
`∫_F (φ p)(t₂) - ∫_F (φ p)(t₁) = ∫ ∫_F (φ (∂ₜp + Σᵢ ∂_{vᵢ} rᵢ) + (∂ₜφ p + Σᵢ ∂_{vᵢ}φ rᵢ))`,
the outer integral over `[t₁, t₂]`. -/
theorem setIntegral_mul_sub_eq {ι : Type*} [Fintype ι] (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) (hF : IsAddFundamentalDomain Λ F μ)
    (h : t₁ ≤ t₂) {p : ℝ × E → ℝ} {r : ι → ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hr : ∀ i, ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 (r i) (Icc t₁ t₂ ×ˢ univ) q)
    (hpper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q)
    (hrper : ∀ i, ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, r i (q.1, q.2 + ℓ) = r i q) (v : ι → E) :
    ∫ x in F, φ (t₂, x) * p (t₂, x) ∂μ - ∫ x in F, φ (t₁, x) * p (t₁, x) ∂μ =
      ∫ t in t₁..t₂, ∫ x in F,
        (φ (t, x) * (fderiv ℝ p (t, x) (1, 0) + ∑ i, fderiv ℝ (r i) (t, x) (0, v i)) +
          (fderiv ℝ φ (t, x) (1, 0) * p (t, x) +
            ∑ i, fderiv ℝ φ (t, x) (0, v i) * r i (t, x))) ∂μ := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith_mul hφ0 hp hpper
  choose D hD using fun i ↦ hφ.exists_lipschitzOnWith_mul hφ0 (hr i) (hrper i)
  rw [hF.setIntegral_sub_eq_integral_divergence h hC hD (hφ.mul_periodic hφ0 hpper)
    (fun i ↦ hφ.mul_periodic hφ0 (hrper i)) hK
    (fun t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx))
    (fun i t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx)) v]
  -- Almost everywhere `φ` is differentiable, and the product rule applies.
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (hφ.ae_differentiableAt (μ := μ)),
    Measure.ae_ne volume t₂] with t ht htne htI
  rw [uIoc_of_le h] at htI
  have htI' : t ∈ Ioo t₁ t₂ := ⟨htI.1, htI.2.lt_of_ne htne⟩
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ht] with x hx
  have hd : DifferentiableAt ℝ φ (t, x) := hx (Ioo_subset_Icc_self htI')
  simp only [lineDeriv_mul_eq hφ0 hp htI' hd, lineDeriv_mul_eq hφ0 (hr _) htI' hd,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

end IsLensFunction

end Divergence

/-! ### Weighted energies of linear symmetric hyperbolic systems -/

namespace SymmetricHyperbolic

variable {n N : ℕ}

namespace LinearSystem

/-- The principal symbol `ζ₀ A⁰(t, x) + Σⱼ ζⱼ Aʲ(t, x)` of a linear system at a point, for a
spacetime covector `ζ`. -/
noncomputable def symbol (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ζ (1, 0) • S.A0 t x + ∑ j, ζ (0, EuclideanSpace.single j 1) • S.A j t x

/-- The defining formula of the principal symbol. -/
theorem symbol_def (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    S.symbol t x ζ = ζ (1, 0) • S.A0 t x + ∑ j, ζ (0, EuclideanSpace.single j 1) • S.A j t x := by
  rw [symbol]

/-- The quadratic form of the principal symbol. -/
theorem dotProduct_symbol_mulVec (S : LinearSystem n N) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ S.symbol t x ζ *ᵥ ξ = ζ (1, 0) * (ξ ⬝ᵥ S.A0 t x *ᵥ ξ) +
      ∑ j, ζ (0, EuclideanSpace.single j 1) * (ξ ⬝ᵥ S.A j t x *ᵥ ξ) := by
  simp [symbol_def, add_mulVec, smul_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
    dotProduct_smul]

/-- A weight `χ` on the slab `[t₁, t₂] × ℝⁿ` is *characteristic-monotone* for a linear system when
`σ(dχ) = ∂ₜχ A⁰ + Σⱼ ∂ⱼχ Aʲ` is negative semidefinite at almost every point of the slab at which
`χ` is positive. At a point where `χ` is not differentiable `dχ` is read as `0`, and the condition
holds trivially; for a Lipschitz weight these points form a null set. -/
def IsCharacteristicMonotone (S : LinearSystem n N) (t₁ t₂ : ℝ)
    (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ᵐ q, q ∈ lens t₁ t₂ χ → (-S.symbol q.1 q.2 (fderiv ℝ χ q)).PosSemidef

/-- The definition of a characteristic-monotone weight. -/
theorem isCharacteristicMonotone_iff (S : LinearSystem n N) (t₁ t₂ : ℝ)
    (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    S.IsCharacteristicMonotone t₁ t₂ χ ↔
      ∀ᵐ q, q ∈ lens t₁ t₂ χ → (-S.symbol q.1 q.2 (fderiv ℝ χ q)).PosSemidef := Iff.rfl

/-- A characteristic-monotone weight remains so on a shorter time interval. -/
theorem IsCharacteristicMonotone.mono {S : LinearSystem n N} {s₁ s₂ t₁ t₂ : ℝ}
    {χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hχ : S.IsCharacteristicMonotone t₁ t₂ χ)
    (h : Icc s₁ s₂ ⊆ Icc t₁ t₂) : S.IsCharacteristicMonotone s₁ s₂ χ :=
  Eventually.mono hχ fun _ hq hqs ↦ hq (lens_mono h hqs)

/-- The coefficients of a linear system are admissible for the weighted energy with weight `χ` on
`[t₁, t₂] × ℝⁿ`, with periods `Λ` and lower bound `λ₀ > 0`: on the lens `{χ > 0}` the principal
coefficients are symmetric, `A⁰ ≥ λ₀`, and all coefficients are periodic; at the points of the
closure of the lens the principal coefficients are `C¹` within the slab, that is, they are `C¹` on
a relatively open neighbourhood of the closure, and `B` is continuous within the slab. Nothing is
required away from the closure of the lens. -/
structure IsSymmetricHyperbolicOnLens (S : LinearSystem n N)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (t₁ t₂ : ℝ)
    (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (lowerBound : ℝ) : Prop where
  /-- The lower bound is positive. -/
  lowerBound_pos : 0 < lowerBound
  /-- The time coefficient is symmetric on the lens. -/
  isSymm_A0 : ∀ q ∈ lens t₁ t₂ χ, (S.A0 q.1 q.2).IsSymm
  /-- The space coefficients are symmetric on the lens. -/
  isSymm_A : ∀ j, ∀ q ∈ lens t₁ t₂ χ, (S.A j q.1 q.2).IsSymm
  /-- The time coefficient is bounded below on the lens. -/
  lowerBound_le : ∀ q ∈ lens t₁ t₂ χ, ∀ ξ : Fin N → ℝ,
    lowerBound * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ S.A0 q.1 q.2 *ᵥ ξ
  /-- The time coefficient is `C¹` near the closure of the lens. -/
  contDiffWithinAt_A0 : ∀ q ∈ closure (lens t₁ t₂ χ),
    ContDiffWithinAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
      (Icc t₁ t₂ ×ˢ univ) q
  /-- The space coefficients are `C¹` near the closure of the lens. -/
  contDiffWithinAt_A : ∀ j, ∀ q ∈ closure (lens t₁ t₂ χ),
    ContDiffWithinAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
      (Icc t₁ t₂ ×ˢ univ) q
  /-- The zeroth-order coefficient is continuous near the closure of the lens. -/
  continuousWithinAt_B : ∀ q ∈ closure (lens t₁ t₂ χ),
    ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
      (Icc t₁ t₂ ×ˢ univ) q
  /-- The time coefficient is periodic on the lens. -/
  periodic_A0 : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, S.A0 q.1 (q.2 + ℓ) = S.A0 q.1 q.2
  /-- The space coefficients are periodic on the lens. -/
  periodic_A : ∀ j, ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, S.A j q.1 (q.2 + ℓ) = S.A j q.1 q.2
  /-- The zeroth-order coefficient is periodic on the lens. -/
  periodic_B : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, S.B q.1 (q.2 + ℓ) = S.B q.1 q.2

/-- A symmetric hyperbolic system whose coefficients are periodic, with `C¹` principal coefficients
and continuous zeroth-order coefficient, has admissible coefficients for every weight. -/
theorem IsSymmetricHyperbolic.isSymmetricHyperbolicOnLens {S : LinearSystem n N}
    {lowerBound : ℝ} (hS : S.IsSymmetricHyperbolic lowerBound)
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hA0per : ∀ ℓ ∈ Λ, ∀ t, Function.Periodic (S.A0 t) ℓ)
    (hAper : ∀ j, ∀ ℓ ∈ Λ, ∀ t, Function.Periodic (S.A j t) ℓ)
    (hBper : ∀ ℓ ∈ Λ, ∀ t, Function.Periodic (S.B t) ℓ) (t₁ t₂ : ℝ)
    (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound :=
  have h := (S.isSymmetricHyperbolic_iff lowerBound).1 hS
  { lowerBound_pos := h.1
    isSymm_A0 := fun q _ ↦ (h.2 q.1 q.2).1
    isSymm_A := fun j q _ ↦ (h.2 q.1 q.2).2.1 j
    lowerBound_le := fun q _ ↦ (h.2 q.1 q.2).2.2
    contDiffWithinAt_A0 := fun _ _ ↦ hA0.contDiffWithinAt
    contDiffWithinAt_A := fun j _ _ ↦ (hA j).contDiffWithinAt
    continuousWithinAt_B := fun _ _ ↦ hB.continuousWithinAt
    periodic_A0 := fun ℓ hℓ q _ ↦ hA0per ℓ hℓ q.1 q.2
    periodic_A := fun j ℓ hℓ q _ ↦ hAper j ℓ hℓ q.1 q.2
    periodic_B := fun ℓ hℓ q _ ↦ hBper ℓ hℓ q.1 q.2 }

/-- Admissible coefficients remain so on a shorter time interval. -/
theorem IsSymmetricHyperbolicOnLens.mono {S : LinearSystem n N}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {s₁ s₂ t₁ t₂ : ℝ}
    {χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {lowerBound : ℝ}
    (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound) (h : Icc s₁ s₂ ⊆ Icc t₁ t₂) :
    S.IsSymmetricHyperbolicOnLens Λ s₁ s₂ χ lowerBound where
  lowerBound_pos := hS.lowerBound_pos
  isSymm_A0 q hq := hS.isSymm_A0 q (lens_mono h hq)
  isSymm_A j q hq := hS.isSymm_A j q (lens_mono h hq)
  lowerBound_le q hq := hS.lowerBound_le q (lens_mono h hq)
  contDiffWithinAt_A0 q hq :=
    (hS.contDiffWithinAt_A0 q (closure_mono (lens_mono h) hq)).mono (prod_mono_left h)
  contDiffWithinAt_A j q hq :=
    (hS.contDiffWithinAt_A j q (closure_mono (lens_mono h) hq)).mono (prod_mono_left h)
  continuousWithinAt_B q hq :=
    (hS.continuousWithinAt_B q (closure_mono (lens_mono h) hq)).mono (prod_mono_left h)
  periodic_A0 ℓ hℓ q hq := hS.periodic_A0 ℓ hℓ q (lens_mono h hq)
  periodic_A j ℓ hℓ q hq := hS.periodic_A j ℓ hℓ q (lens_mono h hq)
  periodic_B ℓ hℓ q hq := hS.periodic_B ℓ hℓ q (lens_mono h hq)

/-- The *weighted energy* `E_χ(t) = ∫_F χ ⟪A⁰W, W⟫ dx` of a field `W` at the time `t`, for a weight
`χ` and a set `F` of `ℝⁿ`, in the applications a fundamental domain of the periods. -/
noncomputable def weightedEnergy (S : LinearSystem n N) (F : Set (EuclideanSpace ℝ (Fin n)))
    (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (W : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x in F, χ (t, x) * (W t x ⬝ᵥ S.A0 t x *ᵥ W t x)

/-- The defining formula of the weighted energy. -/
theorem weightedEnergy_def (S : LinearSystem n N) (F : Set (EuclideanSpace ℝ (Fin n)))
    (χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (W : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (t : ℝ) :
    S.weightedEnergy F χ W t = ∫ x in F, χ (t, x) * (W t x ⬝ᵥ S.A0 t x *ᵥ W t x) := by
  rw [weightedEnergy]

namespace IsSymmetricHyperbolicOnLens

variable {S : LinearSystem n N} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {t₁ t₂ t : ℝ}
  {χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {lowerBound : ℝ}
  {W : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {F : Set (EuclideanSpace ℝ (Fin n))}

/-- The energy density `⟪A⁰W, W⟫` is nonnegative on the lens. -/
theorem dotProduct_A0_mulVec_nonneg (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ lens t₁ t₂ χ) (ξ : Fin N → ℝ) :
    0 ≤ ξ ⬝ᵥ S.A0 q.1 q.2 *ᵥ ξ :=
  (mul_nonneg hS.lowerBound_pos.le (dotProduct_self_nonneg ξ)).trans (hS.lowerBound_le q hq ξ)

/-- The weighted energy is nonnegative. -/
theorem weightedEnergy_nonneg (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
    (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x)) (ht : t ∈ Icc t₁ t₂) :
    0 ≤ S.weightedEnergy F χ W t := by
  rw [weightedEnergy_def]
  refine integral_nonneg fun x ↦ ?_
  rcases (hχ0 t ht x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg h.le (hS.dotProduct_A0_mulVec_nonneg (q := (t, x)) ⟨ht, h⟩ _)

/-- At a point of the lens the rate of change `⟪K W, W⟫ + 2 ⟪L W, W⟫` of the energy density is at
most `(κ + 2 C₁) λ₀⁻¹` times it. -/
private theorem dotProduct_energyMatrix_add_le
    (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound) {κ C₁ : ℝ} (hκ0 : 0 ≤ κ)
    (hC₁ : 0 ≤ C₁) {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ lens t₁ t₂ χ)
    (hκ : ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ S.energyMatrix q.1 q.2 *ᵥ ξ ≤ κ * (ξ ⬝ᵥ ξ))
    (hL : ‖WithLp.toLp 2 (S.apply W q.1 q.2)‖ ≤ C₁ * ‖WithLp.toLp 2 (W q.1 q.2)‖) :
    W q.1 q.2 ⬝ᵥ S.energyMatrix q.1 q.2 *ᵥ W q.1 q.2 + 2 * (W q.1 q.2 ⬝ᵥ S.apply W q.1 q.2) ≤
      (κ + 2 * C₁) / lowerBound * (W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2) := by
  have hsq : W q.1 q.2 ⬝ᵥ W q.1 q.2 = ‖WithLp.toLp 2 (W q.1 q.2)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]
  have hcs : W q.1 q.2 ⬝ᵥ S.apply W q.1 q.2 ≤ C₁ * (W q.1 q.2 ⬝ᵥ W q.1 q.2) := by
    have h1 := real_inner_le_norm (WithLp.toLp 2 (W q.1 q.2)) (WithLp.toLp 2 (S.apply W q.1 q.2))
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at h1
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left (hL) (norm_nonneg (WithLp.toLp 2 (W q.1 q.2)))]
  calc _ ≤ (κ + 2 * C₁) * (W q.1 q.2 ⬝ᵥ W q.1 q.2) := by
        linarith [hκ (W q.1 q.2)]
    _ = (κ + 2 * C₁) / lowerBound * (lowerBound * (W q.1 q.2 ⬝ᵥ W q.1 q.2)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hS.lowerBound_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS.lowerBound_le q hq _)
        (div_nonneg (by positivity) hS.lowerBound_pos.le)

section Density

variable (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
  (hW : ∀ q ∈ closure (lens t₁ t₂ χ), ContDiffWithinAt ℝ 1 (uncurry W) (Icc t₁ t₂ ×ˢ univ) q)
  (hWper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, W q.1 (q.2 + ℓ) = W q.1 q.2)

private theorem contDiffWithinAt_dotProduct_mulVec {w : ℝ × EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {M : ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    {s : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffWithinAt ℝ 1 w s q) (hM : ContDiffWithinAt ℝ 1 (fun p ↦ of.symm (M p)) s q) :
    ContDiffWithinAt ℝ 1 (fun p ↦ w p ⬝ᵥ M p *ᵥ w p) s q := by
  have hw' := contDiffWithinAt_pi.1 hw
  have hM' (i j : Fin N) := contDiffWithinAt_pi.1 (contDiffWithinAt_pi.1 hM i) j
  simp only [dotProduct, mulVec]
  exact .sum fun i _ ↦ (hw' i).mul (.sum fun j _ ↦ (hM' i j).mul (hw' j))

include hS hW in
private theorem contDiffWithinAt_density_A0 (q) (hq : q ∈ closure (lens t₁ t₂ χ)) :
    ContDiffWithinAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2) (Icc t₁ t₂ ×ˢ univ) q :=
  contDiffWithinAt_dotProduct_mulVec (hW q hq) (hS.contDiffWithinAt_A0 q hq)

include hS hW in
private theorem contDiffWithinAt_density_A (j : Fin n) (q) (hq : q ∈ closure (lens t₁ t₂ χ)) :
    ContDiffWithinAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      W q.1 q.2 ⬝ᵥ S.A j q.1 q.2 *ᵥ W q.1 q.2) (Icc t₁ t₂ ×ˢ univ) q :=
  contDiffWithinAt_dotProduct_mulVec (hW q hq) (hS.contDiffWithinAt_A j q hq)

include hS hWper in
private theorem periodic_density_A0 (ℓ) (hℓ : ℓ ∈ Λ) (q) (hq : q ∈ lens t₁ t₂ χ) :
    W q.1 (q.2 + ℓ) ⬝ᵥ S.A0 q.1 (q.2 + ℓ) *ᵥ W q.1 (q.2 + ℓ) =
      W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2 := by
  rw [hWper ℓ hℓ q hq, hS.periodic_A0 ℓ hℓ q hq]

include hS hWper in
private theorem periodic_density_A (j : Fin n) (ℓ) (hℓ : ℓ ∈ Λ) (q) (hq : q ∈ lens t₁ t₂ χ) :
    W q.1 (q.2 + ℓ) ⬝ᵥ S.A j q.1 (q.2 + ℓ) *ᵥ W q.1 (q.2 + ℓ) =
      W q.1 q.2 ⬝ᵥ S.A j q.1 q.2 *ᵥ W q.1 q.2 := by
  rw [hWper ℓ hℓ q hq, hS.periodic_A j ℓ hℓ q hq]

variable [Countable Λ] (hχ : IsLensFunction Λ t₁ t₂ χ) (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x))
  (hF : IsAddFundamentalDomain Λ F)

include hS hW hWper hχ hχ0 hF

/-- The weighted energy is finite: its integrand is integrable over a fundamental domain. -/
theorem integrableOn_weightedEnergy (ht : t ∈ Icc t₁ t₂) :
    IntegrableOn (fun x ↦ χ (t, x) * (W t x ⬝ᵥ S.A0 t x *ᵥ W t x)) F :=
  hχ.integrableOn_mul hχ0 hF (hS.contDiffWithinAt_density_A0 hW)
    (hS.periodic_density_A0 hWper) ht

/-- The weighted energy is a Lipschitz function of time. -/
theorem exists_lipschitzOnWith_weightedEnergy :
    ∃ C, LipschitzOnWith C (S.weightedEnergy F χ W) (Icc t₁ t₂) := by
  simpa only [← weightedEnergy_def] using hχ.exists_lipschitzOnWith_setIntegral_mul hχ0 hF
    (hS.contDiffWithinAt_density_A0 hW) (hS.periodic_density_A0 hWper)

/-- **The weighted energy identity.** For a nonnegative lens function `χ`, coefficients admissible
for it and a periodic field `W` which is `C¹` near the closure of the lens `{χ > 0}`,
`E_χ(t) - E_χ(t₁) = ∫ ∫_F (χ (⟪K W, W⟫ + 2 ⟪L W, W⟫) + ⟪σ(dχ) W, W⟫)`,
the outer integral over `[t₁, t]`, where `K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ - B - Bᵀ` is `S.energyMatrix`, `L W` is
`S.apply W` and `σ(dχ) = ∂ₜχ A⁰ + Σⱼ ∂ⱼχ Aʲ` is `S.symbol` at `dχ`. -/
theorem weightedEnergy_sub_eq (ht : t ∈ Icc t₁ t₂) :
    S.weightedEnergy F χ W t - S.weightedEnergy F χ W t₁ =
      ∫ s in t₁..t, ∫ x in F,
        (χ (s, x) * (W s x ⬝ᵥ S.energyMatrix s x *ᵥ W s x + 2 * (W s x ⬝ᵥ S.apply W s x)) +
          W s x ⬝ᵥ S.symbol s x (fderiv ℝ χ (s, x)) *ᵥ W s x) := by
  -- It suffices to treat the slab `[t₁, t] × ℝⁿ`.
  have hsub : Icc t₁ t ⊆ Icc t₁ t₂ := Icc_subset_Icc_right ht.2
  have hcl := closure_mono (lens_mono (φ := χ) hsub)
  have hslab : Icc t₁ t ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Icc t₁ t₂ ×ˢ univ :=
    prod_mono_left hsub
  rw [weightedEnergy_def, weightedEnergy_def]
  refine ((hχ.mono hsub).setIntegral_mul_sub_eq (fun s hs ↦ hχ0 s (hsub hs)) hF ht.1
    (fun q hq ↦ (hS.contDiffWithinAt_density_A0 hW q (hcl hq)).mono hslab)
    (fun j q hq ↦ (hS.contDiffWithinAt_density_A hW j q (hcl hq)).mono hslab)
    (fun ℓ hℓ q hq ↦ hS.periodic_density_A0 hWper ℓ hℓ q (lens_mono hsub hq))
    (fun j ℓ hℓ q hq ↦ hS.periodic_density_A hWper j ℓ hℓ q (lens_mono hsub hq))
    (fun j ↦ EuclideanSpace.single j 1)).trans ?_
  refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
  rw [uIoo_of_le ht.1] at hs
  have hs' : s ∈ Ioo t₁ t₂ := ⟨hs.1, hs.2.trans_le ht.2⟩
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [S.dotProduct_symbol_mulVec]
  congr 1
  rcases (hχ0 s (Ioo_subset_Icc_self hs') x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · -- On the lens the pointwise energy identity applies.
    have hq : (s, x) ∈ lens t₁ t₂ χ := ⟨Ioo_subset_Icc_self hs', h0⟩
    have hnhds : Icc t₁ t₂ ×ˢ univ ∈ 𝓝 (s, x) :=
      prod_mem_nhds (Icc_mem_nhds hs'.1 hs'.2) univ_mem
    have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {g : ℝ × EuclideanSpace ℝ (Fin n) → V}
        (hg : ContDiffWithinAt ℝ 1 g (Icc t₁ t₂ ×ˢ univ) (s, x)) : DifferentiableAt ℝ g (s, x) :=
      (hg.contDiffAt hnhds).differentiableAt one_ne_zero
    have hWd : DifferentiableAt ℝ (uncurry W) (s, x) := hd (hW _ (subset_closure hq))
    rw [(hd (hS.contDiffWithinAt_density_A0 hW _ (subset_closure hq))).fderiv_apply_mk_zero]
    simp only [(hd (hS.contDiffWithinAt_density_A hW _ _ (subset_closure hq))).fderiv_apply_zero_mk,
      fderiv_eq_smul_deriv, one_smul]
    rw [S.energy_identity
      (differentiableAt_entry_fst (hd (hS.contDiffWithinAt_A0 _ (subset_closure hq))))
      (fun j ↦ differentiableAt_entry_snd (hd (hS.contDiffWithinAt_A j _ (subset_closure hq))))
      (TauCeti.hasDerivAt_slice_left hWd).differentiableAt
      hWd.hasFDerivAt_slice_snd.differentiableAt
      (hS.isSymm_A0 _ hq) (fun j ↦ hS.isSymm_A j _ hq)]

/-- Let `χ` be characteristic-monotone and let the rate of change of the energy density be at most
`C` times it on the lens. Then at almost every time the space integral in the weighted energy
identity is at most `C E_χ`. -/
private theorem ae_setIntegral_le_mul_weightedEnergy (hmono : S.IsCharacteristicMonotone t₁ t₂ χ)
    {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ q ∈ lens t₁ t₂ χ, q.1 ∈ Ioo t₁ t₂ →
      W q.1 q.2 ⬝ᵥ S.energyMatrix q.1 q.2 *ᵥ W q.1 q.2 + 2 * (W q.1 q.2 ⬝ᵥ S.apply W q.1 q.2) ≤
        C * (W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2)) :
    ∀ᵐ s : ℝ, s ∈ Ioo t₁ t₂ → ∫ x in F,
      (χ (s, x) * (W s x ⬝ᵥ S.energyMatrix s x *ᵥ W s x + 2 * (W s x ⬝ᵥ S.apply W s x)) +
        W s x ⬝ᵥ S.symbol s x (fderiv ℝ χ (s, x)) *ᵥ W s x) ≤ C * S.weightedEnergy F χ W s := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((S.isCharacteristicMonotone_iff t₁ t₂ χ).1 hmono)]
    with s hsmono hs
  have hs' := Ioo_subset_Icc_self hs
  rw [weightedEnergy_def, ← integral_const_mul]
  refine MeasureTheory.integral_mono_of_integral_nonneg (ae_restrict_of_ae ?_)
    ((hS.integrableOn_weightedEnergy hW hWper hχ hχ0 hF hs').const_mul C) ?_
  · filter_upwards [hsmono] with x hx
    rcases (hχ0 s hs' x).eq_or_lt with h0 | h0
    · -- Where `χ = 0` it has a minimum, so its derivative vanishes.
      have hmin : IsLocalMin χ (s, x) := by
        filter_upwards [prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem] with p hp
        rw [← h0]
        exact hχ0 p.1 hp.1 p.2
      simp [← h0, hmin.fderiv_eq_zero, symbol_def]
    · have h1 := (hx ⟨hs', h0⟩).dotProduct_mulVec_nonneg (W s x)
      rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] at h1
      have h2 := mul_le_mul_of_nonneg_left (hpt (s, x) ⟨hs', h0⟩ hs) h0.le
      dsimp only at h2 ⊢
      linarith
  · rw [integral_const_mul, ← weightedEnergy_def]
    exact mul_nonneg hC (hS.weightedEnergy_nonneg hχ0 hs')

/-- **The weighted energy estimate, with an explicit rate.** Let `χ` be a nonnegative
characteristic-monotone lens function. Suppose that on the lens, at the interior times,
`⟪K ξ, ξ⟫ ≤ κ |ξ|²` for the matrix `K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ - B - Bᵀ`, and `|L W| ≤ C₁ |W|`. Then
`E_χ(t) ≤ exp((κ + 2 C₁) λ₀⁻¹ (t - t₁)) E_χ(t₁)`, where `λ₀` is the lower bound of `A⁰`. -/
theorem weightedEnergy_le_exp_mul (hmono : S.IsCharacteristicMonotone t₁ t₂ χ) {κ C₁ : ℝ}
    (hκ0 : 0 ≤ κ) (hC₁ : 0 ≤ C₁)
    (hκ : ∀ q ∈ lens t₁ t₂ χ, q.1 ∈ Ioo t₁ t₂ → ∀ ξ : Fin N → ℝ,
      ξ ⬝ᵥ S.energyMatrix q.1 q.2 *ᵥ ξ ≤ κ * (ξ ⬝ᵥ ξ))
    (hL : ∀ q ∈ lens t₁ t₂ χ, q.1 ∈ Ioo t₁ t₂ →
      ‖WithLp.toLp 2 (S.apply W q.1 q.2)‖ ≤ C₁ * ‖WithLp.toLp 2 (W q.1 q.2)‖)
    (ht : t ∈ Icc t₁ t₂) :
    S.weightedEnergy F χ W t ≤
      Real.exp ((κ + 2 * C₁) / lowerBound * (t - t₁)) * S.weightedEnergy F χ W t₁ := by
  set C := (κ + 2 * C₁) / lowerBound
  have hC : 0 ≤ C := div_nonneg (by positivity) hS.lowerBound_pos.le
  obtain ⟨D, hD⟩ := hS.exists_lipschitzOnWith_weightedEnergy hW hWper hχ hχ0 hF
  have hslice := hS.ae_setIntegral_le_mul_weightedEnergy hW hWper hχ hχ0 hF hmono hC
    fun q hq hqt ↦ hS.dotProduct_energyMatrix_add_le hκ0 hC₁ hq (hκ q hq hqt) (hL q hq hqt)
  -- Integrated over time, this is the hypothesis of Grönwall's inequality.
  have hgron : ∀ s ∈ Icc t₁ t₂, S.weightedEnergy F χ W s ≤
      S.weightedEnergy F χ W t₁ + C * ∫ r in t₁..s, S.weightedEnergy F χ W r := by
    intro s hs
    have hsub : Icc t₁ s ⊆ Icc t₁ t₂ := Icc_subset_Icc_right hs.2
    rw [← sub_le_iff_le_add', hS.weightedEnergy_sub_eq hW hWper hχ hχ0 hF hs,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs.1,
      intervalIntegral.integral_of_le hs.1]
    refine MeasureTheory.integral_mono_of_integral_nonneg ?_
      (((hD.continuousOn.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul C)
      (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
        mul_nonneg hC (hS.weightedEnergy_nonneg hχ0 (hsub (Ioc_subset_Icc_self hr))))
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hslice, Measure.ae_ne volume t₂] with r hr hrne hrs
    exact hr ⟨hrs.1, (hrs.2.trans hs.2).lt_of_ne hrne⟩
  rw [mul_comm]
  exact le_mul_exp_of_le_add_mul_integral hD.continuousOn.integrableOn_Icc hC
    (ae_restrict_of_forall_mem measurableSet_Icc hgron) ht (hgron t ht)

/-- If the weighted energy vanishes at a time, the field vanishes on the time slice of the lens. -/
theorem eq_zero_of_weightedEnergy_eq_zero (ht : t ∈ Icc t₁ t₂)
    (h0 : S.weightedEnergy F χ W t = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < χ (t, x)) :
    W t x = 0 := by
  have hnn (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ χ (t, y) * (W t y ⬝ᵥ S.A0 t y *ᵥ W t y) := by
    rcases (hχ0 t ht y).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg h.le (hS.dotProduct_A0_mulVec_nonneg (q := (t, y)) ⟨ht, h⟩ _)
  -- The energy density vanishes almost everywhere on `F`, hence everywhere.
  rw [weightedEnergy_def, integral_eq_zero_iff_of_nonneg hnn
    (hS.integrableOn_weightedEnergy hW hWper hχ hχ0 hF ht)] at h0
  have hae : (fun y ↦ χ (t, y) * (W t y ⬝ᵥ S.A0 t y *ᵥ W t y)) =ᵐ[volume] fun _ ↦ 0 := by
    refine hF.ae_of_ae_restrict (fun ℓ y ↦ ?_) h0
    have := hχ.mul_periodic (p := fun q ↦ W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2) hχ0
      (hS.periodic_density_A0 hWper) ℓ ℓ.property t ht y
    rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
    exact Eq.congr_left this
  have hx0 := congrFun ((hχ.continuous_mul hχ0 (hS.contDiffWithinAt_density_A0 hW)
    (hS.periodic_density_A0 hWper) ht).ae_eq_iff_eq volume continuous_const |>.1 hae) x
  have h1 := (mul_eq_zero.1 hx0).resolve_left hx.ne'
  have h2 := hS.lowerBound_le (t, x) ⟨ht, hx⟩ (W t x)
  dsimp only at h2
  rw [h1] at h2
  exact dotProduct_self_eq_zero.1 (le_antisymm
    (nonpos_of_mul_nonpos_right h2 hS.lowerBound_pos) (dotProduct_self_nonneg _))

end Density

/-- The quadratic form of the matrix `K = ∂ₜA⁰ + Σⱼ ∂ⱼAʲ - B - Bᵀ` of the energy identity is bounded
on the lens of a lens function, at the interior times, when the coefficients are admissible. -/
theorem exists_dotProduct_energyMatrix_mulVec_le
    (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound) (hχ : IsLensFunction Λ t₁ t₂ χ) :
    ∃ κ, 0 ≤ κ ∧ ∀ q ∈ lens t₁ t₂ χ, q.1 ∈ Ioo t₁ t₂ → ∀ ξ : Fin N → ℝ,
      ξ ⬝ᵥ S.energyMatrix q.1 q.2 *ᵥ ξ ≤ κ * (ξ ⬝ᵥ ξ) := by
  rcases le_or_gt t₂ t₁ with h | h
  · exact ⟨0, le_rfl, fun q _ hq ↦ absurd (hq.1.trans hq.2) h.not_gt⟩
  -- The matrix `K`, with derivatives within the slab, is continuous on the closure of the lens.
  let D (M : ℝ × EuclideanSpace ℝ (Fin n) → Fin N → Fin N → ℝ) :=
    fderivWithin ℝ M (Icc t₁ t₂ ×ˢ univ)
  let G (q : ℝ × EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
    of (D (fun p ↦ of.symm (S.A0 p.1 p.2)) q (1, 0)) +
      ∑ j, of (D (fun p ↦ of.symm (S.A j p.1 p.2)) q (0, EuclideanSpace.single j 1)) -
      S.B q.1 q.2 - (S.B q.1 q.2)ᵀ
  have hB : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B q.1 q.2)
      (closure (lens t₁ t₂ χ)) :=
    fun q hq ↦ (hS.continuousWithinAt_B q hq).mono closure_lens_subset
  have hG : ContinuousOn G (closure (lens t₁ t₂ χ)) :=
    ((((continuousOn_fderivWithin_closure_lens h hS.contDiffWithinAt_A0).clm_apply
      continuousOn_const).add (continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_fderivWithin_closure_lens h (hS.contDiffWithinAt_A j)).clm_apply
          continuousOn_const)).sub hB).sub
      ((continuous_id.matrix_transpose).comp_continuousOn hB)
  have hGper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, G (q.1, q.2 + ℓ) = G q := by
    intro ℓ hℓ q hq
    have hD0 : D (fun p ↦ of.symm (S.A0 p.1 p.2)) (q.1, q.2 + ℓ) =
        D (fun p ↦ of.symm (S.A0 p.1 p.2)) q := hχ.fderivWithin_add_eq
      (fun ℓ hℓ q hq ↦ congrArg of.symm (hS.periodic_A0 ℓ hℓ q hq)) ℓ hℓ q hq
    have hDj (j : Fin n) : D (fun p ↦ of.symm (S.A j p.1 p.2)) (q.1, q.2 + ℓ) =
        D (fun p ↦ of.symm (S.A j p.1 p.2)) q := hχ.fderivWithin_add_eq
      (fun ℓ hℓ q hq ↦ congrArg of.symm (hS.periodic_A j ℓ hℓ q hq)) ℓ hℓ q hq
    simp only [G, hD0, hDj, hS.periodic_B ℓ hℓ q hq]
  obtain ⟨κ, hκ0, hκ⟩ := hχ.exists_norm_le hG hGper
  refine ⟨κ, hκ0, fun q hq hqt ξ ↦ ?_⟩
  -- At an interior time `K` is the energy matrix.
  have hnhds : Icc t₁ t₂ ×ˢ univ ∈ 𝓝 q := prod_mem_nhds (Icc_mem_nhds hqt.1 hqt.2) univ_mem
  have hd {M : ℝ × EuclideanSpace ℝ (Fin n) → Fin N → Fin N → ℝ}
      (hM : ContDiffWithinAt ℝ 1 M (Icc t₁ t₂ ×ˢ univ) q) : DifferentiableAt ℝ M (q.1, q.2) :=
    (hM.contDiffAt hnhds).differentiableAt one_ne_zero
  have hGK : S.energyMatrix q.1 q.2 = G q := by
    simp only [G, D, fderivWithin_of_mem_nhds hnhds, S.energyMatrix_def,
      matDt_eq_fderiv_apply (hd (hS.contDiffWithinAt_A0 q (subset_closure hq))),
      matDx_eq_fderiv_apply (hd (hS.contDiffWithinAt_A _ q (subset_closure hq)))]
  rw [hGK]
  exact (le_abs_self _).trans ((abs_dotProduct_mulVec_le_frobenius_norm_mul _ ξ).trans
    (mul_le_mul_of_nonneg_right (hκ q hq) (dotProduct_self_nonneg ξ)))

/-- **The weighted energy estimate.** Let `χ` be a nonnegative characteristic-monotone lens function
for a linear system with admissible coefficients, and let `C₁` be a real number. There is a
constant `C`, depending only on the coefficients, `χ` and `C₁`, such that every periodic field `W`
which is `C¹` near the closure of the lens `{χ > 0}` and satisfies `|L W| ≤ C₁ |W|` on the lens has
`E_χ(t) ≤ exp(C (t - t₁)) E_χ(t₁)` for `t ∈ [t₁, t₂]`. -/
theorem exists_weightedEnergy_le_exp_mul [Countable Λ]
    (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound) (hχ : IsLensFunction Λ t₁ t₂ χ)
    (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x)) (hmono : S.IsCharacteristicMonotone t₁ t₂ χ)
    (C₁ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, IsAddFundamentalDomain Λ F →
      ∀ {W : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ},
      (∀ q ∈ closure (lens t₁ t₂ χ), ContDiffWithinAt ℝ 1 (uncurry W) (Icc t₁ t₂ ×ˢ univ) q) →
      (∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, W q.1 (q.2 + ℓ) = W q.1 q.2) →
      (∀ q ∈ lens t₁ t₂ χ, q.1 ∈ Ioo t₁ t₂ →
        ‖WithLp.toLp 2 (S.apply W q.1 q.2)‖ ≤ C₁ * ‖WithLp.toLp 2 (W q.1 q.2)‖) →
      ∀ t ∈ Icc t₁ t₂,
        S.weightedEnergy F χ W t ≤ Real.exp (C * (t - t₁)) * S.weightedEnergy F χ W t₁ := by
  obtain ⟨κ, hκ0, hκ⟩ := hS.exists_dotProduct_energyMatrix_mulVec_le hχ
  exact ⟨(κ + 2 * max C₁ 0) / lowerBound, div_nonneg (by positivity) hS.lowerBound_pos.le,
    fun hF _ hW hWper hL _ ht ↦
      hS.weightedEnergy_le_exp_mul hW hWper hχ hχ0 hF hmono hκ0 (le_max_right C₁ 0) hκ
        (fun q hq hqt ↦ (hL q hq hqt).trans
          (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg _))) ht⟩

/-- **Uniqueness from the weighted energy.** Let `χ` be a nonnegative characteristic-monotone lens
function for a linear system with admissible coefficients and a discrete group of periods. A
periodic field `W` which is `C¹` near the closure of the lens `{χ > 0}`, satisfies `|L W| ≤ C₁ |W|`
on the lens and vanishes on the base `{χ(t₁, ·) > 0}` vanishes on the whole lens. -/
theorem eq_zero_of_eq_zero_base [DiscreteTopology Λ]
    (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound) (hχ : IsLensFunction Λ t₁ t₂ χ)
    (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x)) (hmono : S.IsCharacteristicMonotone t₁ t₂ χ)
    (hW : ∀ q ∈ closure (lens t₁ t₂ χ), ContDiffWithinAt ℝ 1 (uncurry W) (Icc t₁ t₂ ×ˢ univ) q)
    (hWper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, W q.1 (q.2 + ℓ) = W q.1 q.2) {C₁ : ℝ}
    (hL : ∀ q ∈ lens t₁ t₂ χ, q.1 ∈ Ioo t₁ t₂ →
      ‖WithLp.toLp 2 (S.apply W q.1 q.2)‖ ≤ C₁ * ‖WithLp.toLp 2 (W q.1 q.2)‖)
    (hbase : ∀ x, 0 < χ (t₁, x) → W t₁ x = 0) : ∀ q ∈ lens t₁ t₂ χ, W q.1 q.2 = 0 := by
  intro q hq
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  obtain ⟨C, -, hC⟩ := hS.exists_weightedEnergy_le_exp_mul hχ hχ0 hmono C₁
  have ht₁ : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 (hq.1.1.trans hq.1.2)
  have h0 : S.weightedEnergy F χ W t₁ = 0 := by
    rw [weightedEnergy_def]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    rcases (hχ0 t₁ ht₁ x).eq_or_lt with h | h
    · simp [← h]
    · simp [hbase x h]
  have hle := hC hF hW hWper hL q.1 hq.1
  rw [h0, mul_zero] at hle
  exact hS.eq_zero_of_weightedEnergy_eq_zero hW hWper hχ hχ0 hF hq.1
    (le_antisymm hle (hS.weightedEnergy_nonneg hχ0 hq.1)) hq.2

end IsSymmetricHyperbolicOnLens

end LinearSystem

end SymmetricHyperbolic

end TauCeti
