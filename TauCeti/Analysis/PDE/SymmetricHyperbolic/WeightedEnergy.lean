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
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LocalExtr.Touching
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.Euclidean.Abs
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Data.Matrix.DotProduct
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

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

* `TauCeti.SymmetricHyperbolic.LinearSystem.IsCharacteristicMonotone`: characteristic-monotone
  weights. The condition is preserved by multiplication by a nonnegative constant, by maxima, by
  minima and by taking positive parts.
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

/-! ### Weighted energies of linear symmetric hyperbolic systems -/

namespace SymmetricHyperbolic

variable {n N : ℕ}

namespace LinearSystem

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

/-- If `g` satisfies the characteristic condition at a point and `f` touches `g` there from one
side, then `f` satisfies it: the derivative of `f` agrees with that of `g`, or is read as `0`. -/
private theorem posSemidef_neg_symbol_of_eventually_le {S : LinearSystem n N}
    {f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hg : (-S.symbol q.1 q.2 (fderiv ℝ g q)).PosSemidef) (hgd : DifferentiableAt ℝ g q)
    (h : f ≤ᶠ[𝓝 q] g ∨ g ≤ᶠ[𝓝 q] f) (hq : f q = g q) :
    (-S.symbol q.1 q.2 (fderiv ℝ f q)).PosSemidef := by
  by_cases hf : DifferentiableAt ℝ f q
  · rcases h with h | h
    · rwa [hf.hasFDerivAt.eq_of_eventuallyLE hgd.hasFDerivAt h hq]
    · rwa [← hgd.hasFDerivAt.eq_of_eventuallyLE hf.hasFDerivAt h hq.symm]
  · simpa [fderiv_zero_of_not_differentiableAt hf] using PosSemidef.zero

namespace IsCharacteristicMonotone

variable {S : LinearSystem n N} {t₁ t₂ : ℝ} {φ ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- A nonnegative multiple of a characteristic-monotone weight is characteristic-monotone. -/
theorem const_mul (h : S.IsCharacteristicMonotone t₁ t₂ φ) {c : ℝ} (hc : 0 ≤ c) :
    S.IsCharacteristicMonotone t₁ t₂ fun q ↦ c * φ q := by
  filter_upwards [(S.isCharacteristicMonotone_iff t₁ t₂ φ).1 h] with q hq hqL
  obtain ⟨hqt, hpos⟩ := mem_lens.1 hqL
  have hfd : fderiv ℝ (fun q ↦ c * φ q) q = c • fderiv ℝ φ q :=
    congrFun (fderiv_const_smul_field (f := φ) c) q
  rw [hfd, symbol_smul, ← smul_neg]
  exact (hq (mem_lens.2 ⟨hqt, pos_of_mul_pos_right hpos hc⟩)).smul hc

/-- Let `φ` and `ψ` be characteristic-monotone weights which are Lipschitz on the slab. A function
`f` is characteristic-monotone if at each point of its lens it touches `φ` or `ψ` from one side, at
a point of the lens of that weight. -/
private theorem of_touches (h : S.IsCharacteristicMonotone t₁ t₂ φ)
    (h' : S.IsCharacteristicMonotone t₁ t₂ ψ)
    (hφ : ∃ C, LipschitzOnWith C φ (Icc t₁ t₂ ×ˢ univ))
    (hψ : ∃ C, LipschitzOnWith C ψ (Icc t₁ t₂ ×ˢ univ)) {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ q ∈ lens t₁ t₂ f,
      (q ∈ lens t₁ t₂ φ ∧ f q = φ q ∧ (f ≤ φ ∨ φ ≤ f)) ∨
        (q ∈ lens t₁ t₂ ψ ∧ f q = ψ q ∧ (f ≤ ψ ∨ ψ ≤ f))) :
    S.IsCharacteristicMonotone t₁ t₂ f := by
  obtain ⟨C, hC⟩ := hφ
  obtain ⟨C', hC'⟩ := hψ
  have hslab : Convex ℝ (Icc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (convex_Icc t₁ t₂).prod convex_univ
  filter_upwards [(S.isCharacteristicMonotone_iff t₁ t₂ φ).1 h,
    (S.isCharacteristicMonotone_iff t₁ t₂ ψ).1 h',
    hC.locallyLipschitzOn.ae_differentiableAt_of_mem_of_convex (μ := volume.prod volume) hslab,
    hC'.locallyLipschitzOn.ae_differentiableAt_of_mem_of_convex (μ := volume.prod volume) hslab]
    with q hq hq' hd hd' hqL
  have hqs : q ∈ Icc t₁ t₂ ×ˢ univ := ⟨(mem_lens.1 hqL).1, mem_univ _⟩
  rcases hf q hqL with ⟨hL, heq, hle⟩ | ⟨hL, heq, hle⟩
  · exact posSemidef_neg_symbol_of_eventually_le (hq hL) (hd hqs)
      (hle.imp .of_forall .of_forall) heq
  · exact posSemidef_neg_symbol_of_eventually_le (hq' hL) (hd' hqs)
      (hle.imp .of_forall .of_forall) heq

/-- The maximum of two characteristic-monotone weights which are Lipschitz on the slab is
characteristic-monotone. Its lens is the union of their lenses. -/
protected theorem max (h : S.IsCharacteristicMonotone t₁ t₂ φ)
    (h' : S.IsCharacteristicMonotone t₁ t₂ ψ)
    (hφ : ∃ C, LipschitzOnWith C φ (Icc t₁ t₂ ×ˢ univ))
    (hψ : ∃ C, LipschitzOnWith C ψ (Icc t₁ t₂ ×ˢ univ)) :
    S.IsCharacteristicMonotone t₁ t₂ fun q ↦ max (φ q) (ψ q) := by
  refine h.of_touches h' hφ hψ fun q hq ↦ ?_
  obtain ⟨hqt, hpos⟩ := mem_lens.1 hq
  rcases le_total (ψ q) (φ q) with hle | hle
  · exact .inl ⟨mem_lens.2 ⟨hqt, by simpa [hle] using hpos⟩, max_eq_left hle,
      .inr fun _ ↦ le_max_left _ _⟩
  · exact .inr ⟨mem_lens.2 ⟨hqt, by simpa [hle] using hpos⟩, max_eq_right hle,
      .inr fun _ ↦ le_max_right _ _⟩

/-- The minimum of two characteristic-monotone weights which are Lipschitz on the slab is
characteristic-monotone. Its lens is the intersection of their lenses. -/
protected theorem min (h : S.IsCharacteristicMonotone t₁ t₂ φ)
    (h' : S.IsCharacteristicMonotone t₁ t₂ ψ)
    (hφ : ∃ C, LipschitzOnWith C φ (Icc t₁ t₂ ×ˢ univ))
    (hψ : ∃ C, LipschitzOnWith C ψ (Icc t₁ t₂ ×ˢ univ)) :
    S.IsCharacteristicMonotone t₁ t₂ fun q ↦ min (φ q) (ψ q) := by
  refine h.of_touches h' hφ hψ fun q hq ↦ ?_
  obtain ⟨hqt, hpos⟩ := mem_lens.1 hq
  have hpos := lt_min_iff.1 hpos
  rcases le_total (φ q) (ψ q) with hle | hle
  · exact .inl ⟨mem_lens.2 ⟨hqt, hpos.1⟩, min_eq_left hle, .inl fun _ ↦ min_le_left _ _⟩
  · exact .inr ⟨mem_lens.2 ⟨hqt, hpos.2⟩, min_eq_right hle, .inl fun _ ↦ min_le_right _ _⟩

/-- The positive part of a characteristic-monotone weight which is Lipschitz on the slab is
characteristic-monotone. -/
theorem max_zero (h : S.IsCharacteristicMonotone t₁ t₂ φ)
    (hφ : ∃ C, LipschitzOnWith C φ (Icc t₁ t₂ ×ˢ univ)) :
    S.IsCharacteristicMonotone t₁ t₂ fun q ↦ max (φ q) 0 :=
  h.max (.of_forall fun _ hq ↦ absurd (mem_lens.1 hq).2 (lt_irrefl 0)) hφ
    ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩

end IsCharacteristicMonotone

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

/-- The integrand of the weighted energy is nonnegative on the slab. -/
theorem mul_dotProduct_A0_mulVec_nonneg (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
    (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x)) (ht : t ∈ Icc t₁ t₂)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin N → ℝ) : 0 ≤ χ (t, x) * (ξ ⬝ᵥ S.A0 t x *ᵥ ξ) := by
  rcases (hχ0 t ht x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg h.le (hS.dotProduct_A0_mulVec_nonneg (q := (t, x)) (mem_lens.2 ⟨ht, h⟩) ξ)

/-- The weighted energy is nonnegative. -/
theorem weightedEnergy_nonneg (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
    (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x)) (ht : t ∈ Icc t₁ t₂) :
    0 ≤ S.weightedEnergy F χ W t := by
  rw [weightedEnergy_def]
  exact integral_nonneg fun x ↦ hS.mul_dotProduct_A0_mulVec_nonneg hχ0 ht x _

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
    simpa using EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 (W q.1 q.2))
  have hcs : W q.1 q.2 ⬝ᵥ S.apply W q.1 q.2 ≤ C₁ * (W q.1 q.2 ⬝ᵥ W q.1 q.2) := by
    have h1 := (le_abs_self _).trans
      (EuclideanSpace.abs_dotProduct_le_norm_toLp_mul (W q.1 q.2) (S.apply W q.1 q.2))
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left (hL) (norm_nonneg (WithLp.toLp 2 (W q.1 q.2)))]
  calc _ ≤ (κ + 2 * C₁) * (W q.1 q.2 ⬝ᵥ W q.1 q.2) := by
        linarith [hκ (W q.1 q.2)]
    _ = (κ + 2 * C₁) / lowerBound * (lowerBound * (W q.1 q.2 ⬝ᵥ W q.1 q.2)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hS.lowerBound_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS.lowerBound_le q hq _)
        (div_nonneg (by positivity) hS.lowerBound_pos.le)

section ContinuousDensity

variable (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
  (hW : ContinuousOn (uncurry W) (closure (lens t₁ t₂ χ)))
  (hWper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, W q.1 (q.2 + ℓ) = W q.1 q.2)

include hS hW in
private theorem continuousOn_density_A0 :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2) (closure (lens t₁ t₂ χ)) := by
  have hA0 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A0 q.1 q.2)
      (closure (lens t₁ t₂ χ)) := by
    simpa only [coe_ofHomeomorph, comp_def, Equiv.apply_symm_apply] using
      ofHomeomorph.continuous.comp_continuousOn fun q hq ↦
        (hS.contDiffWithinAt_A0 q hq).continuousWithinAt.mono closure_lens_subset
  exact (continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)).comp_continuousOn
    (hW.prodMk hA0)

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

/-- The weighted energy of a field which is continuous on the closure of the lens is finite: its
integrand is integrable over a fundamental domain. -/
theorem integrableOn_weightedEnergy (ht : t ∈ Icc t₁ t₂) :
    IntegrableOn (fun x ↦ χ (t, x) * (W t x ⬝ᵥ S.A0 t x *ᵥ W t x)) F :=
  hχ.integrableOn_mul hχ0 hF (hS.continuousOn_density_A0 hW)
    (hS.periodic_density_A0 hWper) ht

/-- If the weighted energy vanishes at a time, the field vanishes on the time slice of the lens. -/
theorem eq_zero_of_weightedEnergy_eq_zero (ht : t ∈ Icc t₁ t₂)
    (h0 : S.weightedEnergy F χ W t = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < χ (t, x)) :
    W t x = 0 := by
  -- The energy density vanishes almost everywhere on `F`, hence everywhere.
  rw [weightedEnergy_def, integral_eq_zero_iff_of_nonneg
    (fun y ↦ hS.mul_dotProduct_A0_mulVec_nonneg hχ0 ht y _)
    (hS.integrableOn_weightedEnergy hW hWper hχ hχ0 hF ht)] at h0
  have hae : (fun y ↦ χ (t, y) * (W t y ⬝ᵥ S.A0 t y *ᵥ W t y)) =ᵐ[volume] fun _ ↦ 0 := by
    refine hF.ae_of_ae_restrict (fun ℓ y ↦ ?_) h0
    have := hχ.mul_periodic (p := fun q ↦ W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2) hχ0
      (hS.periodic_density_A0 hWper) ℓ ℓ.property t ht y
    rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
    exact Eq.congr_left this
  have hx0 := congrFun ((hχ.continuous_mul hχ0 (hS.continuousOn_density_A0 hW) ht).ae_eq_iff_eq
    volume continuous_const |>.1 hae) x
  have h1 := (mul_eq_zero.1 hx0).resolve_left hx.ne'
  have h2 := hS.lowerBound_le (t, x) (mem_lens.2 ⟨ht, hx⟩) (W t x)
  dsimp only at h2
  rw [h1] at h2
  exact dotProduct_self_eq_zero.1 (le_antisymm
    (nonpos_of_mul_nonpos_right h2 hS.lowerBound_pos) (dotProduct_self_nonneg _))

end ContinuousDensity

section Density

variable (hS : S.IsSymmetricHyperbolicOnLens Λ t₁ t₂ χ lowerBound)
  (hW : ∀ q ∈ closure (lens t₁ t₂ χ), ContDiffWithinAt ℝ 1 (uncurry W) (Icc t₁ t₂ ×ˢ univ) q)
  (hWper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ χ, W q.1 (q.2 + ℓ) = W q.1 q.2)

include hS hW in
private theorem contDiffWithinAt_density_A0 (q) (hq : q ∈ closure (lens t₁ t₂ χ)) :
    ContDiffWithinAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      W q.1 q.2 ⬝ᵥ S.A0 q.1 q.2 *ᵥ W q.1 q.2) (Icc t₁ t₂ ×ˢ univ) q :=
  (hW q hq).dotProduct (ContDiffWithinAt.matrix_mulVec
    (contDiffWithinAt_of_symm_iff.1 (hS.contDiffWithinAt_A0 q hq)) (hW q hq))

include hS hW in
private theorem contDiffWithinAt_density_A (j : Fin n) (q) (hq : q ∈ closure (lens t₁ t₂ χ)) :
    ContDiffWithinAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      W q.1 q.2 ⬝ᵥ S.A j q.1 q.2 *ᵥ W q.1 q.2) (Icc t₁ t₂ ×ˢ univ) q :=
  (hW q hq).dotProduct (ContDiffWithinAt.matrix_mulVec
    (contDiffWithinAt_of_symm_iff.1 (hS.contDiffWithinAt_A j q hq)) (hW q hq))

variable [Countable Λ] (hχ : IsLensFunction Λ t₁ t₂ χ) (hχ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ χ (t, x))
  (hF : IsAddFundamentalDomain Λ F)

include hS hW hWper hχ hχ0 hF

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
    have hq : (s, x) ∈ lens t₁ t₂ χ :=
      mem_lens.2 ⟨Ioo_subset_Icc_self hs', h0⟩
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
  have hint := hS.integrableOn_weightedEnergy
    (fun q hq ↦ (hW q hq).continuousWithinAt.mono closure_lens_subset) hWper hχ hχ0 hF hs'
  refine MeasureTheory.integral_mono_of_integral_nonneg (ae_restrict_of_ae ?_) (hint.const_mul C) ?_
  · filter_upwards [hsmono] with x hx
    rcases (hχ0 s hs' x).eq_or_lt with h0 | h0
    · -- Where `χ = 0` it has a minimum, so its derivative vanishes.
      have hmin : IsLocalMin χ (s, x) := by
        filter_upwards [prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem] with p hp
        rw [← h0]
        exact hχ0 p.1 hp.1 p.2
      simp [← h0, hmin.fderiv_eq_zero]
    · have h1 := (hx (mem_lens.2 ⟨hs', h0⟩)).dotProduct_mulVec_nonneg (W s x)
      rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] at h1
      have h2 := mul_le_mul_of_nonneg_left (hpt (s, x) (mem_lens.2 ⟨hs', h0⟩) hs) h0.le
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
  have hD {M : ℝ × EuclideanSpace ℝ (Fin n) → Fin N → Fin N → ℝ}
      (hM : ∀ q ∈ closure (lens t₁ t₂ χ), ContDiffWithinAt ℝ 1 M (Icc t₁ t₂ ×ˢ univ) q)
      (v : ℝ × EuclideanSpace ℝ (Fin n)) :
      ContinuousOn (fun q ↦ of (D M q v)) (closure (lens t₁ t₂ χ)) := by
    simpa only [coe_ofHomeomorph, comp_def] using ofHomeomorph.continuous.comp_continuousOn
      ((continuousOn_fderivWithin_closure_lens h hM).clm_apply continuousOn_const)
  have hG : ContinuousOn G (closure (lens t₁ t₂ χ)) :=
    (((hD hS.contDiffWithinAt_A0 _).add (continuousOn_finsetSum _ fun j _ ↦
      hD (hS.contDiffWithinAt_A j) _)).sub hB).sub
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
  obtain ⟨hqt, hqpos⟩ := mem_lens.1 hq
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  obtain ⟨C, -, hC⟩ := hS.exists_weightedEnergy_le_exp_mul hχ hχ0 hmono C₁
  have ht₁ : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 (hqt.1.trans hqt.2)
  have h0 : S.weightedEnergy F χ W t₁ = 0 := by
    rw [weightedEnergy_def]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    rcases (hχ0 t₁ ht₁ x).eq_or_lt with h | h
    · simp [← h]
    · simp [hbase x h]
  have hle := hC hF hW hWper hL q.1 hqt
  rw [h0, mul_zero] at hle
  exact hS.eq_zero_of_weightedEnergy_eq_zero
    (fun p hp ↦ (hW p hp).continuousWithinAt.mono closure_lens_subset) hWper hχ hχ0 hF hqt
    (le_antisymm hle (hS.weightedEnergy_nonneg hχ0 hqt)) hqpos

end IsSymmetricHyperbolicOnLens

end LinearSystem

end SymmetricHyperbolic

end TauCeti
