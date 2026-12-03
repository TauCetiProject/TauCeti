/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Taming
public import TauCeti.Analysis.PDE.SeibergWitten.ConeDefect

/-!
# The area of the cutoff current and Taubes's area inequality

Let `(a, α, β)` solve Taubes's large-parameter Seiberg–Witten equations at parameter `r` on a
closed symplectic four-manifold `X`, twisted by a Hermitian line `E`, and let
`Θ = i F_a + d(χ(|α|²) τ)` be its **cutoff current** (`TauCeti.SeibergWitten.cutoffCurrent`).
Since `Θ - i F_a` is exact, `ω` is closed and self-dual, and `[i F_a / (2π)] = c₁(E)`, the
**area** of `Θ`, its pairing with the Kähler form,

`∫_X ⟪ω, Θ⟫ vol = ∫_X Θ ∧ ω = ∫_X i F_a ∧ ω = 2π ⟨c₁(E) ∪ [ω], [X]⟩`,

is a topological quantity, independent of `r` and of the solution. The cutoff current is close
to the cone of positive `(1,1)`-forms: its integrated distance to that cone is `O(r^(-1/2))`
under Taubes's coarse bounds (`TauCeti.SeibergWitten.integral_infDist_positiveCone_le`). The
Kähler form pairs nonnegatively with positive `(1,1)`-forms and controls their norm (Wirtinger),
so the area of `Θ` is almost nonnegative and almost equal to its mass:

* `-(√2 K) / √r ≤ ∫ ⟪ω, Θ⟫` (`TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`);
* `∫ ‖Θ‖ ≤ ∫ ⟪ω, Θ⟫ + (√2 + 1) K / √r`
  (`TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`),

where `K` is the constant of the cone defect estimate, which depends only on Taubes's coarse
constants, the volume, the bound on the forcing and the bound on `χ'`. The pointwise inputs are
`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`
with the Kähler form as taming form, `ω(v, J v) = ‖v‖²` and `‖ω‖ = √2` in dimension four.

**Taubes's area inequality.** Hence a label `E` with large-parameter solutions at arbitrarily
large `r`, with uniform coarse constants, has `⟨c₁(E) ∪ [ω], [X]⟩ ≥ 0`. Quantitatively, if the
area of `Θ` is at most `-a < 0`, then `r ≤ 2 K² / a²`
(`TauCeti.SeibergWitten.le_two_mul_sq_div_sq_of_integral_inner_kahlerForm_le_neg`): beyond this
threshold the large-parameter equations of a label of negative area have no solutions satisfying
the coarse bounds with constant `C`. This is the analytic input of the vanishing of the
Seiberg–Witten invariant for labels of negative area in the chamber of large `r`. When the area is
zero the mass of `Θ` is `O(r^(-1/2))`, so the cutoff currents converge weakly to zero. The
pointwise coarse bounds alone give only `area ≥ -C`, since `|α|² ≤ 1 + C / r` allows
`(r / 8) ∫ (1 - |α|²)` to be of order `-1`; the cone of positive `(1,1)`-forms is what fixes the
sign.

As in `TauCeti.Analysis.PDE.SeibergWitten.ConeDefect`, the fields are functions on an arbitrary
finite measure space, written at each point in a unitary frame of the tangent space, and Taubes's
coarse estimates are hypotheses. The identification of the area with
`2π ⟨c₁(E) ∪ [ω], [X]⟩` on a closed manifold is Stokes's theorem and the Chern–Weil formula, and
is not used here.

## Main results

* `TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`: the area of the cutoff current is
  at least `-O(r^(-1/2))`.
* `TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`: its mass exceeds its
  area by at most `O(r^(-1/2))`.
* `TauCeti.SeibergWitten.le_two_mul_sq_div_sq_of_integral_inner_kahlerForm_le_neg`: a solution
  whose cutoff current has area at most `-a < 0` has `r ≤ 2 K² / a²`.

## References

* C. H. Taubes, *More constraints on symplectic forms from Seiberg–Witten invariants*, Math. Res.
  Lett. 2 (1995), 9–13.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

open CliffordAlgebra Module Metric MeasureTheory Filter Set exteriorPower
open scoped RealInnerProductSpace ComplexConjugate

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

attribute [local instance] finiteDimensional_of_finrank_four

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {χ : ℝ → ℝ} {r C M N : ℝ}
  {X Fβ : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup Fβ]

include h₀ h₂₃ in
/-- The Kähler two-vector of a unitary frame tames `J` with constant one and has norm `√2`, and
an integrable field of two-vectors has integrable norm, pairing with `ω` and distance to the cone
of complex lines: the inputs of the taming estimate
`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`
for `Ω = ω`. -/
private theorem kahlerForm_taming {Θ : X → ⋀[ℝ]^2 V} (hΘi : Integrable Θ μ) :
    (∀ v, ‖v‖ ^ 2 ≤ ⟪J.kahlerForm, ιMulti ℝ 2 ![v, J v]⟫) ∧ ‖J.kahlerForm‖ = √2 ∧
      Integrable (fun x ↦ ⟪J.kahlerForm, Θ x⟫) μ ∧
      Integrable (fun x ↦ infDist (Θ x) (J.complexLineCone : Set (⋀[ℝ]^2 V))) μ := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  refine ⟨fun v ↦ ?_, ?_, hΘi.const_inner _, ?_⟩
  · rw [AlmostComplexStructure.inner_kahlerForm_ιMulti hJ, hJ, real_inner_self_eq_norm_sq]
  · rw [← Real.sqrt_sq (norm_nonneg _), AlmostComplexStructure.norm_kahlerForm_sq_eq_two hJ]
  · -- `0` lies in the cone, so the distance is at most `‖Θ‖`.
    refine hΘi.norm.mono' ((continuous_infDist_pt _).comp_aestronglyMeasurable
      hΘi.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg infDist_nonneg]
    simpa using infDist_le_dist_of_mem (zero_mem J.complexLineCone) (x := Θ x)

include h₀ h₂₃ hQ he hρ h₂

/-- **The area of the cutoff current is almost nonnegative.** Under the hypotheses of the cone
defect estimate `TauCeti.SeibergWitten.integral_infDist_positiveCone_le`, for an integrable field
`Θ` (the cutoff current of a solution of the large-parameter Seiberg–Witten equations, written in
a unitary frame), the pairing of `Θ` with the Kähler two-vector `ω` satisfies

`-(√2 K) / √r ≤ ∫ ⟪ω, Θ⟫`,

where `K = C + A / 4 + 12 C² + 4 C N + 2 M (A + B)`, `A = 2 C (C + Vol X)` and
`B = C² (√A + 1)²` is the constant of the cone defect estimate. On a closed symplectic
four-manifold the left side is `2π ⟨c₁(E) ∪ [ω], [X]⟩`, so this is Taubes's inequality
`⟨c₁(E) ∪ [ω], [X]⟩ ≥ -O(r^(-1/2))` for labels with large-parameter solutions. -/
theorem neg_div_le_integral_inner_kahlerForm [IsFiniteMeasure μ] {F η Θ : X → ⋀[ℝ]^2 V}
    {φ β : X → positiveHalfSpinors o ρ} {Dα Dbar : X → V →L[ℝ] ℂ} {Dβ : X → Fβ}
    (hΘi : Integrable Θ μ)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r) (hN : 0 ≤ N)
    (hχ : ∀ s, χ s ∈ Icc 0 1) (hχ₁ : ∀ s, 1 / 2 < s → χ s = 1) (hχ' : ∀ s, deriv χ s ∈ Icc 0 M)
    (hφ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hF : ∀ᵐ x ∂μ, F x + o.hodgeStar hkl (F x) = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 V) - η x)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ N)
    (hFm : ∀ᵐ x ∂μ, ‖(2⁻¹ : ℝ) • (F x - o.hodgeStar hkl (F x))‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hΘ : ∀ᵐ x ∂μ, ∀ u w, ⟪Θ x, ιMulti ℝ 2 ![u, w]⟫ =
      (1 - χ (‖φ x‖ ^ 2)) * ⟪F x, ιMulti ℝ 2 ![u, w]⟫ +
        2 * deriv χ (‖φ x‖ ^ 2) * (conj (Dα x u) * Dα x w).im)
    (hJlin : ∀ᵐ x ∂μ, IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Dα x - Dbar x : V →L[ℝ] ℂ) : V →ₗ[ℝ] ℂ))
    (hDα' : ∀ᵐ x ∂μ, ‖Dα x - Dbar x‖ ≤ ‖Dα x‖)
    (hδ : Integrable (fun x ↦ 1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hβ2 : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hDα2 : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ)
    (hDbar2 : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hφβ : ∀ᵐ x ∂μ, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβK : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα x - Dbar x‖ ^ 2 ∂μ) + 1)) :
    -(√2 * (C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
        2 * M * (2 * C * (C + μ.real univ) +
          C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)) / √r) ≤
      ∫ x, ⟪J.kahlerForm, Θ x⟫ ∂μ := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  obtain ⟨hω, hω2, hP, hD⟩ := kahlerForm_taming h₀ h₂₃ hΘi
  have hdist := integral_infDist_positiveCone_le h₀ h₂₃ hQ hkl he hρ h₂ hr hC hCr hN hχ hχ₁
    hχ' hφ hβ hF hη hFm hΘ hJlin hDα' hδ hβ2 hDα2 hDbar2 hL1 hφβ hβK hgrad hDbar
  rw [← AlmostComplexStructure.complexLineCone_eq_positiveCone hJ] at hdist
  -- The taming estimate with `c₀ = 0` bounds the area below by `-‖ω‖` times the cone defect.
  have h := AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (J := fun _ ↦ J) (Ω := fun _ ↦ J.kahlerForm) (K := 1) (B := √2) le_rfl
    (ae_of_all _ fun _ v ↦ (zero_mul (‖v‖ ^ 2)).trans_le ((sq_nonneg _).trans (hω v)))
    (ae_of_all _ fun _ v ↦ by simp [AlmostComplexStructure.norm_apply hJ])
    (ae_of_all _ fun _ ↦ hω2.le) hΘi.norm hP hD
  rw [mul_div_assoc]
  nlinarith [Real.sqrt_nonneg 2]

/-- **The mass of the cutoff current is almost its area.** Under the hypotheses of
`TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`, the total norm of the cutoff
current exceeds its pairing with the Kähler two-vector `ω` by `O(r^(-1/2))`:

`∫ ‖Θ‖ ≤ ∫ ⟪ω, Θ⟫ + (√2 + 1) K / √r`,

with `K` the constant of the cone defect estimate. On a closed symplectic four-manifold the area
`∫ ⟪ω, Θ⟫` is `2π ⟨c₁(E) ∪ [ω], [X]⟩`, so the mass of the cutoff current is at most
`2π ⟨c₁(E) ∪ [ω], [X]⟩ + O(r^(-1/2))`, and it tends to zero for a label of area zero. -/
theorem integral_norm_le_integral_inner_kahlerForm_add_div [IsFiniteMeasure μ]
    {F η Θ : X → ⋀[ℝ]^2 V}
    {φ β : X → positiveHalfSpinors o ρ} {Dα Dbar : X → V →L[ℝ] ℂ} {Dβ : X → Fβ}
    (hΘi : Integrable Θ μ)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r) (hN : 0 ≤ N)
    (hχ : ∀ s, χ s ∈ Icc 0 1) (hχ₁ : ∀ s, 1 / 2 < s → χ s = 1) (hχ' : ∀ s, deriv χ s ∈ Icc 0 M)
    (hφ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hF : ∀ᵐ x ∂μ, F x + o.hodgeStar hkl (F x) = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 V) - η x)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ N)
    (hFm : ∀ᵐ x ∂μ, ‖(2⁻¹ : ℝ) • (F x - o.hodgeStar hkl (F x))‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hΘ : ∀ᵐ x ∂μ, ∀ u w, ⟪Θ x, ιMulti ℝ 2 ![u, w]⟫ =
      (1 - χ (‖φ x‖ ^ 2)) * ⟪F x, ιMulti ℝ 2 ![u, w]⟫ +
        2 * deriv χ (‖φ x‖ ^ 2) * (conj (Dα x u) * Dα x w).im)
    (hJlin : ∀ᵐ x ∂μ, IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Dα x - Dbar x : V →L[ℝ] ℂ) : V →ₗ[ℝ] ℂ))
    (hDα' : ∀ᵐ x ∂μ, ‖Dα x - Dbar x‖ ≤ ‖Dα x‖)
    (hδ : Integrable (fun x ↦ 1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hβ2 : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hDα2 : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ)
    (hDbar2 : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hφβ : ∀ᵐ x ∂μ, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβK : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα x - Dbar x‖ ^ 2 ∂μ) + 1)) :
    ∫ x, ‖Θ x‖ ∂μ ≤ ∫ x, ⟪J.kahlerForm, Θ x⟫ ∂μ +
      (√2 + 1) * (C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
        2 * M * (2 * C * (C + μ.real univ) +
          C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)) / √r := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  obtain ⟨hω, hω2, hP, hD⟩ := kahlerForm_taming h₀ h₂₃ hΘi
  have hdist := integral_infDist_positiveCone_le h₀ h₂₃ hQ hkl he hρ h₂ hr hC hCr hN hχ hχ₁
    hχ' hφ hβ hF hη hFm hΘ hJlin hDα' hδ hβ2 hDα2 hDbar2 hL1 hφβ hβK hgrad hDbar
  rw [← AlmostComplexStructure.complexLineCone_eq_positiveCone hJ] at hdist
  -- The Kähler form tames `J` with constant one, so the taming estimate bounds the mass.
  have h := AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (J := fun _ ↦ J) (Ω := fun _ ↦ J.kahlerForm) (K := 1) (B := √2) zero_le_one
    (ae_of_all _ fun _ v ↦ (one_mul (‖v‖ ^ 2)).trans_le (hω v))
    (ae_of_all _ fun _ v ↦ by simp [AlmostComplexStructure.norm_apply hJ])
    (ae_of_all _ fun _ ↦ hω2.le) hΘi.norm hP hD
  rw [mul_div_assoc]
  nlinarith [Real.sqrt_nonneg 2]

/-- **Taubes's area inequality: no large-parameter solutions for a label of negative area.**
Under the hypotheses of `TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`, if the
area of the cutoff current is at most `-a` with `a > 0`, then `r ≤ 2 K² / a²`, with `K` the
constant of the cone defect estimate. On a closed symplectic four-manifold the area is
`2π ⟨c₁(E) ∪ [ω], [X]⟩`, so for a label with `⟨c₁(E) ∪ [ω], [X]⟩ < 0` the large-parameter
equations have no solutions with these coarse constants once `r > 2 K² / a²`, where
`a = -2π ⟨c₁(E) ∪ [ω], [X]⟩`. -/
theorem le_two_mul_sq_div_sq_of_integral_inner_kahlerForm_le_neg [IsFiniteMeasure μ]
    {F η Θ : X → ⋀[ℝ]^2 V}
    {φ β : X → positiveHalfSpinors o ρ} {Dα Dbar : X → V →L[ℝ] ℂ} {Dβ : X → Fβ} {a : ℝ}
    (ha : 0 < a) (harea : ∫ x, ⟪J.kahlerForm, Θ x⟫ ∂μ ≤ -a)
    (hΘi : Integrable Θ μ)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r) (hN : 0 ≤ N)
    (hχ : ∀ s, χ s ∈ Icc 0 1) (hχ₁ : ∀ s, 1 / 2 < s → χ s = 1) (hχ' : ∀ s, deriv χ s ∈ Icc 0 M)
    (hφ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hF : ∀ᵐ x ∂μ, F x + o.hodgeStar hkl (F x) = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 V) - η x)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ N)
    (hFm : ∀ᵐ x ∂μ, ‖(2⁻¹ : ℝ) • (F x - o.hodgeStar hkl (F x))‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hΘ : ∀ᵐ x ∂μ, ∀ u w, ⟪Θ x, ιMulti ℝ 2 ![u, w]⟫ =
      (1 - χ (‖φ x‖ ^ 2)) * ⟪F x, ιMulti ℝ 2 ![u, w]⟫ +
        2 * deriv χ (‖φ x‖ ^ 2) * (conj (Dα x u) * Dα x w).im)
    (hJlin : ∀ᵐ x ∂μ, IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Dα x - Dbar x : V →L[ℝ] ℂ) : V →ₗ[ℝ] ℂ))
    (hDα' : ∀ᵐ x ∂μ, ‖Dα x - Dbar x‖ ≤ ‖Dα x‖)
    (hδ : Integrable (fun x ↦ 1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hβ2 : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hDα2 : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ)
    (hDbar2 : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hφβ : ∀ᵐ x ∂μ, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβK : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα x - Dbar x‖ ^ 2 ∂μ) + 1)) :
    r ≤ 2 * (C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
        2 * M * (2 * C * (C + μ.real univ) +
          C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)) ^ 2 / a ^ 2 := by
  set K := C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
    2 * M * (2 * C * (C + μ.real univ) + C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)
  have h := neg_div_le_integral_inner_kahlerForm h₀ h₂₃ hQ hkl he hρ h₂ hΘi hr hC hCr hN hχ
    hχ₁ hχ' hφ hβ hF hη hFm hΘ hJlin hDα' hδ hβ2 hDα2 hDbar2 hL1 hφβ hβK hgrad hDbar
  have hq : 0 < √r := Real.sqrt_pos.2 (by linarith)
  -- From `-(√2 K) / √r ≤ -a`: `a √r ≤ √2 K`, and squaring gives `a² r ≤ 2 K²`.
  have hle : a * √r ≤ √2 * K :=
    (le_div_iff₀ hq).1 (by linarith [h.trans harea] : a ≤ √2 * K / √r)
  have hsq : (a * √r) ^ 2 ≤ (√2 * K) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hq.le) hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt zero_le_two] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

end TauCeti.SeibergWitten
