/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LineDeriv
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LogInterpolation
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Adjoint
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The logarithmic estimate of Beale, Kato and Majda

Let `u` be a solenoidal field on a `d`-dimensional real inner product space `E`, with derivative
`∇u` and vorticity tensor `Ω = ∇u - (∇u)†`. The map `Ω ↦ ∇u` is a singular integral operator, so it
is not bounded on `L^∞`. It is bounded up to a logarithm of a higher norm: for `s > d / 2 + 1`,

`‖∇u‖_∞ ≤ C (‖Ω‖₂ + ‖Ω‖_∞ (1 + log⁺ (‖u‖_{Hˢ} / ‖Ω‖_∞)))`,

where `C` depends only on `E` and `s`. This is unchanged when `u` is multiplied by a constant. It
implies the more common form

`‖∇u‖_∞ ≤ C (1 + ‖Ω‖₂ + ‖Ω‖_∞ (1 + log⁺ ‖u‖_{Hˢ}))`.

Used with an energy estimate `d/dt ‖u‖_{Hˢ} ≤ C ‖∇u‖_∞ ‖u‖_{Hˢ}` for the Euler or Navier–Stokes
equations, this bounds `‖u‖_{Hˢ}` in terms of the time integral of `‖Ω‖_∞`, which is how Beale,
Kato and Majda show that the integral is infinite when a smooth solution breaks down.

All pointwise norms of operators are operator norms. Replacing them by Hilbert–Schmidt norms changes
`C` by a factor that depends only on `d`. The `Hˢ` norm of a real field is that of its
complexification, with values in `WithLp 2 (Complexification E)`.

## The argument

Let `J^r` be the Bessel potential of order `r`, let `f = ∂_v uⱼ`, and let `Ωⱼₖ = ∂ₖuⱼ - ∂ⱼuₖ`. Since
`div u = 0`, `Δf = ∑ₖ ∂ₖ ∂_v Ωⱼₖ`. For every `n`,

`f = J^{-2n} f - (2π)⁻² ∑_{i < n} ∑ₖ J^{-2(i+1)} ∂ₖ ∂_v Ωⱼₖ`.

* *Low frequencies.* For `2n > d / 2`, the operator `J^{-2n}` maps `L²` to `L^∞`, so the first term
  is bounded by `‖∇u‖₂`. The gradient energy identity bounds this by `‖Ω‖₂`.
* *High frequencies.* The operators `J^{-2(i+1)} ∂ₖ ∂_v` have order at most `0`, so they map `L^∞`
  to `B^0_{∞,∞}`. This bounds the `B^0_{∞,∞}` norm of `f - J^{-2n} f` by `‖Ω‖_∞`. Its
  `B^σ_{∞,∞}` norm, for `σ = s - 1 - d / 2 > 0`, is bounded by `‖u‖_{Hˢ}`. The `L^∞` bound then
  follows from logarithmic interpolation between the two.

The argument uses neither the singular symbol `ξₖ ξₗ / ‖ξ‖²` nor a cutoff near `ξ = 0`.

## Main statements

* `TauCeti.exists_lineDerivOp_toDistr_eq_and_norm_le_mul_posLog`: the estimate for one derivative of
  one component of a divergence-free family in `B^s_{p,q}`, with `s > d / p + 1` and values in a
  complex Banach space. The low frequencies are measured in `Lᵖ`.
* `TauCeti.exists_lpNorm_weakFDeriv_top_le_mul_posLog`: the estimate for the weak derivative of a
  real solenoidal `Hˢ` field, with the ratio of norms in the logarithm.
* `TauCeti.exists_lpNorm_weakFDeriv_top_le_one_add_posLog`: the form with `log⁺ ‖u‖_{Hˢ}`.
* `TauCeti.exists_norm_fderiv_le_one_add_posLog`: that form at every point, for a `C¹` field and its
  `TauCeti.vorticity`.

## References

* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), 61–66.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, Corollary 2.8.
-/

public section

open MeasureTheory TemperedDistribution LineDeriv
open scoped BesselPotentialSpace ENNReal SchwartzMap LineDeriv Laplacian Real

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι]

namespace TauCeti

variable [CompleteSpace F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **The high-frequency part.** If `Δf = ∑ₖ ∂_{bₖ} ∂_v aₖ` with `aₖ ∈ Lᵖ`, then `f - J^{-2n} f`
lies in `B^0_{p,∞}`, with norm at most a constant times `∑ₖ ‖aₖ‖_p`. -/
private theorem exists_toDistr_eq_sub_besselPotential_and_norm_le (φ : ContDiffBump (0 : E))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : OrthonormalBasis ι ℝ E) (v : E) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : 𝓢'(E, F)) (a : ι → Lp F p (volume : Measure E)),
      Δ f = ∑ k, ∂_{b k} (∂_{v} (a k : 𝓢'(E, F))) →
      ∃ w : BesovSpace F φ 0 p ∞,
        w.toDistr = f - besselPotential E F (-(2 * n)) f ∧ ‖w‖ ≤ K * ∑ k, ‖a k‖ := by
  -- Each term is the bounded operator `J^{-2(i+1)} ∂_{bₖ} ∂_v : Lᵖ → B^0_{p,∞} → B^{2i}_{p,∞}`.
  let R (k : ι) (i : ℕ) : Lp F p (volume : Measure E) →L[ℂ] BesovSpace F φ 0 p ∞ :=
    BesovSpace.inclusion F φ p (by positivity : (0 : ℝ) ≤ 2 * i) le_rfl ∘L
      (BesovSpace.besselPotentialEquiv F φ p ∞ (-(2 * (i + 1)))
        (by ring : (2 * i : ℝ) = -2 - -(2 * (i + 1)))).toContinuousLinearMap ∘L
      BesovSpace.lineDerivCLM F φ p ∞ (by norm_num : (-2 : ℝ) = -1 - 1) (b k) ∘L
      BesovSpace.lineDerivCLM F φ p ∞ (by norm_num : (-1 : ℝ) = 0 - 1) v ∘L
      BesovSpace.ofLpCLM F φ p
  have hR (k : ι) (i : ℕ) (x : Lp F p (volume : Measure E)) : (R k i x).toDistr =
      besselPotential E F (-(2 * (i + 1))) (∂_{b k} (∂_{v} (x : 𝓢'(E, F)))) := by
    simp [R]
  let Q (k : ι) : Lp F p (volume : Measure E) →L[ℂ] BesovSpace F φ 0 p ∞ :=
    ∑ i ∈ Finset.range n, R k i
  refine ⟨((2 * π) ^ 2)⁻¹ * ∑ k, ‖Q k‖, by positivity, fun f a hf ↦
    ⟨-((2 * π) ^ 2)⁻¹ • ∑ k, Q k (a k), ?_, ?_⟩⟩
  · rw [sub_besselPotential_neg_two_mul_eq_sum, hf, BesovSpace.toDistr_real_smul,
      ← BesovSpace.toDistrCLM_apply]
    simp only [Q, map_sum, _root_.sum_apply, BesovSpace.toDistrCLM_apply, hR]
    rw [Finset.sum_comm]
  · rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_assoc, Finset.sum_mul]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ((Q k).le_opNorm _).trans ?_)
    gcongr
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (a i)) (Finset.mem_univ k)

/-- **The low-frequency part.** For `2n > d / p` in dimension `d`, the Bessel potential `J^{-2n}` is
bounded from `Lᵖ` to `L^∞`. -/
private theorem exists_eq_besselPotential_and_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (hn : Module.finrank ℝ E * p.toReal⁻¹ < 2 * n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Lp F p (volume : Measure E), ∃ h : Lp F ∞ (volume : Measure E),
      (h : 𝓢'(E, F)) = besselPotential E F (-(2 * n)) (g : 𝓢'(E, F)) ∧ ‖h‖ ≤ K * ‖g‖ := by
  let φ : ContDiffBump (0 : E) := default
  let S : Lp F p (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
    BesovSpace.toLpCLM F φ ∞ ∞ (by simpa using hn) ∘L
      BesovSpace.inclusionOfExponentLE F φ ∞ (le_top : p ≤ ∞) ∘L
      (BesovSpace.besselPotentialEquiv F φ p ∞ (-(2 * n))
        (by ring : (2 * n : ℝ) = 0 - -(2 * n))).toContinuousLinearMap ∘L
      BesovSpace.ofLpCLM F φ p
  refine ⟨‖S‖, norm_nonneg _, fun g ↦ ⟨S g, ?_, S.le_opNorm g⟩⟩
  simp only [S, ContinuousLinearMap.comp_apply, BesovSpace.coe_toLpCLM,
    BesovSpace.toDistr_inclusionOfExponentLE, ContinuousLinearEquiv.coe_coe,
    BesovSpace.toDistr_besselPotentialEquiv, BesovSpace.toDistr_ofLpCLM]

/-- **The bound in the stronger norm.** For `s > d / p + 1` in dimension `d`, the map
`T ↦ ∂_v T - J^{-2n} ∂_v T` is bounded from `B^s_{p,q}` to `B^σ_{∞,q}`, where
`σ = s - 1 - d / p > 0`. -/
private theorem exists_toDistr_eq_lineDerivOp_sub_and_norm_le (φ : ContDiffBump (0 : E))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {s : ℝ}
    (hs : Module.finrank ℝ E * p.toReal⁻¹ + 1 < s) (v : E) (n : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ T : BesovSpace F φ s p q, ∃ w : BesovSpace F φ σ ∞ q,
      w.toDistr = ∂_{v} T.toDistr - besselPotential E F (-(2 * n)) (∂_{v} T.toDistr) ∧
        ‖w‖ ≤ K * ‖T‖ := by
  set σ : ℝ := s - 1 - Module.finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) with hσ
  let D : BesovSpace F φ s p q →L[ℂ] BesovSpace F φ σ ∞ q :=
    BesovSpace.inclusionOfExponentLE F φ q (le_top : p ≤ ∞) ∘L
      BesovSpace.lineDerivCLM F φ p q rfl v
  let P : BesovSpace F φ σ ∞ q →L[ℂ] BesovSpace F φ σ ∞ q :=
    ContinuousLinearMap.id ℂ _ -
      BesovSpace.inclusion F φ ∞ (le_add_of_nonneg_right (by positivity) : σ ≤ σ + 2 * n) le_rfl ∘L
        (BesovSpace.besselPotentialEquiv F φ ∞ q (-(2 * n))
          (by ring : σ + 2 * n = σ - -(2 * n))).toContinuousLinearMap
  have hD (T : BesovSpace F φ s p q) : (D T).toDistr = ∂_{v} T.toDistr :=
    (BesovSpace.toDistr_inclusionOfExponentLE _ _).trans (BesovSpace.toDistr_lineDerivCLM _ _ _)
  refine ⟨σ, ?_, ‖P ∘L D‖, norm_nonneg _, fun T ↦ ⟨P (D T), by simp [P, hD],
    (P ∘L D).le_opNorm T⟩⟩
  simp only [hσ, ENNReal.toReal_top, inv_zero, sub_zero]
  linarith

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The Laplacian of a derivative of a component of a divergence-free field, in terms of the
antisymmetrized derivatives. -/
private theorem laplacian_lineDerivOp_eq_sum (b : OrthonormalBasis ι ℝ E) {T : ι → 𝓢'(E, F)}
    (hT : ∑ i, ∂_{b i} (T i) = 0) (v : E) (j : ι) :
    Δ (∂_{v} (T j)) = ∑ k, ∂_{b k} (∂_{v} (∂_{b k} (T j) - ∂_{b j} (T k))) := by
  have hdiv : ∑ i, ∂_{b i} (∂_{v} (T i)) = 0 := by
    simp_rw [lineDerivOp_comm _ _ v, ← lineDerivOp_sum, hT, lineDerivOp_zero]
  rw [laplacian_eq_sum_lineDerivOp_sub_of_sum_lineDerivOp_eq_zero b hdiv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_eq_add_neg (∂_{b k} (T j)), lineDerivOp_add, lineDerivOp_neg, ← sub_eq_add_neg,
    lineDerivOp_comm _ v, lineDerivOp_comm _ v]

/-- **The logarithmic estimate for a divergence-free family.** Let `s > d / p + 1`, where `d` is the
dimension of `E`, and let the components `Tᵢ ∈ B^s_{p,q}` of a field in an orthonormal basis `b`
satisfy `∑ᵢ ∂_{bᵢ} Tᵢ = 0`. Suppose that `∂_{bₖ} Tⱼ - ∂_{bⱼ} Tₖ` is a function `aₖ ∈ L^∞` for every
`k`, and that `∂_v Tⱼ` is a function `g ∈ Lᵖ`. Then `∂_v Tⱼ` is an `L^∞` function `h`, and
`‖h‖_∞ ≤ C (‖g‖_p + A (1 + log⁺ (‖Tⱼ‖ / A)))` with `A = ∑ₖ ‖aₖ‖_∞`. The constant `C` does not depend
on the field. -/
theorem exists_lineDerivOp_toDistr_eq_and_norm_le_mul_posLog (φ : ContDiffBump (0 : E))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (b : OrthonormalBasis ι ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E * p.toReal⁻¹ + 1 < s) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ι → BesovSpace F φ s p q, ∑ i, ∂_{b i} (T i).toDistr = 0 →
      ∀ (j : ι) (a : ι → Lp F ∞ (volume : Measure E)),
      (∀ k, ∂_{b k} (T j).toDistr - ∂_{b j} (T k).toDistr = a k) →
      ∀ g : Lp F p (volume : Measure E), ∂_{v} (T j).toDistr = g →
      ∃ h : Lp F ∞ (volume : Measure E), ∂_{v} (T j).toDistr = h ∧
        ‖h‖ ≤ C * (‖g‖ + (∑ k, ‖a k‖) * (1 + log⁺ (‖T j‖ / ∑ k, ‖a k‖))) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Module.finrank ℝ E * p.toReal⁻¹)
  obtain ⟨K₁, hK₁, hhigh⟩ :=
    exists_toDistr_eq_sub_besselPotential_and_norm_le (F := F) φ ∞ b v n
  obtain ⟨K₂, hK₂, hlow⟩ := exists_eq_besselPotential_and_norm_le (E := E) (F := F) p (n := n)
    (hn.trans_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  obtain ⟨σ, hσ, K₃, hK₃, hstrong⟩ :=
    exists_toDistr_eq_lineDerivOp_sub_and_norm_le (F := F) φ p q hs v n
  set K : ℝ := K₁ + K₃ + 1
  set c : ℝ := 1 + (1 - 2 ^ (-σ))⁻¹ + (σ * Real.log 2)⁻¹
  have hc : 0 ≤ c := by
    have hgeom : 0 ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := inv_nonneg.2 <| sub_nonneg.2 <|
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hσ.le)
    positivity
  refine ⟨c * K + K₂, by positivity, fun T hT j a ha g hg ↦ ?_⟩
  set A : ℝ := ∑ k, ‖a k‖
  -- The high frequencies `∂_v Tⱼ - J^{-2n} ∂_v Tⱼ`, as elements `w₀` of `B^0_{∞,∞}` and `w₁` of
  -- `B^σ_{∞,q}`, and the low frequencies `h₂ = J^{-2n} ∂_v Tⱼ`.
  obtain ⟨w₀, hw₀, hw₀A⟩ := hhigh (∂_{v} (T j).toDistr) a <| by
    simp_rw [laplacian_lineDerivOp_eq_sum b hT v j, ha]
  obtain ⟨w₁, hw₁, hw₁T⟩ := hstrong (T j)
  obtain ⟨h₂, hh₂, hh₂g⟩ := hlow g
  refine ⟨BesovSpace.toLpCLM F φ ∞ q hσ w₁ + h₂, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_add, BesovSpace.coe_toLpCLM, hw₁, hh₂, ← hg, sub_add_cancel]
  have hh₁ : ‖BesovSpace.toLpCLM F φ ∞ q hσ w₁‖ ≤ c * (K * (A * (1 + log⁺ (‖T j‖ / A)))) :=
    BesovSpace.norm_toLpCLM_apply_le_mul_posLog_of_le hσ (hw₁.trans hw₀.symm) (by positivity)
      (hw₁T.trans (by gcongr; linarith)) (hw₀A.trans (by gcongr; linarith))
  have hX : 0 ≤ A * (1 + log⁺ (‖T j‖ / A)) :=
    mul_nonneg (by positivity) (add_nonneg zero_le_one Real.posLog_nonneg)
  have hcK : 0 ≤ c * K := by positivity
  calc _ ≤ c * (K * (A * (1 + log⁺ (‖T j‖ / A)))) + K₂ * ‖g‖ :=
        (norm_add_le _ _).trans (add_le_add hh₁ hh₂g)
    _ ≤ (c * K + K₂) * (‖g‖ + A * (1 + log⁺ (‖T j‖ / A))) := by
      nlinarith [mul_nonneg hcK (norm_nonneg g), mul_nonneg hK₂ hX]

/-- For `p ≤ r` and `s > d (1 / p - 1 / r) + 1` in dimension `d`, the directional derivatives of
elements of `B^s_{p,q}` are `Lʳ` functions. -/
private theorem exists_lineDerivOp_toDistr_eq (φ : ContDiffBump (0 : E)) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hpr : p ≤ r) {s : ℝ}
    (hs : Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) + 1 < s) (T : BesovSpace F φ s p q)
    (v : E) : ∃ h : Lp F r (volume : Measure E), ∂_{v} T.toDistr = h :=
  ⟨BesovSpace.toLpCLM F φ r q (by linarith) (BesovSpace.inclusionOfExponentLE F φ q hpr
    (BesovSpace.lineDerivCLM F φ p q rfl v T)), by
      rw [BesovSpace.coe_toLpCLM, BesovSpace.toDistr_inclusionOfExponentLE,
        BesovSpace.toDistr_lineDerivCLM]⟩

section RealField

open ContinuousLinearMap
open scoped InnerProductSpace

variable {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- The complex-valued component of a real vector along `e`. -/
private noncomputable def componentL (e : E) : E →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem componentL_apply (e x : E) : componentL e x = ((⟪e, x⟫_ℝ : ℝ) : ℂ) := by
  simp [componentL]

/-- If the distributional derivative of a component of `u` is a function, it is the component of
the weak derivative `U`. -/
private theorem ae_eq_componentL_apply (hU : HasWeakFDerivOn volume ⊤ u U) {e v : E}
    {G : Lp ℂ r (volume : Measure E)}
    (hG : ∂_{v} ((componentL e).compLp u : 𝓢'(E, ℂ)) = G) :
    G =ᵐ[volume] fun x ↦ componentL e (U x v) := by
  have h₁ := hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hG
  have h₂ := ((hU.hasWeakLineDerivOn v).clm_comp (componentL e)).congr_ae
    (ae_restrict_of_ae ((componentL e).coeFn_compLp' u).symm)
  simpa using h₁.ae_eq h₂

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The operator norm is at most the sum of the absolute values of the matrix entries. -/
private theorem norm_le_sum_sum_norm_componentL (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) :
    ‖A‖ ≤ ∑ l, ∑ j, ‖componentL (b j) (A (b l))‖ := by
  refine (A.opNorm_le_sum_norm_apply_orthonormalBasis b).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  simpa [componentL_apply, real_inner_comm] using
    (innerSL ℝ (A (b l))).opNorm_le_sum_norm_apply_orthonormalBasis b

/-- If the derivatives of the components of `u` are `Lʳ` functions, then `U ∈ Lʳ`. -/
private theorem memLp_of_forall_lineDerivOp_eq (hU : HasWeakFDerivOn volume ⊤ u U)
    (b : OrthonormalBasis ι ℝ E)
    (h : ∀ j l, ∃ G : Lp ℂ r (volume : Measure E),
      ∂_{b l} ((componentL (b j)).compLp u : 𝓢'(E, ℂ)) = G) : MemLp U r volume := by
  choose G hG using h
  have hmeas : AEStronglyMeasurable U volume := by
    simpa using hU.locallyIntegrableOn_deriv.aestronglyMeasurable
  refine (memLp_finsetSum Finset.univ fun l _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
    (Lp.memLp (G j l)).norm).of_le hmeas ?_
  have hae : ∀ᵐ x, ∀ j l, G j l x = componentL (b j) (U x (b l)) :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun l ↦ ae_eq_componentL_apply hU (hG j l)
  filter_upwards [hae] with x hx
  simp only [hx]
  exact (norm_le_sum_sum_norm_componentL b (U x)).trans (Real.le_norm_self _)

/-- The complex matrix entry `A ↦ ⟪e, A v⟫`. -/
private noncomputable def entryL (e v : E) : (E →L[ℝ] E) →L[ℝ] ℂ :=
  componentL e ∘L ContinuousLinearMap.apply ℝ E v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem entryL_apply (e v : E) (A : E →L[ℝ] E) :
    entryL e v A = ((⟪e, A v⟫_ℝ : ℝ) : ℂ) := by
  simp [entryL, componentL_apply]

/-- If `U ∈ Lʳ`, the distributional derivatives of the components of `u` are the entries of
`U`. -/
private theorem lineDerivOp_compLp_componentL (hU : HasWeakFDerivOn volume ⊤ u U)
    (hUr : MemLp U r volume) (e v : E) :
    ∂_{v} ((componentL e).compLp u : 𝓢'(E, ℂ)) =
      ((entryL e v).compLp (hUr.toLp U) : Lp ℂ r (volume : Measure E)) := by
  refine HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq ?_
  refine (((hU.hasWeakLineDerivOn v).clm_comp (componentL e)).congr_ae
    (ae_restrict_of_ae ((componentL e).coeFn_compLp' u).symm)).congr_ae_deriv
    (ae_restrict_of_ae ?_)
  filter_upwards [(entryL e v).coeFn_compLp (hUr.toLp U), hUr.coeFn_toLp] with x hx hx'
  rw [hx, hx', entryL_apply, componentL_apply]

/-- For unit vectors `e` and `v`, the entry `⟪e, U v⟫` has `Lʳ` norm at most that of `U`. -/
private theorem norm_compLp_entryL_le (hUr : MemLp U r volume) {e v : E} (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) :
    ‖((entryL e v).compLp (hUr.toLp U) : Lp ℂ r (volume : Measure E))‖ ≤ lpNorm U r volume := by
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hUr.coeFn_toLp, ← one_mul ‖hUr.toLp U‖]
  refine ((entryL e v).norm_compLp_le _).trans ?_
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [entryL_apply, Complex.norm_real, one_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  simpa [he, hv] using A.le_opNorm v

/-- The components of a solenoidal field have distributional divergence zero. -/
private theorem sum_lineDerivOp_compLp_componentL (hdiv : IsSolenoidalOn volume ⊤ u)
    (hU : HasWeakFDerivOn volume ⊤ u U) (hUr : MemLp U r volume) (b : OrthonormalBasis ι ℝ E) :
    ∑ i, ∂_{b i} ((componentL (b i)).compLp u : 𝓢'(E, ℂ)) = 0 := by
  simp_rw [lineDerivOp_compLp_componentL hU hUr, ← Lp.toTemperedDistribution_sum]
  suffices h : ∑ i, (entryL (b i) (b i)).compLp (hUr.toLp U) = 0 by
    rw [h, Lp.toTemperedDistribution_zero]
  have htr : (fun x ↦ LinearMap.trace ℝ E (U x).toLinearMap) =ᵐ[volume] 0 := by
    simpa using hU.hasWeakDivergenceOn.ae_eq (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hdiv)
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (entryL (b i) (b i)).compLp (hUr.toLp U),
    ae_all_iff.2 fun i ↦ (entryL (b i) (b i)).coeFn_compLp (hUr.toLp U), hUr.coeFn_toLp, htr]
    with x hsum hi hx hx0
  rw [hsum, Finset.sum_apply]
  simp only [hi, hx, entryL_apply, Pi.zero_apply]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  simpa [LinearMap.trace_eq_sum_inner _ b] using hx0

/-- The antisymmetrized derivatives of the components of `u` are the entries of `U - U†`. -/
private theorem exists_lineDerivOp_sub_eq_and_norm_le (hU : HasWeakFDerivOn volume ⊤ u U)
    (hUr : MemLp U r volume) (b : OrthonormalBasis ι ℝ E) (j k : ι) :
    ∃ a : Lp ℂ r (volume : Measure E),
      ∂_{b k} ((componentL (b j)).compLp u : 𝓢'(E, ℂ)) -
        ∂_{b j} ((componentL (b k)).compLp u : 𝓢'(E, ℂ)) = a ∧
      ‖a‖ ≤ lpNorm (fun x ↦ U x - adjoint (U x)) r volume := by
  refine ⟨(entryL (b j) (b k)).compLp (hUr.toLp U) - (entryL (b k) (b j)).compLp (hUr.toLp U),
    ?_, ?_⟩
  · simp_rw [lineDerivOp_compLp_componentL hU hUr, Lp.toTemperedDistribution_sub]
  rw [Lp.norm_def, toReal_eLpNorm]
  refine (lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1) (Lp.aestronglyMeasurable _)
    (hUr.sub hUr.adjoint) ?_).trans_eq (one_mul _)
  filter_upwards [Lp.coeFn_sub ((entryL (b j) (b k)).compLp (hUr.toLp U))
    ((entryL (b k) (b j)).compLp (hUr.toLp U)), (entryL (b j) (b k)).coeFn_compLp (hUr.toLp U),
    (entryL (b k) (b j)).coeFn_compLp (hUr.toLp U), hUr.coeFn_toLp] with x hsub h₁ h₂ hx
  have hentry : ⟪b j, U x (b k)⟫_ℝ - ⟪b k, U x (b j)⟫_ℝ =
      ⟪b j, (U x - adjoint (U x)) (b k)⟫_ℝ := by
    rw [_root_.sub_apply, inner_sub_right, adjoint_inner_right, real_inner_comm (U x (b j))]
  rw [hsub, Pi.sub_apply, h₁, h₂, hx, entryL_apply, entryL_apply, ← Complex.ofReal_sub, hentry,
    Complex.norm_real, one_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  simpa using (U x - adjoint (U x)).le_opNorm (b k)

/-- The component along `e` of the complexification of `u` is the complexification of the
component of `u`. -/
private theorem toDistr_postcomp_innerSL {s : ℝ}
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    (hw : w.toDistr =
      ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u : Lp _ 2 volume))
    (e : E) :
    (BesselPotentialSpace.postcomp E s 2
      (innerSL ℂ (WithLp.complexificationOfRealₗᵢ E e)) w).toDistr = (componentL e).compLp u := by
  ext ψ
  rw [BesselPotentialSpace.toDistr_postcomp_apply, hw, ← Lp.toTemperedDistribution_compLp_apply]
  congr 2
  refine Lp.ext ?_
  filter_upwards [(innerSL ℂ (WithLp.complexificationOfRealₗᵢ E e)).coeFn_compLp
    ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u),
    (WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp u,
    (componentL e).coeFn_compLp u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, innerSL_apply_apply, componentL_apply]
  exact WithLp.inner_complexificationOfRealₗᵢ e (u x)

/-- The components of a real `Hˢ` field lie in `B^s_{2,∞}`, with norms bounded by its `Hˢ`
norm. -/
private theorem exists_toDistr_eq_compLp_componentL_and_norm_le (φ : ContDiffBump (0 : E))
    (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : Lp E 2 (volume : Measure E)}
      {w : H^{s}(E, WithLp 2 (Complexification E))},
      w.toDistr =
        ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u : Lp _ 2 volume) →
      ∀ e : E, ‖e‖ = 1 → ∃ T : BesovSpace ℂ φ s 2 ∞,
        T.toDistr = (componentL e).compLp u ∧ ‖T‖ ≤ K * ‖w‖ := by
  set B : H^{s}(E, ℂ) →L[ℂ] BesovSpace ℂ φ s 2 ∞ := BesselPotentialSpace.toBesovSpace φ
  refine ⟨‖B‖, norm_nonneg _, fun {u w} hw e he ↦ ⟨B (BesselPotentialSpace.postcomp E s 2
    (innerSL ℂ (WithLp.complexificationOfRealₗᵢ E e)) w), ?_, ?_⟩⟩
  · rw [← toDistr_postcomp_innerSL hw]
    exact BesselPotentialSpace.toDistr_toBesovSpace _
  · have hpost : ‖BesselPotentialSpace.postcomp E s 2
        (innerSL ℂ (WithLp.complexificationOfRealₗᵢ E e))‖ ≤ 1 :=
      (BesselPotentialSpace.norm_postcomp_le _).trans_eq (by
        rw [innerSL_apply_norm, LinearIsometry.norm_map, he])
    refine (B.le_opNorm _).trans ?_
    gcongr
    simpa using ContinuousLinearMap.le_of_opNorm_le _ hpost w

/-- For `s > d / 2 + 1`, the weak derivative of a real `Hˢ` field is square integrable and
essentially bounded. -/
private theorem memLp_two_and_memLp_top {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    (hw : w.toDistr =
      ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u : Lp _ 2 volume))
    (hU : HasWeakFDerivOn volume ⊤ u U) : MemLp U 2 volume ∧ MemLp U ∞ volume := by
  have hd : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨K, -, hK⟩ := exists_toDistr_eq_compLp_componentL_and_norm_le (E := E) default s
  choose T hT _ using fun j ↦ hK hw (b j) (b.norm_eq_one j)
  refine ⟨memLp_of_forall_lineDerivOp_eq hU b fun j l ↦ ?_,
    memLp_of_forall_lineDerivOp_eq hU b fun j l ↦ ?_⟩ <;> rw [← hT]
  · exact exists_lineDerivOp_toDistr_eq _ le_rfl (by rw [sub_self, mul_zero]; linarith) _ _
  · refine exists_lineDerivOp_toDistr_eq _ le_top ?_ _ _
    simpa [div_eq_mul_inv] using hs

/-- The logarithmic estimate for one entry of the derivative. -/
private theorem exists_lineDerivOp_compLp_componentL_eq_and_norm_le {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) / 2 + 1 < s) (b : OrthonormalBasis ι ℝ E) (l : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E}
      {w : H^{s}(E, WithLp 2 (Complexification E))},
      w.toDistr =
        ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u : Lp _ 2 volume) →
      IsSolenoidalOn volume ⊤ u → HasWeakFDerivOn volume ⊤ u U →
      ∀ j, ∃ h : Lp ℂ ∞ (volume : Measure E),
        ∂_{b l} ((componentL (b j)).compLp u : 𝓢'(E, ℂ)) = h ∧
        ‖h‖ ≤ C * (lpNorm (fun x ↦ U x - adjoint (U x)) 2 volume +
          lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume *
            (1 + log⁺ (‖w‖ / lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume))) := by
  let φ : ContDiffBump (0 : E) := default
  obtain ⟨C, hC₀, hC⟩ := exists_lineDerivOp_toDistr_eq_and_norm_le_mul_posLog (F := ℂ) φ 2 ∞ b
    (by simpa [div_eq_mul_inv] using hs) (b l)
  obtain ⟨K, hK₀, hK⟩ := exists_toDistr_eq_compLp_componentL_and_norm_le φ s
  set c : ℝ := √(Module.finrank ℝ E / 2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  set D : ℝ := Fintype.card ι + K + 1
  have hD : 0 < D := by positivity
  refine ⟨C * (c + D), by positivity, fun {u U w} hw hdiv hU j ↦ ?_⟩
  obtain ⟨hU₂, hUtop⟩ := memLp_two_and_memLp_top hs hw hU
  choose T hT hTn using fun j ↦ hK hw (b j) (b.norm_eq_one j)
  choose a ha haW using fun k ↦ exists_lineDerivOp_sub_eq_and_norm_le hU hUtop b j k
  set W₂ : ℝ := lpNorm (fun x ↦ U x - adjoint (U x)) 2 volume
  set W : ℝ := lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume
  have hg := lineDerivOp_compLp_componentL hU hU₂ (b j) (b l)
  obtain ⟨h, hh, hhn⟩ := hC T
    (by simpa only [hT] using sum_lineDerivOp_compLp_componentL hdiv hU hU₂ b) j a
    (fun k ↦ by simpa only [hT] using ha k) _ ((congrArg _ (hT j)).trans hg)
  refine ⟨h, by rw [← hT, hh], hhn.trans ?_⟩
  have hgn : ‖(entryL (b j) (b l)).compLp (hU₂.toLp U)‖ ≤ c * W₂ := by
    refine le_trans ?_ (hdiv.lpNorm_two_le_mul_lpNorm_sub_adjoint hU (Lp.memLp u) hU₂)
    exact norm_compLp_entryL_le hU₂ (b.norm_eq_one j) (b.norm_eq_one l)
  have hA : ∑ k, ‖a k‖ ≤ D * W := calc
    ∑ k, ‖a k‖ ≤ ∑ _k : ι, W := Finset.sum_le_sum fun k _ ↦ haW k
    _ = Fintype.card ι * W := by simp
    _ ≤ D * W := by
      gcongr
      · exact lpNorm_nonneg
      · linarith
  have hTD : ‖T j‖ ≤ D * ‖w‖ := (hTn j).trans <| by
    gcongr
    linarith [(Fintype.card ι).cast_nonneg (α := ℝ)]
  have hlog := Real.mul_one_add_posLog_div_mono (by positivity) hA (norm_nonneg (T j)) hTD
  rw [mul_div_mul_left _ _ hD.ne', mul_assoc] at hlog
  have hW₂ : 0 ≤ W₂ := lpNorm_nonneg
  have hX : 0 ≤ W * (1 + log⁺ (‖w‖ / W)) :=
    mul_nonneg lpNorm_nonneg (add_nonneg zero_le_one Real.posLog_nonneg)
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg hD.le hW₂, mul_nonneg hc hX]

/-- **The logarithmic estimate of Beale, Kato and Majda.** Let `s > d / 2 + 1`, where `d` is the
dimension of `E`. There is a constant `C` such that the following holds for every solenoidal
`u ∈ L²(E; E)` whose complexification is `w ∈ Hˢ`. If `U` is the weak derivative of `u` and
`Ω = U - U†`, then `U ∈ L² ∩ L^∞` and
`‖U‖_∞ ≤ C (‖Ω‖₂ + ‖Ω‖_∞ (1 + log⁺ (‖w‖_{Hˢ} / ‖Ω‖_∞)))`. -/
theorem exists_lpNorm_weakFDeriv_top_le_mul_posLog {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E}
      {w : H^{s}(E, WithLp 2 (Complexification E))},
      w.toDistr =
        ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u : Lp _ 2 volume) →
      IsSolenoidalOn volume ⊤ u → HasWeakFDerivOn volume ⊤ u U →
      MemLp U 2 volume ∧ MemLp U ∞ volume ∧
        lpNorm U ∞ volume ≤ C * (lpNorm (fun x ↦ U x - adjoint (U x)) 2 volume +
          lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume *
            (1 + log⁺ (‖w‖ / lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume))) := by
  set b := stdOrthonormalBasis ℝ E
  choose C hC₀ hC using exists_lineDerivOp_compLp_componentL_eq_and_norm_le hs b
  refine ⟨∑ l, ∑ _j : Fin (Module.finrank ℝ E), C l,
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ hC₀ l,
    fun {u U w} hw hdiv hU ↦ ?_⟩
  obtain ⟨hU₂, hUtop⟩ := memLp_two_and_memLp_top hs hw hU
  refine ⟨hU₂, hUtop, ?_⟩
  choose h hh hhn using fun l ↦ hC l hw hdiv hU
  simp_rw [Finset.sum_mul]
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hUtop.coeFn_toLp]
  refine Lp.norm_le_of_ae_bound_top (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
    (norm_nonneg _).trans (hhn l j)) ?_
  have hae : ∀ᵐ x, ∀ l j, h l j x = componentL (b j) (U x (b l)) :=
    ae_all_iff.2 fun l ↦ ae_all_iff.2 fun j ↦ ae_eq_componentL_apply hU (hh l j)
  have hbound : ∀ᵐ x, ∀ l j, ‖h l j x‖ ≤ ‖h l j‖ :=
    ae_all_iff.2 fun l ↦ ae_all_iff.2 fun j ↦ Lp.ae_norm_le_norm_top _
  filter_upwards [hUtop.coeFn_toLp, hae, hbound] with x hx hx₁ hx₂
  rw [hx]
  refine (norm_le_sum_sum_norm_componentL b (U x)).trans
    (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← hx₁]
  exact (hx₂ l j).trans (hhn l j)

/-- **The logarithmic estimate of Beale, Kato and Majda**, with only the `Hˢ` norm in the
logarithm: `‖U‖_∞ ≤ C (1 + ‖Ω‖₂ + ‖Ω‖_∞ (1 + log⁺ ‖w‖_{Hˢ}))`, under the hypotheses of
`TauCeti.exists_lpNorm_weakFDeriv_top_le_mul_posLog`. The norms on the right are finite, because
that theorem also gives `U ∈ L² ∩ L^∞`. -/
theorem exists_lpNorm_weakFDeriv_top_le_one_add_posLog {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E}
      {w : H^{s}(E, WithLp 2 (Complexification E))},
      w.toDistr =
        ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp u : Lp _ 2 volume) →
      IsSolenoidalOn volume ⊤ u → HasWeakFDerivOn volume ⊤ u U →
      lpNorm U ∞ volume ≤ C * (1 + lpNorm (fun x ↦ U x - adjoint (U x)) 2 volume +
        lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume * (1 + log⁺ ‖w‖)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lpNorm_weakFDeriv_top_le_mul_posLog hs
  refine ⟨C, hC₀, fun {u U w} hw hdiv hU ↦ (hC hw hdiv hU).2.2.trans
    (mul_le_mul_of_nonneg_left ?_ hC₀)⟩
  linarith [Real.mul_one_add_posLog_div_le_one_add
    (x := lpNorm (fun x ↦ U x - adjoint (U x)) ∞ volume) lpNorm_nonneg ‖w‖]

/-- **The logarithmic estimate of Beale, Kato and Majda for `C¹` fields.** Let `s > d / 2 + 1`,
where `d` is the dimension of `E`. There is a constant `C` such that every divergence-free `C¹`
field `u ∈ L²(E; E)` with vorticity `Ω` whose complexification is `w ∈ Hˢ` satisfies
`‖∇u(x)‖ ≤ C (1 + ‖Ω‖₂ + ‖Ω‖_∞ (1 + log⁺ ‖w‖_{Hˢ}))` at every point `x`. -/
theorem exists_norm_fderiv_le_one_add_posLog {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → E} (hu₂ : MemLp u 2 volume)
      {w : H^{s}(E, WithLp 2 (Complexification E))},
      w.toDistr = ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp
        (hu₂.toLp u) : Lp _ 2 volume) →
      ContDiff ℝ 1 u → (∀ x, LinearMap.trace ℝ E (fderiv ℝ u x) = 0) →
      ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + lpNorm (vorticity u) 2 volume +
        lpNorm (vorticity u) ∞ volume * (1 + log⁺ ‖w‖)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lpNorm_weakFDeriv_top_le_one_add_posLog hs
  refine ⟨C, hC₀, fun {u} hu₂ {w} hw hu hdiv ↦ ?_⟩
  have hae : u =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens E) : Set E)] hu₂.toLp u :=
    ae_restrict_of_ae hu₂.coeFn_toLp.symm
  have hU : HasWeakFDerivOn volume ⊤ (hu₂.toLp u) (fderiv ℝ u) :=
    hu.contDiffOn.hasWeakFDerivOn_fderiv.congr_ae hae
  have hsol : IsSolenoidalOn volume ⊤ (hu₂.toLp u) :=
    (hu.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x).congr_ae hae
  have hbound := hC hw hsol hU
  simp_rw [← vorticity_eq_fderiv_sub_adjoint] at hbound
  intro x
  refine le_trans ?_ hbound
  refine (Continuous.ae_le_iff_le volume (hu.continuous_fderiv one_ne_zero).norm
    continuous_const).1 ?_ x
  exact ae_le_lpNorm_exponent_top (memLp_two_and_memLp_top hs hw hU).2

end RealField

end TauCeti
