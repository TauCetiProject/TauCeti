/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization.Prod
public import TauCeti.Analysis.Pseudodifferential.Symbol.ConicLift
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Normed.Lp.ProdLp.Topology

/-!
# Chart operators of one factor in a product chart

Let `Op(a)` be a chart operator on a factor `ℝⁿ` of a product chart `ℝⁿ × ℝⁿ'`, localized as
`φ Op(a) ψ` by smooth compactly supported cutoffs, for instance a chart term of an operator `P` on
the first factor of a product of manifolds. A product chart reads the product in one Euclidean
space `ℝᴺ` through a linear isometry `e : ℝᴺ ≃ WithLp 2 (ℝⁿ × ℝⁿ')`, and the two factors are the
coordinates `P₁ = fst ∘ e` and `P₂ = snd ∘ e`. In this chart the amplified operator `P ⊗ 1`,
localized by a cutoff `θ` in the second factor, acts by

`u ↦ (z ↦ φ(x) θ(y) Op(a) (ψ v(·, y)) (x))`, where `(x, y) = e z` and `v = u ∘ e⁻¹`,

that is, by `φ Op(a) ψ` in the first variable with the second as a parameter. This file writes it
as a quantization on `ℝᴺ` and compares it with the quantization of the lift of `a` cut off near
the axis `P₁ ζ = 0` (`TauCeti.Symbol.conicLift`), which, unlike the uncut lift `a(P₁ z, P₁ ζ)`,
is a symbol on `ℝᴺ`.

* **The chart decomposition is exact.** Let `θ'` be a second cutoff in the second factor, equal to
  `1` on the support of `θ`, and `ρ(z) = ψ(x) θ'(y)` the input cutoff in both variables. Then
  `Op(a ∘ (P₁ × P₁)) (ρ u) (z) = θ'(y) Op(a) (ψ v(·, y)) (x)`
  (`Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul`),
  so the amplified operator is `(φ ⊗ θ) Op(a ∘ (P₁ × P₁)) ρ` exactly: since `θ θ' = θ`, the
  complementary cutoff `1 - ρ` does not contribute.
* **The cut-off lift is `O(ε ^ m)` close.** Hence the error of replacing the amplified operator by
  `(φ ⊗ θ) Op(c a) ρ`, where `c a` is the cut-off lift, is
  `(φ ⊗ θ) (Op(a ∘ (P₁ × P₁)) - Op(c a)) ρ`. For fixed spatial cutoffs `φ`, `ψ`, `θ`, `θ'` it is
  bounded from `H^s` to `H^{s - m}` by `C ε ^ m`, uniformly in the conic cutoff, the frequency
  cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`
  (`Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le`),
  by the position estimates of the cutoff error and the boundedness of multiplication by `ρ` on
  `H^s`, combined in
  `Symbol.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le`.
  For operators of order `m = 1` and `s = 1` this is the bound `C ε` from `H¹` to `L²`.

The same holds for chart operators of the second factor, amplified to `1 ⊗ Q`
(`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul`,
`TauCeti.Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_sndL_le`).
These are the chart-by-chart comparisons of the external product of two elliptic operators with
classical operators on the product, each of whose entries is a lift `P ⊗ 1` or `1 ⊗ Q`.

For `ℝᴺ = ℝ^{n + n'}` the product charts `TauCeti.prodEuclideanChartedSpace` use
`EuclideanSpace.finAddEquivProd`, which is `WithLp.ofLp` after the linear isometry
`EuclideanSpace.finAddLinearIsometryEquivProd`
(`EuclideanSpace.ofLp_finAddLinearIsometryEquivProd`), a choice of `e`. In these coordinates the
uncut lift of a symbol along either factor acts on the slices of its input
(`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_fstL_finAddLinearIsometryEquivProd`,
`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_sndL_finAddLinearIsometryEquivProd`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory WithLp FourierTransform
open scoped SchwartzMap ContDiff

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n n' : ℕ}

/-- The identification `𝕜ⁿ⁺ⁿ' ≃ 𝕜ⁿ × 𝕜ⁿ'` of `EuclideanSpace.finAddEquivProd`, as a linear
isometry onto the `L²` product `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')`. These are the coordinates in which the
product charts `TauCeti.prodEuclideanChartedSpace` read the two factors. -/
def finAddLinearIsometryEquivProd :
    EuclideanSpace 𝕜 (Fin (n + n')) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n')) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

/-- `EuclideanSpace.finAddLinearIsometryEquivProd` is `EuclideanSpace.finAddEquivProd` followed by
the identification of `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')` with `𝕜ⁿ × 𝕜ⁿ'`. -/
@[simp]
theorem ofLp_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    ofLp (finAddLinearIsometryEquivProd z) = finAddEquivProd z :=
  (rfl)

/-- The first coordinate of `EuclideanSpace.finAddLinearIsometryEquivProd`. -/
@[simp]
theorem fst_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    (finAddLinearIsometryEquivProd z).fst = (finAddEquivProd z).1 :=
  (rfl)

/-- The second coordinate of `EuclideanSpace.finAddLinearIsometryEquivProd`. -/
@[simp]
theorem snd_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    (finAddLinearIsometryEquivProd z).snd = (finAddEquivProd z).2 :=
  (rfl)

/-- `EuclideanSpace.finAddEquivProd` inverts `EuclideanSpace.finAddLinearIsometryEquivProd` on
pairs: the point of `𝕜ⁿ⁺ⁿ'` with coordinates `(x, y)` in `WithLp 2 (𝕜ⁿ × 𝕜ⁿ')` has coordinates
`(x, y)` in `𝕜ⁿ × 𝕜ⁿ'`. -/
theorem finAddEquivProd_finAddLinearIsometryEquivProd_symm_toLp
    (q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n')) :
    finAddEquivProd (finAddLinearIsometryEquivProd.symm (toLp 2 q)) = q := by
  rw [← ofLp_finAddLinearIsometryEquivProd, LinearIsometryEquiv.apply_symm_apply, ofLp_toLp]

end EuclideanSpace

namespace TauCeti

namespace Symbol

variable {N n n' : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}
  (e : CoordinateSpace N ≃ₗᵢ[ℝ] WithLp 2 (CoordinateSpace n × CoordinateSpace n'))

/-- A product `g(x) h(y)` of smooth compactly supported functions of the two factors, read in the
coordinates `e`, is smooth with compact support. -/
private theorem contDiff_and_hasCompactSupport_mul {g : CoordinateSpace n → ℝ}
    {h : CoordinateSpace n' → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    ContDiff ℝ ∞ (fun z : CoordinateSpace N ↦ g (e z).fst * h (e z).snd) ∧
      HasCompactSupport fun z : CoordinateSpace N ↦ g (e z).fst * h (e z).snd :=
  ⟨(contDiff_mul_fst_snd hg hh).comp e.contDiff,
    (WithLp.hasCompactSupport_fst_mul_snd hgc hhc).comp_homeomorph e.toHomeomorph⟩

/-! ### Chart operators of the first factor -/

/-- **The amplified chart operator of the first factor is a quantization on the product.** Let
`e : ℝᴺ ≃ WithLp 2 (ℝⁿ × ℝⁿ')` be a linear isometry and `P₁ = fst ∘ e`, let `a` be a symbol on
`ℝⁿ`, and let `ψ` on `ℝⁿ` and `θ'` on `ℝⁿ'` be smooth with compact support. For the input cutoff
`ρ(z) = ψ(x) θ'(y)`, where `(x, y) = e z`,

`Op(a ∘ (P₁ × P₁)) (ρ u) (z) = θ'(y) Op(a) (ψ v(·, y)) (x)`, with `v = u ∘ e⁻¹`.

So the quantization of the uncut lift, after the input cutoff `ρ`, is `Op(a) ψ ⊗ θ'`. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul
    (a : Symbol n V W m)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {θ' : CoordinateSpace n' → ℝ} (hθ' : ContDiff ℝ ∞ θ') (hθ'c : HasCompactSupport θ')
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (a.coefficient ∘
        ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap))
        (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u) z =
      (θ' (e z).snd : ℂ) • quantizeSchwartzValue a.coefficient (SchwartzMap.smulLeftCLM V ψ
        (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
        (e z).fst := by
  have hχ : (fun z ↦ ψ (e z).fst * θ' (e z).snd).HasTemperateGrowth :=
    (contDiff_and_hasCompactSupport_mul e hψ hψc hθ' hθ'c).2.hasTemperateGrowth
      (contDiff_and_hasCompactSupport_mul e hψ hψc hθ' hθ'c).1
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice (e z).fst
  rw [quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv e
    (a.continuous_coefficient_slice _).aestronglyMeasurable hC]
  -- The slice of `ρ u` at `y` is `θ'(y) ψ v(·, y)`.
  have hslice : SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
        (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u)) =
      (θ' (e z).snd : ℂ) • SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)) := by
    ext x
    simp [SchwartzMap.withLpSliceLeftCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hχ,
      SchwartzMap.smulLeftCLM_apply_apply (hψc.hasTemperateGrowth hψ), mul_comm (ψ x),
      mul_smul, Complex.coe_smul]
  rw [hslice, quantizeSchwartzValue_smul_right]

/-- **The cut-off lift approximates the amplified chart operator of the first factor.** Let
`e : ℝᴺ ≃ WithLp 2 (ℝⁿ × ℝⁿ')` be a linear isometry and `P₁ = fst ∘ e`, let `a` be a symbol of
order `m ≥ 0` on `ℝⁿ`, let `φ`, `ψ` on `ℝⁿ` and `θ`, `θ'` on `ℝⁿ'` be smooth with compact
support, with `θ' = 1` on the support of `θ`, and write `ρ(z) = ψ(x) θ'(y)` with `(x, y) = e z`.
For every real `s` there is a constant `C` such that the amplified chart operator

`T u (z) = φ(x) θ(y) Op(a) (ψ v(·, y)) (x)`, `v = u ∘ e⁻¹`,

and the localized quantization `(φ ⊗ θ) Op(c a) ρ` of the cut-off lift `c a`
(`TauCeti.Symbol.conicLift` along `P₁`) satisfy

`‖T u - (φ ⊗ θ) Op(c a) (ρ u)‖_{H^{s - m}} ≤ C ε ^ m ‖u‖_{H^s}`

for every Schwartz function `u` on `ℝᴺ`, every conic cutoff, every frequency cutoff, and all
`ε > 0` and `R ≥ max 1 ε⁻¹`. The Sobolev norms are the weighted `L²` norms of the Fourier
transforms. For `m = 1` and `s = 1` this is the bound `C ε` from `H¹` to `L²`. -/
theorem exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le
    (hm : 0 ≤ m) (a : Symbol n V W m) {φ ψ : CoordinateSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    {θ θ' : CoordinateSpace n' → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ' : ContDiff ℝ ∞ θ') (hθ'c : HasCompactSupport θ')
    (hθθ' : Set.EqOn θ' 1 (Function.support θ)) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R → ∀ u : 𝓢(CoordinateSpace N, V),
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
            𝓕 (fun z ↦ (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue a.coefficient
                (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
                  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
                    u))) (e z).fst -
              (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue
                (a.conicLift ((fstL 2 ℝ _ _).comp
                  e.toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne'
                  hR₁).coefficient
                (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u) z) ξ)
            2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
  set P₁ := (fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hout, houtc⟩ := contDiff_and_hasCompactSupport_mul e hφ hφc hθ hθc
  obtain ⟨hin, hinc⟩ := contDiff_and_hasCompactSupport_mul e hψ hψc hθ' hθ'c
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le
      P₁ hm a hout houtc hin hinc s
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR u ↦ ?_⟩
  -- Since `θ θ' = θ`, the amplified chart operator is `(φ ⊗ θ) Op(a ∘ (P₁ × P₁)) ρ`.
  have hT (z : CoordinateSpace N) :
      (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue a.coefficient
          (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
          (e z).fst =
        (φ (e z).fst * θ (e z).snd) • quantizeSchwartzValue (a.coefficient ∘ P₁.prodMap P₁)
          (SchwartzMap.smulLeftCLM V (fun z ↦ ψ (e z).fst * θ' (e z).snd) u) z := by
    rw [quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul e a hψ hψc
        hθ' hθ'c,
      Complex.coe_smul, smul_smul]
    by_cases h : θ (e z).snd = 0
    · simp [h]
    · rw [hθθ' h, Pi.one_apply, mul_one]
  simp_rw [hT, ← smul_sub]
  exact hest χ f hε hR₁ hR u

/-! ### Chart operators of the second factor -/

/-- **The amplified chart operator of the second factor is a quantization on the product.** Let
`e : ℝᴺ ≃ WithLp 2 (ℝⁿ × ℝⁿ')` be a linear isometry and `P₂ = snd ∘ e`, let `b` be a symbol on
`ℝⁿ'`, and let `θ'` on `ℝⁿ` and `ψ` on `ℝⁿ'` be smooth with compact support. For the input cutoff
`ρ(z) = θ'(x) ψ(y)`, where `(x, y) = e z`,

`Op(b ∘ (P₂ × P₂)) (ρ u) (z) = θ'(x) Op(b) (ψ v(x, ·)) (y)`, with `v = u ∘ e⁻¹`.

So the quantization of the uncut lift, after the input cutoff `ρ`, is `θ' ⊗ Op(b) ψ`. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul
    (b : Symbol n' V W m)
    {θ' : CoordinateSpace n → ℝ} (hθ' : ContDiff ℝ ∞ θ') (hθ'c : HasCompactSupport θ')
    {ψ : CoordinateSpace n' → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (b.coefficient ∘
        ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap))
        (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u) z =
      (θ' (e z).fst : ℂ) • quantizeSchwartzValue b.coefficient (SchwartzMap.smulLeftCLM V ψ
        (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
        (e z).snd := by
  have hχ : (fun z ↦ θ' (e z).fst * ψ (e z).snd).HasTemperateGrowth :=
    (contDiff_and_hasCompactSupport_mul e hθ' hθ'c hψ hψc).2.hasTemperateGrowth
      (contDiff_and_hasCompactSupport_mul e hθ' hθ'c hψ hψc).1
  obtain ⟨C, -, hC⟩ := b.exists_bound_coefficient_slice (e z).snd
  rw [quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv e
    (b.continuous_coefficient_slice _).aestronglyMeasurable hC]
  -- The slice of `ρ u` at `x` is `θ'(x) ψ v(x, ·)`.
  have hslice : SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
        (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u)) =
      (θ' (e z).fst : ℂ) • SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)) := by
    ext y
    simp [SchwartzMap.withLpSliceRightCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hχ,
      SchwartzMap.smulLeftCLM_apply_apply (hψc.hasTemperateGrowth hψ), mul_smul,
      Complex.coe_smul]
  rw [hslice, quantizeSchwartzValue_smul_right]

/-- **The cut-off lift approximates the amplified chart operator of the second factor.** Let
`e : ℝᴺ ≃ WithLp 2 (ℝⁿ × ℝⁿ')` be a linear isometry and `P₂ = snd ∘ e`, let `b` be a symbol of
order `m ≥ 0` on `ℝⁿ'`, let `θ`, `θ'` on `ℝⁿ` and `φ`, `ψ` on `ℝⁿ'` be smooth with compact
support, with `θ' = 1` on the support of `θ`, and write `ρ(z) = θ'(x) ψ(y)` with `(x, y) = e z`.
For every real `s` there is a constant `C` such that the amplified chart operator

`T u (z) = θ(x) φ(y) Op(b) (ψ v(x, ·)) (y)`, `v = u ∘ e⁻¹`,

and the localized quantization `(θ ⊗ φ) Op(c b) ρ` of the cut-off lift `c b`
(`TauCeti.Symbol.conicLift` along `P₂`) satisfy

`‖T u - (θ ⊗ φ) Op(c b) (ρ u)‖_{H^{s - m}} ≤ C ε ^ m ‖u‖_{H^s}`

for every Schwartz function `u` on `ℝᴺ`, every conic cutoff, every frequency cutoff, and all
`ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_sndL_le
    (hm : 0 ≤ m) (b : Symbol n' V W m) {θ θ' : CoordinateSpace n → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ' : ContDiff ℝ ∞ θ')
    (hθ'c : HasCompactSupport θ') (hθθ' : Set.EqOn θ' 1 (Function.support θ))
    {φ ψ : CoordinateSpace n' → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R → ∀ u : 𝓢(CoordinateSpace N, V),
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
            𝓕 (fun z ↦ (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue b.coefficient
                (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
                  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
                    u))) (e z).snd -
              (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue
                (b.conicLift ((sndL 2 ℝ _ _).comp
                  e.toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne'
                  hR₁).coefficient
                (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u) z) ξ)
            2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
  set P₂ := (sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hout, houtc⟩ := contDiff_and_hasCompactSupport_mul e hθ hθc hφ hφc
  obtain ⟨hin, hinc⟩ := contDiff_and_hasCompactSupport_mul e hθ' hθ'c hψ hψc
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_smulLeftCLM_le
      P₂ hm b hout houtc hin hinc s
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR u ↦ ?_⟩
  -- Since `θ θ' = θ`, the amplified chart operator is `(θ ⊗ φ) Op(b ∘ (P₂ × P₂)) ρ`.
  have hT (z : CoordinateSpace N) :
      (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue b.coefficient
          (SchwartzMap.smulLeftCLM V ψ (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u)))
          (e z).snd =
        (θ (e z).fst * φ (e z).snd) • quantizeSchwartzValue (b.coefficient ∘ P₂.prodMap P₂)
          (SchwartzMap.smulLeftCLM V (fun z ↦ θ' (e z).fst * ψ (e z).snd) u) z := by
    rw [quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul e b hθ'
        hθ'c hψ hψc,
      Complex.coe_smul, smul_smul]
    by_cases h : θ (e z).fst = 0
    · simp [h]
    · rw [mul_right_comm, hθθ' h, Pi.one_apply, mul_one]
  simp_rw [hT, ← smul_sub]
  exact hest χ f hε hR₁ hR u

/-! ### The product coordinates of `ℝⁿ⁺ⁿ'` -/

/-- `TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv` for a symbol, in the
product coordinates `EuclideanSpace.finAddLinearIsometryEquivProd`: the uncut lift of `a` along the
first coordinate acts on `u` by `Op(a)` on the slice of `u` at the second coordinate. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_finAddLinearIsometryEquivProd
    (a : Symbol n V W m) (u : 𝓢(CoordinateSpace (n + n'), V)) (z : CoordinateSpace (n + n')) :
    quantizeSchwartzValue (a.coefficient ∘
        ((fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
          ).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
        ((fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
          ).toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a.coefficient (SchwartzMap.withLpSliceLeftCLM ℂ
        (EuclideanSpace.finAddLinearIsometryEquivProd z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n')
            ).symm.toContinuousLinearEquiv u))
        (EuclideanSpace.finAddLinearIsometryEquivProd z).fst := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice
    (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n') z).fst
  exact quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv _
    (a.continuous_coefficient_slice _).aestronglyMeasurable hC u

/-- `TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv` for a symbol, in the
product coordinates `EuclideanSpace.finAddLinearIsometryEquivProd`: the uncut lift of `b` along the
second coordinate acts on `u` by `Op(b)` on the slice of `u` at the first coordinate. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_finAddLinearIsometryEquivProd
    (b : Symbol n' V W m) (u : 𝓢(CoordinateSpace (n + n'), V)) (z : CoordinateSpace (n + n')) :
    quantizeSchwartzValue (b.coefficient ∘
        ((sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
          ).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
        ((sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
          ).toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue b.coefficient (SchwartzMap.withLpSliceRightCLM ℂ
        (EuclideanSpace.finAddLinearIsometryEquivProd z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n')
            ).symm.toContinuousLinearEquiv u))
        (EuclideanSpace.finAddLinearIsometryEquivProd z).snd := by
  obtain ⟨C, -, hC⟩ := b.exists_bound_coefficient_slice
    (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n') z).snd
  exact quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv _
    (b.continuous_coefficient_slice _).aestronglyMeasurable hC u

end Symbol

end TauCeti
