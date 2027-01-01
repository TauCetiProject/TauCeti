/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Martingale.StronglyOrthogonal
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.Martingale.Product.SingleJump
import TauCeti.Probability.Martingale.SquareIntegrable.PredictableJump
import TauCeti.Probability.Martingale.SquareIntegrable.StronglyOrthogonal
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The inner product of `ℳ²` with a single jump

Let `L` be a square-integrable martingale, `S` a stopping time, and `ξ` a square-integrable random
variable known at time `S` such that `ξ 1_{S < ∞}` is centered given the strict past `𝓕_{S−}`. Then
the inner product in `ℳ²` of `L` with the martingale `ξ 1_{[[S, ∞[[}` only sees the jump of `L` at
time `S`:

`⟪L, ξ 1_{[[S, ∞[[}⟫ = E[⟪L_S - L_{S−}, ξ⟫ 1_{S < ∞}]`

(`TauCeti.SquareIntegrable.inner_eq_integral_of_indist_singleJump`). In particular the two
martingales are strongly orthogonal (`TauCeti.IsStronglyOrthogonal`), which means that
`⟪L, ξ 1_{[[S, ∞[[}⟫` is a martingale, when `L` almost surely does not jump at `S`
(`TauCeti.SquareIntegrable.isStronglyOrthogonal_of_indist_singleJump`). Both follow from a statement
about processes: `⟪L, ξ 1_{[[S, ∞[[}⟫ - ⟪L_S - L_{S−}, ξ⟫ 1_{[[S, ∞[[}` is a martingale
(`TauCeti.IsSquareIntegrable.martingale_bilin_singleJump_sub`), which is proved for a general
continuous bilinear map in place of the inner product.

The martingales `Z` which are strongly orthogonal to `X` form a closed subset of `ℳ²`
(`TauCeti.SquareIntegrable.isClosed_setOf_isStronglyOrthogonal`, in
`TauCeti.Probability.Martingale.SquareIntegrable.StronglyOrthogonal`), so both statements pass to
convergent series of single jumps
(`TauCeti.SquareIntegrable.hasSum_integral_inner_of_indist_singleJump` and
`TauCeti.SquareIntegrable.isStronglyOrthogonal_of_hasSum_singleJump`).

The left value `L_{S−}` is the value at `S` of the left-limit process
(`MeasureTheory.leftLimProcess`): the left limit when the time is not isolated on the left, and the
value at its predecessor when there is one. The statements thus have content on `ℕ`, where jumps are
increments, as well as on `ℝ≥0`. At the initial time the left value is the value itself, so there is
no jump there. That `L` does not jump at `S` is the equality `L_{S−} = L_S`.

The statements in `ℳ²` take as input a martingale `Z ∈ ℳ²` which is indistinguishable from
`ξ 1_{[[S, ∞[[}`. On `{S < ∞}` the jump `ξ` is then almost surely equal to `Z_S`, which is known at
time `S` and square-integrable, so only the centering of `ξ` given the strict past is assumed. For a
centered jump (`TauCeti.IsCenteredJump`), they apply to its class in `ℳ²`
(`TauCeti.IsCenteredJump.toSquareIntegrable`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.21.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 17.5.

## Provenance

The statements on the inner product with a single jump and on strong orthogonality are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/MartingaleStructure/PredictableJump.lean` and
`BrownianMotion/MartingaleStructure/PredictableJumpPart.lean` by Rémy Degenne, declarations
`IsSquareIntegrable.integral_inner_limitProcess_singleJump`,
`IsSquareIntegrable.isStronglyOrthogonal_singleJump`, `hasSum_inner_tsum_toSquareIntegrable` and
`isStronglyOrthogonal_tsum_toSquareIntegrable`. The proofs are different: they go through the
product process of `TauCeti.Probability.Martingale.Product.SingleJump`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι}

namespace IsSquareIntegrable

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {L : ι → Ω → E} {ξ : Ω → F}

omit [CompleteSpace F] [CompleteSpace G] in
/-- The product of the left value `L_{S−}` with a jump at time `S` is integrable at every time at
which the jump is in `L²`. -/
private theorem integrable_singleJump_bilin_leftLimProcess (hL : IsSquareIntegrable L 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (hS : IsStoppingTime 𝓕 S) {t : ι}
    (hξ2 : MemLp (singleJump S ξ t) 2 P) :
    Integrable (singleJump S (fun ω ↦ B (stoppedValue (leftLimProcess L) S ω) (ξ ω)) t) P := by
  have h := hS.memLp_singleJump (hL.memLp_two_indicator_stoppedValue_leftLimProcess hS) t
  rw [singleJump_indicator_lt_top, singleJump_eq_indicator] at h
  rw [singleJump_eq_indicator] at hξ2 ⊢
  exact h.integrable_indicator_bilin B hξ2

/-- **Product of a square-integrable martingale with a centered jump.** Let `L` be a
square-integrable martingale, `S` a stopping time, and `ξ` known at time `S`, with `ξ 1_{S < ∞}`
integrable and centered given the strict past of `S`, and `ξ 1_{S ≤ t}` in `L²` for every time `t`.
Then `B (L, ξ 1_{[[S, ∞[[}) - B (L_S - L_{S−}, ξ) 1_{[[S, ∞[[}` is a martingale. -/
theorem martingale_bilin_singleJump_sub (hL : IsSquareIntegrable L 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) P)
    (hξ2 : ∀ t, MemLp (singleJump S ξ t) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) - singleJump S
      (fun ω ↦ B (stoppedValue L S ω - stoppedValue (leftLimProcess L) S ω) (ξ ω)) t ω) 𝓕 P := by
  borelize ι
  have hrc (ω : Ω) := (hL.isCadlag ω).isRightContinuous
  exact hL.martingale.bilin_singleJump_sub_of_memLp B
    hL.isStronglyProgressive
    (.of_forall hrc) hL.memLp_two hS hξ hξint hξ2 hcond
    (hL.martingale.stronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess
      (fun ω ↦ (hL.isCadlag ω).tendsto_nhdsLT) S)
    fun t ↦ hL.integrable_singleJump_bilin_leftLimProcess B hS (hξ2 t)

/-- **Expected product with a centered jump**, at a fixed time `t`: if `L` is a square-integrable
martingale, `S` is a stopping time, `ξ 1_{S < ∞}` is integrable, centered given the strict past of
`S`, and almost surely equal to a random variable known at time `S`, and `ξ 1_{S ≤ t}` is in `L²` at
this time `t`, then
`E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - L_{S−}, ξ) 1_{S ≤ t}]`. -/
theorem integral_bilin_singleJump (hL : IsSquareIntegrable L 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hS : IsStoppingTime 𝓕 S)
    (hξ : AEStronglyMeasurable[hS.measurableSpace] ({ω | S ω < ⊤}.indicator ξ) P)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) P) {t : ι}
    (hξ2 : MemLp (singleJump S ξ t) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂P = ∫ ω, singleJump S
      (fun ω ↦ B (stoppedValue L S ω - stoppedValue (leftLimProcess L) S ω) (ξ ω)) t ω ∂P := by
  exact hL.martingale.integral_bilin_singleJump_of_memLp B
    (.of_forall fun ω ↦ (hL.isCadlag ω).isRightContinuous) (hL.memLp_two t) hS hξ hξint hξ2
    hcond
    (hL.martingale.stronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess
      (fun ω ↦ (hL.isCadlag ω).tendsto_nhdsLT) S).aestronglyMeasurable
    (hL.integrable_singleJump_bilin_leftLimProcess B hS hξ2)

/-- **Expected product with a centered jump**, at infinity: if `ξ 1_{S < ∞}` is in `L²`,
centered given the strict past of `S`, and almost surely equal to a random variable known at time
`S`, then the expectations `E[B (L_t, ξ 1_{S ≤ t})]` converge to `E[B (L_S - L_{S−}, ξ) 1_{S < ∞}]`
as `t → ∞`. The value at a fixed time `t` is given by
`TauCeti.IsSquareIntegrable.integral_bilin_singleJump`. -/
theorem tendsto_integral_bilin_singleJump (hL : IsSquareIntegrable L 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (hS : IsStoppingTime 𝓕 S)
    (hξ : AEStronglyMeasurable[hS.measurableSpace] ({ω | S ω < ⊤}.indicator ξ) P)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    Tendsto (fun t ↦ ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂P) atTop
      (𝓝 (∫ ω, {ω | S ω < ⊤}.indicator (fun ω ↦
        B (stoppedValue L S ω - stoppedValue (leftLimProcess L) S ω) (ξ ω)) ω ∂P)) := by
  have hξt (t : ι) : MemLp (singleJump S ξ t) 2 P := by
    simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξ2 t
  simp only [hL.integral_bilin_singleJump B hS hξ (hξ2.integrable one_le_two) (hξt _) hcond]
  set f : Ω → G := fun ω ↦ B (stoppedValue L S ω - stoppedValue (leftLimProcess L) S ω) (ξ ω)
  have hint : Integrable ({ω | S ω < ⊤}.indicator f) P := by
    exact (hL.memLp_two_indicator_sub_leftLimProcess hS).integrable_indicator_bilin B hξ2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ ‖{ω | S ω < ⊤}.indicator f ω‖) (.of_forall fun t ↦ ?_)
    (.of_forall fun t ↦ .of_forall fun ω ↦ ?_) hint.norm
    (.of_forall fun ω ↦ tendsto_singleJump_atTop S f ω)
  · simpa only [singleJump_indicator_lt_top] using
      (hS.integrable_singleJump hint t).aestronglyMeasurable
  · simpa only [singleJump_indicator_lt_top] using
      norm_singleJump_le S ({ω | S ω < ⊤}.indicator f) t ω

/-- If the square-integrable martingale `L` almost surely does not jump at the stopping time `S`,
and `ξ` is known at time `S`, with `ξ 1_{S < ∞}` integrable and centered given the strict past of
`S`, and `ξ 1_{S ≤ t}` in `L²` for every time `t`, then the product `B (L, ξ 1_{[[S, ∞[[})` is a
martingale. The absence of a jump is the equality `L_{S−} = L_S` on `{S < ∞}`; it is no condition at
the initial time. -/
theorem martingale_bilin_singleJump (hL : IsSquareIntegrable L 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) P)
    (hξ2 : ∀ t, MemLp (singleJump S ξ t) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hjump : ∀ᵐ ω ∂P, S ω < ⊤ → stoppedValue (leftLimProcess L) S ω = stoppedValue L S ω) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω)) 𝓕 P := by
  refine hL.martingale.bilin_singleJump_of_memLp B
    (.of_forall fun ω ↦ (hL.isCadlag ω).isRightContinuous) hL.memLp_two hS hξ hξint hξ2 hcond ?_
  refine (hL.martingale.stronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess
    (fun ω ↦ (hL.isCadlag ω).tendsto_nhdsLT) S).aestronglyMeasurable.congr ?_
  filter_upwards [hjump] with ω hω
  by_cases hSω : S ω < ⊤
  · simp [hSω, hω hSω]
  · simp [hSω]

end IsSquareIntegrable

namespace SquareIntegrable

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `Z ∈ ℳ²` is the single jump `ξ 1_{[[S, ∞[[}` at a stopping time `S`, then `ξ` is almost
surely equal on `{S < ∞}` to a random variable `ζ` which is known at time `S`, with `ζ 1_{S < ∞}` in
`L²`, and `Z` is also the single jump `ζ 1_{[[S, ∞[[}`. If `ξ 1_{S < ∞}` is centered given the
strict past of `S`, so is `ζ 1_{S < ∞}`. -/
private theorem exists_jump_of_indist_singleJump {Z : SquareIntegrable E P 𝓕} {ξ : Ω → E}
    (hS : IsStoppingTime 𝓕 S)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hZ : Z ≡ᵐ[P] singleJump S ξ) :
    ∃ ζ : Ω → E, StronglyMeasurable[hS.measurableSpace] ζ ∧
      MemLp ({ω | S ω < ⊤}.indicator ζ) 2 P ∧
      P[{ω | S ω < ⊤}.indicator ζ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, S ω < ⊤ → ζ ω = ξ ω) ∧ Z ≡ᵐ[P] singleJump S ζ := by
  borelize ι
  have hae : ∀ᵐ ω ∂P, S ω < ⊤ → stoppedValue Z S ω = ξ ω := by
    filter_upwards [hZ] with ω hω hSω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hSω.ne
    rw [stoppedValue_of_eq hs.symm, hω, singleJump_of_le hs.ge]
  refine ⟨_, Z.isSquareIntegrable.isStronglyProgressive.stronglyMeasurable_stoppedValue hS,
    Z.isSquareIntegrable.memLp_two_indicator_stoppedValue hS, (condExp_congr_ae ?_).trans hcond,
    hae, ?_⟩
  · filter_upwards [hae] with ω hω
    by_cases hSω : S ω < ⊤
    · simp [hSω, hω hSω]
    · simp [hSω]
  · filter_upwards [hZ, hae] with ω h1 h2 t
    by_cases hSt : S ω ≤ t
    · rw [h1, singleJump_of_le hSt, singleJump_of_le hSt, h2 (hSt.trans_lt (WithTop.coe_lt_top t))]
    · rw [h1, singleJump_of_not_le hSt, singleJump_of_not_le hSt]

/-- **Inner product with a single jump** (He–Wang–Yan 6.21). Let `X ∈ ℳ²`, let `S` be a stopping
time, and let `Z ∈ ℳ²` be the single jump `ξ 1_{[[S, ∞[[}`, where `ξ 1_{S < ∞}` is centered given
the strict past of `S`. Then `⟪X, Z⟫ = E[⟪X_S - X_{S−}, ξ⟫ 1_{S < ∞}]`. -/
theorem inner_eq_integral_of_indist_singleJump (X : SquareIntegrable E P 𝓕)
    {Z : SquareIntegrable E P 𝓕} {ξ : Ω → E} (hS : IsStoppingTime 𝓕 S)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hZ : Z ≡ᵐ[P] singleJump S ξ) :
    ⟪X, Z⟫ = ∫ ω, {ω | S ω < ⊤}.indicator
      (fun ω ↦ ⟪stoppedValue X S ω - stoppedValue (leftLimProcess X) S ω, ξ ω⟫) ω ∂P := by
  obtain ⟨ζ, hζ, hζ2, hζcond, hζξ, hZζ⟩ := exists_jump_of_indist_singleJump hS hcond hZ
  refine (tendsto_nhds_unique (X.tendsto_integral_inner Z) ?_).trans (integral_congr_ae
    (f := {ω | S ω < ⊤}.indicator
      fun ω ↦ ⟪stoppedValue X S ω - stoppedValue (leftLimProcess X) S ω, ζ ω⟫) ?_)
  · refine (X.isSquareIntegrable.tendsto_integral_bilin_singleJump (innerSL ℝ) hS
      (hζ.indicator hS.measurableSet_lt_top).aestronglyMeasurable hζ2 hζcond).congr
        fun t ↦ integral_congr_ae ?_
    filter_upwards [hZζ.ae_eq_eval t] with ω hω
    rw [hω, innerSL_apply_apply]
  · filter_upwards [hζξ] with ω h
    by_cases hSω : S ω < ⊤
    · simp [hSω, h hSω]
    · simp [hSω]

/-- **A martingale is strongly orthogonal to the centered jumps at times where it does not jump**
(Métivier 17.5). If `X ∈ ℳ²` almost surely does not jump at the stopping time `S`, and `Z ∈ ℳ²` is
the single jump `ξ 1_{[[S, ∞[[}`, where `ξ 1_{S < ∞}` is centered given the strict past of `S`, then
`X` and `Z` are strongly orthogonal. -/
theorem isStronglyOrthogonal_of_indist_singleJump (X : SquareIntegrable E P 𝓕)
    {Z : SquareIntegrable E P 𝓕} {ξ : Ω → E} (hS : IsStoppingTime 𝓕 S)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hZ : Z ≡ᵐ[P] singleJump S ξ)
    (hjump : ∀ᵐ ω ∂P, S ω < ⊤ → stoppedValue (leftLimProcess X) S ω = stoppedValue X S ω) :
    IsStronglyOrthogonal X Z 𝓕 P := by
  obtain ⟨ζ, hζ, hζ2, hζcond, -, hZζ⟩ := exists_jump_of_indist_singleJump hS hcond hZ
  refine isStronglyOrthogonal_iff.2 <| (X.isSquareIntegrable.martingale_bilin_singleJump
    (innerSL ℝ) hS hζ (hζ2.integrable one_le_two)
    (fun t ↦ by simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hζ2 t)
    hζcond hjump).congr
      (fun t ↦ (X.isSquareIntegrable.martingale.stronglyAdapted t).inner
        (Z.isSquareIntegrable.martingale.stronglyAdapted t)) fun t ↦ ?_
  filter_upwards [hZζ.ae_eq_eval t] with ω hω
  rw [hω, innerSL_apply_apply]

/-- **Inner product with a series of single jumps.** If `w ∈ ℳ²` is the sum of the centered single
jumps `ξ k 1_{[[S k, ∞[[}`, and `X ∈ ℳ²`, then `⟪X, w⟫` is the sum of the series of the
`E[⟪X_{S k} - X_{S k −}, ξ k⟫ 1_{S k < ∞}]`. The graphs of the times `S k` need not be disjoint. -/
theorem hasSum_integral_inner_of_indist_singleJump {κ : Type*} (X : SquareIntegrable E P 𝓕)
    {S : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {Z : κ → SquareIntegrable E P 𝓕}
    {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w) (hS : ∀ k, IsStoppingTime 𝓕 (S k))
    (hcond : ∀ k, P[{ω | S k ω < ⊤}.indicator (ξ k) | 𝓕.leftMeasurableSpace (S k)] =ᵐ[P] 0)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (S k) (ξ k)) :
    HasSum (fun k ↦ ∫ ω, {ω | S k ω < ⊤}.indicator (fun ω ↦
      ⟪stoppedValue X (S k) ω - stoppedValue (leftLimProcess X) (S k) ω, ξ k ω⟫) ω ∂P) ⟪X, w⟫ := by
  simpa only [innerSL_apply_apply, X.inner_eq_integral_of_indist_singleJump (hS _) (hcond _)
    (hZ _)] using hw.mapL (innerSL ℝ X)

/-- **Strong orthogonality to a series of single jumps.** If `w ∈ ℳ²` is the sum of the centered
single jumps `ξ k 1_{[[S k, ∞[[}`, and `X ∈ ℳ²` almost surely does not jump at any of the times
`S k`, then `X` and `w` are strongly orthogonal. -/
theorem isStronglyOrthogonal_of_hasSum_singleJump {κ : Type*} (X : SquareIntegrable E P 𝓕)
    {S : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {Z : κ → SquareIntegrable E P 𝓕}
    {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w) (hS : ∀ k, IsStoppingTime 𝓕 (S k))
    (hcond : ∀ k, P[{ω | S k ω < ⊤}.indicator (ξ k) | 𝓕.leftMeasurableSpace (S k)] =ᵐ[P] 0)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (S k) (ξ k))
    (hjump : ∀ k, ∀ᵐ ω ∂P, S k ω < ⊤ →
      stoppedValue (leftLimProcess X) (S k) ω = stoppedValue X (S k) ω) :
    IsStronglyOrthogonal X w 𝓕 P :=
  X.isStronglyOrthogonal_of_hasSum hw fun k ↦
    X.isStronglyOrthogonal_of_indist_singleJump (hS k) (hcond k) (hZ k) (hjump k)

end SquareIntegrable

end TauCeti
