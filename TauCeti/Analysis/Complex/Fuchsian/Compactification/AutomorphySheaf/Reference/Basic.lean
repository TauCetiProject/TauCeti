/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Chart
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Automorphy.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv

/-!
# The reference section of a `1`-form on a compactified quotient

Let `Γ ≤ PSL(2, ℝ)` be discrete and let `π : ℍ → X(Γ)` be the projection to the compactified
quotient. A `1`-form `ω` on `X(Γ)` pulls back to `π^* ω = f(τ) dτ`, where `f`
(`Subgroup.CompactifiedQuotient.pullbackCoeff`) satisfies the weight-two transformation law
`f(γ τ) = (c τ + d)² f(τ)` for `γ ∈ Γ`. So `f ^ n` is a meromorphic reference section of weight
`2 n`, through which the even-weight automorphy sheaf becomes a divisor sheaf
(`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`).

When `ω` is meromorphic, at a point `τ` whose stabilizer has order `e` the order of `f` is
`e · ord_{π τ} ω + e - 1` (`Subgroup.CompactifiedQuotient.meromorphicOrderAt_pullbackCoeff`), the
`e - 1` coming from the ramification of `π`. Near a cusp, `f` is the coefficient of `ω` in the
cusp chart times `dq / dτ` (`Subgroup.CompactifiedQuotient.pullbackCoeff_eq_coeff_cuspChart_mul`),
so `f ^ n` is the weight-`2 n` automorphy frame times `c(q) ^ n (2πi / w) ^ n q ^ n`
(`Subgroup.CompactifiedQuotient.pullbackCoeff_pow_eq`).

## Main declarations

* `Subgroup.CompactifiedQuotient.pullbackCoeff`: the coefficient `f` of `π^* ω`.
* `Subgroup.CompactifiedQuotient.pullbackCoeff_smul`: the weight-two transformation law of `f`.
* `Subgroup.CompactifiedQuotient.pullbackCoeffPow`: `f ^ n` as a meromorphic function on `ℍ`.
* `Subgroup.CompactifiedQuotient.meromorphicLift`: the function `(φ ∘ π) f ^ n` on `ℍ` attached
  to a meromorphic function `φ` on `X(Γ)`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Chapter 3.
-/

public noncomputable section

open Filter Function IsManifold MulAction Set TauCeti UpperHalfPlane
open scoped Manifold MatrixGroups OnePoint Topology
open TauCeti.RiemannSurface
open TauCeti.Subgroup.CuspDatum (coordinate differentialFrame horodisc)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] (ω : OneForm Γ.CompactifiedQuotient)

/-- The coefficient `f` of the pullback `π^* ω = f(τ) dτ` of a `1`-form `ω` on `X(Γ)` along the
projection `π : ℍ → X(Γ)`. -/
def pullbackCoeff (τ : ℍ) : ℂ :=
  (ω.pullback fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) :
    Γ.CompactifiedQuotient)).coeff (chartAt ℂ τ) (chartAt ℂ τ τ)

/-- **The weight-two transformation law.** -/
theorem pullbackCoeff_smul {g : SL(2, ℝ)} (hg : (g : PSL(2, ℝ)) ∈ Γ) (τ : ℍ) :
    pullbackCoeff ω (g • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2 * pullbackCoeff ω τ := by
  set π : ℍ → Γ.CompactifiedQuotient := fun σ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ)
  have hgd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun σ : ℍ ↦ g • σ := by
    simpa only [Matrix.SpecialLinearGroup.mapGL_smul] using
      mdifferentiable_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp)
  have hinv : π ∘ (fun σ : ℍ ↦ g • σ) = π := funext fun σ ↦
    congrArg ofQuotient (Quotient.sound ⟨⟨_, hg⟩, (UpperHalfPlane.pslMk_smul g σ)⟩)
  have h := OneForm.coeff_pullback (ω.pullback π) (chart_mem_maximalAtlas τ)
    (chart_mem_maximalAtlas (g • τ)) (mem_chart_source ℂ τ) (mem_chart_source ℂ (g • τ)) (hgd τ)
  have hπ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π :=
    Γ.mdifferentiable_ofQuotient_comp_quotientMk
  rw [← OneForm.pullback_comp ω hgd hπ, hinv] at h
  have hderiv : deriv ((chartAt ℂ (g • τ) ∘ fun σ : ℍ ↦ g • σ) ∘ (chartAt ℂ τ).symm)
      (chartAt ℂ τ τ) = (denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2)⁻¹ := by
    rw [← Matrix.SpecialLinearGroup.smulDeriv_coe,
      ← Matrix.ProjectiveSpecialLinearGroup.deriv_coe_smul]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq
      (chartAt ℂ (g • τ) ∘ fun σ : ℍ ↦ g • σ) τ] with w hw
    rw [hw]
    -- The chart of `ℍ` is the inclusion into `ℂ`, and `(g : PSL(2, ℝ))` acts as `g`, both by
    -- definition.
    rfl
  simp only [pullbackCoeff]
  rw [hderiv] at h
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2 ≠ 0 :=
    pow_ne_zero _ (denom_ne_zero _ _)
  rw [h, mul_comm (_ ^ 2), inv_mul_cancel_right₀ hd]

/-- On the upper half-plane, the coefficient of a `1`-form in the chart at `τ` is, near `τ`, the
function of the point of `ℍ`. -/
private theorem coeff_eventuallyEq_pullbackCoeff (τ : ℍ) :
    (pullbackCoeff ω) ∘ (chartAt ℂ τ).symm =ᶠ[𝓝 (chartAt ℂ τ τ)]
      (ω.pullback fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) :
        Γ.CompactifiedQuotient)).coeff (chartAt ℂ τ) := by
  filter_upwards [(chartAt ℂ τ).open_target.mem_nhds (mem_chart_target ℂ τ)] with w hw
  simp only [Function.comp_apply, pullbackCoeff]
  exact congrArg _ ((chartAt ℂ τ).right_inv hw)

/-- The coefficient of the pullback is meromorphic where `ω` is. -/
theorem meromorphicAt_pullbackCoeff {τ : ℍ}
    (hω : ω.MeromorphicAt (ofQuotient (Quotient.mk _ τ))) :
    RiemannSurface.MeromorphicAt (pullbackCoeff ω) τ := by
  rw [RiemannSurface.meromorphicAt_def]
  have h := OneForm.MeromorphicAt.pullback (f := fun σ : ℍ ↦ (ofQuotient (Quotient.mk _ σ) :
    Γ.CompactifiedQuotient)) (x := τ) hω
    (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk)
  rw [OneForm.meromorphicAt_def] at h
  exact h.congr ((coeff_eventuallyEq_pullbackCoeff ω τ).symm.filter_mono nhdsWithin_le_nhds)

/-- The coefficient of the pullback is holomorphic where `ω` is. -/
theorem mdifferentiableAt_pullbackCoeff {τ : ℍ}
    (hω : ω.HolomorphicAt (ofQuotient (Quotient.mk _ τ))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pullbackCoeff ω) τ := by
  have h := OneForm.HolomorphicAt.pullback (f := fun σ : ℍ ↦ (ofQuotient (Quotient.mk _ σ) :
    Γ.CompactifiedQuotient)) (x := τ) hω
    (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk)
  rw [OneForm.holomorphicAt_def] at h
  rw [TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm]
  simpa using (h.congr (coeff_eventuallyEq_pullbackCoeff ω τ).symm).differentiableAt

/-- The coefficient of `π^* η` at `τ` depends only on the value of `η` at `π τ`: if
`η (π τ) = c • ω (π τ)`, then the coefficient of `π^* η` at `τ` is `c` times that of `π^* ω`. -/
theorem pullbackCoeff_eq_mul_of_apply_eq_smul {η : OneForm Γ.CompactifiedQuotient} {τ : ℍ}
    {c : ℂ} (h : η (ofQuotient (Quotient.mk _ τ)) = c • ω (ofQuotient (Quotient.mk _ τ))) :
    pullbackCoeff η τ = c * pullbackCoeff ω τ := by
  have he : chartAt ℂ τ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℍ := chart_mem_maximalAtlas τ
  have hω := (OneForm.coeff_eq_iff (ω.pullback fun σ : ℍ ↦
    (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) he
    (mem_chart_source ℂ τ) (c := pullbackCoeff ω τ)).mp rfl
  rw [pullbackCoeff, OneForm.coeff_eq_iff _ he (mem_chart_source ℂ τ), mul_smul, hω]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [h]

/-- **The order of the coefficient at an interior point.** If the stabilizer of `τ` has order
`e`, then `ord_τ f = e · ord_{π τ} ω + e - 1`. -/
theorem meromorphicOrderAt_pullbackCoeff {τ : ℍ}
    (hω : ω.MeromorphicAt (ofQuotient (Quotient.mk _ τ))) :
    RiemannSurface.meromorphicOrderAt (pullbackCoeff ω) τ =
      ω.order (ofQuotient (Quotient.mk _ τ)) * Nat.card (stabilizer Γ τ) +
        (((Nat.card (stabilizer Γ τ) : ℤ) - 1 : ℤ) : WithTop ℤ) := by
  have hmult :=
    TauCeti.Subgroup.CompactifiedQuotient.localMultiplicity_ofQuotient_quotientMk (Γ := Γ) τ
  have hnc : ¬ EventuallyConst (fun σ : ℍ ↦
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) (𝓝 τ) :=
    (localMultiplicity_pos_iff
      (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk)).1
      (hmult ▸ card_stabilizer_pos Γ τ)
  rw [RiemannSurface.meromorphicOrderAt_def, _root_.meromorphicOrderAt_congr
    ((coeff_eventuallyEq_pullbackCoeff ω τ).filter_mono nhdsWithin_le_nhds), ← OneForm.order_def,
    OneForm.order_pullback (f := fun σ : ℍ ↦ (ofQuotient (Quotient.mk _ σ) :
      Γ.CompactifiedQuotient)) (x := τ) hω
    (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk) hnc, hmult]

/-- **The coefficient near a cusp.** On the horodisc of height `A ≥ w` at the cusp of `D`, the
coefficient of `π^* ω` is the coefficient of `ω` in the cusp chart at the cusp coordinate `q`,
times `dq / dτ`. -/
theorem pullbackCoeff_eq_coeff_cuspChart_mul (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A)
    {τ : ℍ} (hτ : τ ∈ horodisc D A) :
    pullbackCoeff ω τ =
      ω.coeff (cuspChart D hA) (coordinate D τ) * differentialFrame D 1 τ := by
  have hsrc : (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient) ∈
      (cuspChart D hA).source :=
    (cuspChart_source D hA).symm ▸ (ofQuotient_mem_cuspNhd_iff D A).mpr ⟨τ, hτ, rfl⟩
  have h := OneForm.coeff_pullback (f := fun σ : ℍ ↦
    (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) ω
    (chart_mem_maximalAtlas τ) (subset_maximalAtlas (cuspChart_mem_atlas D hA))
    (mem_chart_source ℂ τ) hsrc
    (Γ.mdifferentiable_ofQuotient_comp_quotientMk τ)
  rw [cuspChart_ofQuotient_mk D hA hτ] at h
  rw [pullbackCoeff, h, TauCeti.Subgroup.CuspDatum.differentialFrame_def, pow_one]
  congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  have hopen : ∀ᶠ w in 𝓝 (chartAt ℂ τ τ), (chartAt ℂ τ).symm w ∈ horodisc D A :=
    ((chartAt ℂ τ).continuousAt_symm (mem_chart_target ℂ τ)).preimage_mem_nhds
      (by simpa only [(chartAt ℂ τ).left_inv (mem_chart_source ℂ τ)] using
        (TauCeti.Subgroup.CuspDatum.isOpen_horodisc D A).mem_nhds hτ)
  filter_upwards [TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq (coordinate D) τ, hopen]
    with w hw hwA
  simp only [Function.comp_apply] at hw ⊢
  rw [cuspChart_ofQuotient_mk D hA hwA, hw]

/-- On the horodisc, `π^* ω` is continuous at `τ` when its coefficient in the cusp chart is
continuous at the cusp coordinate of `τ`. -/
theorem continuousAt_pullbackCoeff (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A) {τ : ℍ}
    (hτ : τ ∈ horodisc D A)
    (hc : ContinuousAt (ω.coeff (cuspChart D hA)) (coordinate D τ)) :
    ContinuousAt (pullbackCoeff ω) τ := by
  have hco : ContinuousAt (coordinate D) τ :=
    (TauCeti.Subgroup.CuspDatum.mdifferentiable_coordinate D τ).continuousAt
  refine ((hc.comp hco).mul (TauCeti.Subgroup.CuspDatum.mdifferentiable_differentialFrame D 1
    τ).continuousAt).congr ?_
  filter_upwards [(TauCeti.Subgroup.CuspDatum.isOpen_horodisc D A).mem_nhds hτ] with σ hσ
  exact (pullbackCoeff_eq_coeff_cuspChart_mul ω D hA hσ).symm

/-- **`f ^ n` in the automorphy frame at a cusp.** On the horodisc, the `n`-th power of the
coefficient of `π^* ω` is the weight-`2 n` automorphy frame times `c(q) ^ n (2πi/w) ^ n q ^ n`,
where `c` is the coefficient of `ω` in the cusp chart. -/
theorem pullbackCoeff_pow_eq (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A) {s : SL(2, ℝ)}
    (hs : (s : PSL(2, ℝ)) = D.scaling) (n : ℕ) {τ : ℍ} (hτ : τ ∈ horodisc D A) :
    pullbackCoeff ω τ ^ n = TauCeti.Subgroup.CuspDatum.automorphyFrame D s (2 * n) 0 τ *
      (ω.coeff (cuspChart D hA) (coordinate D τ) ^ n *
        ((2 * Real.pi * Complex.I / D.width) ^ n * coordinate D τ ^ n)) := by
  have hpow : differentialFrame D 1 τ ^ n = differentialFrame D n τ := by
    simp only [TauCeti.Subgroup.CuspDatum.differentialFrame_def, ← pow_mul, one_mul]
  rw [pullbackCoeff_eq_coeff_cuspChart_mul ω D hA hτ, mul_pow, hpow,
    TauCeti.Subgroup.CuspDatum.differentialFrame_eq_automorphyFrame_mul hs n τ, mul_left_comm]

/-! ### The reference section -/

section Reference

local notation "π₀" => fun z : ℍ ↦
  (ofQuotient (Quotient.mk (orbitRel Γ ℍ) z) : Γ.CompactifiedQuotient)

/-- Forms agreeing near an interior point have agreeing pullback coefficients near its lift. -/
theorem pullbackCoeff_congr_nhdsNE {ω η : OneForm Γ.CompactifiedQuotient} {τ : ℍ}
    (h : ∀ᶠ x in 𝓝[≠] (π₀ τ), ω x = η x) :
    pullbackCoeff ω =ᶠ[𝓝[≠] τ] pullbackCoeff η :=
  ((Subgroup.tendsto_ofQuotient_mk_nhdsNE Γ τ).eventually h).mono fun z hz ↦ by
    exact (pullbackCoeff_eq_mul_of_apply_eq_smul η (η := ω) (c := 1)
      (by simpa only [one_smul] using hz)).trans (one_mul _)

/-- In every interior chart, the coefficient of the descended form times the coordinate
derivative recovers the original coefficient. This includes charts with ramification. -/
theorem pullbackCoeff_eq_coeff_chart_mul_deriv (η : OneForm Γ.CompactifiedQuotient)
    {τ : ℍ} {e : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient) (hτ : π₀ τ ∈ e.source) :
    pullbackCoeff η τ =
      η.coeff e (e (π₀ τ)) * deriv (fun z ↦ e (π₀ (ofComplex z))) (τ : ℂ) := by
  have h := OneForm.coeff_pullback (f := π₀) η
    (chart_mem_maximalAtlas τ) he (mem_chart_source ℂ τ) hτ
    (Γ.mdifferentiable_ofQuotient_comp_quotientMk τ)
  rw [pullbackCoeff, h]
  -- The upper-half-plane chart and its inverse are the coercion and ofComplex;
  -- beta reduction identifies their composite with the displayed complex-coordinate function.
  congr 1

/-- The preferred interior chart is the stabilizer power of the disc coordinate. The pullback
formula uses that power also at an elliptic point, where its derivative can vanish. -/
theorem pullbackCoeff_eq_coeff_ellipticChart_mul_deriv (η : OneForm Γ.CompactifiedQuotient)
    (q : orbitRel.Quotient Γ ℍ) {τ : ℍ} (hτ : dist τ q.out < Subgroup.chartRadius Γ q.out) :
    let e := chartAt ℂ (ofQuotient q : Γ.CompactifiedQuotient)
    let m := Nat.card (stabilizer Γ q.out)
    pullbackCoeff η τ =
      η.coeff e ((discCoordinate q.out τ : ℂ) ^ m) *
        deriv (fun z ↦ (discCoordinate q.out (ofComplex z) : ℂ) ^ m) (τ : ℂ) := by
  let e := chartAt ℂ (ofQuotient q : Γ.CompactifiedQuotient)
  let m := Nat.card (stabilizer Γ q.out)
  have hε := Subgroup.chartRadius_pos Γ q.out
  have hopen := Subgroup.isOpenEmbedding_orbitRelQuotientMap_stabilizerBall_chartRadius Γ q.out
  have he (z : ℍ) (hz : dist z q.out < Subgroup.chartRadius Γ q.out) :
      e (π₀ z) = (discCoordinate q.out z : ℂ) ^ m := by
    -- Expose the locally chosen chart so the canonical chart transition rewrites apply.
    rw [show e = chartAt ℂ (ofQuotient q : Γ.CompactifiedQuotient) from rfl,
      chartAt_ofQuotient, Subgroup.chartAt_eq, ofQuotientChart_ofQuotient]
    exact Subgroup.stabilizerBallQuotientChart_mk hε hopen hz
  have hs : π₀ τ ∈ e.source := by
    -- Expand the same local chart abbreviation in its source membership statement.
    change π₀ τ ∈ (chartAt ℂ (ofQuotient q : Γ.CompactifiedQuotient)).source
    rw [chartAt_ofQuotient, Subgroup.chartAt_eq, ofQuotient_mem_ofQuotientChart_source_iff]
    apply (Subgroup.mem_stabilizerBallQuotientChart_source_iff hε hopen).2
    exact ⟨1, by simpa only [one_smul] using hτ⟩
  rw [pullbackCoeff_eq_coeff_chart_mul_deriv η (chart_mem_maximalAtlas _) hs, he τ hτ]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
  filter_upwards [Metric.isOpen_ball.mem_nhds hτ] with z hz
  simpa only [Function.comp_apply, ofComplex_apply, e, m] using he z hz

variable (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)

/-- The `n`-th power of the coefficient of `π^* ω`, as a meromorphic function on `ℍ`. -/
def pullbackCoeffPow (n : ℕ) : MeromorphicFunction ℍ :=
  MeromorphicFunction.ofMeromorphic fun τ ↦
    (meromorphicAt_pullbackCoeff ω (hω (ofQuotient (Quotient.mk _ τ)))).pow n

include hω hω₀ in
/-- The coefficient of `π^* ω` has finite order everywhere. -/
theorem meromorphicOrderAt_pullbackCoeff_ne_top (τ : ℍ) :
    TauCeti.RiemannSurface.meromorphicOrderAt (pullbackCoeff ω) τ ≠ ⊤ := by
  rw [meromorphicOrderAt_pullbackCoeff ω (hω _)]
  lift ω.order (ofQuotient (Quotient.mk _ τ)) to ℤ using hω₀ _ with o
  exact WithTop.add_ne_top.2 ⟨WithTop.mul_ne_top WithTop.coe_ne_top
    (WithTop.natCast_ne_top _), WithTop.coe_ne_top⟩

include hω hω₀ in
/-- Near every point, the coefficient of `π^* ω` is continuous and nonzero off the point. -/
theorem eventually_pullbackCoeff_ne_zero_and_continuousAt (τ : ℍ) :
    ∀ᶠ σ in 𝓝[≠] τ, pullbackCoeff ω σ ≠ 0 ∧ ContinuousAt (pullbackCoeff ω) σ :=
  ((meromorphicAt_pullbackCoeff ω (hω _)).eventually_ne_zero
    (meromorphicOrderAt_pullbackCoeff_ne_top ω hω hω₀ τ)).and
    ((meromorphicAt_pullbackCoeff ω (hω _)).eventually_contMDiffAt.mono fun _ h ↦ h.continuousAt)

theorem pullbackCoeffPow_apply_of_continuousAt {n : ℕ} {σ : ℍ}
    (hc : ContinuousAt (pullbackCoeff ω) σ) :
    pullbackCoeffPow ω hω n σ = ↑(pullbackCoeff ω σ ^ n) :=
  MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ (hc.pow n)

/-- The powers of the coefficient of `π^* ω` multiply: `f ^ (m + n) = f ^ m f ^ n`. -/
theorem pullbackCoeffPow_add (m n : ℕ) :
    pullbackCoeffPow ω hω (m + n) = pullbackCoeffPow ω hω m * pullbackCoeffPow ω hω n := by
  simp only [pullbackCoeffPow, MeromorphicFunction.ofMeromorphic_pow
    (fun τ ↦ meromorphicAt_pullbackCoeff ω (hω (ofQuotient (Quotient.mk _ τ))))]
  exact pow_add _ m n

include hω₀ in
theorem pullbackCoeffPow_ne_zero (n : ℕ) : pullbackCoeffPow ω hω n ≠ 0 := by
  intro h
  obtain ⟨σ, hne, hc⟩ :=
    (eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ UpperHalfPlane.I).exists
  have h1 := pullbackCoeffPow_apply_of_continuousAt (n := n) ω hω hc
  rw [h, MeromorphicFunction.coe_zero] at h1
  exact pow_ne_zero n hne (OnePoint.coe_injective h1).symm

/-- The order of `f ^ n` at `τ` is `n (e · ord_{π τ} ω + e - 1)`, for `e` the order of the
stabilizer of `τ`. -/
theorem order_pullbackCoeffPow {n : ℕ} (τ : ℍ) :
    MeromorphicFunction.order τ (pullbackCoeffPow ω hω n) =
      n • (ω.order (ofQuotient (Quotient.mk _ τ)) * Nat.card (stabilizer Γ τ) +
        (((Nat.card (stabilizer Γ τ) : ℤ) - 1 : ℤ) : WithTop ℤ)) := by
  rw [pullbackCoeffPow, MeromorphicFunction.ofMeromorphic_pow
      (fun τ ↦ meromorphicAt_pullbackCoeff ω (hω (ofQuotient (Quotient.mk _ τ)))) n,
    AddValuation.map_pow,
    MeromorphicFunction.order_apply, TauCeti.RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ τ),
    meromorphicOrderAt_pullbackCoeff ω (hω _)]

/-- The function on `ℍ` attached to a meromorphic function `φ` on `X(Γ)`: the finite part of
`(φ ∘ π) f ^ n`, where `f(τ) dτ = π^* ω`. When `φ` satisfies the bound of the weight-`2 n`
divisor it is a global section of weight `2 n`
(`Subgroup.CompactifiedQuotient.isAutomorphySection_meromorphicLift`). -/
def meromorphicLift (n : ℕ) (φ : MeromorphicFunction Γ.CompactifiedQuotient) : ℍ → ℂ :=
  (compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n).finitePart

theorem meromorphicLift_def (n : ℕ) (φ : MeromorphicFunction Γ.CompactifiedQuotient) :
    meromorphicLift ω hω n φ =
      (compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n).finitePart :=
  (rfl)

/-- The meromorphic function of the lift is `(φ ∘ π) f ^ n`. -/
theorem ofMeromorphic_meromorphicLift {n : ℕ} (φ : MeromorphicFunction Γ.CompactifiedQuotient)
    (h : ∀ τ, MeromorphicAt (meromorphicLift ω hω n φ) τ) :
    MeromorphicFunction.ofMeromorphic h =
      compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n :=
  MeromorphicFunction.ofMeromorphic_finitePart _

/-- Away from the poles of `φ ∘ π` and the discontinuities of `f`, the lift is `φ(π σ) f(σ) ^ n`. -/
theorem meromorphicLift_apply {n : ℕ} (φ : MeromorphicFunction Γ.CompactifiedQuotient) {σ : ℍ}
    (h1 : φ (ofQuotient (Quotient.mk _ σ)) ≠ ∞) (h2 : ContinuousAt (pullbackCoeff ω) σ) :
    meromorphicLift ω hω n φ σ =
      φ.finitePart (ofQuotient (Quotient.mk _ σ)) * pullbackCoeff ω σ ^ n := by
  have hc : compactifiedQuotientUpperHalfPlaneComap Γ φ σ =
      ↑(φ.finitePart (ofQuotient (Quotient.mk _ σ))) := by
    rw [compactifiedQuotientUpperHalfPlaneComap_apply, MeromorphicFunction.coe_finitePart h1]
  exact MeromorphicFunction.finitePart_of_eq_coe
    (MeromorphicFunction.mul_apply_of_eq_coe hc (pullbackCoeffPow_apply_of_continuousAt ω hω h2))

end Reference

end Subgroup.CompactifiedQuotient
