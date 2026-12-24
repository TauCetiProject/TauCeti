/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Reference.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Existence
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import all TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Reference.Basic
import all TauCeti.Analysis.Complex.RiemannSurface.Differential.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Descend
import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Descent of weight-two differentials to the compactified quotient

A covariant holomorphic coefficient on the upper half-plane determines a meromorphic one-form
on the compactification. Native differential-section normalization removes the arbitrary values
of a reference-form quotient at its zeros. The interior coefficient identity includes ramified
elliptic charts, and the normalized cusp coefficients satisfy the total residue theorem.

The coordinate conventions follow Diamond and Shurman, *A First Course in Modular Forms*
(Springer, 2005), Sections 2.2 and 2.4, pages 50–52 and 58–60. Compactness for general discrete
groups is an explicit native hypothesis; the textbook treats congruence groups.
-/

public noncomputable section

open Complex Filter Function IsManifold Matrix.ProjectiveSpecialLinearGroup MulAction
  Set TauCeti TauCeti.RiemannSurface Topology UpperHalfPlane
open scoped Complex.UnitDisc Manifold MatrixGroups Topology
open TauCeti.Subgroup.CuspDatum (coordinate differentialFrame horodisc)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

local notation "π₀" => fun z : ℍ ↦
  (ofQuotient (Quotient.mk (orbitRel Γ ℍ) z) : Γ.CompactifiedQuotient)

variable (f : ℍ → ℂ)

/-- The differential coefficient in the normalized punctured cusp coordinate. -/
def weightTwoCuspCoeff (D : Γ.CuspDatum) (q : ℂ) : ℂ :=
  let z := ofComplex (Periodic.invQParam D.width q)
  (D.width : ℂ) / (2 * (Real.pi : ℂ) * I) *
    (f (D.scaling⁻¹ • z) * smulDeriv D.scaling⁻¹ z) / q

omit [DiscreteTopology Γ] in
/-- The normalized cusp coefficient is the scaled coefficient in the logarithmic lift. -/
theorem weightTwoCuspCoeff_def (D : Γ.CuspDatum) (q : ℂ) :
    weightTwoCuspCoeff f D q =
      (D.width : ℂ) / (2 * (Real.pi : ℂ) * I) *
        (f (D.scaling⁻¹ • ofComplex (Periodic.invQParam D.width q)) *
          smulDeriv D.scaling⁻¹ (ofComplex (Periodic.invQParam D.width q))) / q := by
  rfl

variable {f}

private theorem ratio_invariant
    (ω : OneForm Γ.CompactifiedQuotient)
    (hf : ∀ (g : Γ) z, f (g • z) * smulDeriv (g : PSL(2, ℝ)) z = f z) :
    ∀ g ∈ Γ, ∀ z : ℍ, (f / pullbackCoeff ω) (g • z) = (f / pullbackCoeff ω) z := by
  let p := QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))
  have hΓ : (Γ.comap p).map p = Γ :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
  have hF : ∀ g ∈ Γ.comap p, ∀ z : ℍ,
      f (g • z) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ (2 * (1 : ℤ)) * f z := by
    intro g hg z
    have h := hf ⟨(g : PSL(2, ℝ)), hg⟩ z
    -- Expose the effective-group coercion so the native PSL action lemma can rewrite it.
    change f ((g : PSL(2, ℝ)) • z) * smulDeriv (g : PSL(2, ℝ)) z = f z at h
    rw [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.smulDeriv_coe] at h
    have hd := pow_ne_zero 2 (denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z)
    have heq := (div_eq_iff hd).mp (by simpa only [div_eq_mul_inv] using h)
    simpa only [mul_one, one_mul, zpow_ofNat, mul_comm] using heq
  simpa only [pow_one] using div_pullbackCoeff_pow_smul (ω := ω) hΓ hF

private def rawForm (f : ℍ → ℂ) (ω : OneForm Γ.CompactifiedQuotient) :
    OneForm Γ.CompactifiedQuotient := descend (Γ := Γ) (f / pullbackCoeff ω) • ω

private theorem rawForm_pullback_eventuallyEq
    (ω : OneForm Γ.CompactifiedQuotient)
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
    (hf : ∀ (g : Γ) z, f (g • z) * smulDeriv (g : PSL(2, ℝ)) z = f z) (τ : ℍ) :
    pullbackCoeff (rawForm f ω) =ᶠ[𝓝[≠] τ] f := by
  filter_upwards [eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ τ] with z hz
  rw [pullbackCoeff_eq_mul_of_apply_eq_smul ω (η := rawForm f ω) (c := f z / pullbackCoeff ω z)
    (by
      -- Unfold the local raw form only to apply the canonical descent evaluation identity.
      change descend (Γ := Γ) (f / pullbackCoeff ω) (π₀ z) • ω (π₀ z) = _
      rw [descend_ofQuotient_mk (ratio_invariant ω hf), Pi.div_apply]),
    div_mul_cancel₀ _ hz.1]

private theorem rawForm_cusp_eventuallyEq
    (ω : OneForm Γ.CompactifiedQuotient)
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
    (hf : ∀ (g : Γ) z, f (g • z) * smulDeriv (g : PSL(2, ℝ)) z = f z)
    (D : Γ.CuspDatum) :
    (rawForm f ω).coeff (cuspChart D le_rfl) =ᶠ[𝓝[≠] 0] weightTwoCuspCoeff f D := by
  let e := cuspChart D le_rfl
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
    subset_maximalAtlas (cuspChart_mem_atlas D le_rfl)
  have hs := ofCusp_mem_cuspChart_source D le_rfl
  have hm := meromorphicAt_coeff_cuspChart ω D (hω _)
  have hn := hω₀ (ofCusp D.cuspOrbit)
  rw [OneForm.order_eq_of_mem_maximalAtlas he hs, cuspChart_ofCusp] at hn
  filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hn, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (cuspRadius_pos D D.width))] with q hωq hq₀ hq
  have hq₁ := mem_ball_zero_iff.mp hq
  obtain ⟨hcoord, hτ, heq⟩ := cuspChart_logarithmicLift D le_rfl hq₁ hq₀
  let z := ofComplex (Periodic.invQParam D.width q)
  let τ := D.scaling⁻¹ • z
  have hframe := (TauCeti.Subgroup.CuspDatum.hasDerivAt_coordinate D τ).deriv
  have hwidth : (D.width : ℂ) ≠ 0 := ofReal_ne_zero.mpr D.width_pos.ne'
  have hscale := smulDeriv_ne_zero D.scaling τ
  have hinv : smulDeriv D.scaling⁻¹ z = (smulDeriv D.scaling τ)⁻¹ := by
    simpa only [τ, smul_inv_smul] using smulDeriv_inv D.scaling τ
  rw [rawForm, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply, heq,
    descend_ofQuotient_mk (ratio_invariant ω hf), Pi.div_apply,
    pullbackCoeff_eq_coeff_cuspChart_mul ω D le_rfl hτ,
    TauCeti.Subgroup.CuspDatum.differentialFrame_def, pow_one, hframe, hcoord]
  -- Expand the local chart abbreviations after the coordinate and frame identities.
  change f τ / (ω.coeff e q *
      (q * (2 * (Real.pi : ℂ) * I / D.width) * smulDeriv D.scaling τ)) * ω.coeff e q =
    (D.width : ℂ) / (2 * (Real.pi : ℂ) * I) * (f τ * smulDeriv D.scaling⁻¹ z) / q
  -- The meromorphic nonvanishing statement uses the same chart, named locally as e.
  change ω.coeff e q ≠ 0 at hωq
  rw [hinv]
  field_simp [hωq, hq₀, hwidth, hscale, Complex.two_pi_I_ne_zero]

private theorem rawForm_meromorphic
    (ω : OneForm Γ.CompactifiedQuotient)
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
    (hf : ∀ (g : Γ) z, f (g • z) * smulDeriv (g : PSL(2, ℝ)) z = f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (D : ∀ c : Γ.CuspOrbit, {d : Γ.CuspDatum // d.cuspOrbit = c})
    (hcusp : ∀ c, _root_.MeromorphicAt (weightTwoCuspCoeff f (D c).val) 0)
    (x : Γ.CompactifiedQuotient) :
    (rawForm f ω).MeromorphicAt x := by
  cases x with
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h τ =>
      -- Expose rawForm as a scalar multiple to use native meromorphic multiplication.
      change (descend (Γ := Γ) (f / pullbackCoeff ω) • ω).MeromorphicAt _
      apply OneForm.MeromorphicAt.smul _ (hω _)
      rw [meromorphicAt_ofQuotient_mk_iff, descend_comp_ofQuotient_mk (ratio_invariant ω hf)]
      rw [div_eq_mul_inv]
      exact (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hhol)).mul
        (meromorphicAt_pullbackCoeff ω (hω _)).inv
  | ofCusp c =>
    have hd := (hcusp c).congr (rawForm_cusp_eventuallyEq ω hω hω₀ hf (D c).val).symm
    rw [← cuspChart_ofCusp (D c).val le_rfl,
      ← OneForm.meromorphicAt_iff_of_mem_maximalAtlas
        (subset_maximalAtlas (cuspChart_mem_atlas (D c).val le_rfl))
        (ofCusp_mem_cuspChart_source (D c).val le_rfl), (D c).property] at hd
    exact hd

private theorem rawForm_order_nonneg {τ : ℍ}
    (ω : OneForm Γ.CompactifiedQuotient)
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
    (hf : ∀ (g : Γ) z, f (g • z) * smulDeriv (g : PSL(2, ℝ)) z = f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hm : (rawForm f ω).MeromorphicAt (π₀ τ)) :
    0 ≤ (rawForm f ω).order (π₀ τ) := by
  have ho := meromorphicOrderAt_pullbackCoeff (rawForm f ω) hm
  rw [RiemannSurface.meromorphicOrderAt_congr (rawForm_pullback_eventuallyEq ω hω hω₀ hf τ)] at ho
  -- The pullback order is m times the quotient order plus the ramification correction m - 1.
  let m := Nat.card (stabilizer Γ τ)
  have hm : 0 < m := card_stabilizer_pos Γ τ
  have h : 0 ≤ (rawForm f ω).order (π₀ τ) * (m : WithTop ℤ) +
      (((m : ℤ) - 1 : ℤ) : WithTop ℤ) := by
    rw [← ho]
    exact meromorphicOrderAt_nonneg_of_continuousAt (hhol τ).continuousAt
  cases horder : (rawForm f ω).order (π₀ τ) with
  | top => exact le_top
  | coe a =>
    simp only [horder] at h
    have h' : 0 ≤ a * (m : ℤ) + ((m : ℤ) - 1) := by exact_mod_cast h
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    have ha : 0 ≤ a := by
      by_contra! hneg
      have hmul := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hm'.le
      omega
    exact_mod_cast ha

private theorem pullbackCoeff_congr_nhdsNE {ω η : OneForm Γ.CompactifiedQuotient} {τ : ℍ}
    (h : ∀ᶠ x in 𝓝[≠] (π₀ τ), ω x = η x) :
    pullbackCoeff ω =ᶠ[𝓝[≠] τ] pullbackCoeff η :=
  ((Subgroup.tendsto_ofQuotient_mk_nhdsNE Γ τ).eventually h).mono fun z hz ↦ by
    exact (pullbackCoeff_eq_mul_of_apply_eq_smul η (η := ω) (c := 1)
      (by simpa only [one_smul] using hz)).trans (one_mul _)

/-- A holomorphic weight-two coefficient with meromorphic normalized cusp expansions determines
a meromorphic differential on the compactification. Its interior pullback recovers the original
coefficient at every point, including elliptic points. -/
theorem exists_weightTwoDifferential [CompactSpace Γ.CompactifiedQuotient]
    (hf : ∀ (g : Γ) z, f (g • z) * smulDeriv (g : PSL(2, ℝ)) z = f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (D : ∀ c : Γ.CuspOrbit, {d : Γ.CuspDatum // d.cuspOrbit = c})
    (hcusp : ∀ c, _root_.MeromorphicAt (weightTwoCuspCoeff f (D c).val) 0) :
    ∃ η : OneForm Γ.CompactifiedQuotient,
      (∀ x, η.MeromorphicAt x) ∧
      (∀ q : orbitRel.Quotient Γ ℍ, η.HolomorphicAt (ofQuotient q)) ∧
      pullbackCoeff η = f ∧
      ∀ D : Γ.CuspDatum, η.coeff (cuspChart D le_rfl) =ᶠ[𝓝[≠] 0] weightTwoCuspCoeff f D := by
  -- First construct the descended meromorphic germ using a native reference differential.
  obtain ⟨ω, hω, hω₀⟩ := exists_oneForm_meromorphicAt_order_ne_top
    (X := Γ.CompactifiedQuotient)
  let θ := rawForm f ω
  have hθ : ∀ x, θ.MeromorphicAt x := rawForm_meromorphic ω hω hω₀ hf hhol D hcusp
  let B := -θ.divisor
  have hB (x : Γ.CompactifiedQuotient) : ((-B x : ℤ) : WithTop ℤ) ≤ θ.order x := by
    by_cases hx : θ.order x = ⊤
    · rw [hx]
      exact le_top
    · have hx' := (OneForm.coe_coeff_divisor hθ hx).le
      -- Identify divisor evaluation with its integer coefficient before normalization.
      change ((θ.divisor x : ℤ) : WithTop ℤ) ≤ θ.order x at hx'
      simpa only [B, neg_apply, neg_neg] using hx'
  -- Normalize point values through differential sections while preserving every germ.
  let s := differentialSections.normalize B θ hθ hB
  let η := differentialSections.toOneForm B s
  have hη (x : Γ.CompactifiedQuotient) :=
    differentialSections.isDifferentialSectionAt_toOneForm s x
  have heq (x : Γ.CompactifiedQuotient) : ∀ᶠ y in 𝓝[≠] x, η y = θ y :=
    differentialSections.toOneForm_normalize_eventuallyEq hθ hB x
  -- Ramified interior pullback orders force the normalized differential to be holomorphic.
  have hηhol (q : orbitRel.Quotient Γ ℍ) : η.HolomorphicAt (ofQuotient q) := by
    induction q using Quotient.inductionOn with
    | h τ =>
      apply (hη _).holomorphicAt
      have hx := rawForm_order_nonneg ω hω hω₀ hf hhol (hθ (π₀ τ))
      -- B is the negative divisor of θ; expose that local definition in the section bound.
      change -θ.divisor (π₀ τ) ≤ 0
      rw [neg_nonpos]
      -- Divisor evaluation is its coefficient accessor, needed by coeff_divisor.
      change 0 ≤ θ.divisor.coeff (π₀ τ)
      rw [OneForm.coeff_divisor hθ]
      by_cases ht : θ.order (π₀ τ) = ⊤
      · simp [ht]
      · exact WithTop.coe_nonneg.mp ((WithTop.coe_untop₀_of_ne_top ht).symm ▸ hx)
  -- Recover the interior coefficient by continuity, then transfer each punctured cusp germ.
  refine ⟨η, fun x ↦ (hη x).meromorphicAt, hηhol, ?_, ?_⟩
  · funext τ
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] τ)
      ((mdifferentiableAt_pullbackCoeff η (hηhol _)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      ((hhol τ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((pullbackCoeff_congr_nhdsNE (heq (π₀ τ))).trans
        (rawForm_pullback_eventuallyEq ω hω hω₀ hf τ))
  · intro D
    refine EventuallyEq.trans ?_ (rawForm_cusp_eventuallyEq ω hω hω₀ hf D)
    filter_upwards [(tendsto_cuspChart_symm_nhdsNE D le_rfl).eventually
      (heq (ofCusp D.cuspOrbit))] with q hq
    change η.coeff (cuspChart D le_rfl) q = θ.coeff (cuspChart D le_rfl) q
    simp only [OneForm.coeff, hq]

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

end Subgroup.CompactifiedQuotient
