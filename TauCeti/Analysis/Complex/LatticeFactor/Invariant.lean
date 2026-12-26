/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Complex.LatticeFactor.AlternatingForm
public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.ContDiff.LatticeCocycle
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ContinuousLog.SimplyConnected
import TauCeti.MeasureTheory.Group.FundamentalDomain.SegmentAverage

/-!
# The alternating form of a holomorphic factor of automorphy is of type `(1,1)`

Let `L` be a full lattice in a finite-dimensional complex vector space `V`, and let `J` be a
holomorphic factor of automorphy for `L`, with alternating form `E`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm`). Then the real extension of `E` to
`V` is invariant under multiplication by `i`: `E (i v, i w) = E (v, w)`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.realForm_alternatingForm_I_smul`). For the factor of
automorphy of a holomorphic line bundle on the complex torus `V / L` this is the first Riemann
relation: the first Chern class of the line bundle has type `(1,1)`.

## Proof

Write `J l = exp (2πi f l)` with `f l` entire. The differentials `df l` form an additive cocycle of
`L` with values in the complex linear forms on `V`, so there is a smooth function `θ` on `V` with
values in the complex linear forms such that `θ (z + l) - θ z = df l z`. The exterior derivative
`ω` of `θ` is periodic, since the second derivatives of `f l` are symmetric. By the fundamental
theorem of calculus, `-E l m` is the integral of `ω (l, m)` over the parallelogram spanned by `l`
and `m` at any point; averaging over a fundamental domain of `L`, it is the mean value of
`ω (l, m)`. The mean value of `ω` is a real bilinear form on `V`, so it is `-E` everywhere. As `θ`
takes complex linear values, `ω` has no component of type `(0,2)`, so neither has `E`; as `E` is
real, it has none of type `(2,0)` either.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open Complex MeasureTheory Multiplicative Module
open scoped ContDiff Real

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The exterior derivative of a one-form with complex linear values. -/
private noncomputable def extForm (θ : V → V →L[ℂ] ℂ) (z v w : V) : ℂ :=
  fderiv ℝ θ z v w - fderiv ℝ θ z w v

/-- The exterior derivative of a one-form with complex linear values has no component of type
`(0,2)`. -/
private theorem extForm_sub_I_smul (θ : V → V →L[ℂ] ℂ) (z v w : V) :
    extForm θ z v w - extForm θ z (I • v) (I • w) +
      I * (extForm θ z (I • v) w + extForm θ z v (I • w)) = 0 := by
  simp only [extForm, map_smul, smul_eq_mul]
  linear_combination (fderiv ℝ θ z v w - fderiv ℝ θ z w v) * I_mul_I

private theorem continuous_fderiv_apply_apply {θ : V → V →L[ℂ] ℂ} (hθ : ContDiff ℝ 1 θ) (v w : V) :
    Continuous fun z ↦ fderiv ℝ θ z v w :=
  ((ContinuousLinearMap.apply ℂ ℂ w).continuous).comp
    ((hθ.continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem continuous_extForm {θ : V → V →L[ℂ] ℂ} (hθ : ContDiff ℝ 1 θ) (v w : V) :
    Continuous fun z ↦ extForm θ z v w :=
  (continuous_fderiv_apply_apply hθ v w).sub (continuous_fderiv_apply_apply hθ w v)

/-- The integral of a one-form along a segment is computed by a derivative: the increment along `l`
of the values at `w` is the integral of `Dθ l w`. -/
private theorem sub_eq_intervalIntegral {θ : V → V →L[ℂ] ℂ} (hθ : ContDiff ℝ 1 θ) (z l w : V) :
    θ (z + l) w - θ z w = ∫ t in (0 : ℝ)..1, fderiv ℝ θ (z + t • l) l w := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ θ (z + t • l) w) (fderiv ℝ θ (z + t • l) l w) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ z + t • l) l t := by
      simpa using ((hasDerivAt_id t).smul_const l).const_add z
    have h₂ := ((hθ.differentiable (by simp) (z + t • l)).hasFDerivAt).comp_hasDerivAt t h₁
    exact ((ContinuousLinearMap.apply ℂ ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h₂
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ θ (z + t • l) l w :=
    (continuous_fderiv_apply_apply hθ l w).comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  simp

/-- The increment of an entire function along `v` is the integral of its differential. -/
private theorem apply_add_sub_eq_intervalIntegral [FiniteDimensional ℂ V] {f : V → ℂ}
    (hf : Differentiable ℂ f) (z v : V) :
    f (z + v) - f z = ∫ t in (0 : ℝ)..1, fderiv ℂ f (z + t • v) v := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f (z + t • v)) (fderiv ℂ f (z + t • v) v) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ z + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    exact ((hf (z + t • v)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h₁
  have hc : Continuous fun t : ℝ ↦ fderiv ℂ f (z + t • v) v :=
    (((hf.contDiff_of_finiteDimensional (n := 1)).continuous_fderiv (by simp)).comp
      (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  simp

/-- If the increment of `θ` by `k` is the differential of an entire function, then `dθ` is periodic
under `k`, because second derivatives are symmetric. -/
private theorem periodic_extForm [FiniteDimensional ℂ V] {θ : V → V →L[ℂ] ℂ} (hθ : ContDiff ℝ 1 θ)
    {f : V → ℂ} (hf : Differentiable ℂ f) {k : V} (hθf : ∀ z, θ (z + k) - θ z = fderiv ℂ f z)
    (v w : V) : Function.Periodic (fun z ↦ extForm θ z v w) k := fun z ↦ by
  have hf₂ : ContDiff ℂ 2 f := hf.contDiff_of_finiteDimensional
  have hf' : Differentiable ℂ (fderiv ℂ f) :=
    (hf₂.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hd : fderiv ℝ θ (z + k) = fderiv ℝ θ z + fderiv ℝ (fderiv ℂ f) z := by
    have h : (fun y ↦ θ (y + k)) = θ + fderiv ℂ f := by
      ext1 y
      rw [Pi.add_apply, ← hθf y, add_sub_cancel]
    rw [← fderiv_comp_add_right, h, fderiv_add (hθ.differentiable (by simp) z)
      ((hf' z).restrictScalars ℝ)]
  have h := ((hf₂.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq v w
  simp only [extForm, hd, (hf' z).fderiv_restrictScalars ℝ, add_apply,
    ContinuousLinearMap.coe_restrictScalars']
  linear_combination h

/-- If the increments of `θ` by `l` and `m` are the differentials of the entire functions `f` and
`g`, then the difference of increments that defines the alternating form is the integral of
`-dθ (l, m)` over the parallelogram spanned by `l` and `m` at `z`. -/
private theorem neg_sub_sub_eq_intervalIntegral [FiniteDimensional ℂ V] {θ : V → V →L[ℂ] ℂ}
    (hθ : ContDiff ℝ 1 θ) {f g : V → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {l m : V} (hθf : ∀ z, θ (z + l) - θ z = fderiv ℂ f z)
    (hθg : ∀ z, θ (z + m) - θ z = fderiv ℂ g z) (z : V) :
    -((g (z + l) - g z) - (f (z + m) - f z)) =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, extForm θ (z + a • l + b • m) l m := by
  have hD (v w : V) : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ θ (z + p.1 • l + p.2 • m) v w :=
    (continuous_fderiv_apply_apply hθ v w).comp (by fun_prop)
  have h₁ : g (z + l) - g z =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, fderiv ℝ θ (z + a • l + b • m) m l := by
    rw [apply_add_sub_eq_intervalIntegral hg]
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    rw [← hθg, sub_apply]
    exact sub_eq_intervalIntegral hθ _ _ _
  have h₂ : f (z + m) - f z =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, fderiv ℝ θ (z + a • l + b • m) l m := by
    rw [apply_add_sub_eq_intervalIntegral hf, intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun b _ ↦ ?_
      rw [← hθf, sub_apply]
      refine (sub_eq_intervalIntegral hθ _ _ _).trans ?_
      exact intervalIntegral.integral_congr fun a _ ↦ by simp only [add_right_comm]
    · exact ((hD l m).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hci (v w : V) (a : ℝ) :
      IntervalIntegrable (fun b : ℝ ↦ fderiv ℝ θ (z + a • l + b • m) v w) volume 0 1 :=
    ((continuous_fderiv_apply_apply hθ v w).comp (by fun_prop)).intervalIntegrable _ _
  have hcj (v w : V) : IntervalIntegrable
      (fun a : ℝ ↦ ∫ b in (0 : ℝ)..1, fderiv ℝ θ (z + a • l + b • m) v w) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a b : ℝ ↦ fderiv ℝ θ (z + a • l + b • m) v w) (hD v w) 0 1).intervalIntegrable _ _
  rw [h₁, h₂, neg_sub, ← intervalIntegral.integral_sub (hcj _ _) (hcj _ _)]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  rw [← intervalIntegral.integral_sub (hci _ _ a) (hci _ _ a)]
  -- The integrand is the definition of `extForm`.
  rfl

variable [FiniteDimensional ℂ V] {L : Submodule ℤ V}

/-- Let `f l` be entire with `df l` the coboundary of `θ`. Then minus the difference of increments
that defines the alternating form is the mean value of `dθ (l, m)`. -/
private theorem mul_eq_setIntegral_extForm [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {s : Set V}
    (hs : IsAddFundamentalDomain L.toAddSubgroup s μ)
    (hsb : Bornology.IsBounded s) {f : L → V → ℂ} (hf : ∀ l, Differentiable ℂ (f l))
    {θ : V → V →L[ℂ] ℂ} (hθ : ContDiff ℝ 1 θ)
    (hθf : ∀ (l : L) (z : V), θ (z + l) - θ z = fderiv ℂ (f l) z) {l m : L} {E : ℂ}
    (hE : ∀ z, E = (f m (z + l) - f m z) - (f l (z + m) - f l z)) :
    -(μ.real s * E) = ∫ z in s, extForm θ z l m ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hω := continuous_extForm hθ (l : V) (m : V)
  have hper (k : V) (hk : k ∈ L.toAddSubgroup) : Function.Periodic (fun z ↦ extForm θ z l m) k :=
    periodic_extForm hθ (hf ⟨k, hk⟩) (hθf ⟨k, hk⟩) _ _
  have hpar (z : V) := neg_sub_sub_eq_intervalIntegral hθ (hf l) (hf m) (hθf l) (hθf m) z
  simp only [← hE] at hpar
  have hω' : Continuous fun z ↦ ∫ b in (0 : ℝ)..1, extForm θ (z + b • (m : V)) l m :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z (b : ℝ) ↦ extForm θ (z + b • (m : V)) l m)
      (hω.comp (by fun_prop : Continuous fun p : V × ℝ ↦ p.1 + p.2 • (m : V))) 0 1
  calc -(μ.real s * E) = ∫ _ in s, -E ∂μ := by simp
    _ = ∫ z in s, (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1,
          extForm θ (z + a • (l : V) + b • (m : V)) l m) ∂μ := by simp_rw [← hpar]
    _ = ∫ z in s, (∫ b in (0 : ℝ)..1, extForm θ (z + b • (m : V)) l m) ∂μ :=
        hs.setIntegral_intervalIntegral_add_smul hsb hω' (fun k hk z ↦
          intervalIntegral.integral_congr fun b _ ↦ by
            simpa only [add_right_comm] using hper k hk (z + b • (m : V))) _
    _ = ∫ z in s, extForm θ z l m ∂μ :=
        hs.setIntegral_intervalIntegral_add_smul hsb hω hper _

/-- The integral of `dθ` over a bounded set is a real bilinear form, and it has no component of type
`(0,2)`. -/
private theorem exists_bilinForm_eq_setIntegral_extForm [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsFiniteMeasureOnCompacts μ] {s : Set V} (hsb : Bornology.IsBounded s)
    {θ : V → V →L[ℂ] ℂ} (hθ : ContDiff ℝ 1 θ) :
    ∃ T : V →ₗ[ℝ] V →ₗ[ℝ] ℂ, (∀ v w, T v w = ∫ z in s, extForm θ z v w ∂μ) ∧
      ∀ v w, T v w - T (I • v) (I • w) + I * (T (I • v) w + T v (I • w)) = 0 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hi (v w : V) : IntegrableOn (fun z ↦ extForm θ z v w) s μ :=
    ((continuous_extForm hθ v w).continuousOn.integrableOn_compact hsb.isCompact_closure).mono_set
      subset_closure
  refine ⟨LinearMap.mk₂ ℝ (fun v w ↦ ∫ z in s, extForm θ z v w ∂μ) (fun v v' w ↦ ?_)
    (fun c v w ↦ ?_) (fun v w w' ↦ ?_) (fun c v w ↦ ?_), fun v w ↦ rfl, fun v w ↦ ?_⟩
  · rw [← integral_add (hi _ _) (hi _ _)]
    simp only [extForm, map_add, add_apply, add_sub_add_comm]
  · rw [← integral_smul]
    simp only [extForm, map_smul, smul_apply, smul_sub, ContinuousLinearMap.map_smul_of_tower]
  · rw [← integral_add (hi _ _) (hi _ _)]
    simp only [extForm, map_add, add_apply, add_sub_add_comm]
  · rw [← integral_smul]
    simp only [extForm, map_smul, smul_apply, smul_sub, ContinuousLinearMap.map_smul_of_tower]
  · have h₁ : IntegrableOn (fun z ↦ extForm θ z v w - extForm θ z (I • v) (I • w)) s μ :=
      (hi _ _).sub (hi _ _)
    have h₂ : IntegrableOn
        (fun z ↦ I * (extForm θ z (I • v) w + extForm θ z v (I • w))) s μ :=
      ((hi _ _).add (hi _ _)).const_mul _
    simp only [LinearMap.mk₂_apply]
    rw [← integral_sub (hi _ _) (hi _ _), ← integral_add (hi _ _) (hi _ _),
      ← integral_const_mul, ← integral_add h₁ h₂]
    simp [extForm_sub_I_smul]

/-- The differentials of entire logarithms of a holomorphic factor of automorphy of a discrete
subgroup are the coboundary of a smooth one-form. -/
private theorem exists_contDiff_forall_add_sub_eq_fderiv [DiscreteTopology L]
    {J : AutomorphyFactor (Multiplicative L) V ℂˣ} {f : L → V → ℂ}
    (hf : ∀ l, Differentiable ℂ (f l))
    (hfJ : ∀ (l : L) (z : V), exp (2 * π * I * f l z) = J (ofAdd l) z) :
    ∃ θ : V → V →L[ℂ] ℂ, ContDiff ℝ 1 θ ∧
      ∀ (l : L) (z : V), θ (z + l) - θ z = fderiv ℂ (f l) z := by
  refine L.exists_contDiff_forall_add_sub_eq_of_cocycle (n := 1)
    (c := fun l ↦ fderiv ℂ (f l)) (fun l ↦
      (((hf l).contDiff_of_finiteDimensional (n := 2)).fderiv_right (by norm_num)).restrict_scalars
        ℝ) fun l m z ↦ ?_
  obtain ⟨n, hn⟩ := J.exists_int_forall_log_add_eq (hf l).continuous (hf m).continuous
    (hf (l + m)).continuous (hfJ l) (hfJ m) (hfJ (l + m))
  have hl : DifferentiableAt ℂ (fun z ↦ f l (z + m)) z := by
    have := hf l
    fun_prop
  rw [funext hn, fderiv_add_const, fderiv_fun_add hl (hf m z), fderiv_comp_add_right]

variable [DiscreteTopology L] [IsZLattice ℝ L] {J : AutomorphyFactor (Multiplicative L) V ℂˣ}

/-- **The first Riemann relation.** The alternating form `E` of a holomorphic factor of automorphy
of a full lattice in a finite-dimensional complex vector space `V`, extended to a real bilinear
form on `V`, satisfies `E (i v, i w) = E (v, w)`. -/
theorem realForm_alternatingForm_I_smul (hJ : ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ))
    (v w : V) :
    ComplexTorus.realForm L (J.alternatingForm fun g ↦ (hJ g).continuous) (I • v) (I • w) =
      ComplexTorus.realForm L (J.alternatingForm fun g ↦ (hJ g).continuous) v w := by
  set E := J.alternatingForm fun g ↦ (hJ g).continuous
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  borelize V
  choose f hf hfJ using fun l : L ↦
    (hJ (ofAdd l)).exists_differentiable_exp_two_pi_mul_I_eq fun _ ↦ Units.ne_zero _
  obtain ⟨θ, hθ, hθf⟩ := exists_contDiff_forall_add_sub_eq_fderiv hf hfJ
  -- A bounded fundamental domain.
  let b := Module.finBasis ℤ L
  let s := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  let μ : Measure V := Measure.addHaar
  have hsb : Bornology.IsBounded s := ZSpan.fundamentalDomain_isBounded _
  have hs : IsAddFundamentalDomain L.toAddSubgroup s μ := by
    have h := ZSpan.isAddFundamentalDomain' (b.ofZLatticeBasis ℝ L) μ
    rwa [b.ofZLatticeBasis_span ℝ] at h
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hμ : μ.real s ≠ 0 := (measureReal_ne_zero_iff hsb.measure_lt_top.ne).2
    (ZSpan.measure_fundamentalDomain_ne_zero _)
  -- The mean value of `dθ` is `-E`, first on the lattice and then on its real span.
  obtain ⟨T, hT, hI⟩ := exists_bilinForm_eq_setIntegral_extForm μ hsb hθ
  have hTE : T = (ComplexTorus.realForm L E).compr₂ (-μ.real s • ofRealCLM.toLinearMap) := by
    refine LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := L)) fun l hl ↦
      LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := L)) fun m hm ↦ ?_
    have h := mul_eq_setIntegral_extForm hs hsb hf hθ hθf (l := ⟨l, hl⟩) (m := ⟨m, hm⟩)
      (coe_alternatingForm_eq (fun g ↦ (hJ g).continuous) (hf _).continuous (hf _).continuous
        (hfJ _) (hfJ _))
    have hr := ComplexTorus.realForm_coe L E ⟨l, hl⟩ ⟨m, hm⟩
    rw [hT, ← h, LinearMap.compr₂_apply, hr]
    simp [E]
  -- `dθ` has no component of type `(0,2)`, so neither has its mean value: take real parts.
  have hre := congrArg re (hI v w)
  simp only [hTE, LinearMap.compr₂_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    ofRealCLM_apply, real_smul, ← ofReal_mul, ← ofReal_sub, ← ofReal_add, add_re, ofReal_re,
    I_mul_re, ofReal_im, neg_zero, add_zero, zero_re] at hre
  exact (mul_left_cancel₀ (neg_ne_zero.2 hμ) (sub_eq_zero.1 hre)).symm

end TauCeti.AutomorphicBundles.AutomorphyFactor
