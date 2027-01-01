/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.UniformCutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Mollification.Friedrichs
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interior regularity from an a priori estimate

Let `T : (E →L[ℝ] X) →L[ℝ] Y` be a linear map. It defines the first-order differential operator
with constant coefficients `u ↦ T (∇u)`, from `X`-valued to `Y`-valued functions on `E`: the
divergence, the exterior derivative, or both together, for example. Suppose that it satisfies the
a priori estimate

`‖∇w‖_p ≤ C ‖T (∇w)‖_p` for all smooth compactly supported `w`.

Then the estimate is also a regularity theorem. If `u ∈ Lᵖ(Ω)` and `T (∇u) = g` in the sense of
distributions, with `g ∈ Lᵖ(Ω)`, then `u` has a weak derivative in `Lᵖ` on every open set `Ω'`
whose `δ`-neighbourhood lies in `Ω`, and

`‖∇u‖_{Lᵖ(Ω')} ≤ C (‖g‖_{Lᵖ(Ω)} + (4 / δ) ‖T‖ ‖u‖_{Lᵖ(Ω)})`.

The equation is multiplied by a cutoff and mollified. The a priori estimate shows that the
derivatives of the mollifications converge in `Lᵖ`.

The equation may be differentiated first: if `T (∇u) = g` and `u'`, `g'` are iterated weak
derivatives of `u` and `g` in the same directions, then `T (∇u') = g'` in the sense of
distributions. So `u'` has a weak derivative on `Ω'` if `u'` and `g'` are in `Lᵖ(Ω)`. This is how
the a priori estimate gives one more derivative than is known at each step of a bootstrap argument.

## Main statements

* `TauCeti.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq`: the regularity theorem for a
  distributional solution of `T (∇u) = g`.
* `TauCeti.HasWeakFDerivOn.exists_hasWeakFDerivOn_of_hasWeakIteratedLineDerivOn`: the regularity
  theorem for an iterated weak derivative of a solution.
* `TauCeti.HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le`: bounds for the derivatives of `u` and of
  `T (∇u)` to order `n` give bounds for the derivatives of `u` to order `n + 1`.

## References

* L. C. Evans, *Partial Differential Equations*, Section 5.3.1 (local approximation by
  mollification).
-/

public section

open ContinuousLinearMap Filter LineDeriv MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ContDiff Distributions ENNReal NNReal Topology

namespace TauCeti

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure E} {p : ℝ≥0∞} {Ω Ω' : Opens E}
  {u : E → X} {g : E → Y}

section Expansion

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The value of `T` at `A`, expanded in a basis of `E`. -/
private theorem apply_eq_sum_apply_smulRight {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (T : (E →L[ℝ] X) →L[ℝ] Y) (c : ι → E →L[ℝ] ℝ) (hc : ∀ i v, c i v = b.repr v i)
    (A : E →L[ℝ] X) : T A = ∑ i, T ((c i).smulRight (A (b i))) := by
  rw [← map_sum]
  congr 1
  ext v
  conv_lhs => rw [← b.sum_repr v, map_sum]
  simp [hc]

end Expansion

omit [FiniteDimensional ℝ E] in
/-- Pairing a locally integrable function with a continuous compactly supported field of linear
forms gives an integrable function. -/
private theorem integrable_apply_smulRight (T : (E →L[ℝ] X) →L[ℝ] Y)
    (hu : LocallyIntegrableOn u Ω μ) {η : E → E →L[ℝ] ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) :
    Integrable (fun x => T ((η x).smulRight (u x))) μ := by
  have hsub : tsupport (fun x => compL ℝ X (E →L[ℝ] X) Y T (StrongDual.smulRightL ℝ E X (η x))) ⊆
      tsupport η := closure_mono fun x hx hx' => hx (by simp [hx'])
  simpa using hu.integrable_clm_apply_of_hasCompactSupport
    ((compL ℝ X (E →L[ℝ] X) Y T).continuous.comp
      ((StrongDual.smulRightL ℝ E X).continuous.comp hη)).continuousOn
    (hηc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hηΩ)

omit [FiniteDimensional ℝ E] in
/-- **The equation for a product with a cutoff.** If `T (∇u) = g` on `Ω` in the sense of
distributions and the support of `χ` is a subset of `Ω`, then `T (∇(χ u)) = χ g + T (∇χ ⊗ u)` on
the whole space. -/
private theorem integral_fderiv_smulRight_smul_eq
    (T : (E →L[ℝ] X) →L[ℝ] Y) (hu : LocallyIntegrableOn u Ω μ) (hg : LocallyIntegrableOn g Ω μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχΩ : tsupport χ ⊆ Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, T ((fderiv ℝ ψ x).smulRight (χ x • u x)) ∂μ =
      -∫ x, ψ x • (χ x • g x + T ((fderiv ℝ χ x).smulRight (u x))) ∂μ := by
  have hψχ : ContDiff ℝ ∞ (fun x => ψ x * χ x) := hψ.mul hχ
  have hc : HasCompactSupport (fun x => ψ x * χ x) := hψc.mul_right
  have hs : tsupport (fun x => ψ x * χ x) ⊆ Ω := (tsupport_mul_subset_right).trans hχΩ
  have hfd (x : E) : fderiv ℝ (fun x => ψ x * χ x) x = ψ x • fderiv ℝ χ x + χ x • fderiv ℝ ψ x :=
    fderiv_fun_mul (hψ.differentiable (by simp) x) (hχ.differentiable (by simp) x)
  have hi₁ : Integrable (fun x => T ((fderiv ℝ (fun x => ψ x * χ x) x).smulRight (u x))) μ :=
    integrable_apply_smulRight T hu (hψχ.continuous_fderiv (by simp)) (hc.fderiv (𝕜 := ℝ))
      ((tsupport_fderiv_subset ℝ).trans hs)
  have hi₂ : Integrable (fun x => (ψ x * χ x) • g x) μ :=
    hg.integrable_smul_left_of_hasCompactSupport hψχ.continuous.continuousOn hc hs
  have hi₃ : Integrable (fun x => ψ x • T ((fderiv ℝ χ x).smulRight (u x))) μ := by
    have h := integrable_apply_smulRight T hu (η := fun x => ψ x • fderiv ℝ χ x)
      (hψ.continuous.smul (hχ.continuous_fderiv (by simp))) hψc.smul_right
      ((tsupport_smul_subset_right ψ (fderiv ℝ χ)).trans ((tsupport_fderiv_subset ℝ).trans hχΩ))
    refine h.congr (.of_forall fun x => ?_)
    have : (ψ x • fderiv ℝ χ x).smulRight (u x) = ψ x • (fderiv ℝ χ x).smulRight (u x) := by
      ext v
      simp [mul_smul]
    simp only [this, map_smul]
  have key := h _ hψχ hc hs
  have h₁ (x : E) : T ((fderiv ℝ ψ x).smulRight (χ x • u x)) =
      T ((fderiv ℝ (fun x => ψ x * χ x) x).smulRight (u x)) -
        ψ x • T ((fderiv ℝ χ x).smulRight (u x)) := by
    rw [hfd, ← map_smul, ← map_sub]
    congr 1
    ext v
    simp [smul_smul, add_smul, mul_comm]
  simp_rw [h₁, smul_add, smul_smul]
  rw [integral_sub hi₁ hi₃, integral_add hi₂ hi₃, key]
  abel

/-- The mollifications of a solution `w ∈ Lᵖ` of `T (∇w) = f` on the whole space satisfy
`T (∇(ρₙ ⋆ w)) → f` in `Lᵖ`. This is Friedrichs' theorem for constant coefficients. -/
private theorem tendsto_eLpNorm_apply_fderiv_convolution_sub [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {w : E → X} {f : E → Y} (hw : MemLp w p μ) (hf : MemLp f p μ)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, T ((fderiv ℝ ψ x).smulRight (w x)) ∂μ = -∫ x, ψ x • f x ∂μ) :
    Tendsto (fun n : ℕ => eLpNorm ((fun x => T (fderiv ℝ
      ((ContDiffBump.shrinking one_pos n : ContDiffBump (0 : E)).normed μ ⋆[lsmul ℝ ℝ, μ] w) x)) -
        f) p μ) atTop (𝓝 0) := by
  let b := finBasis ℝ E
  let c (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  have hc (i) (v : E) : c i v = b.repr v i := rfl
  have hwl : LocallyIntegrable w μ := hw.locallyIntegrable Fact.out
  have hT (A : E →L[ℝ] X) : ∑ i, (T ∘L StrongDual.smulRightL ℝ E X (c i)) (A (b i)) = T A := by
    rw [apply_eq_sum_apply_smulRight b T c hc A]
    rfl
  have key := tendsto_eLpNorm_sum_apply_fderiv_convolution_sub (μ := μ) hp Finset.univ
    (a := fun i _ => T ∘L StrongDual.smulRightL ℝ E X (c i)) (K := 0) (fun _ _ => contDiff_const)
    (fun _ _ => LipschitzWith.const _) b hw hf (fun ψ hψ hψc => ?_)
    (φ := fun n : ℕ => (ContDiffBump.shrinking one_pos n : ContDiffBump (0 : E)))
    (ContDiffBump.tendsto_rOut_shrinking one_pos) (R := 2) fun n => ?_
  · simpa only [hT] using key
  · have hi (i) : Integrable (fun y => fderiv ℝ ψ y (b i) •
        (T ∘L StrongDual.smulRightL ℝ E X (c i)) (w y)) μ := by
      have h₁ := (hwl.integrable_smul_left_of_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hψc.fderiv (𝕜 := ℝ)).mono fun y hy hy' => hy (by simp [hy']) :
          HasCompactSupport fun y => fderiv ℝ ψ y (b i)))
      simpa using (T ∘L StrongDual.smulRightL ℝ E X (c i)).integrable_comp h₁
    simp only [fderiv_fun_const, zero_apply, smul_zero, add_zero]
    rw [← integral_finsetSum _ fun i _ => hi i, neg_eq_iff_eq_neg, ← h ψ hψ hψc]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simpa using hT ((fderiv ℝ ψ y).smulRight (w y))
  · rw [ContDiffBump.rOut_shrinking_eq_two_mul_rIn,
      mul_div_cancel_right₀ _ (ContDiffBump.rIn_pos _).ne']

omit [NormedSpace ℝ X] in
/-- A sequence in `Lᵖ` whose differences are bounded by `C (eₙ + eₘ)`, with `eₙ → 0`, converges in
`Lᵖ`. -/
private theorem exists_tendsto_eLpNorm_sub {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [CompleteSpace X] [Fact (1 ≤ p)] {G : ℕ → α → X} (hG : ∀ n, MemLp (G n) p ν)
    {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0)) {C : ℝ≥0}
    (h : ∀ n m, eLpNorm (G n - G m) p ν ≤ C * (e n + e m)) :
    ∃ U : α → X, Tendsto (fun n => eLpNorm (G n - U) p ν) atTop (𝓝 0) := by
  obtain ⟨V, hV⟩ : ∃ V : Lp X p ν, Tendsto (fun n => (hG n).toLp) atTop (𝓝 V) := by
    refine cauchySeq_tendsto_of_complete ((Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm _).2 ?_)
    have hlim : Tendsto (fun n : ℕ × ℕ => C * (e n.1 + e n.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using ENNReal.Tendsto.const_mul ((he.comp tendsto_fst).add (he.comp tendsto_snd))
        (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    exact (eLpNorm_congr_ae ((hG n.1).coeFn_toLp.sub (hG n.2).coeFn_toLp)).trans_le (h n.1 n.2)
  exact ⟨V, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hV).congr fun n =>
    eLpNorm_congr_ae ((hG n).coeFn_toLp.sub .rfl)⟩

/-- **The regularity theorem for compactly supported solutions.** A compactly supported
`w ∈ Lᵖ` with `T (∇w) = f ∈ Lᵖ` on the whole space has a weak derivative `U ∈ Lᵖ` with
`‖U‖_p ≤ C ‖f‖_p`. -/
private theorem exists_eLpNorm_le_forall_hasWeakFDerivOn [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    {w : E → X} {f : E → Y} (hw : MemLp w p μ) (hwc : HasCompactSupport w) (hf : MemLp f p μ)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, T ((fderiv ℝ ψ x).smulRight (w x)) ∂μ = -∫ x, ψ x • f x ∂μ) :
    ∃ U : E → E →L[ℝ] X, eLpNorm U p μ ≤ C * eLpNorm f p μ ∧
      ∀ Ω' : Opens E, Bornology.IsBounded (Ω' : Set E) → HasWeakFDerivOn μ Ω' w U := by
  let φ (n : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos n
  let W (n : ℕ) : E → X := (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] w
  let e (n : ℕ) : ℝ≥0∞ := eLpNorm ((fun x => T (fderiv ℝ (W n) x)) - f) p μ
  have he : Tendsto e atTop (𝓝 0) := tendsto_eLpNorm_apply_fderiv_convolution_sub hp T hw hf h
  have hW (n) : ContDiff ℝ ∞ (W n) :=
    (φ n).contDiff_normed_convolution (hw.locallyIntegrable Fact.out)
  have hWc (n) : HasCompactSupport (W n) := (φ n).hasCompactSupport_normed.convolution _ hwc
  have hdW (n) : MemLp (fderiv ℝ (W n)) p μ := ((hW n).continuous_fderiv
    (by simp)).memLp_of_hasCompactSupport ((hWc n).fderiv (𝕜 := ℝ))
  -- The a priori estimate for the difference of two mollifications.
  have hdiff (n m : ℕ) : eLpNorm (fderiv ℝ (W n) - fderiv ℝ (W m)) p μ ≤ C * (e n + e m) := by
    have hfd : fderiv ℝ (W n - W m) = fderiv ℝ (W n) - fderiv ℝ (W m) := funext fun x =>
      fderiv_sub ((hW n).differentiable (by simp) x) ((hW m).differentiable (by simp) x)
    rw [← hfd]
    refine (hT _ ((hW n).sub (hW m)) ((hWc n).sub (hWc m))).trans ?_
    gcongr
    refine le_of_eq_of_le ?_ (eLpNorm_sub_le Fact.out)
    have hfd' (x : E) : fderiv ℝ (fun y => W n y - W m y) x =
        fderiv ℝ (W n) x - fderiv ℝ (W m) x := congrFun hfd x
    refine congrArg (eLpNorm · p μ) (funext fun x => ?_)
    simp only [hfd', Pi.sub_apply, map_sub, sub_sub_sub_cancel_right]
  obtain ⟨U, hU'⟩ := exists_tendsto_eLpNorm_sub hdW he hdiff
  refine ⟨U, ?_, fun Ω' hΩ' => ?_⟩
  · have hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (W n) - U) p μ + C * (e n + eLpNorm f p μ))
        atTop (𝓝 (C * eLpNorm f p μ)) := by
      simpa using hU'.add (ENNReal.Tendsto.const_mul (he.add_const (eLpNorm f p μ))
        (Or.inr ENNReal.coe_ne_top))
    refine ge_of_tendsto' hlim fun n => ?_
    calc eLpNorm U p μ = eLpNorm (fderiv ℝ (W n) - (fderiv ℝ (W n) - U)) p μ := by simp
      _ ≤ eLpNorm (fderiv ℝ (W n)) p μ + eLpNorm (fderiv ℝ (W n) - U) p μ :=
        eLpNorm_sub_le Fact.out
      _ ≤ C * (e n + eLpNorm f p μ) + eLpNorm (fderiv ℝ (W n) - U) p μ := by
        gcongr
        refine (hT _ (hW n) (hWc n)).trans ?_
        gcongr
        simpa using eLpNorm_add_le (f := (fun x => T (fderiv ℝ (W n) x)) - f) (g := f)
          (μ := μ) (Fact.out : 1 ≤ p)
      _ = _ := add_comm _ _
  · have : IsFiniteMeasure (μ.restrict Ω') := ⟨by simpa using hΩ'.measure_lt_top⟩
    refine hasWeakFDerivOn_of_tendsto_eLpNorm (l := atTop) (p := p) Fact.out (u := W)
      (U := fun n => fderiv ℝ (W n)) (fun n =>
        ((hW n).of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv) ?_ ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_normed_convolution_sub hp (ContDiffBump.tendsto_rOut_shrinking one_pos)
          hw) (fun _ => zero_le) fun _ => eLpNorm_restrict_le _ _ _ _
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU'
        (fun _ => zero_le) fun _ => eLpNorm_restrict_le _ _ _ _

/-- The bound for the term `T (∇χ ⊗ u)` that a cutoff `χ` with `‖∇χ‖ ≤ c` adds to the equation. -/
private theorem eLpNorm_apply_smulRight_le (T : (E →L[ℝ] X) →L[ℝ] Y)
    {η : E → E →L[ℝ] ℝ} (hη : Continuous η) {c : ℝ} (hηc : ∀ x, ‖η x‖ ≤ c)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eLpNorm (fun x => T ((η x).smulRight (u x))) p (μ.restrict Ω) ≤
      ‖T‖ₑ * ENNReal.ofReal c * eLpNorm u p (μ.restrict Ω) := by
  have hm : AEStronglyMeasurable (fun x => T ((η x).smulRight (u x))) (μ.restrict Ω) :=
    T.continuous.comp_aestronglyMeasurable
      ((StrongDual.smulRightL ℝ E X).aestronglyMeasurable_comp₂ hη.aestronglyMeasurable hu)
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖T‖ * c) (g := u) hm
    (.of_forall fun x => (T.le_opNorm _).trans (by
      rw [norm_smulRight_apply, mul_assoc]
      gcongr
      exact hηc x)) p
  rwa [ENNReal.ofReal_mul (norm_nonneg T), ofReal_norm] at this

/-- **Interior regularity from an a priori estimate.** Let `T` be a linear map on `E →L[ℝ] X` such
that `‖∇w‖_p ≤ C ‖T (∇w)‖_p` for all smooth compactly supported `w`, where `1 ≤ p < ∞`. Let
`u, g ∈ Lᵖ(Ω)`, with `Ω` bounded, satisfy `T (∇u) = g` on `Ω` in the sense of distributions. Then
`u` has a weak derivative on every open set `Ω'` whose `δ`-neighbourhood is in `Ω`, and

`‖∇u‖_{Lᵖ(Ω')} ≤ C (‖g‖_{Lᵖ(Ω)} + ‖T‖ (4 / δ) ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {δ : ℝ} (hδ : 0 < δ)
    (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω) (hu : MemLp u p (μ.restrict Ω))
    (hg : MemLp g p (μ.restrict Ω))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ) :
    ∃ U : E → E →L[ℝ] X, HasWeakFDerivOn μ Ω' u U ∧ eLpNorm U p (μ.restrict Ω') ≤
      C * (eLpNorm g p (μ.restrict Ω) +
        ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω)) := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχs, hχd⟩ := exists_contDiff_cutoff_thickening (Ω' : Set E) hδ
  have hχΩ : tsupport χ ⊆ Ω := hχs.trans hΩ'
  have hχc : HasCompactSupport χ :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hΩ.subset hχΩ)
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  have hout {x : E} (hx : x ∉ Ω) : χ x = 0 ∧ fderiv ℝ χ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ (tsupport_fderiv_subset ℝ h))⟩
  have hnorm (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  -- The localized function and the right-hand side of its equation.
  let w : E → X := fun x => χ x • u x
  let g₁ : E → Y := fun x => χ x • g x
  let g₂ : E → Y := fun x => T ((fderiv ℝ χ x).smulRight (u x))
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hw : MemLp w p (μ.restrict Ω) := hu.of_le
    (hχ.continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable) (.of_forall fun x => by
      simpa [w, norm_smul] using mul_le_of_le_one_left (norm_nonneg (u x)) (hnorm x))
  have hg₁' (x : E) : ‖g₁ x‖ ≤ ‖g x‖ := by
    simpa [g₁, norm_smul] using mul_le_of_le_one_left (norm_nonneg (g x)) (hnorm x)
  have hg₁m : AEStronglyMeasurable g₁ (μ.restrict Ω) :=
    hχ.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hg₂ : eLpNorm g₂ p (μ.restrict Ω) ≤
      ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω) :=
    eLpNorm_apply_smulRight_le T (hχ.continuous_fderiv (by simp)) hχd hu.aestronglyMeasurable
  have hsum : eLpNorm (g₁ + g₂) p (μ.restrict Ω) ≤ eLpNorm g p (μ.restrict Ω) +
      ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω) :=
    (eLpNorm_add_le Fact.out).trans (add_le_add (eLpNorm_mono hg₁m hg₁') hg₂)
  have hwi : (Ω : Set E).indicator w = w :=
    indicator_eq_self.2 fun x hx => by_contra fun hxΩ => hx (by simp [w, hout hxΩ])
  have hgi : (Ω : Set E).indicator (g₁ + g₂) = g₁ + g₂ :=
    indicator_eq_self.2 fun x hx => by_contra fun hxΩ => hx (by simp [g₁, g₂, hout hxΩ])
  have hgp : MemLp (g₁ + g₂) p (μ.restrict Ω) := (hg.of_le hg₁m (.of_forall hg₁')).add
      ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2
        (hg₂.trans_lt (ENNReal.mul_lt_top (by finiteness) hu.eLpNorm_lt_top)))
  obtain ⟨U, hUle, hU⟩ := exists_eLpNorm_le_forall_hasWeakFDerivOn hp T hT
    (w := w) (f := g₁ + g₂) (hwi ▸ (memLp_indicator_iff_restrict hΩm).2 hw) hχc.smul_right
    (hgi ▸ (memLp_indicator_iff_restrict hΩm).2 hgp) fun ψ hψ hψc =>
      integral_fderiv_smulRight_smul_eq T
        (IntegrableOn.locallyIntegrableOn (hu.integrable Fact.out))
        (IntegrableOn.locallyIntegrableOn (hg.integrable Fact.out)) h hχ hχΩ hψ hψc
  have hsub : (Ω' : Set E) ⊆ Ω := (self_subset_thickening hδ _).trans hΩ'
  refine ⟨U, (hU Ω' (hΩ.subset hsub)).congr_ae ?_, ?_⟩
  · refine (ae_restrict_mem Ω'.isOpen.measurableSet).mono fun x hx => ?_
    simp [w, hχ1 hx]
  · rw [← hgi, eLpNorm_indicator_eq_eLpNorm_restrict hΩm] at hUle
    exact (eLpNorm_restrict_le _ _ _ _).trans (hUle.trans (by gcongr))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A directional derivative of a test function commutes with an iterated one. -/
private theorem iteratedLineDerivOp_lineDerivOp_comm {n : ℕ} (φ : 𝓓(Ω, ℝ)) (v : Fin n → E)
    (w : E) : (∂^{v} (∂_{w} φ) : 𝓓(Ω, ℝ)) = ∂_{w} (∂^{v} φ : 𝓓(Ω, ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
      TestFunction.lineDerivOp_comm]

/-- **The differentiated equation.** If `D` is the weak derivative of `u` and `u'`, `g'` are
iterated weak derivatives of `u` and of `T (D)` along the same directions, then `T (∇u') = g'` in
the sense of distributions. -/
theorem HasWeakFDerivOn.integral_fderiv_smulRight_eq_of_hasWeakIteratedLineDerivOn
    [CompleteSpace Y] {D : E → E →L[ℝ] X} (hD : HasWeakFDerivOn μ Ω u D)
    (T : (E →L[ℝ] X) →L[ℝ] Y) {n : ℕ} {v : Fin n → E} {u' : E → X} {g' : E → Y}
    (hu' : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (hg' : HasWeakIteratedLineDerivOn μ Ω (fun x => T (D x)) g' v) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, T ((fderiv ℝ φ x).smulRight (u' x)) ∂μ = -∫ x, φ x • g' x ∂μ := by
  have := hu'.completeSpace
  let b := finBasis ℝ E
  let c (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  let a (i : Fin (finrank ℝ E)) : X →L[ℝ] Y := T ∘L StrongDual.smulRightL ℝ E X (c i)
  have hT (A : E →L[ℝ] X) : T A = ∑ i, a i (A (b i)) :=
    apply_eq_sum_apply_smulRight b T c (fun _ _ => rfl) A
  let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφΩ⟩
  have hΦ (x : E) : Φ x = φ x := rfl
  -- The identity for one basis direction, before applying `a i`.
  have hone (i) : ∫ x, fderiv ℝ φ x (b i) • u' x ∂μ =
      -((-1 : ℝ) ^ n • ∫ x, (∂^{v} Φ : 𝓓(Ω, ℝ)) x • D x (b i) ∂μ) := by
    have h₁ := hu'.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul (∂_{b i} Φ)
    rw [iteratedLineDerivOp_lineDerivOp_comm] at h₁
    simp only [TestFunction.lineDerivOp_apply] at h₁
    rw [(hD.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul] at h₁
    have hφ' (x : E) : lineDeriv ℝ (Φ : E → ℝ) x (b i) = fderiv ℝ φ x (b i) :=
      (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    simp only [hφ'] at h₁
    rw [← smul_neg, h₁, smul_smul, ← mul_pow]
    simp
  have hi₁ (i) : Integrable (fun x => fderiv ℝ φ x (b i) • u' x) μ := by
    refine ((∂_{b i} Φ).integrable_smul hu'.locallyIntegrableOn_deriv).congr
      (.of_forall fun x => ?_)
    simp only [TestFunction.lineDerivOp_apply]
    rw [(Φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rfl
  have hi₂ (i) : Integrable (fun x => (∂^{v} Φ : 𝓓(Ω, ℝ)) x • D x (b i)) μ :=
    (∂^{v} Φ).integrable_smul (hD.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
  calc ∫ x, T ((fderiv ℝ φ x).smulRight (u' x)) ∂μ
      = ∑ i, a i (∫ x, fderiv ℝ φ x (b i) • u' x ∂μ) := by
        simp_rw [hT, smulRight_apply]
        rw [integral_finsetSum _ fun i _ => (a i).integrable_comp (hi₁ i)]
        exact Finset.sum_congr rfl fun i _ => (a i).integral_comp_comm (hi₁ i)
    _ = -((-1 : ℝ) ^ n • ∫ x, (∂^{v} Φ : 𝓓(Ω, ℝ)) x • T (D x) ∂μ) := by
        simp_rw [hone, map_neg, map_smul, ← (a _).integral_comp_comm (hi₂ _),
          Finset.sum_neg_distrib, ← Finset.smul_sum]
        rw [← integral_finsetSum _ fun i _ => (a i).integrable_comp (hi₂ i)]
        simp_rw [hT, Finset.smul_sum, map_smul]
    _ = -∫ x, φ x • g' x ∂μ := by
        rw [hg'.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul Φ, smul_smul, ← mul_pow]
        simp [hΦ]

/-- **Interior regularity for iterated weak derivatives of a solution.** Let `T` satisfy the
a priori estimate `‖∇w‖_p ≤ C ‖T (∇w)‖_p` for smooth compactly supported `w`, where `1 ≤ p < ∞`.
Let `D` be the weak derivative of `u` on the bounded open set `Ω`, and let `u'` and `g'` be the
iterated weak derivatives of `u` and of `T (D)` along the same directions. If `u', g' ∈ Lᵖ(Ω)`,
then `u'` has a weak derivative on every open set `Ω'` whose `δ`-neighbourhood is in `Ω`, and

`‖∇u'‖_{Lᵖ(Ω')} ≤ C (‖g'‖_{Lᵖ(Ω)} + ‖T‖ (4 / δ) ‖u'‖_{Lᵖ(Ω)})`. -/
theorem HasWeakFDerivOn.exists_hasWeakFDerivOn_of_hasWeakIteratedLineDerivOn
    [μ.IsAddHaarMeasure] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {D : E → E →L[ℝ] X} (hD : HasWeakFDerivOn μ Ω u D) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {δ : ℝ} (hδ : 0 < δ)
    (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω) {n : ℕ} {v : Fin n → E} {u' : E → X} {g' : E → Y}
    (hu' : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (hg' : HasWeakIteratedLineDerivOn μ Ω (fun x => T (D x)) g' v)
    (hu'p : MemLp u' p (μ.restrict Ω)) (hg'p : MemLp g' p (μ.restrict Ω)) :
    ∃ U : E → E →L[ℝ] X, HasWeakFDerivOn μ Ω' u' U ∧ eLpNorm U p (μ.restrict Ω') ≤
      C * (eLpNorm g' p (μ.restrict Ω) +
        ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u' p (μ.restrict Ω)) := by
  have := hu'.completeSpace
  exact exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq hp T hT hΩ hδ hΩ' hu'p hg'p
    fun φ => hD.integral_fderiv_smulRight_eq_of_hasWeakIteratedLineDerivOn T hu' hg'

/-- **The gain of one derivative, with bounds.** Let `T` satisfy the a priori estimate `‖∇w‖_{q
(n+1)} ≤ C ‖T (∇w)‖_{q (n+1)}` for smooth compactly supported `w`. Let `Ω` be a bounded open set
of measure at most `R`, and let `D` be the weak derivative of `u` on `Ω`. If for `j ≤ n` the weak
derivatives of order `j` of `u` are bounded by `M` in `L^{q j}(Ω)` and those of `T (D)` by `N` in
`L^{q (j+1)}(Ω)`, where `q (n + 1) ≤ q n`, then on every open set `Ω'` whose `δ`-neighbourhood is
in `Ω` the weak derivatives of `u` of order `j ≤ n + 1` are bounded in `L^{q j}(Ω')`. -/
theorem HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le [μ.IsAddHaarMeasure] [CompleteSpace Y]
    {n : ℕ} {q : ℕ → ℝ≥0∞} {M N R : ℝ≥0} (hq1 : 1 ≤ q (n + 1)) (hq : q (n + 1) ≠ ⊤)
    (hqn : q (n + 1) ≤ q n) {D : E → E →L[ℝ] X}
    (hD : HasWeakFDerivOn μ Ω u D) (T : (E →L[ℝ] X) →L[ℝ] Y) {C : ℝ≥0}
    (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) (q (n + 1)) μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) (q (n + 1)) μ)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hR : μ Ω ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω) (hu : HasWeakDerivBoundsOn μ Ω n q M u)
    (hg : HasWeakDerivBoundsOn μ Ω n (fun j => q (j + 1)) N fun x => T (D x)) :
    HasWeakDerivBoundsOn μ Ω' (n + 1) q (M + C * (N + ‖T‖₊ * (4 / δ).toNNReal *
      (M * R ^ (1 / (q (n + 1)).toReal - 1 / (q n).toReal)))) u := by
  have hsub : Ω' ≤ Ω := (self_subset_thickening hδ _).trans hΩ'
  have : Fact (1 ≤ q (n + 1)) := ⟨hq1⟩
  have hq0 : 0 < q (n + 1) := zero_lt_one.trans_le hq1
  have hs : 0 ≤ 1 / (q (n + 1)).toReal - 1 / (q n).toReal := by
    rcases eq_or_ne (q n) ⊤ with h | h
    · simp [h]
    · exact sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hq0.ne' hq)
        (ENNReal.toReal_mono h hqn))
  set s := 1 / (q (n + 1)).toReal - 1 / (q n).toReal
  refine hasWeakDerivBoundsOn_iff.2 fun j hj v => ?_
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact hasWeakDerivBoundsOn_iff.1 (hu.mono hsub le_rfl le_self_add) j (by lia) v
  obtain ⟨u', hu', hu'M⟩ := hasWeakDerivBoundsOn_iff.1 hu n le_rfl (Fin.init v)
  obtain ⟨g', hg', hg'N⟩ := hasWeakDerivBoundsOn_iff.1 hg n le_rfl (Fin.init v)
  have hu'q : eLpNorm u' (q (n + 1)) (μ.restrict Ω) ≤
      (M * (∏ i, ‖Fin.init v i‖₊) * R ^ s : ℝ≥0) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqn hq0).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hs]
    gcongr
  obtain ⟨U, hU, hUle⟩ := hD.exists_hasWeakFDerivOn_of_hasWeakIteratedLineDerivOn hq T hT hΩ hδ hΩ'
    hu' hg' ((memLp_iff_eLpNorm_of_pos hq0).2 (hu'q.trans_lt ENNReal.coe_lt_top))
    ((memLp_iff_eLpNorm_of_pos hq0).2 (hg'N.trans_lt ENNReal.coe_lt_top))
  refine ⟨fun x => U x (v (Fin.last n)), ?_, ?_⟩
  · simpa using (hu'.mono hsub).snoc (hU.hasWeakLineDerivOn (v (Fin.last n)))
  calc eLpNorm (fun x => U x (v (Fin.last n))) (q (n + 1)) (μ.restrict Ω')
      ≤ ‖v (Fin.last n)‖₊ * (C * (((N * ∏ i, ‖Fin.init v i‖₊ : ℝ≥0) : ℝ≥0∞) +
          ‖T‖ₑ * ENNReal.ofReal (4 / δ) *
            ((M * (∏ i, ‖Fin.init v i‖₊) * R ^ s : ℝ≥0) : ℝ≥0∞))) := by
        refine (eLpNorm_clm_apply_const_le _).trans ?_
        gcongr
        refine hUle.trans ?_
        gcongr
    _ = ((C * (N + ‖T‖₊ * (4 / δ).toNNReal * (M * R ^ s))) * ∏ i, ‖v i‖₊ : ℝ≥0) := by
        rw [Fin.prod_univ_castSucc, ENNReal.ofReal, eNorm_eq_nnNorm T]
        push_cast
        simp only [Fin.init]
        ring
    _ ≤ _ := by
        gcongr
        exact le_add_self

end TauCeti
