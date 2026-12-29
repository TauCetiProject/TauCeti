/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.AlmostEverywhere
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.L1
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison

/-!
# The principal value on `Lᵖ` and the `L²` Hilbert transform

The Hilbert transform `TauCeti.hilbertTransform f x` is the limit, as `ε → 0⁺`, of the truncated
integrals `π⁻¹ ∫_{ε < |x - y|} f y / (x - y) dy`, and `0` where the limit does not exist. For
`f ∈ Lᵖ`, `1 < p < ∞`, with values in a UMD space, in particular in a Hilbert space, the limit
exists for almost every `x`, and the resulting function is in `Lᵖ`. It agrees almost everywhere with
every bounded operator on `Lᵖ` that has the symbol `-i sign ξ`. For `p = 2` and values in a complex
Hilbert space this operator is `TauCeti.rieszTransform F 1`, the Fourier multiplier on `L²`. The
identities on `L²` that follow hold for values in a real Hilbert space too, which embeds
isometrically in its complexification.

The proof passes to the integrals over `ε < |t| < R`, whose convergence almost everywhere and in
`Lᵖ` is known (`TauCeti.exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel`). For
`f ∈ Lᵖ` the truncated integrals converge absolutely, so the limit over the two cutoffs is the
principal value (`TauCeti.hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel`).

The statements on UMD spaces assume `1 ≤ p` and a finite UMD constant at `p`, which on a nonzero
space excludes `p = 1` and `p = ∞` (`TauCeti.UMD.CubeBound.one_lt_and_lt_top`).

## Main results

* `TauCeti.ae_hasHilbertTransformAt_of_randomBound`: for `f ∈ Lᵖ` with values in a UMD space the
  principal value exists almost everywhere.
* `TauCeti.ae_hasHilbertTransformAt_of_memLp`: the same for values in a real or complex inner
  product space and `1 < p ≤ ∞`.
* `TauCeti.eLpNorm_hilbertTransform_le_of_randomBound`,
  `TauCeti.memLp_hilbertTransform_of_randomBound`, `TauCeti.memLp_hilbertTransform`: the principal
  value defines a function in `Lᵖ`, with a bound by the UMD constants.
* `TauCeti.tendsto_eLpNorm_integral_hilbertKernel_sub_hilbertTransform_of_randomBound`: the
  integrals over `ε < |t| < R` converge to it in `Lᵖ`.
* `TauCeti.hilbertTransform_ae_eq_of_fourier`: the principal value is every bounded operator on
  `Lᵖ` with symbol `-i sign ξ`.
* `TauCeti.hilbertTransform_ae_eq_rieszTransform`, `TauCeti.toLp_hilbertTransform`: on `L²` the
  principal value is `TauCeti.rieszTransform F 1`.
* `TauCeti.fourier_toLp_hilbertTransform_ae_eq`, `TauCeti.eLpNorm_two_hilbertTransform`,
  `TauCeti.hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp_two`,
  `TauCeti.integral_inner_hilbertTransform_left`: on `L²` the principal value has the symbol
  `-i sign ξ`, preserves the norm, has square `-1` and is skew-adjoint.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, §5.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

open Filter FourierTransform MeasureTheory Set Topology
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

/-! ### Values in a UMD space -/

section UMD

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} {A B : ℝ≥0} {f : ℝ → X}

/-- For `f ∈ Lᵖ`, `1 ≤ p < ∞`, a limit of the integrals over `ε < |t| < R` is the principal
value. -/
private theorem hasHilbertTransformAt_of_tendsto (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p) {x : ℝ} {L : X}
    (h : Tendsto (fun u : ℝ × ℝ ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
      (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L)) :
    HasHilbertTransformAt f L x :=
  (hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (eventually_nhdsWithin_of_forall fun _ hε ↦
      integrableOn_inv_sub_smul_of_memLp hp hp_top hf x hε)).2 h

/-- In a space that is not complete every Bochner integral is `0`, and so is every principal
value. -/
private theorem hasHilbertTransformAt_zero_of_not_completeSpace (hX : ¬CompleteSpace X)
    (f : ℝ → X) (x : ℝ) : HasHilbertTransformAt f 0 x := by
  simp [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_def,
    integral_of_not_completeSpace hX]

variable [CompleteSpace X] (hp : 1 ≤ p) (hA : UMD.RandomBound X false p A)
  (hB : UMD.RandomBound X true p B) (hf : MemLp f p)

include hp hA hB hf

/-- The principal value exists almost everywhere and is in `Lᵖ`, with norm at most `2 A B ‖f‖`,
where `A` and `B` are the two randomized UMD constants, and the integrals over `ε < |t| < R`
converge to it in `Lᵖ` as `ε → 0⁺` and `R → ∞` independently. -/
private theorem hilbertTransform_spec :
    (∀ᵐ x, HasHilbertTransformAt f (hilbertTransform f x) x) ∧
      MemLp (hilbertTransform f) p ∧
      eLpNorm (hilbertTransform f) p volume ≤ (2 * (A * B) : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
        ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) -
          hilbertTransform f) p volume) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have h0 (g : ℝ → X) : g = 0 := Subsingleton.elim _ _
    refine ⟨.of_forall fun x ↦ ?_, ?_, ?_, ?_⟩
    · rw [h0 f, hilbertTransform_zero]
      exact hasHilbertTransformAt_zero x
    · rw [h0 (hilbertTransform f)]
      exact MemLp.zero
    · simp [h0 (hilbertTransform f)]
    · simp [h0 (_ - _)]
  -- On a nonzero space the two bounds exclude the exponents `1` and `∞`.
  obtain ⟨hp₁, hp_top⟩ := (hB.cubeBound hA).one_lt_and_lt_top hp
  obtain ⟨g, hgp, hgn, hglim, hg⟩ :=
    exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel hp₁ hp_top.ne hA hB hf
  have hH : ∀ᵐ x, HasHilbertTransformAt f (g x) x :=
    hg.mono fun x hx ↦ hasHilbertTransformAt_of_tendsto hp hp_top.ne hf hx
  have hfg : hilbertTransform f =ᵐ[volume] g := hH.mono fun x hx ↦ hx.hilbertTransform_eq
  refine ⟨hH.mono fun x hx ↦ hasHilbertTransformAt_hilbertTransform_iff.2 ⟨_, hx⟩,
    (memLp_congr_ae hfg).2 hgp, (eLpNorm_congr_ae hfg).trans_le hgn, hglim.congr fun u ↦ ?_⟩
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hfg.symm)

/-- **Almost everywhere existence of the principal value.** For `f ∈ Lᵖ` with values in a space with
finite randomized UMD constants at the exponent `p ≥ 1`, the truncated integrals of `f` at `x`
converge for almost every `x`. Unless the space is zero, these constants are finite only for
`1 < p < ∞`. -/
theorem ae_hasHilbertTransformAt_of_randomBound :
    ∀ᵐ x, HasHilbertTransformAt f (hilbertTransform f x) x :=
  (hilbertTransform_spec hp hA hB hf).1

/-- For `f ∈ Lᵖ` with values in a space with finite randomized UMD constants at the exponent
`p ≥ 1`, the Hilbert transform of `f` is in `Lᵖ`. -/
theorem memLp_hilbertTransform_of_randomBound : MemLp (hilbertTransform f) p :=
  (hilbertTransform_spec hp hA hB hf).2.1

omit hf in
/-- **M. Riesz's theorem for the principal value.** For `f` with values in a space with finite
randomized UMD constants `A` and `B` at `p ≥ 1`, `‖H f‖_p ≤ 2 A B ‖f‖_p`. For `f` not in `Lᵖ` the
right-hand side is infinite, unless the space is zero. -/
theorem eLpNorm_hilbertTransform_le_of_randomBound :
    eLpNorm (hilbertTransform f) p volume ≤ (2 * (A * B) : ℝ≥0) * eLpNorm f p volume := by
  by_cases hf : MemLp f p
  · exact (hilbertTransform_spec hp hA hB hf).2.2.1
  rcases subsingleton_or_nontrivial X with hX | hX
  · simp [Subsingleton.elim (hilbertTransform f) 0]
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hA₀ : A ≠ 0 := fun h ↦ by simpa [h] using hA.one_le hp₀
  have hB₀ : B ≠ 0 := fun h ↦ by simpa [h] using hB.one_le hp₀
  have hf_top : eLpNorm f p volume = ∞ := 
    not_lt_top_iff.1 ((memLp_iff_eLpNorm_of_ne_zero hp₀).not.1 hf)
  rw [hf_top, ENNReal.mul_top (by simp [hA₀, hB₀])]
  exact le_top

/-- For `f ∈ Lᵖ` with values in a space with finite randomized UMD constants at the exponent
`p ≥ 1`, the integrals of `f (x - t) / (π t)` over `ε < |t| < R` converge in `Lᵖ` to the Hilbert
transform of `f` as `ε → 0⁺` and `R → ∞` independently. -/
theorem tendsto_eLpNorm_integral_hilbertKernel_sub_hilbertTransform_of_randomBound :
    Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
      ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) -
        hilbertTransform f) p volume) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
  (hilbertTransform_spec hp hA hB hf).2.2.2

end UMD

/-- **The principal value is the operator with symbol `-i sign ξ`.** Let `H` be a bounded operator
on `Lᵖ(ℝ; X)`, `p ≥ 1`, for a complex space `X`, complete or not, with a finite UMD constant at
`p`, that acts on Schwartz functions by the symbol `-i sign ξ`. Then `H f` is almost everywhere the
principal value of the Hilbert transform of `f`, for every `f ∈ Lᵖ`. -/
theorem hilbertTransform_ae_eq_of_fourier {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0} (hC : UMD.CubeBound ℝ X p C)
    (H : Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ))
    (hH : ∀ g : 𝓢(ℝ, X), (H (g.toLp p volume) : ℝ → X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • 𝓕 (g : ℝ → X) ξ))
    {f : ℝ → X} (hf : MemLp f p) : hilbertTransform f =ᵐ[volume] H (hf.toLp f) := by
  rcases subsingleton_or_nontrivial X with hX₀ | hX₀
  · exact .of_forall fun _ ↦ Subsingleton.elim _ _
  -- On a nonzero space the UMD bound excludes the exponents `1` and `∞`.
  obtain ⟨hp, hp_lt⟩ := hC.one_lt_and_lt_top Fact.out
  have hp_top := hp_lt.ne
  by_cases hX : CompleteSpace X
  swap
  · -- without completeness both sides are zero
    have hH0 : ⇑H = ⇑(0 : Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ)) := by
      refine (SchwartzMap.denseRange_toLpCLM hp_top).equalizer H.continuous
        (ContinuousLinearMap.continuous _) (funext fun g ↦ Lp.ext ?_)
      refine (hH g).trans (.trans (.of_eq (funext fun x ↦ ?_)) (Lp.coeFn_zero X p volume).symm)
      simp [Real.fourierInv_eq, integral_of_not_completeSpace hX]
    rw [hH0]
    filter_upwards [Lp.coeFn_zero X p volume] with x hx
    rw [(hasHilbertTransformAt_zero_of_not_completeSpace hX f x).hilbertTransform_eq]
    exact hx.symm
  have hlim : Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
      ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) -
        (H (hf.toLp f) : ℝ → X)) p volume) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (H.tendsto_hilbertAnnularIntegralLp_of_fourier hp hp_top hC hH (hf.toLp f))).congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with u hu
    exact eLpNorm_congr_ae ((hilbertAnnularIntegralLp_ae_eq_strict p hu hf).sub .rfl)
  filter_upwards [ae_tendsto_integral_hilbertKernel_of_tendstoInMeasure hp hp_top
    (hC.randomBound hp.le hp_top false) (hC.randomBound hp.le hp_top true) hf
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp).ne' hlim)] with x hx
  exact (hasHilbertTransformAt_of_tendsto hp.le hp_top hf hx).hilbertTransform_eq

/-! ### Values in a Hilbert space -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {f : ℝ → F}
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]

include 𝕜

/-- **Almost everywhere existence of the principal value.** For `f ∈ Lᵖ`, `1 < p ≤ ∞`, with values
in a real or complex inner product space, the truncated integrals of `f` at `x` have a limit for
almost every `x`. For `p = ∞` these integrals need not converge absolutely; where they do not,
they are `0`. -/
theorem ae_hasHilbertTransformAt_of_memLp (hp : 1 < p) (hf : MemLp f p) :
    ∀ᵐ x, HasHilbertTransformAt f (hilbertTransform f x) x := by
  wlog hp_top : p ≠ ∞ generalizing p f
  · -- A bounded function is in `L²` on every ball, and existence at `x` is a local property.
    obtain rfl := not_ne_iff.1 hp_top
    have h2 (n : ℕ) : MemLp ((Metric.ball (0 : ℝ) n).indicator f) 2 := by
      have := isFiniteMeasure_restrict.2
        (measure_ball_lt_top (μ := volume) (x := (0 : ℝ)) (r := n)).ne
      exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
        ((hf.restrict _).mono_exponent le_top)
    filter_upwards [ae_all_iff.2 fun n ↦ this ENNReal.one_lt_two (h2 n) ENNReal.ofNat_ne_top]
      with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine hasHilbertTransformAt_hilbertTransform_iff.2
      (exists_hasHilbertTransformAt_of_eventuallyEq ?_ ⟨_, hx n⟩
        (eventually_nhdsWithin_of_forall fun ε hε ↦
          integrableOn_inv_sub_smul_of_memLp one_le_two ENNReal.ofNat_ne_top (h2 n) x hε))
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with y hy
    exact (indicator_of_mem hy f).symm
  by_cases hF : CompleteSpace F
  swap
  · exact .of_forall fun x ↦ hasHilbertTransformAt_hilbertTransform_iff.2
      ⟨0, hasHilbertTransformAt_zero_of_not_completeSpace hF f x⟩
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact ae_hasHilbertTransformAt_of_randomBound hp.le (hC.real.randomBound hp.le hp_top false)
    (hC.real.randomBound hp.le hp_top true) hf

/-- For `f ∈ Lᵖ`, `1 < p < ∞`, with values in a real or complex inner product space, the
Hilbert transform of `f` is in `Lᵖ`. -/
theorem memLp_hilbertTransform (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p) :
    MemLp (hilbertTransform f) p := by
  by_cases hF : CompleteSpace F
  swap
  · rw [funext fun x ↦
      (hasHilbertTransformAt_zero_of_not_completeSpace hF f x).hilbertTransform_eq]
    exact MemLp.zero'
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact memLp_hilbertTransform_of_randomBound hp.le (hC.real.randomBound hp.le hp_top false)
    (hC.real.randomBound hp.le hp_top true) hf

end InnerProductSpace

/-! ### The operator on `L²` -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f g : ℝ → F}

/-- **The principal value is the `L²` Hilbert transform.** For `f ∈ L²` with values in a complex
Hilbert space, the principal value of the Hilbert transform of `f` agrees almost everywhere with
`TauCeti.rieszTransform F 1`, the Fourier multiplier with symbol `-i sign ξ`. -/
theorem hilbertTransform_ae_eq_rieszTransform (hf : MemLp f 2) :
    hilbertTransform f =ᵐ[volume] rieszTransform F (1 : ℝ) (hf.toLp f) := by
  refine hilbertTransform_ae_eq_of_fourier (UMD.cubeBound_one_at_two (𝕜 := ℂ)).real _
    (fun g ↦ ?_) hf
  rw [rieszTransform_def]
  refine (g.coeFn_fourierMultiplierCLM_toLp_eq_fourierInv _).trans (.of_eq ?_)
  funext x
  refine Real.fourierInv_congr_ae ?_ x
  filter_upwards [coeFn_rieszSymbolLp (1 : ℝ)] with ξ hξ
  rw [hξ]

/-- The class in `L²` of the principal value is `TauCeti.rieszTransform F 1`. -/
theorem toLp_hilbertTransform (hf : MemLp f 2) (hHf : MemLp (hilbertTransform f) 2) :
    hHf.toLp (hilbertTransform f) = rieszTransform F (1 : ℝ) (hf.toLp f) :=
  Lp.ext (hHf.coeFn_toLp.trans (hilbertTransform_ae_eq_rieszTransform hf))

/-- **The Hilbert transform as a multiplier on `L²`**: the Fourier transform of `H f` is
`-i sign ξ` times the Fourier transform of `f`. -/
theorem fourier_toLp_hilbertTransform_ae_eq (hf : MemLp f 2) (hHf : MemLp (hilbertTransform f) 2) :
    (𝓕 (hHf.toLp (hilbertTransform f)) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ (-Complex.I * Real.sign ξ) • (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure ℝ)) ξ := by
  rw [toLp_hilbertTransform hf hHf, fourier_rieszTransform]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp (1 : ℝ))
    (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure ℝ)), coeFn_rieszSymbolLp (1 : ℝ)] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂, rieszSymbol_real]
  simp

/-- `TauCeti.eLpNorm_two_hilbertTransform` for a complex Hilbert space. -/
private theorem eLpNorm_two_hilbertTransform_complex (hf : MemLp f 2) :
    eLpNorm (hilbertTransform f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_congr_ae (hilbertTransform_ae_eq_rieszTransform hf), ← Lp.eNorm_def,
    ← Lp.eNorm_toLp, ← ofReal_norm, ← ofReal_norm, norm_rieszTransform_real_apply, abs_one,
    one_mul]

/-- `TauCeti.hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp_two` for a complex Hilbert
space. -/
private theorem hilbertTransform_hilbertTransform_ae_eq_neg_complex (hf : MemLp f 2) :
    hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  have hHf := memLp_hilbertTransform ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top hf
  refine (hilbertTransform_ae_eq_rieszTransform hHf).trans ?_
  rw [toLp_hilbertTransform hf hHf, rieszTransform_one_rieszTransform_one_apply]
  exact (Lp.coeFn_neg _).trans hf.coeFn_toLp.neg

/-- `TauCeti.integral_inner_hilbertTransform_left` for a complex Hilbert space. -/
private theorem integral_inner_hilbertTransform_left_complex (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, inner ℂ (hilbertTransform f x) (g x) = -∫ x, inner ℂ (f x) (hilbertTransform g x) := by
  have h : inner ℂ (rieszTransform F (1 : ℝ) (hf.toLp f)) (hg.toLp g) =
      -inner ℂ (hf.toLp f) (rieszTransform F (1 : ℝ) (hg.toLp g)) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_rieszTransform,
      _root_.neg_apply, inner_neg_right]
  rw [L2.inner_def, L2.inner_def] at h
  convert h using 1
  · refine integral_congr_ae ?_
    filter_upwards [hilbertTransform_ae_eq_rieszTransform hf, hg.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  · refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [hilbertTransform_ae_eq_rieszTransform hg, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]

end L2

/-! ### Real and complex Hilbert spaces -/

section RCLike

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]

include 𝕜

/-- A real or complex Hilbert space embeds isometrically in a complex one, the complexification of
its real structure. The embedding preserves the real part of the inner product and commutes with the
Hilbert transform on `L²`. -/
private theorem exists_linearIsometry_comp_hilbertTransform_ae_eq [CompleteSpace F] :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (T : F →ₗᵢ[ℝ] G), (∀ x y, inner ℂ (T x) (T y) = (RCLike.re (inner 𝕜 x y) : ℂ)) ∧
        ∀ f : ℝ → F, MemLp f 2 → MemLp (T ∘ f) 2 ∧
          hilbertTransform (T ∘ f) =ᵐ[volume] T ∘ hilbertTransform f := by
  -- the real inner product `re ⟪x, y⟫`, on the given real normed space
  let : InnerProductSpace ℝ F :=
    { inner x y := RCLike.re (inner 𝕜 x y)
      norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := 𝕜) x
      conj_inner_symm x y := inner_re_symm (𝕜 := 𝕜) y x
      add_left x y z := by rw [inner_add_left, map_add]
      smul_left x y r := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_left, RCLike.smul_re,
          conj_trivial] }
  let T := WithLp.complexificationOfRealₗᵢ F
  refine ⟨WithLp 2 (Complexification F), inferInstance, inferInstance, inferInstance, T,
    WithLp.inner_complexificationOfRealₗᵢ,
    fun f hf ↦ ⟨T.toContinuousLinearMap.comp_memLp' hf, ?_⟩⟩
  filter_upwards [ae_hasHilbertTransformAt_of_memLp 𝕜 ENNReal.one_lt_two hf] with x hx
  exact (hx.continuousLinearMap_comp (eventually_nhdsWithin_of_forall fun ε hε ↦
    integrableOn_inv_sub_smul_of_memLp one_le_two ENNReal.ofNat_ne_top hf x hε)
    T.toContinuousLinearMap).hilbertTransform_eq

/-- **The Hilbert transform is an isometry of `L²`**, for values in a real or complex Hilbert space:
`‖H f‖₂ = ‖f‖₂`. -/
theorem eLpNorm_two_hilbertTransform [CompleteSpace F] (hf : MemLp f 2) :
    eLpNorm (hilbertTransform f) 2 volume = eLpNorm f 2 volume := by
  obtain ⟨G, _, _, _, T, -, hT⟩ := exists_linearIsometry_comp_hilbertTransform_ae_eq 𝕜 (F := F)
  have hTn (g : ℝ → F) (hg : MemLp g 2) : eLpNorm (T ∘ g) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae (T.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      hg.aestronglyMeasurable (.of_forall fun x ↦ T.norm_map _)
  rw [← hTn _ (memLp_hilbertTransform 𝕜 ENNReal.one_lt_two ENNReal.ofNat_ne_top hf),
    ← eLpNorm_congr_ae (hT f hf).2,
    eLpNorm_two_hilbertTransform_complex (hT f hf).1, hTn f hf]

/-- **The square of the Hilbert transform on `L²`** is `-1`, for values in a real or complex Hilbert
space: `H (H f) = -f` almost everywhere. -/
theorem hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp_two [CompleteSpace F]
    (hf : MemLp f 2) : hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  obtain ⟨G, _, _, _, T, -, hT⟩ := exists_linearIsometry_comp_hilbertTransform_ae_eq 𝕜 (F := F)
  filter_upwards [(hT _ (memLp_hilbertTransform 𝕜 ENNReal.one_lt_two ENNReal.ofNat_ne_top hf)).2,
    hilbertTransform_hilbertTransform_ae_eq_neg_complex (hT f hf).1] with x h₁ h₂
  refine T.injective ?_
  rw [Pi.neg_apply, map_neg, ← Function.comp_apply (f := T), ← h₁,
    ← hilbertTransform_congr_ae (hT f hf).2]
  exact h₂

/-- **The Hilbert transform is skew-adjoint on `L²`**, for values in a real or complex inner product
space: `∫ ⟪H f, g⟫ = -∫ ⟪f, H g⟫`. -/
theorem integral_inner_hilbertTransform_left (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, inner 𝕜 (hilbertTransform f x) (g x) = -∫ x, inner 𝕜 (f x) (hilbertTransform g x) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [(hasHilbertTransformAt_zero_of_not_completeSpace hF _ _).hilbertTransform_eq]
  obtain ⟨G, _, _, _, T, hTi, hT⟩ := exists_linearIsometry_comp_hilbertTransform_ae_eq 𝕜 (F := F)
  have hH {f : ℝ → F} (hf : MemLp f 2) : MemLp (hilbertTransform f) 2 :=
    memLp_hilbertTransform 𝕜 ENNReal.one_lt_two ENNReal.ofNat_ne_top hf
  -- the identity for the real parts
  have hre {f : ℝ → F} (hf : MemLp f 2) :
      RCLike.re (∫ x, inner 𝕜 (hilbertTransform f x) (g x)) =
        RCLike.re (-∫ x, inner 𝕜 (f x) (hilbertTransform g x)) := by
    have h := integral_inner_hilbertTransform_left_complex (hT f hf).1 (hT g hg).1
    simp only [Function.comp_apply] at h
    rw [integral_congr_ae (g := fun x ↦ (RCLike.re (inner 𝕜 (hilbertTransform f x) (g x)) : ℂ))
        ((hT f hf).2.mono fun x hx ↦ (congrArg (inner ℂ · _) hx).trans (hTi _ _)),
      integral_congr_ae (g := fun x ↦ (RCLike.re (inner 𝕜 (f x) (hilbertTransform g x)) : ℂ))
        ((hT g hg).2.mono fun x hx ↦ (congrArg (inner ℂ _) hx).trans (hTi _ _)),
      integral_complex_ofReal, integral_complex_ofReal] at h
    rw [map_neg, ← integral_re ((hH hf).integrable_inner hg),
      ← integral_re (hf.integrable_inner (hH hg))]
    exact_mod_cast h
  -- the imaginary part is the real part for `i f`
  have h := hre (hf.const_smul (RCLike.I : 𝕜))
  simp only [hilbertTransform_const_smul, Pi.smul_apply, inner_smul_left, integral_const_mul] at h
  refine RCLike.ext (hre hf) ?_
  simpa using h

end RCLike

end TauCeti
