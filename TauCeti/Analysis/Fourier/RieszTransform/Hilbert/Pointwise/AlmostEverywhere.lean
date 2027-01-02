/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.AlmostEverywhere
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.L1
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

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
* `TauCeti.exists_continuousLinearMap_hilbertTransform_ae_eq_of_randomBound`,
  `TauCeti.exists_continuousLinearMap_hilbertTransform_ae_eq`: on `Lᵖ` the principal value is
  almost everywhere a bounded linear operator.
* `TauCeti.hilbertTransform_ae_eq_of_fourier`: the principal value is every bounded operator on
  `Lᵖ` with symbol `-i sign ξ`.
* `MeasureTheory.MemLp.hilbertTransform_ae_eq_rieszTransform`,
  `MeasureTheory.MemLp.toLp_hilbertTransform`: on `L²` the
  principal value is `TauCeti.rieszTransform F 1`.
* `MeasureTheory.MemLp.fourier_toLp_hilbertTransform_ae_eq`, `TauCeti.eLpNorm_two_hilbertTransform`,
  `TauCeti.integral_inner_hilbertTransform_left`: on `L²` the principal value has the symbol
  `-i sign ξ`, preserves the norm and is skew-adjoint.
* `TauCeti.hilbertTransform_hilbertTransform_ae_eq_neg_of_randomBound`,
  `TauCeti.hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp`: inversion on `Lᵖ`.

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

omit hp hf in
/-- **The principal value is a bounded operator on `Lᵖ`.** For a space with finite randomized
UMD constants at `p ≥ 1`, there is a bounded real-linear operator on `Lᵖ` that squares to minus
the identity and agrees almost everywhere with the principal value of the Hilbert transform of
every `f ∈ Lᵖ`. -/
theorem exists_continuousLinearMap_hilbertTransform_ae_eq_of_randomBound [Fact (1 ≤ p)] :
    ∃ H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ),
      H.comp H = -ContinuousLinearMap.id ℝ (Lp X p (volume : Measure ℝ)) ∧
        ∀ f : Lp X p (volume : Measure ℝ), hilbertTransform f =ᵐ[volume] H f := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨0, ContinuousLinearMap.ext fun g ↦ Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _),
      fun g ↦ .of_forall fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨hp₁, hp_top⟩ := (hB.cubeBound hA).one_lt_and_lt_top Fact.out
  have : Fact (p ≠ ∞) := ⟨hp_top.ne⟩
  obtain ⟨H, -, hsq, -, hlim⟩ :=
    exists_real_hilbertTransform_tendsto_annularIntegralLp hp₁ hA hB
  refine ⟨H, hsq, fun g ↦ ?_⟩
  filter_upwards [ae_tendsto_integral_hilbertKernel_of_tendstoInMeasure hp₁ hp_top.ne hA hB
    (Lp.memLp g) (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp₁).ne' (hlim g))]
    with x hx
  exact (hasHilbertTransformAt_of_tendsto Fact.out hp_top.ne (Lp.memLp g) hx).hilbertTransform_eq

/-- The Hilbert transform squares to minus the identity almost everywhere on `Lᵖ` for
spaces with finite randomized UMD constants at `p ≥ 1`. -/
theorem hilbertTransform_hilbertTransform_ae_eq_neg_of_randomBound :
    hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨H, hsq, heq⟩ := exists_continuousLinearMap_hilbertTransform_ae_eq_of_randomBound hA hB
  have hfg : hilbertTransform f =ᵐ[volume] H (hf.toLp f) :=
    (EventuallyEq.of_eq (funext (hilbertTransform_congr_ae hf.coeFn_toLp.symm))).trans (heq _)
  refine (EventuallyEq.of_eq (funext (hilbertTransform_congr_ae hfg))).trans ((heq _).trans ?_)
  rw [← ContinuousLinearMap.comp_apply, hsq]
  exact (Lp.coeFn_neg _).trans hf.coeFn_toLp.neg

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
    have hH0 : H = 0 := by
      refine ContinuousLinearMap.ext_schwartzMap_toLp hp_top fun g ↦ Lp.ext ?_
      refine (hH g).trans (.trans (.of_eq (funext fun x ↦ ?_)) (Lp.coeFn_zero X p volume).symm)
      simp [Real.fourierInv_eq, integral_of_not_completeSpace hX]
    rw [hH0]
    filter_upwards [Lp.coeFn_zero X p volume] with x hx
    rw [(hasHilbertTransformAt_zero_of_not_completeSpace hX f x).hilbertTransform_eq]
    exact hx.symm
  have hlim := tendstoInMeasure_of_tendsto_Lp
    (H.tendsto_hilbertAnnularIntegralLp_of_fourier hp hp_top hC hH (hf.toLp f))
  have heq := ae_tendsto_integral_hilbertKernel_of_tendstoInMeasure hp hp_top
    (hC.randomBound hp.le hp_top false) (hC.randomBound hp.le hp_top true) hf
    (hlim.congr' (tendsto_fst.eventually self_mem_nhdsWithin |>.mono fun _ hu ↦
      hilbertAnnularIntegralLp_ae_eq_strict p hu hf) .rfl)
  filter_upwards [heq] with x hx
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
  · -- The restriction to a ball is in L², so its positive truncations converge absolutely.
    obtain rfl := not_ne_iff.1 hp_top
    have h2 (n : ℕ) : MemLp ((Metric.ball (0 : ℝ) n).indicator f) 2 :=
      memLp_indicator_of_memLp_top hf measurableSet_ball.nullMeasurableSet
        (measure_ball_lt_top (μ := volume) (x := (0 : ℝ)) (r := n)).ne 2
    filter_upwards [ae_all_iff.2 fun n ↦ this ENNReal.one_lt_two (h2 n) ENNReal.ofNat_ne_top]
      with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine hasHilbertTransformAt_hilbertTransform_iff.2
      (EventuallyEq.exists_hasHilbertTransformAt ?_ ⟨_, hx n⟩
        (eventually_nhdsWithin_of_forall fun ε hε ↦
          integrableOn_inv_sub_smul_of_memLp one_le_two ENNReal.ofNat_ne_top (h2 n) x hε))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hn))] with y hy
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

/-- **The principal value is a bounded operator on `Lᵖ`**, `1 < p < ∞`, for values in a real or
complex inner product space over `𝕜`: it agrees almost everywhere with a bounded `𝕜`-linear
operator on `Lᵖ`. -/
theorem exists_continuousLinearMap_hilbertTransform_ae_eq [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ H : Lp F p (volume : Measure ℝ) →L[𝕜] Lp F p (volume : Measure ℝ),
      ∀ f : Lp F p (volume : Measure ℝ), hilbertTransform f =ᵐ[volume] H f := by
  by_cases hF : CompleteSpace F
  swap
  · -- without completeness every principal value is `0`
    refine ⟨0, fun f ↦ .of_forall fun x ↦ ?_⟩
    simp [(hasHilbertTransformAt_zero_of_not_completeSpace hF f x).hilbertTransform_eq]
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  obtain ⟨H, -, hH⟩ := exists_continuousLinearMap_hilbertTransform_ae_eq_of_randomBound
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true)
  -- the real-linear operator commutes with the scalars of `𝕜`, as the principal value does
  have hsmul (c : 𝕜) (f : Lp F p (volume : Measure ℝ)) : H (c • f) = c • H f := by
    refine Lp.ext ?_
    filter_upwards [hH (c • f), hH f, Lp.coeFn_smul c (H f)] with x h₁ h₂ h₃
    rw [← h₁, h₃, Pi.smul_apply, ← h₂, hilbertTransform_congr_ae (Lp.coeFn_smul c f),
      hilbertTransform_const_smul]
  exact ⟨⟨⟨H.toLinearMap.toAddHom, hsmul⟩, H.continuous⟩, hH⟩

/-- On `Lᵖ` with values in a real or complex Hilbert space, `1 < p < ∞`, the Hilbert transform
squares to minus the identity almost everywhere. -/
theorem hilbertTransform_hilbertTransform_ae_eq_neg_of_memLp [CompleteSpace F]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p) :
    hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact hilbertTransform_hilbertTransform_ae_eq_neg_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf

end InnerProductSpace

/-! ### The operator on `L²` -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f g : ℝ → F}

/-- **The principal value is the `L²` Hilbert transform.** For `f ∈ L²` with values in a complex
Hilbert space, the principal value of the Hilbert transform of `f` agrees almost everywhere with
`TauCeti.rieszTransform F 1`, the Fourier multiplier with symbol `-i sign ξ`. -/
theorem _root_.MeasureTheory.MemLp.hilbertTransform_ae_eq_rieszTransform (hf : MemLp f 2) :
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
theorem _root_.MeasureTheory.MemLp.toLp_hilbertTransform (hf : MemLp f 2) :
    (memLp_hilbertTransform ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top hf).toLp _ =
      rieszTransform F (1 : ℝ) (hf.toLp f) :=
  Lp.ext (MemLp.coeFn_toLp _ |>.trans hf.hilbertTransform_ae_eq_rieszTransform)

/-- The Fourier transform of `H f` is `-i sign ξ` times the Fourier transform of `f`. -/
theorem _root_.MeasureTheory.MemLp.fourier_toLp_hilbertTransform_ae_eq (hf : MemLp f 2) :
    (𝓕 ((memLp_hilbertTransform ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top hf).toLp _) :
      Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ (-Complex.I * Real.sign ξ) • (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure ℝ)) ξ := by
  have hs : rieszSymbolLp (1 : ℝ) = (memLp_rieszSymbol (1 : ℝ) volume).toLp _ :=
    Lp.ext ((coeFn_rieszSymbolLp _).trans (MemLp.coeFn_toLp _).symm)
  rw [hf.toLp_hilbertTransform, rieszTransform_def, hs]
  simpa only [rieszSymbol_real, one_mul] using
    Lp.coeFn_fourier_fourierMultiplierCLM_toLp (hf.toLp f) (memLp_rieszSymbol (1 : ℝ) volume)

/-- `TauCeti.eLpNorm_two_hilbertTransform` for a complex Hilbert space. -/
private theorem eLpNorm_two_hilbertTransform_complex (hf : MemLp f 2) :
    eLpNorm (hilbertTransform f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_congr_ae hf.hilbertTransform_ae_eq_rieszTransform, ← Lp.eNorm_def,
    ← Lp.eNorm_toLp, ← ofReal_norm, ← ofReal_norm, norm_rieszTransform_real_apply, abs_one,
    one_mul]

/-- `TauCeti.integral_inner_hilbertTransform_left` for a complex Hilbert space. -/
private theorem integral_inner_hilbertTransform_left_complex (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, inner ℂ (hilbertTransform f x) (g x) = -∫ x, inner ℂ (f x) (hilbertTransform g x) := by
  have hHf := memLp_hilbertTransform ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top hf
  rw [← L2.toLp_inner_of_ae_eq hHf hg.coeFn_toLp,
    ← L2.toLp_inner_of_ae_eq hf hg.hilbertTransform_ae_eq_rieszTransform.symm,
    hf.toLp_hilbertTransform, ← ContinuousLinearMap.adjoint_inner_right, adjoint_rieszTransform,
    _root_.neg_apply, inner_neg_right]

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
    { InnerProductSpace.rclikeToReal 𝕜 F with
      toNormedSpace := inferInstance
      smul_left x y r := by
        rw [real_inner_eq_re_inner 𝕜, real_inner_eq_re_inner 𝕜,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_left, RCLike.smul_re,
          conj_trivial] }
  let T := WithLp.complexificationOfRealₗᵢ F
  refine ⟨WithLp 2 (Complexification F), inferInstance, inferInstance, inferInstance, T,
    fun x y ↦ by rw [← real_inner_eq_re_inner 𝕜, WithLp.inner_complexificationOfRealₗᵢ],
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
  exact (T.eLpNorm_comp (hilbertTransform f) 2 volume).symm.trans <|
    (eLpNorm_congr_ae (hT f hf).2.symm).trans <|
      (eLpNorm_two_hilbertTransform_complex (hT f hf).1).trans (T.eLpNorm_comp f 2 volume)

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
