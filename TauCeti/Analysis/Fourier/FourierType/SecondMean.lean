/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange

/-!
# Fourier type of the Lions–Peetre mean spaces

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces and `0 < θ < 1`. Suppose that `Xⱼ`
has the Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` on a finite-dimensional real inner product
space `E` (`TauCeti.FourierBound`), where `1 ≤ pⱼ < ∞` and `pⱼ ≤ qⱼ`. Measure functions with values
in `X₀ ∩ X₁` by the Lions–Peetre second mean `S = TauCeti.CompatibleCouple.secondMean θ p₀ p₁`
built from the same exponents `p₀, p₁`. For `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, every simple function `u : E → X₀ ∩ X₁` whose support has finite
measure satisfies

`‖ξ ↦ S (𝓕 u ξ)‖_{L^q} ≤ A₀ ^ (1 - θ) A₁ ^ θ ‖x ↦ S (u x)‖_{Lᵖ}`

(`TauCeti.CompatibleCouple.eLpNorm_secondMean_fourier_le`). For conjugate exponents `qⱼ = pⱼ'`
with `pⱼ ≤ 2`, this is the Fourier type `p` of the mean space of `(X₀, X₁)` with the constant
`A₀ ^ (1 - θ) A₁ ^ θ`, on the simple functions with values in the intersection.

## The argument

Fix `r > 1`. Each nonzero value `y` of `u` has a mean representation `ρ y` whose two weighted norms
are at most `(r S y) ^ (p / p₀)` and `(r S y) ^ (p / p₁)`
(`TauCeti.CompatibleCouple.exists_isMeanRepresentation_meanENorm_le_rpow`). Writing
`u = ∑ y, 1_{u = y} y`, the function `R ξ = ∑ y, 𝓕 1_{u = y} ξ • ρ y` represents `𝓕 u ξ`, so
`S (𝓕 u ξ) ≤ α ξ ^ (1 - θ) β ξ ^ θ` for the two weighted norms `α ξ`, `β ξ` of `R ξ`. Hölder's
inequality bounds `‖ξ ↦ S (𝓕 u ξ)‖_q` by `‖α‖_{q₀} ^ (1 - θ) ‖β‖_{q₁} ^ θ`. For each `t > 0` the
function `ξ ↦ R ξ t` is the Fourier transform of `x ↦ ρ (u x) t`. Minkowski's inequality for mixed
norms (`p₀ ≤ q₀`), the Fourier bound in `X₀` and Fubini's theorem therefore give

`‖α‖_{q₀} ≤ A₀ ‖x ↦ ‖t ^ (-θ) ρ (u x) t‖_{L^{p₀}(dt / t; X₀)}‖_{p₀} ≤ A₀ ‖r S ∘ u‖_p ^ (p / p₀)`,

and similarly `‖β‖_{q₁} ≤ A₁ ‖r S ∘ u‖_p ^ (p / p₁)`. Since `(1 - θ) p / p₀ + θ p / p₁ = 1`, the
product is `A₀ ^ (1 - θ) A₁ ^ θ r ‖S ∘ u‖_p`, and `r` can be taken arbitrarily close to `1`.

## References

* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969).
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 2.4 and Appendix C.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

namespace CompatibleCouple

variable {E X₀ X₁ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {C : CompatibleCouple ℂ X₀ X₁ V}

/-! ### Simple functions as sums over their nonzero values -/

/-- Summing over the nonzero values `y` of a simple function `u`, the scalar indicators of the
fibres `u = y` select `w (u x)` from a family `w` with `w 0 = 0`. -/
private theorem sum_indicator_fiber_smul {α F W : Type*} [MeasurableSpace α] [Zero F]
    [DecidableEq F] [AddCommGroup W] [Module ℂ W] (u : SimpleFunc α F) {w : F → W} (hw : w 0 = 0)
    (x : α) :
    ∑ y ∈ u.range.erase 0, (u ⁻¹' {y}).indicator (fun _ ↦ (1 : ℂ)) x • w y = w (u x) := by
  by_cases hx : u x = 0
  · rw [hx, hw]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy' : x ∉ u ⁻¹' {y} := by
      simpa [hx] using (Finset.ne_of_mem_erase hy).symm
    simp [hy']
  rw [Finset.sum_eq_single_of_mem (u x) (Finset.mem_erase.2 ⟨hx, u.mem_range_self x⟩)]
  · simp
  · intro y _ hy
    have hy' : x ∉ u ⁻¹' {y} := by simpa using Ne.symm hy
    simp [hy']

/-- The indicator of a fibre `u = y`, `y ≠ 0`, of a simple function whose support has finite
measure is integrable. -/
private theorem integrable_indicator_fiber {F : Type*} [Zero F] [DecidableEq F]
    (u : SimpleFunc E F) (hu : volume (Function.support u) < ∞) {y : F}
    (hy : y ∈ u.range.erase 0) : Integrable ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) :=
  (integrable_indicator_iff (u.measurableSet_fiber y)).2 (integrableOn_const
    ((SimpleFunc.finMeasSupp_iff_support.2 hu).meas_preimage_singleton_ne_zero
      (Finset.mem_erase.1 hy).1).ne)

/-! ### One endpoint -/

section Endpoint

variable [DecidableEq C.inter] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (L : C.inter →L[ℂ] Y) (a : ℝ) (u : SimpleFunc E C.inter) {ρ : C.inter → ℝ → C.inter}

/-- The weighted integrand `(t, ξ) ↦ t ^ a ‖L (R ξ t)‖` of the endpoint estimate, for
`R ξ = ∑ y, 𝓕 1_{u = y} ξ • ρ y` summed over the nonzero values of `u`, is jointly measurable. -/
private theorem aestronglyMeasurable_sum_fourier_smul (hu : volume (Function.support u) < ∞)
    (hρ : ∀ y, AEStronglyMeasurable (ρ y) multHaar) :
    AEStronglyMeasurable (fun z : ℝ × E ↦ z.1 ^ a * ‖L ((∑ y ∈ u.range.erase 0,
      𝓕 ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) z.2 • ρ y) z.1)‖) (multHaar.prod volume) := by
  refine (measurable_fst.pow_const a).aestronglyMeasurable.mul
    (L.continuous.comp_aestronglyMeasurable ?_).norm
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact Finset.aestronglyMeasurable_fun_sum _ fun y hy ↦
    ((integrable_indicator_fiber u hu hy).continuous_fourier.aestronglyMeasurable.comp_snd).smul
      (hρ y).comp_fst

omit [DecidableEq C.inter] in
/-- The weighted integrand `(t, x) ↦ t ^ a ‖L (ρ (u x) t)‖` is jointly measurable. -/
private theorem aestronglyMeasurable_comp_simpleFunc
    (hρ : ∀ y, AEStronglyMeasurable (ρ y) multHaar) (hρ0 : ρ 0 = 0) :
    AEStronglyMeasurable (fun z : ℝ × E ↦ z.1 ^ a * ‖L (ρ (u z.2) z.1)‖)
      (multHaar.prod volume) := by
  classical
  have h (z : ℝ × E) : L (ρ (u z.2) z.1) = ∑ y ∈ u.range.erase 0,
      (u ⁻¹' {y}).indicator (fun _ ↦ (1 : ℂ)) z.2 • L (ρ y z.1) :=
    (sum_indicator_fiber_smul u (w := fun y ↦ L (ρ y z.1)) (by simp [hρ0]) z.2).symm
  simp only [h]
  exact (measurable_fst.pow_const a).aestronglyMeasurable.mul
    (Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
      ((measurable_const.indicator (u.measurableSet_fiber y)).aestronglyMeasurable.comp_snd).smul
        (L.continuous.comp_aestronglyMeasurable (hρ y)).comp_fst).norm

/-- **The Fourier bound on a slice.** For fixed `t`, the function `ξ ↦ L (R ξ t)`, with
`R ξ = ∑ y, 𝓕 1_{u = y} ξ • ρ y`, is the Fourier transform of `x ↦ L (ρ (u x) t)`, so a Fourier
bound `A` for `Y` at `(p', q')` bounds its weighted `L^{q'}` norm. -/
private theorem eLpNorm_sum_fourier_slice_le [CompleteSpace Y] {p' q' : ℝ≥0∞} [Fact (1 ≤ p')]
    [Fact (1 ≤ q')] {A : ℝ≥0} (hA : FourierBound Y E p' q' A)
    (hu : volume (Function.support u) < ∞) (hρ0 : ρ 0 = 0) (t : ℝ) :
    eLpNorm (fun ξ ↦ t ^ a * ‖L ((∑ y ∈ u.range.erase 0,
        𝓕 ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) ξ • ρ y) t)‖) q' volume ≤
      A * eLpNorm (fun x ↦ t ^ a * ‖L (ρ (u x) t)‖) p' volume := by
  set s := u.range.erase 0
  set φ : C.inter → E → ℂ := fun y ↦ (u ⁻¹' {y}).indicator fun _ ↦ 1
  have hφ (y : C.inter) (hy : y ∈ s) : Integrable (φ y) := integrable_indicator_fiber u hu hy
  -- `‖ξ ↦ c ‖h ξ‖‖_r = ‖c‖ ‖h‖_r`.
  have hmul {h : E → Y} (hh : AEStronglyMeasurable h volume) (r : ℝ≥0∞) :
      eLpNorm (fun z ↦ t ^ a * ‖h z‖) r volume = ‖t ^ a‖ₑ * eLpNorm h r volume := by
    have h' := eLpNorm_const_smul (t ^ a) (fun z ↦ ‖h z‖) r volume
    rw [eLpNorm_norm h hh] at h'
    simpa only [Pi.smul_def, smul_eq_mul] using h'
  -- The function `g : x ↦ L (ρ (u x) t)`, written as a sum over the values of `u`.
  set g : E → Y := fun x ↦ ∑ y ∈ s, φ y x • L (ρ y t)
  have hg (x : E) : g x = L (ρ (u x) t) :=
    sum_indicator_fiber_smul u (w := fun y ↦ L (ρ y t)) (by simp [hρ0]) x
  have hFg (ξ : E) : L ((∑ y ∈ s, 𝓕 (φ y) ξ • ρ y) t) = 𝓕 g ξ := by
    rw [fourier_sum_smul_const s hφ]
    simp [Finset.sum_apply]
  have hgi : Integrable g := integrable_finsetSum s fun y hy ↦ (hφ y hy).smul_const _
  have hgp : MemLp g p' := by
    refine memLp_finsetSum s fun y hy ↦ ?_
    have h : (fun x ↦ φ y x • L (ρ y t)) = (u ⁻¹' {y}).indicator fun _ ↦ L (ρ y t) := by
      ext x
      by_cases hx : x ∈ u ⁻¹' {y} <;> simp [φ, hx]
    rw [h]
    exact memLp_indicator_const p' (u.measurableSet_fiber y).nullMeasurableSet _
      (Or.inr ((SimpleFunc.finMeasSupp_iff_support.2 hu).meas_preimage_singleton_ne_zero
        (Finset.mem_erase.1 hy).1).ne)
  calc eLpNorm (fun ξ ↦ t ^ a * ‖L ((∑ y ∈ s, 𝓕 (φ y) ξ • ρ y) t)‖) q' volume
      = ‖t ^ a‖ₑ * eLpNorm (𝓕 g) q' volume := by
        simp only [hFg]
        exact hmul hgi.continuous_fourier.aestronglyMeasurable _
    _ ≤ ‖t ^ a‖ₑ * (A * eLpNorm g p' volume) := by
        gcongr
        exact hA.eLpNorm_fourier_le hgi hgp
    _ = A * eLpNorm (fun x ↦ t ^ a * ‖L (ρ (u x) t)‖) p' volume := by
        rw [mul_left_comm, ← hmul hgi.aestronglyMeasurable]
        simp only [hg]

/-- **One endpoint of the estimate.** Let `L : X₀ ∩ X₁ → Y` be continuous linear, let `Y` have the
Fourier bound `A` at `(p', q')` with `p' ≤ q'`, and let `ρ y : ℝ → X₀ ∩ X₁` be strongly measurable
with `ρ 0 = 0` and weighted norms `‖t ↦ t ^ a ‖L (ρ y t)‖‖_{L^{p'}(dt / t)} ≤ h y ^ r`, where
`p' r = p`. For a simple function `u` whose support has finite measure, put
`R ξ = ∑ y, 𝓕 1_{u = y} ξ • ρ y`, the sum over the nonzero values of `u`. Then the `L^{q'}` norm in
`ξ` of `‖t ↦ t ^ a ‖L (R ξ t)‖‖_{L^{p'}(dt / t)}` is at most `A ‖h ∘ u‖_p ^ r`: Minkowski's
inequality for mixed norms moves the `L^{q'}` norm inside, the Fourier bound applies on each slice
`t`, and Fubini's theorem exchanges the two `L^{p'}` norms. -/
private theorem eLpNorm_eLpNorm_sum_fourier_le [CompleteSpace Y] {p' q' p : ℝ≥0∞} [Fact (1 ≤ p')]
    [Fact (1 ≤ q')] (hpq : p' ≤ q') {A : ℝ≥0} (hA : FourierBound Y E p' q' A)
    (hu : volume (Function.support u) < ∞) (hρ : ∀ y, AEStronglyMeasurable (ρ y) multHaar)
    (hρ0 : ρ 0 = 0) {h : C.inter → ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hpr : p' * ENNReal.ofReal r = p)
    (hρh : ∀ y, eLpNorm (fun t ↦ t ^ a * ‖L (ρ y t)‖) p' multHaar ≤ h y ^ r) :
    eLpNorm (fun ξ ↦ eLpNorm (fun t ↦ t ^ a * ‖L ((∑ y ∈ u.range.erase 0,
        𝓕 ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) ξ • ρ y) t)‖) p' multHaar) q' volume ≤
      A * eLpNorm (fun x ↦ h (u x)) p volume ^ r := by
  have hF := aestronglyMeasurable_sum_fourier_smul L a u hu hρ
  have hG := aestronglyMeasurable_comp_simpleFunc L a u hρ hρ0
  calc _ ≤ eLpNorm (fun t ↦ eLpNorm (fun ξ ↦ t ^ a * ‖L ((∑ y ∈ u.range.erase 0,
          𝓕 ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) ξ • ρ y) t)‖) q' volume) p' multHaar :=
        eLpNorm_eLpNorm_swap_le hF hpq
    _ ≤ eLpNorm (fun t ↦ (A : ℝ≥0∞) *
          eLpNorm (fun x ↦ t ^ a * ‖L (ρ (u x) t)‖) p' volume) p' multHaar :=
        eLpNorm_mono_eNorm_ae hF.eLpNorm_prod_right (.of_forall fun t ↦ by
          simpa only [eNorm_eq_self] using eLpNorm_sum_fourier_slice_le L a u hA hu hρ0 t)
    _ = A * eLpNorm (fun x ↦ eLpNorm (fun t ↦ t ^ a * ‖L (ρ (u x) t)‖) p' multHaar) p' volume := by
        rw [eLpNorm_const_mul_ennreal hG.eLpNorm_prod_right, ← eLpNorm_prod_eq_eLpNorm_eLpNorm hG,
          eLpNorm_prod_eq_eLpNorm_eLpNorm_left hG]
    _ ≤ A * eLpNorm (fun x ↦ ‖h (u x)‖ₑ ^ r) p' volume := by
        gcongr
        refine eLpNorm_mono_eNorm_ae (u.map fun y ↦ eLpNorm (fun t ↦ t ^ a * ‖L (ρ y t)‖) p'
          multHaar).measurable.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        simpa only [eNorm_eq_self] using hρh (u x)
    _ = A * eLpNorm (fun x ↦ h (u x)) p volume ^ r := by
        rw [eLpNorm_eNorm_rpow (fun x ↦ h (u x)) (u.map h).measurable.aestronglyMeasurable hr, hpr]

end Endpoint

/-! ### The estimate -/

/-- For finite nonzero `p₀, p₁` and `1 / p = (1 - θ) / p₀ + θ / p₁` with `0 < θ < 1`, the ratios
`r₀ = p / p₀` and `r₁ = p / p₁` are positive with `(1 - θ) r₀ + θ r₁ = 1`. -/
private theorem exists_exponent_ratios {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧ (1 - θ) * r₀ + θ * r₁ = 1 ∧
      p₀ * ENNReal.ofReal r₀ = p ∧ p₁ * ENNReal.ofReal r₁ = p := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ht₀ : ENNReal.ofReal (1 - θ) * p₀⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hp₀0)
  have ht₁ : ENNReal.ofReal θ * p₁⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hp₁0)
  have hpt : p ≠ ∞ := by
    rintro rfl
    rw [ENNReal.inv_top, eq_comm, add_eq_zero, mul_eq_zero, mul_eq_zero] at hp
    rcases hp.1 with h | h
    · rw [ENNReal.ofReal_eq_zero] at h
      linarith
    · exact hp₀ (ENNReal.inv_eq_zero.1 h)
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [ENNReal.inv_zero] at hp
    exact ENNReal.add_ne_top.2 ⟨ht₀, ht₁⟩ hp.symm
  have hP := ENNReal.toReal_pos hp0 hpt
  have hP₀ := ENNReal.toReal_pos hp₀0 hp₀
  have hP₁ := ENNReal.toReal_pos hp₁0 hp₁
  have key : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ := by
    have h := congrArg ENNReal.toReal hp
    rwa [ENNReal.toReal_inv, ENNReal.toReal_add ht₀ ht₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hθ0.le, ENNReal.toReal_inv,
      ENNReal.toReal_inv] at h
  have hratio {p' : ℝ≥0∞} (hp' : p' ≠ ∞) (hP' : 0 < p'.toReal) :
      p' * ENNReal.ofReal (p.toReal / p'.toReal) = p := by
    rw [← ENNReal.ofReal_toReal hp', ← ENNReal.ofReal_mul hP'.le, ENNReal.toReal_ofReal hP'.le,
      mul_div_cancel₀ _ hP'.ne', ENNReal.ofReal_toReal hpt]
  refine ⟨p.toReal / p₀.toReal, p.toReal / p₁.toReal, by positivity, by positivity, ?_,
    hratio hp₀ hP₀, hratio hp₁ hP₁⟩
  calc (1 - θ) * (p.toReal / p₀.toReal) + θ * (p.toReal / p₁.toReal)
      = p.toReal * ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) := by ring
    _ = 1 := by rw [← key, mul_inv_cancel₀ hP.ne']

/-- If `ρ y` represents each value `y` of a simple function `u` whose support has finite measure,
then `∑ y, 𝓕 1_{u = y} ξ • ρ y`, summed over the nonzero values of `u`, represents `𝓕 u ξ`: write
`u = ∑ y, 1_{u = y} • y`. -/
private theorem isMeanRepresentation_sum_fourier_smul [DecidableEq C.inter] [CompleteSpace X₀]
    [CompleteSpace X₁] [ContinuousAdd V] [T2Space V] (u : SimpleFunc E C.inter)
    (hu : volume (Function.support u) < ∞) {ρ : C.inter → ℝ → C.inter}
    (hρ : ∀ y, C.IsMeanRepresentation (ρ y) (C.fstToSum (C.interFst y))) (ξ : E) :
    C.IsMeanRepresentation (∑ y ∈ u.range.erase 0,
      𝓕 ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) ξ • ρ y)
      (C.fstToSum (C.interFst (𝓕 (⇑u) ξ))) := by
  set s := u.range.erase 0
  set φ : C.inter → E → ℂ := fun y ↦ (u ⁻¹' {y}).indicator fun _ ↦ 1
  have hu_eq : 𝓕 (⇑u) ξ = ∑ y ∈ s, 𝓕 (φ y) ξ • y := by
    have hu' : (⇑u) = fun x ↦ ∑ y ∈ s, φ y x • y :=
      funext fun x ↦ (sum_indicator_fiber_smul u (w := id) rfl x).symm
    rw [hu']
    exact fourier_sum_smul_const s (fun y hy ↦ integrable_indicator_fiber u hu hy) (fun y ↦ y) ξ
  rw [hu_eq]
  simp only [map_sum, map_smul]
  exact IsMeanRepresentation.sum s fun y _ ↦ (hρ y).smul _

/-- **The estimate for given representations.** If every value `y` of `u` has a mean
representation `ρ y` whose weighted norms are at most `h y ^ r₀` and `h y ^ r₁`, where
`p₀ r₀ = p₁ r₁ = p` and `(1 - θ) r₀ + θ r₁ = 1`, then
`‖ξ ↦ S (𝓕 u ξ)‖_{L^q} ≤ A₀ ^ (1 - θ) A₁ ^ θ ‖h ∘ u‖_{Lᵖ}`. -/
private theorem eLpNorm_secondMean_fourier_le_of_isMeanRepresentation [CompleteSpace X₀]
    [CompleteSpace X₁] [ContinuousAdd V] [T2Space V] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)]
    [Fact (1 ≤ q₁)] (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : (1 - θ) * r₀ + θ * r₁ = 1)
    (hpr₀ : p₀ * ENNReal.ofReal r₀ = p) (hpr₁ : p₁ * ENNReal.ofReal r₁ = p) {A₀ A₁ : ℝ≥0}
    (h₀ : FourierBound X₀ E p₀ q₀ A₀) (h₁ : FourierBound X₁ E p₁ q₁ A₁)
    (u : SimpleFunc E C.inter) (hu : volume (Function.support u) < ∞)
    {ρ : C.inter → ℝ → C.inter} {h : C.inter → ℝ≥0∞}
    (hρ : ∀ y, C.IsMeanRepresentation (ρ y) (C.fstToSum (C.interFst y))) (hρ0 : ρ 0 = 0)
    (hρ₀ : ∀ y, C.meanENormFst θ p₀ (ρ y) ≤ h y ^ r₀)
    (hρ₁ : ∀ y, C.meanENormSnd θ p₁ (ρ y) ≤ h y ^ r₁) :
    eLpNorm (fun ξ ↦ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst (𝓕 (⇑u) ξ)))) q volume ≤
      (A₀ : ℝ≥0∞) ^ (1 - θ) * (A₁ : ℝ≥0∞) ^ θ * eLpNorm (fun x ↦ h (u x)) p volume := by
  classical
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hp₀1 : 1 ≤ p₀ := Fact.out
  have hp₁1 : 1 ≤ p₁ := Fact.out
  have hρm (y : C.inter) : AEStronglyMeasurable (ρ y) multHaar := (hρ y).aestronglyMeasurable
  -- `R ξ = ∑ y, 𝓕 1_{u = y} ξ • ρ y` represents `𝓕 u ξ`.
  set R : E → ℝ → C.inter := fun ξ ↦ ∑ y ∈ u.range.erase 0,
    𝓕 ((u ⁻¹' {y}).indicator fun _ ↦ (1 : ℂ)) ξ • ρ y
  have hR (ξ : E) : C.IsMeanRepresentation (R ξ) (C.fstToSum (C.interFst (𝓕 (⇑u) ξ))) :=
    isMeanRepresentation_sum_fourier_smul u hu hρ ξ
  -- Hölder's inequality for the geometric mean of the two weighted norms of `R ξ`.
  have hS : AEStronglyMeasurable
      (fun ξ ↦ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst (𝓕 (⇑u) ξ)))) volume :=
    ((continuous_secondMean_fstToSum_interFst ⟨hθ0.le, hθ1.le⟩ hp₀1 hp₁1).comp
      (SimpleFunc.finMeasSupp_iff_support.2 hu).integrable.continuous_fourier).aestronglyMeasurable
  have hαm : AEStronglyMeasurable (fun ξ ↦ C.meanENormFst θ p₀ (R ξ)) volume := by
    simpa only [meanENormFst_def] using
      (aestronglyMeasurable_sum_fourier_smul C.interFst (-θ) u hu hρm).eLpNorm_prod_left
  have hβm : AEStronglyMeasurable (fun ξ ↦ C.meanENormSnd θ p₁ (R ξ)) volume := by
    simpa only [meanENormSnd_def] using
      (aestronglyMeasurable_sum_fourier_smul C.interSnd (1 - θ) u hu hρm).eLpNorm_prod_left
  -- The two endpoint estimates.
  have hα : eLpNorm (fun ξ ↦ C.meanENormFst θ p₀ (R ξ)) q₀ volume ≤
      A₀ * eLpNorm (fun x ↦ h (u x)) p volume ^ r₀ := by
    simpa only [meanENormFst_def] using eLpNorm_eLpNorm_sum_fourier_le C.interFst (-θ) u hpq₀ h₀
      hu hρm hρ0 hr₀ hpr₀ fun y ↦ by simpa only [meanENormFst_def] using hρ₀ y
  have hβ : eLpNorm (fun ξ ↦ C.meanENormSnd θ p₁ (R ξ)) q₁ volume ≤
      A₁ * eLpNorm (fun x ↦ h (u x)) p volume ^ r₁ := by
    simpa only [meanENormSnd_def] using eLpNorm_eLpNorm_sum_fourier_le C.interSnd (1 - θ) u hpq₁
      h₁ hu hρm hρ0 hr₁ hpr₁ fun y ↦ by simpa only [meanENormSnd_def] using hρ₁ y
  -- Since `(1 - θ) r₀ + θ r₁ = 1`, the product of the endpoint bounds is the claimed bound.
  set N := eLpNorm (fun x ↦ h (u x)) p volume
  calc _ ≤ eLpNorm (fun ξ ↦ C.meanENormFst θ p₀ (R ξ)) q₀ volume ^ (1 - θ) *
          eLpNorm (fun ξ ↦ C.meanENormSnd θ p₁ (R ξ)) q₁ volume ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le ⟨hθ0.le, hθ1.le⟩ hq hS hαm hβm
          (.of_forall fun ξ ↦ by simpa only [eNorm_eq_self] using
            secondMean_le_rpow_mul_rpow ⟨hθ0, hθ1⟩ (by positivity) (by positivity) (hR ξ))
    _ ≤ (A₀ * N ^ r₀) ^ (1 - θ) * (A₁ * N ^ r₁) ^ θ := by
        gcongr
    _ = (A₀ : ℝ≥0∞) ^ (1 - θ) * (A₁ : ℝ≥0∞) ^ θ * N ^ ((1 - θ) * r₀ + θ * r₁) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.rpow_add_of_nonneg _ _ (by nlinarith) (by positivity), mul_comm r₀, mul_comm r₁]
        ring
    _ = _ := by rw [hr, ENNReal.rpow_one]

/-- **Fourier type of the Lions–Peetre mean space.** Let `0 < θ < 1`, let `Xⱼ` have the Fourier
bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` with `1 ≤ pⱼ < ∞` and `pⱼ ≤ qⱼ`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Measured in the second mean
`S = secondMean θ p₀ p₁` built from the same exponents, every simple function `u : E → X₀ ∩ X₁`
whose support has finite measure satisfies
`‖ξ ↦ S (𝓕 u ξ)‖_{L^q} ≤ A₀ ^ (1 - θ) A₁ ^ θ ‖x ↦ S (u x)‖_{Lᵖ}`. -/
theorem eLpNorm_secondMean_fourier_le [CompleteSpace X₀] [CompleteSpace X₁] [ContinuousAdd V]
    [T2Space V] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {A₀ A₁ : ℝ≥0}
    (h₀ : FourierBound X₀ E p₀ q₀ A₀) (h₁ : FourierBound X₁ E p₁ q₁ A₁)
    (u : SimpleFunc E C.inter) (hu : volume (Function.support u) < ∞) :
    eLpNorm (fun ξ ↦ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst (𝓕 (⇑u) ξ)))) q volume ≤
      (A₀ : ℝ≥0∞) ^ (1 - θ) * (A₁ : ℝ≥0∞) ^ θ *
        eLpNorm (fun x ↦ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst (u x)))) p volume := by
  classical
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hp₀1 : 1 ≤ p₀ := Fact.out
  have hp₁1 : 1 ≤ p₁ := Fact.out
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀1).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁1).ne'
  obtain ⟨r₀, r₁, hr₀, hr₁, hr, hpr₀, hpr₁⟩ :=
    exists_exponent_ratios ⟨hθ0, hθ1⟩ hp₀0 hp₁0 hp₀ hp₁ hp
  set S : C.inter → ℝ≥0∞ := fun v ↦ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst v))
  set K : ℝ≥0∞ := (A₀ : ℝ≥0∞) ^ (1 - θ) * (A₁ : ℝ≥0∞) ^ θ
  -- It suffices to prove the bound with an extra factor `r > 1`, and let `r` tend to `1`.
  have htend : Filter.Tendsto
      (fun r : ℝ ↦ K * eLpNorm (fun x ↦ S (u x)) p volume * ENNReal.ofReal r)
      (nhdsWithin 1 (Ioi 1)) (nhds (K * eLpNorm (fun x ↦ S (u x)) p volume)) := by
    simpa using ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) (Or.inl (by simp))
  refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun r (hr1 : 1 < r) ↦ ?_)
  -- Each value `y` of `u` has a mean representation with weighted norms at most
  -- `(r S y) ^ r₀` and `(r S y) ^ r₁`; the value `0` has the representation `0`.
  have hrep (y : C.inter) : ∃ ρ : ℝ → C.inter,
      C.IsMeanRepresentation ρ (C.fstToSum (C.interFst y)) ∧
      C.meanENormFst θ p₀ ρ ≤ (ENNReal.ofReal r * S y) ^ r₀ ∧
      C.meanENormSnd θ p₁ ρ ≤ (ENNReal.ofReal r * S y) ^ r₁ ∧ (y = 0 → ρ = 0) := by
    by_cases hy : y = 0
    · subst hy
      exact ⟨0, by simpa using IsMeanRepresentation.zero, by simp, by simp, fun _ ↦ rfl⟩
    have hS0 : S y ≠ 0 := fun h ↦ hy <| C.interFst_injective <| C.fstToSum_injective <| by
      rw [map_zero, map_zero]
      exact (secondMean_eq_zero_iff ⟨hθ0, hθ1⟩ hp₀1 hp₁1).1 h
    have hSt : S y ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
      (secondMean_fstToSum_interFst_le ⟨hθ0.le, hθ1.le⟩ y)
    obtain ⟨ρ, h, hρ₀, hρ₁⟩ := exists_isMeanRepresentation_meanENorm_le_rpow ⟨hθ0, hθ1⟩ hp₀0
      hp₁0 hr₀ hr₁ hr (by simpa using
        ENNReal.mul_lt_mul_left hS0 hSt (ENNReal.one_lt_ofReal.2 hr1))
    exact ⟨ρ, h, hρ₀, hρ₁, fun h ↦ absurd h hy⟩
  choose ρ hρ hρ₀ hρ₁ hρ0 using hrep
  calc _ ≤ K * eLpNorm (fun x ↦ ENNReal.ofReal r * S (u x)) p volume :=
        eLpNorm_secondMean_fourier_le_of_isMeanRepresentation ⟨hθ0, hθ1⟩ hpq₀ hpq₁ hq hr₀ hr₁ hr
          hpr₀ hpr₁ h₀ h₁ u hu hρ (hρ0 0 rfl) hρ₀ hρ₁
    _ = K * eLpNorm (fun x ↦ S (u x)) p volume * ENNReal.ofReal r := by
        rw [eLpNorm_const_mul_ennreal (f := fun x ↦ S (u x))
          (u.map S).measurable.aestronglyMeasurable]
        ring

end CompatibleCouple

end TauCeti
