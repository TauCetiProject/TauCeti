/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Pi
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.MeasureTheory.Measure.Haar.Quotient
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Unfolding theta integrals over idele classes

Integrating the adelic theta function against a class weight unfolds to integrating the original
weighted test function on the ideles. The weight can include both a Hecke
character and a complex power of the idele norm; neither changes under principal multiplication.

This is the unfolding of the zeta integral in Tate's thesis, *Fourier analysis in number fields and
Hecke's zeta-functions*, §4.4. The quotient measure is normalized by pushing forward the idele
measure restricted to a fundamental domain, and the result does not require Poisson summation.

The unfolding needs the weighted test function to be integrable on the ideles. For a Schwartz–Bruhat
function and a quasi-character of exponent `σ > 1` this is
`integrable_mul_of_mem_adeleSchwartzBruhat`, the absolute convergence of Tate's zeta integral; it
follows from the convergence of the Mellin integral of the theta function, because the quotient
measure is a Haar measure on the idele class group (`isHaarMeasure_map_mk_restrict`).

For the application to continuation of Hecke Euler products at `1`, see the unfolding of the
idelic tent integral in [grh-lean, `ContinuationAtOne.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean#L610-L648).
-/

public section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- A weight on idele classes is constant on the orbit of an idele `a` under principal ideles, so
the weighted value of `f` at `u a`, for `u ∈ K^×`, is `w (a) f (a u)`. -/
private theorem mul_comp_principalSubgroupEquiv_smul (w : IdeleClassGroup (𝓞 K) K → ℂ)
    (f : 𝔸[K] → ℂ) (u : Kˣ) (a : IdeleGroup (𝓞 K) K) :
    w ↑(IdeleGroup.principalSubgroupEquiv (𝓞 K) K u • a) *
        f ↑(IdeleGroup.principalSubgroupEquiv (𝓞 K) K u • a) =
      w a * f ((a : 𝔸[K]) * algebraMap K 𝔸[K] u) := by
  set γ := IdeleGroup.principalSubgroupEquiv (𝓞 K) K u with hγ
  have hq : (QuotientGroup.mk ((γ : IdeleGroup (𝓞 K) K) * a) : IdeleClassGroup (𝓞 K) K) = a := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr γ.property]
    exact one_mul (a : IdeleClassGroup (𝓞 K) K)
  have he : ((γ : IdeleGroup (𝓞 K) K) : 𝔸[K]) = algebraMap K 𝔸[K] (u : K) := by
    rw [hγ, IdeleGroup.coe_principalSubgroupEquiv_apply, IdeleGroup.val_unitEmbedding_apply]
  simp only [Subgroup.smul_def, smul_eq_mul, hq, Units.val_mul, he, mul_comm _ (a : 𝔸[K])]

section Unfolding

variable [MeasurableSpace (IdeleGroup (𝓞 K) K)] [MeasurableMul (IdeleGroup (𝓞 K) K)]

/-- **Tate unfolding.** For the quotient measure induced by a fundamental domain for the
principal ideles, a class-weighted theta sum is integrable and its integral is the integral of the
weighted test function over the ideles. No pointwise convergence assumption or integrability
of the unweighted test function is required. -/
theorem integral_mul_adelicTheta {μ : Measure (IdeleGroup (𝓞 K) K)} [SFinite μ]
    [μ.IsMulLeftInvariant] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ)
    {f : 𝔸[K] → ℂ} (hf : Measurable fun a : IdeleGroup (𝓞 K) K ↦ f (a : 𝔸[K]))
    {w : IdeleClassGroup (𝓞 K) K → ℂ} (hw : Measurable w)
    (hi : Integrable (fun a : IdeleGroup (𝓞 K) K ↦ w a * f (a : 𝔸[K])) μ) :
    let ν := (μ.restrict D).map (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K)
    Integrable (fun c ↦ w c * adelicTheta K f c) ν ∧
      ∫ c, w c * adelicTheta K f c ∂ν = ∫ a, w a * f (a : 𝔸[K]) ∂μ := by
  intro ν
  let Γ := IdeleGroup.principalSubgroup (𝓞 K) K
  let e : Kˣ ≃* Γ := IdeleGroup.principalSubgroupEquiv (𝓞 K) K
  let : MeasurableSpace Γ := ⊤
  have : MeasurableSingletonClass Γ := ⟨fun _ ↦ trivial⟩
  have : MeasurableConstSMul Γ (IdeleGroup (𝓞 K) K) :=
    ⟨fun g ↦ measurable_const_mul (g : IdeleGroup (𝓞 K) K)⟩
  have hπ : MeasurePreserving (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K)
      (μ.restrict D) ν := ⟨QuotientGroup.measurable_coe, rfl⟩
  apply hD.integral_quotient_eq_of_ae_eq_tsum hπ hi
    (hw.mul (measurable_adelicTheta hf)).aestronglyMeasurable
  -- Reindex the orbit sum by field units; the weight is constant on the entire orbit.
  filter_upwards with a
  rw [Function.comp_apply, Pi.mul_apply, adelicTheta_mk, ← tsum_mul_left, ← e.toEquiv.tsum_eq,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
  exact tsum_congr fun u ↦ (mul_comp_principalSubgroupEquiv_smul w f u a).symm

end Unfolding

section Convergence

variable [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]

/-- The pushforward to the idele class group of a Haar measure on the ideles, restricted to a
fundamental domain for the principal ideles, is a Haar measure. -/
theorem isHaarMeasure_map_mk_restrict {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure]
    [BorelSpace (IdeleClassGroup (𝓞 K) K)] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ) :
    ((μ.restrict D).map
      (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K)).IsHaarMeasure :=
  (isFundamentalDomain_op_iff.2 hD).isHaarMeasure_quotientMeasure

/-- **Absolute convergence of Tate's zeta integral.** For `f ∈ S(𝔸_K)` and a quasi-character `χ` of
the idele class group with `|χ (c)| = ‖c‖ ^ σ`, `σ > 1`, the function `a ↦ χ (a) f (a)` is
integrable on the ideles. -/
theorem integrable_mul_of_mem_adeleSchwartzBruhat (μ : Measure (IdeleGroup (𝓞 K) K))
    [μ.IsHaarMeasure] {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) {χ : HeckeCharacter K}
    (hχ : 1 < χ.shift) :
    Integrable (fun a : IdeleGroup (𝓞 K) K ↦
      (χ (a : IdeleClassGroup (𝓞 K) K) : ℂ) * f (a : 𝔸[K])) μ := by
  obtain ⟨D, -, hD⟩ := (IdeleGroup.principalSubgroup (𝓞 K) K).exists_isFundamentalDomain_mul_left μ
  have := isHaarMeasure_map_mk_restrict hD
  have hcont := continuous_of_mem_adeleSchwartzBruhat hf
  let e := (IdeleGroup.principalSubgroupEquiv (𝓞 K) K).toEquiv
  let w : IdeleGroup (𝓞 K) K → ℂ := fun a ↦ (χ (a : IdeleClassGroup (𝓞 K) K) : ℂ) * f (a : 𝔸[K])
  -- the class function `G = χ θ_{|f|}` is integrable, and `|G|` is the orbit sum of `|χ f|`
  let G : IdeleClassGroup (𝓞 K) K → ℂ := fun c ↦ (χ c : ℂ) * adelicTheta K (fun x ↦ ‖f x‖) c
  have hG : Integrable G ((μ.restrict D).map QuotientGroup.mk) := by
    have h := integrable_adelePiTheta_mul_of_norm_le (ι := Unit)
      (f := fun x ↦ (‖f (x default)‖ : ℂ))
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_apply _)).norm)
      (comp_eval_mem_adelePiSchwartzBruhat_iff.2 hf) (fun x ↦ by simp)
      ((μ.restrict D).map QuotientGroup.mk) (χ := χ) (by simpa using hχ)
    simpa only [adelePiTheta_eq_adelicTheta] using h
  have horbit (a : IdeleGroup (𝓞 K) K) (u : Kˣ) :
      ‖w (e u • a)‖ = ‖(χ a : ℂ)‖ * ‖f ((a : 𝔸[K]) * algebraMap K 𝔸[K] u)‖ :=
    (congrArg norm (mul_comp_principalSubgroupEquiv_smul (fun c ↦ (χ c : ℂ)) f u a)).trans
      (norm_mul _ _)
  have hw : AEStronglyMeasurable w μ :=
    ((Units.continuous_val.comp (χ.continuous.comp QuotientGroup.continuous_mk)).mul
      (hcont.comp Units.continuous_val)).aestronglyMeasurable
  refine (hD.integrable_iff_integrable_tsum_norm hw).2 ⟨.of_forall fun a ↦ ?_, ?_⟩
  · rw [← e.summable_iff]
    simp only [Function.comp_def, horbit]
    exact ((summable_comp_mul_algebraMap a hf).norm.comp_injective Units.val_injective).mul_left _
  · refine ((hG.comp_measurable QuotientGroup.measurable_coe).norm).congr (.of_forall fun a ↦ ?_)
    dsimp only
    rw [← e.tsum_eq, Function.comp_apply]
    simp only [horbit, G, adelicTheta_mk, norm_mul, ← Complex.ofReal_tsum, Complex.norm_real,
      tsum_mul_left]
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]

end Convergence

end TauCeti.GlobalNumberFields
