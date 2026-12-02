/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InfiniteSum
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding

/-!
# Unfolding theta integrals over idele classes

The theta sum of an adelic test function measurable on the ideles is measurable on idele
classes, even when some orbits have nonsummable series. Integrating it against a weight unfolds to
integrating the original weighted test function on the ideles. The weight can include both a Hecke
character and a complex power of the idele norm; neither changes under principal multiplication.

This is the unfolding of the zeta integral in Tate's thesis, *Fourier analysis in number fields and
Hecke's zeta-functions*, §4.4. The quotient measure is normalized by pushing forward the idele
measure restricted to a fundamental domain, and the result does not require Poisson summation.
-/

public section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  [MeasurableSpace (IdeleGroup (𝓞 K) K)] [MeasurableMul (IdeleGroup (𝓞 K) K)]

/-- A test function measurable on the ideles has measurable adelic theta function on idele
classes, with the series value zero on nonsummable orbits. -/
theorem measurable_adelicTheta {f : 𝔸[K] → ℂ}
    (hf : Measurable fun a : IdeleGroup (𝓞 K) K ↦ f (a : 𝔸[K])) :
    Measurable (adelicTheta K f) := by
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  have : Countable Kˣ := Units.val_injective.countable
  apply QuotientGroup.measurable_from_quotient.mpr
  simp only [Function.comp_def, adelicTheta_mk]
  refine (StronglyMeasurable.tsum_of_countable fun (u : Kˣ) ↦ ?_).measurable
  have hu := hf.comp (measurable_mul_const (IdeleGroup.unitEmbedding (𝓞 K) K u))
  simpa only [Function.comp_def, Units.val_mul, IdeleGroup.val_unitEmbedding_apply] using
    hu.stronglyMeasurable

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
  have hinj : Function.Injective (IdeleGroup.unitEmbedding (𝓞 K) K) := by
    intro a b hab
    apply Units.ext
    apply AdeleRing.algebraMap_injective (𝓞 K) K
    simpa only [IdeleGroup.val_unitEmbedding_apply] using congrArg Units.val hab
  let e : Kˣ ≃* Γ := MonoidHom.ofInjective hinj
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  have : Countable Kˣ := Units.val_injective.countable
  have : Countable Γ := e.symm.injective.countable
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
  rw [Function.comp_apply, Pi.mul_apply, adelicTheta_mk, ← tsum_mul_left, ← e.toEquiv.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  have hq : (QuotientGroup.mk (((e.toEquiv u : Γ) : IdeleGroup (𝓞 K) K) * a) :
      IdeleClassGroup (𝓞 K) K) = a := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (e.toEquiv u).property]
    exact one_mul (a : IdeleClassGroup (𝓞 K) K)
  have he : (((e.toEquiv u : Γ) : IdeleGroup (𝓞 K) K) : 𝔸[K]) =
      algebraMap K 𝔸[K] (u : K) := IdeleGroup.val_unitEmbedding_apply _ _ u
  simp only [Subgroup.smul_def, smul_eq_mul, hq, Units.val_mul, he,
    mul_comm _ (a : 𝔸[K])]

end TauCeti.GlobalNumberFields
