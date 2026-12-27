/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The area of a cap lifted along a convergent end

Let `u : ℝ × ℝ → M` be a smooth map of period one in its second coordinate into a compact
manifold, such as the end of a Floer cylinder, of a pair of pants or of a PSS plane read in end
coordinates. Its loops `t ↦ u (s, t)` along `s ∈ [0, ∞)` trace a free homotopy of loops `F` from
its loop `γ₀` at height `0` to its asymptotic loop `γ₁` (`TauCeti.asymptoticLoopHomotopy` of `u`
clamped at the height `0`), and caps of `γ₀` lift along `F` to caps of `γ₁`
(`TauCeti.Floer.RawCap.transportAlong`). For a free homotopy given by a smooth map of the square,
lifting changes the area of a cap by minus the integral of the closed two-form over the square
(`TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`). This file proves the same for the
half-infinite cylinder, so that areas of cap classes of asymptotic orbits are integrals over the
ends of the maps that reach them.

**The hypothesis.** The loops converge in `C¹`, read through a smooth chart: a partial
diffeomorphism `Φ` from `M` to a normed space `V`, whose source contains `u` beyond some height, and
a smooth loop `ξ` in its target, with `Φ ∘ u` converging to the stationary cylinder `(s, t) ↦ ξ t`
together with its derivative, uniformly in `t`. Then `γ₁ = Φ⁻¹ ∘ ξ`. This is the form of the
exponential convergence of a Floer solution at a nondegenerate orbit in a symplectic chart
(`IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`, in the
namespace `TauCeti.SmoothTwoForm`). The convergence of the derivatives is what controls the area
swept out between the loops of `u` and `γ₁`, which `C⁰` convergence of loops of unbounded length
does not.

**The results.** For a closed `C¹` two-form `φ`, if `γ₀` and `γ₁` have smooth based caps, then for
every raw cap `D` of `γ₀` the integrals of `φ` over `u` on `[0, T] × [0, 1]` converge as `T → ∞`,
to the area of `D` minus the area of the lifted cap
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`). If `u^* φ` is
integrable over the half-cylinder `[0, ∞) × [0, 1]`,

`area (transportAlong F D) = area D - ∫_{[0, ∞) × [0, 1]} u^* φ`

(`TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`), and the same holds for cap
classes (`TauCeti.Floer.SphericalCapClass.area_transportAlong_eq_sub_setIntegral`), since the
rectangles `[0, T] × [0, 1]` exhaust the half-cylinder
(`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod`).

Such an end has loops converging in `C¹` in the tangent bundle of `M`
(`TauCeti.Floer.HasLoopLimit.of_partialDiffeomorph`), so the convergence is a case of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_hasLoopLimit`,
which refers to no chart.

## Main results

* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`: the integrals of
  `φ` over `u` up to the height `T` converge to the change of area of a raw cap lifted along `u`.
* `TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_eq_sub_setIntegral`: for an integrable
  pullback, lifting a raw cap or a cap class along `u` subtracts the integral of `φ` over the
  half-cylinder from its area.
* `TauCeti.Floer.ConvergentEnd.source_and_conv_of_eqOn`,
  `TauCeti.Floer.ConvergentEnd.source_and_conv_of_forall_ge_eq`: the convergence hypothesis holds
  for an end that agrees beyond some height with an end satisfying it, or with a loop.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the energy of cylinders.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the exponential convergence of Floer trajectories at their
  ends.
-/

public section

noncomputable section

namespace TauCeti.Floer

open Set Filter Function Real MeasureTheory
open scoped Topology _root_.Manifold ContDiff Interval Topology.Homotopy

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace ConvergentEnd

/-! ### The convergence hypothesis under changes of the end -/

section Hypothesis

variable {n : WithTop ℕ∞} {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n} {ξ : ℝ → V}
  {v w : ℝ × ℝ → M} {a : ℝ}

/-- **The convergence hypothesis only depends on the end at large heights.** If `v` agrees with
`w` beyond the height `a` and the loops of `w` converge in `C¹` to `ξ` through the chart `Φ`, then
so do the loops of `v`. -/
theorem source_and_conv_of_eqOn (h : EqOn v w {z | a < z.1})
    (hsrc : ∀ᶠ s in atTop, ∀ t, w (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (w (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ w) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    (∀ᶠ s in atTop, ∀ t, v (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (v (s, t)) - ξ t‖ +
        ‖fderiv ℝ (Φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  have hO : IsOpen {z : ℝ × ℝ | a < z.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨(hsrc.and (eventually_gt_atTop a)).mono fun s hs t ↦ ?_, fun ε hε ↦
    ((hconv ε hε).and (eventually_gt_atTop a)).mono fun s hs t ↦ ?_⟩
  · rw [h (x := (s, t)) hs.2]
    exact hs.1 t
  · have he : Φ ∘ v =ᶠ[𝓝 (s, t)] Φ ∘ w :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds (x := (s, t)) hs.2) fun z hz ↦ congrArg Φ (h hz)
    rw [h (x := (s, t)) hs.2, he.fderiv_eq]
    exact hs.1 t

/-- **An end which is eventually constant in the height converges in `C¹`**: if beyond the height
`a` the end is the loop `ℓ`, which lies in the source of the chart `Φ` and is differentiable read
through it, then its loops converge to `ℓ` in `C¹` through `Φ`. -/
theorem source_and_conv_of_forall_ge_eq {ℓ : ℝ → M} (hℓ : ∀ t, ℓ t ∈ Φ.source)
    (hv : ∀ s t, a ≤ s → v (s, t) = ℓ t) (hd : Differentiable ℝ fun t ↦ Φ (ℓ t)) :
    (∀ᶠ s in atTop, ∀ t, v (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (v (s, t)) - Φ (ℓ t)‖ +
        ‖fderiv ℝ (Φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (deriv (fun t ↦ Φ (ℓ t)) t)‖ ≤ ε := by
  refine ⟨(eventually_ge_atTop a).mono fun s hs t ↦ by rw [hv s t hs]; exact hℓ t,
    fun ε hε ↦ (eventually_gt_atTop a).mono fun s hs t ↦ ?_⟩
  -- Beyond `a` the end read through `Φ` is the loop read through `Φ`, constant in the height.
  have he : Φ ∘ v =ᶠ[𝓝 (s, t)] fun z ↦ Φ (ℓ z.2) :=
    Filter.eventuallyEq_of_mem ((continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (x := (s, t)) (mem_Ioi.2 hs)) fun z hz ↦ by simp [hv z.1 z.2 (le_of_lt hz)]
  have hD : HasFDerivAt (fun z : ℝ × ℝ ↦ Φ (ℓ z.2))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (fun t ↦ Φ (ℓ t)) t)) (s, t) := by
    have h₁ : HasFDerivAt (fun t ↦ Φ (ℓ t))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (fun t ↦ Φ (ℓ t)) t)) t := (hd t).hasDerivAt.hasFDerivAt
    have h₂ : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_snd
    refine (h₁.comp (s, t) h₂).congr_fderiv ?_
    ext <;> simp
  rw [hv s t hs.le, sub_self, norm_zero, he.fderiv_eq, hD.fderiv, sub_self, norm_zero, add_zero]
  exact hε.le

end Hypothesis

end ConvergentEnd

section Main

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M W 2} {u : ℝ × ℝ → M}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}

/-- **The area of a cap lifted along a convergent end.** Let `u` be a smooth map of the plane of
period one in its second coordinate, into a compact manifold, whose loops converge in `C¹` as
`s → ∞`, read through a chart `Φ` with values in a normed space `V`, to the loop `ξ` of `V`:
beyond some height `u` lies in the source of `Φ`, and `Φ ∘ u` converges to the stationary
cylinder `(s, t) ↦ ξ t` with its first derivative, uniformly in `t`. Let `F` be the free homotopy
of loops traced by `u` along `[0, ∞)`, from its loop `γ₀` at height `0` to its asymptotic loop
`γ₁ = Φ⁻¹ ∘ ξ`, and let `φ` be a closed `C¹` two-form. If both loops have smooth based caps, then
for every raw cap `D` of `γ₀` the integral of `φ` over `u` on `[0, T] × [0, 1]` converges as
`T → ∞`, to the area of `D` minus that of the cap lifted along `F`. -/
theorem RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    Tendsto (fun T ↦ rectangleIntegral φ u (0, 0) (T, 1)) atTop
      (𝓝 (RawCap.area φ h₀ D - RawCap.area φ h₁ (RawCap.transportAlong F D))) :=
  RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_hasLoopLimit hφ hdφ hu hup
    (.of_partialDiffeomorph (a := 0) (hu.of_le (by simp)).contMDiffOn hξ hξp hξΦ hsrc hconv)
    F hF h₀ h₁ D

/-- **The area of a cap lifted along a convergent end**, for an integrable pullback. Under the
hypotheses of `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`, if
`u^* φ` is integrable over the half-cylinder `[0, ∞) × [0, 1]`, lifting a raw cap of the loop of
`u` at height `0` along `u` to its asymptotic loop subtracts the integral of `φ` over the
half-cylinder from its area. -/
theorem RawCap.area_transportAlong_eq_sub_setIntegral (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    RawCap.area φ h₁ (RawCap.transportAlong F D) = RawCap.area φ h₀ D -
      ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have h := tendsto_nhds_unique ((tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod tendsto_id
    measurableSet_Icc hint).congr' ?_)
    (RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hφ hdφ hu hup hξ hξp hξΦ hsrc
      hconv F hF h₀ h₁ D)
  · rw [h, sub_sub_cancel]
  · filter_upwards [eventually_ge_atTop 0] with T hT
    rw [id, Icc_prod_Icc]
    exact (hφ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨hT, zero_le_one⟩)

end Main

end TauCeti.Floer

namespace TauCeti.Floer.SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped _root_.Manifold Topology.Homotopy

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
  {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}

/-- **The area of a cap class lifted along a convergent end.** Under the hypotheses of
`TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`, lifting a cap class of the loop of
`u` at height `0` along `u` to its asymptotic loop subtracts the integral of `σ` over the
half-cylinder `[0, ∞) × [0, 1]` from its area. -/
theorem area_transportAlong_eq_sub_setIntegral
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (hξp : Function.Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in Filter.atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : MeasureTheory.IntegrableOn (fun z ↦ σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Set.Ici 0 ×ˢ Set.Icc 0 1))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Set.Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (q : SphericalCapClass ω c γ₀) :
    area hσ hdσ hω₁ h₁ (transportAlong F q) = area hσ hdσ hω₀ h₀ q -
      ∫ z in Set.Ici 0 ×ˢ Set.Icc 0 1, σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, area_mk, area_mk,
      RawCap.area_transportAlong_eq_sub_setIntegral hσ hdσ hu hup hξ hξp hξΦ hsrc hconv hint F hF
        h₀ h₁ D]

end TauCeti.Floer.SphericalCapClass
