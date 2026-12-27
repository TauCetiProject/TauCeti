/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Reparametrization
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Truncation
import TauCeti.Topology.Separation.Basic

/-!
# The area of caps glued along a member of the associativity family

A member `τ` of the associativity family of the pair-of-pants product has as domain the sphere with
three moving input ends of centers `TauCeti.Floer.associativityCenter f τ i` and scales
`TauCeti.Floer.associativityScale f τ i`, for the plumbing factor `f = exp (-2πL) / 4` of the neck
length `L > 4`. A map `u` of this sphere into a compact manifold, whose loops along the input ends
converge to `γ₁`, `γ₂`, `γ₃` and along the output end to `γ`, glues cap classes `q₁`, `q₂`, `q₃` of
the inputs to a cap class of `γ` (`TauCeti.Floer.SphericalCapClass.associativityGlue`). This file
computes its area for a closed `C¹` two-form `σ`:

`area (associativityGlue q₁ q₂ q₃) - area q₁ - area q₂ - area q₃ = lim_{R → ∞} ∫_{Σ_R} u^* σ`,

where `Σ_R` is the truncation of the sphere of the member `τ` along the circles at height `R` of its
ends (`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`). The map `u` is smooth, and its
loops along the ends converge in `C¹` (`TauCeti.Floer.HasLoopLimit`). Neither integrability of
`u^* σ` nor charts containing loops of `u` are assumed, so the formula applies to all closed
two-forms at once, not only to the symplectic form, for which integrability follows from finite
energy.

**The proof.** The flow `Φ_τ = TauCeti.Floer.associativityFlow L τ` is an orientation preserving
diffeomorphism of the plane which carries the truncations of the plumbed sphere of `(x₁ x₂) x₃`, the
sphere of the member `0`, onto those of the sphere of the member `τ`, and the ends to the ends,
point by point in the end coordinates. So the integrals of `u^* σ` and `(u ∘ Φ_τ)^* σ` over the
truncations agree, and it suffices to treat a map `v` of the plumbed sphere. Cut `v` along the
middle circle of the neck into its two halves, each constant in the height beyond the middle circle.
These are maps of pairs of pants, one of whose ends is eventually constant and hence has loops
converging in `C¹` to the loop of `v` along the middle circle. The area law of a pair of pants
(`TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit`)
applies to both halves, the cap glued along the inserted half is the cap of an input of the
receiving half, and the areas of the halves over truncations add up to that of `v`
(`TauCeti.Floer.setIntegral_puncturedSphereTruncation_plumbed_eq_add`).

## Main results

* `TauCeti.Floer.HasLoopLimit.comp_associativityFlow`: the loops of a map along an input end, read
  through the flow on the plumbed sphere, converge in `C¹` to the same loop.
* `TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue`:
  the integrals of `u^* σ` over the truncations converge to the area of the glued cap class minus
  the areas of the input cap classes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped Topology _root_.Manifold

namespace TauCeti.Floer

/-- **The loops of a map of the sphere of the member `τ` along an input end, read through the flow
on the plumbed sphere, converge in `C¹` to the same loop.** Here the chart `e` of an end of the
plumbed sphere is the end lift of the input `i` of the member `0`. This is the `C¹` form of
`TauCeti.Floer.tendsto_comp_realChart_associativityFlow_of_eq`. -/
theorem HasLoopLimit.comp_associativityFlow {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {L τ : ℝ} {u : ℝ × ℝ → M} {g : ℝ → M} (hL : 0 ≤ L)
    (i : Fin 3) {e : ℝ × ℝ → ℝ × ℝ} (he : ∀ z, Complex.equivRealProdCLM.symm (e z) =
      associativityCenter (Real.exp (-(2 * π * L)) / 4) 0 i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) 0 i *
          zero.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    (hg : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift w)) g) :
    HasLoopLimit I (u ∘ realChart (associativityFlow L τ) ∘ e) g :=
  hg.congr (a := 1) fun s t hs ↦ by
    simp only [comp_apply, realChart_associativityFlow_of_eq hL i he (z := (s, t)) hs.le]

namespace SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L τ : ℝ} {u : ℝ × ℝ → M} {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂}
  {γ₃ : Path y₃ y₃} {γ : Path y y} {g₁ g₂ g₃ g : ℝ → M}

/-- **The area of the cap of the neck loop glued along the inserted half**, as a limit of integrals
over truncations. The neck loop is contractible because of this cap. -/
private theorem exists_cap_and_tendsto_setIntegral_area_plumbedInsertedHom (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (zero.plumbingMap L) ∘ endChart one) g₂)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    ∃ hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := zero) (by decide)
        (by linarith)) v,
      Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        σ (plumbedInsertedMap zero L u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap zero L u) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap zero L u) z (0, 1)]) atTop
        (𝓝 (area hσ hdσ (hω _) hn
            (pantsGlue (plumbedInsertedHom hu.continuousOn (by decide) hL hγ₁ hγ₂)
              (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁) q₁)
              (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂)
                q₂)) -
          area hσ hdσ (hω y₁) hc₁ q₁ - area hσ hdσ (hω y₂) hc₂ q₂)) := by
  have hq : (zero : Puncture) ≠ inf := by decide
  have hI := contMDiffOn_plumbedInsertedMap hu hq hL
  have hδ₁ := fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t)
  have hδ₂ := fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₂ t)
  have hn := contMDiff_plumbedNeckLoop hu hq (by linarith)
  have hnp : Periodic (fun t ↦ u (endChart zero (L / 2, t))) 1 := fun t ↦ by
    simp [endChart_add_one]
  have hcn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn hq (by linarith)) v := by
    refine exists_isSmoothBasedCap_iff.2 ⟨?_, _, hn, hnp, fun t ↦
      (plumbedNeckLoop_apply hu.continuousOn hq (by linarith) t).symm⟩
    induction pantsGlue (plumbedInsertedHom hu.continuousOn hq hL hγ₁ hγ₂)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₁) q₁)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₂) q₂)
      using induction_on with | h D => exact RawCap.nonempty_iff.1 ⟨D⟩
  refine ⟨hcn, ?_⟩
  -- The input ends are those of `u`, and the output end is eventually the constant neck loop.
  have hI₁ : HasLoopLimit I (plumbedInsertedMap zero L u ∘ endChart zero) g₁ :=
    hg₁.congr (a := 0) fun s t hs ↦
      plumbedInsertedMap_endChart_of_nonneg hq (by linarith) (by decide) (le_of_lt hs)
  have hI₂ : HasLoopLimit I (plumbedInsertedMap zero L u ∘ endChart one) g₂ :=
    hg₂.congr (a := 0) fun s t hs ↦
      plumbedInsertedMap_endChart_of_nonneg hq (by linarith) (by decide) (le_of_lt hs)
  have hIn : HasLoopLimit I (fun z ↦ plumbedInsertedMap zero L u (endChart inf (-z.1, z.2))) _ :=
    .of_forall_lt (a := L / 2) hn hnp fun s t hs ↦
      plumbedInsertedMap_endChart_of_le (by linarith) t
  have hIc₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hI (q := zero) (by decide) hδ₁
    (exists_isSmoothBasedCap_iff.1 hc₁).1
  have hIc₂ := exists_isSmoothBasedCap_pairOfPantsInputLoop hI (q := one) (by decide) hδ₂
    (exists_isSmoothBasedCap_iff.1 hc₂).1
  rw [plumbedInsertedHom_def]
  exact tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit hI
    hδ₁ hδ₂ (tendsto_plumbedInsertedMap_endChart_inf hu.continuousOn hq (by linarith)) hI₁ hI₂ hIn
    (hω _) (hω _) (hω _) hc₁ hc₂ (IsSmoothBasedCap.exists_collaredTrans hIc₁ hIc₂) hIc₁ hIc₂ hcn
    q₁ q₂

/-- **The area of a cap glued along a plumbed sphere, as a limit of integrals over truncations**:
the area laws of the two halves of the plumbed sphere, cut along the middle circle of the neck,
added up. -/
private theorem tendsto_setIntegral_area_glue₃_plumbedSphereHomLeft (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (zero.plumbingMap L) ∘ endChart one) g₂)
    (hg₃ : HasLoopLimit I (u ∘ endChart one) g₃)
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          puncturedSphereTruncation (zero.plumbedCenters one L) (zero.plumbedScales one L) R,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop
      (𝓝 (area hσ hdσ (hω y) h
          (glue₃ (plumbedSphereHomLeft hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
            (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁).trans
              (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₁)
            (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
              (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₂)
            (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide) (by decide)
              hγ₃ hγ) q₃)) -
        area hσ hdσ (hω y₁) hc₁ q₁ - area hσ hdσ (hω y₂) hc₂ q₂ -
          area hσ hdσ (hω y₃) hc₃ q₃)) := by
  have hq : (zero : Puncture) ≠ inf := by decide
  have hL0 : 0 < L := by linarith
  obtain ⟨hcn, key₁⟩ := exists_cap_and_tendsto_setIntegral_area_plumbedInsertedHom hL hu hγ₁ hγ₂
    hg₁ hg₂ hω hc₁ hc₂ q₁ q₂
  have hR := contMDiffOn_plumbedReceivingMap hu hq (by linarith)
  have hεn := tendsto_plumbedReceivingMap_endChart_self hu.continuousOn hq hL0
  have hε₃ := fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (q := zero) (by decide)
    (by linarith) (by decide) (by decide) (hγ₃ t)
  have hn := contMDiff_plumbedNeckLoop hu hq hL0
  have hnp : Periodic (fun t ↦ u (endChart zero (L / 2, t))) 1 := fun t ↦ by
    simp [endChart_add_one]
  -- The input end `0` is eventually the constant neck loop, and the other ends are those of `u`.
  have hRn : HasLoopLimit I (plumbedReceivingMap zero L u ∘ endChart zero) _ :=
    .of_forall_lt (a := L / 2) hn hnp fun s t hs ↦ plumbedReceivingMap_endChart_of_le hs.le t
  have hR₃ : HasLoopLimit I (plumbedReceivingMap zero L u ∘ endChart one) g₃ :=
    hg₃.congr (a := 0) fun s t hs ↦ plumbedReceivingMap_endChart_of_ne hq (by linarith)
      (by decide) (by decide) (le_of_lt hs)
  have hRi : HasLoopLimit I (fun z ↦ plumbedReceivingMap zero L u (endChart inf (-z.1, z.2))) g :=
    hg.congr (a := 0) fun s t hs ↦ plumbedReceivingMap_endChart_inf
      (le_min (by linarith) (by linarith) : -s ≤ min 0 (L / 2 - 1))
  have hRc₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hR (q := zero) (by decide) hεn
    (exists_isSmoothBasedCap_iff.1 hcn).1
  have hRc₂ := exists_isSmoothBasedCap_pairOfPantsInputLoop hR (q := one) (by decide) hε₃
    (exists_isSmoothBasedCap_iff.1 hc₃).1
  have key₂ := tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit hR
    hεn hε₃ (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t)) hRn hR₃ hRi (hω _) (hω _)
    (hω _) hcn hc₃ (IsSmoothBasedCap.exists_collaredTrans hRc₁ hRc₂) hRc₁ hRc₂ h
    (pantsGlue (plumbedInsertedHom hu.continuousOn hq hL hγ₁ hγ₂)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₁) q₁)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₂) q₂)) q₃
  rw [glue₃_plumbedSphereHomLeft, plumbedReceivingHomLeft_def]
  convert (key₂.add key₁).congr' ?_ using 2
  · -- The area of the cap of the middle circle of the neck cancels. The glued cap of `key₂` is
    -- that of the goal up to unfolding the seams, so atoms are compared with `ring!`.
    ring!
  · filter_upwards [eventually_ge_atTop (L / 2)] with R hR
    exact (setIntegral_puncturedSphereTruncation_plumbed_eq_add (hσ.of_le (by norm_num)) hq hL
      (hu.of_le (by simp)) hR (by decide) (by decide)).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] in
/-- A smooth map of the sphere of the member `τ`, read through the flow, is a smooth map of the
plumbed sphere. -/
private theorem contMDiffOn_comp_realChart_associativityFlow_plumbed (hL : 0 ≤ L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ realChart (associativityFlow L τ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} := by
  rw [← setOf_forall_ne_endCenter_plumbingMap_endCenter (q := zero) (r := one) (by decide)
    (by decide) (by decide) L, ← associativityCenter_eq_plumbedCenters_of_nonpos le_rfl]
  exact contMDiffOn_comp_realChart_associativityFlow hL τ hu

/-- **The area of a cap glued along a member of the associativity family is the limit of truncated
integrals.** Let `u` be a smooth map of the sphere of the member `τ` of the associativity family
of neck length `L > 4` into a compact manifold, whose loops along the input ends `0`, `1`, `2`
converge to `γ₁`, `γ₂`, `γ₃` and along the output end to `γ`, in `C¹` to smooth loops
(`TauCeti.Floer.HasLoopLimit`), and let `σ` be a closed `C¹` two-form. Glue cap classes `q₁`, `q₂`,
`q₃` of the inputs along `u` to a cap class of `γ`
(`TauCeti.Floer.SphericalCapClass.associativityGlue`). Then the integrals of `u^* σ` over the
truncations of the sphere converge as `R → ∞`, to the area of the glued cap class minus the areas of
`q₁`, `q₂` and `q₃`. No integrability of `u^* σ` is assumed, and the limit loops need not lie in
charts. -/
theorem tendsto_setIntegral_puncturedSphereTruncation_area_associativityGlue (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 0 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 0 * zero.cylindricalEndLift w)) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 1 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 1 * zero.cylindricalEndLift w)) g₂)
    (hg₃ : HasLoopLimit I (u ∘ realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ 2 +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ 2 * zero.cylindricalEndLift w)) g₃)
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          puncturedSphereTruncation (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) R,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop
      (𝓝 (area hσ hdσ (hω y) h
          (associativityGlue hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ q₁ q₂ q₃) -
        area hσ hdσ (hω y₁) hc₁ q₁ - area hσ hdσ (hω y₂) hc₂ q₂ -
          area hσ hdσ (hω y₃) hc₃ q₃)) := by
  have hL₀ : 0 ≤ L := by linarith
  have hφ := contDiff_realChart_associativityFlow hL₀ (n := ⊤) τ
  -- Read through the flow, `u` is a smooth map of the plumbed sphere with the same loops.
  have hv := contMDiffOn_comp_realChart_associativityFlow_plumbed hL₀ hu
  have key := tendsto_setIntegral_area_glue₃_plumbedSphereHomLeft hL hv
    (fun t ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 0
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero_eq_associativityCenter_add_mul
        (hγ₁ t))
    (fun t ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 1
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_one_eq_associativityCenter_add_mul
        (hγ₂ t))
    (fun t ↦ tendsto_comp_realChart_associativityFlow_of_eq hL₀ 2
      equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul (hγ₃ t))
    (fun t ↦ tendsto_comp_realChart_associativityFlow_endChart_inf hL₀ (hγ t))
    (HasLoopLimit.comp_associativityFlow hL₀ 0
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_zero_eq_associativityCenter_add_mul
      hg₁)
    (HasLoopLimit.comp_associativityFlow hL₀ 1
      equivRealProdCLM_symm_realChart_plumbingMap_endChart_one_eq_associativityCenter_add_mul
      hg₂)
    (HasLoopLimit.comp_associativityFlow hL₀ 2
      equivRealProdCLM_symm_endChart_one_eq_associativityCenter_add_mul
      hg₃)
    (hg.congr (a := 2) fun s t hs ↦ by
      simp only [comp_apply]
      rw [realChart_associativityFlow_endChart_inf hL₀ (z := (-s, t)) (by simpa using hs.le)])
    hω hc₁ hc₂ hc₃ h q₁ q₂ q₃
  rw [associativityGlue_def]
  refine key.congr' ?_
  -- The flow carries truncations to truncations, and preserves the integral of the two-form.
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [← associativityCenter_eq_plumbedCenters_of_nonpos le_rfl,
    ← associativityScale_eq_plumbedScales_of_nonpos le_rfl,
    ← image_realChart_associativityFlow_preimage_puncturedSphereTruncation hL₀ τ hR]
  have ha := (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hL₀ 0).1
  refine (integral_apply_mfderiv_image σ
    (isCompact_preimage_puncturedSphereTruncation _ _ R).measurableSet
    (realChart_associativityFlow_injective hL₀ τ).injOn
    (fun w _ ↦ hφ.differentiable (by simp) w)
    (fun w _ ↦ (det_fderiv_realChart_associativityFlow_pos hL₀ τ w).le) fun w hw ↦ ?_).symm
  refine (hu.contMDiffAt ((isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).mem_nhds
    ?_)).mdifferentiableAt (by simp)
  exact image_realChart_associativityFlow hL₀ τ ▸
    mem_image_of_mem _ (preimage_puncturedSphereTruncation_subset ha R hw)

end SphericalCapClass

end TauCeti.Floer
