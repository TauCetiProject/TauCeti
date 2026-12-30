/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Area
import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Halves
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Truncation

/-!
# The area of caps glued along a plumbed sphere, as a limit over truncations

Composing two pair-of-pants products plumbs the output end of an inserted pair of pants `S'` into
an input end `q ∈ {0, 1}` of a receiving pair of pants `S` along a neck of length `L`, through the
plumbing map `ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`; the result is the
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`. For a map `u` of `Σ_L` whose loops converge along
its four ends, `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Basic` cuts `u` along the
middle circle `s_q = L/2` of the neck into a receiving half and an inserted half, two maps of the
pair of pants, and glues caps of the three input loops along the resulting seamed four-holed sphere.
This file computes the area of the glued cap class for a closed `C¹` two-form `σ`: for cap classes
`q₁`, `q₂`, `q₃` of the input loops it is

`area q₁ + area q₂ + area q₃ + lim_{R → ∞} ∫_{Σ_R} u^* σ`,

where `Σ_R` is the truncation `TauCeti.ThricePuncturedSphere.Puncture.plumbedTruncation` of the
plumbed sphere. No integrability of `u^* σ` is assumed, so the formula applies to all closed
two-forms at once. For `u^* σ` integrable, `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Area` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Area` compute the area through the integrals
over the pieces of `Σ_L` and over `Σ_L`.

**The proof.** Each half of `u` is constant in the height beyond the middle circle, so its neck end
has loops converging in `C¹` to the loop of `u` along the middle circle
(`TauCeti.Floer.hasLoopLimit_plumbedReceivingMap_endChart_self`,
`TauCeti.Floer.hasLoopLimit_plumbedInsertedMap_endChart_inf`), which need not lie in a chart, and
its other ends are those of `u` or of `u ∘ ψ`. Gluing caps along the seamed four-holed sphere of `u`
is gluing them along the inserted half into a cap class of the neck loop and gluing that along the
receiving half (`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft`). The area law of a
pair of pants
(`TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom`)
applies to both halves, the area of the cap class of the neck loop cancels, and the integrals of the
two halves over truncations add up to that of `u`
(`TauCeti.Floer.setIntegral_plumbedTruncation_eq_add`).

## Main results

* `SphericalCapClass.tendsto_setIntegral_plumbedTruncation_area_glue₃_plumbedSphereHomLeft`,
  `SphericalCapClass.tendsto_setIntegral_plumbedTruncation_area_glue₃_plumbedSphereHomRight`:
  the integrals of `u^* σ` over the truncations converge to the area of the glued cap class minus
  the areas of the input cap classes, for the plumbing at the input `0`, the composition
  `(x₁ x₂) x₃`, and at the input `1`, the composition `x₁ (x₂ x₃)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over the four-punctured spheres between its two compositions.
-/

public section

open Set Filter Function MeasureTheory Real TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold Interval

namespace TauCeti.Floer.SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L : ℝ} {u : ℝ × ℝ → M} {g₁ g₂ g₃ g : ℝ → M}
  {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **The area of the cap of the neck loop glued along the inserted half**, as a limit of integrals
over truncations, for the sphere plumbed at an input `q`. The neck loop is contractible because of
this cap. -/
private theorem exists_cap_and_tendsto_setIntegral_area_plumbedInsertedHom {q : Puncture}
    (hq : q ≠ inf) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hg₁ : HasLoopLimit I (u ∘ realChart (q.plumbingMap L) ∘ endChart zero) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (q.plumbingMap L) ∘ endChart one) g₂)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    ∃ hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn hq
        (by linarith)) v,
      Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        σ (plumbedInsertedMap q L u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u) z (0, 1)]) atTop
        (𝓝 (area hσ hdσ (hω _) hn
            (pantsGlue (plumbedInsertedHom hu.continuousOn hq hL hγ₁ hγ₂)
              (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₁) q₁)
              (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₂)
                q₂)) -
          area hσ hdσ (hω y₁) hc₁ q₁ - area hσ hdσ (hω y₂) hc₂ q₂)) := by
  have hI := contMDiffOn_plumbedInsertedMap hu hq hL
  have hcn := exists_isSmoothBasedCap_plumbedNeckLoop hq hL hu hγ₁ hγ₂
    (exists_isSmoothBasedCap_iff.1 hc₁).1 (exists_isSmoothBasedCap_iff.1 hc₂).1
  have hδ₁ (t : unitInterval) :=
    tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t)
  have hδ₂ (t : unitInterval) :=
    tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₂ t)
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop hI (q := zero) (by decide) hδ₁
    (exists_isSmoothBasedCap_iff.1 hc₁).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hI (q := one) (by decide) hδ₂
    (exists_isSmoothBasedCap_iff.1 hc₂).1
  refine ⟨hcn, ?_⟩
  rw [plumbedInsertedHom_def]
  -- The input ends are those of `u`, and the output end is eventually the constant neck loop.
  exact tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom hI hδ₁ hδ₂
    (tendsto_plumbedInsertedMap_endChart_inf hu.continuousOn hq (by linarith))
    (hasLoopLimit_plumbedInsertedMap_endChart hq (by linarith) (by decide) hg₁)
    (hasLoopLimit_plumbedInsertedMap_endChart hq (by linarith) (by decide) hg₂)
    (hasLoopLimit_plumbedInsertedMap_endChart_inf hu hq (by linarith))
    (hω _) (hω _) (hω _) hc₁ hc₂
    (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ hcn q₁ q₂

/-- **The area of a cap glued along the sphere plumbed at the input `0` is the limit of truncated
integrals.** Let `u` be a smooth map of the plumbed sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, `ψ` plumbing
the output of an inserted pair of pants into the input `0` of a receiving one along a neck of length
`L > 4`, into a compact manifold, whose loops along the inputs `0` and `1` of the inserted pair of
pants (read through `ψ`) converge to `γ₁` and `γ₂`, and along the input `1` and the output of the
receiving pair of pants to `γ₃` and `γ`, each in `C¹` to a smooth loop
(`TauCeti.Floer.HasLoopLimit`). Let `σ` be a closed `C¹` two-form, and `ω` the homomorphism of its
integrals over spheres. Glue cap classes `q₁`, `q₂`, `q₃` of `γ₁`, `γ₂`, `γ₃` along the seamed
four-holed sphere of `u` (`TauCeti.Floer.plumbedSphereHomLeft`) into a cap class of `γ`. Then the
integrals of `u^* σ` over the truncations `Σ_R` of the plumbed sphere converge as `R → ∞`, to the
area of the glued cap class minus the areas of `q₁`, `q₂` and `q₃`. No integrability of `u^* σ` is
assumed, and neither the limit loops nor the neck loop need lie in charts. -/
theorem tendsto_setIntegral_plumbedTruncation_area_glue₃_plumbedSphereHomLeft (hL : 4 < L)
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
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' zero.plumbedTruncation L R,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop
      (𝓝 (area hσ hdσ (hω y) h
          (glue₃ (plumbedSphereHomLeft hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
              (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁).trans
                (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₁)
              (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
                (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₂)
              (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide)
                (by decide) hγ₃ hγ) q₃)) -
        area hσ hdσ (hω y₁) hc₁ q₁ - area hσ hdσ (hω y₂) hc₂ q₂ -
          area hσ hdσ (hω y₃) hc₃ q₃)) := by
  have hq : (zero : Puncture) ≠ inf := by decide
  have hL0 : 0 < L := by linarith
  obtain ⟨hcn, key₁⟩ := exists_cap_and_tendsto_setIntegral_area_plumbedInsertedHom hq hL hu hγ₁ hγ₂
    hg₁ hg₂ hω hc₁ hc₂ q₁ q₂
  -- The input end `0` is eventually the constant neck loop, and the other ends are those of `u`.
  have hR := contMDiffOn_plumbedReceivingMap hu hq (by linarith)
  have hδ₀ := tendsto_plumbedReceivingMap_endChart_self hu.continuousOn hq hL0
  have hδ₁ (t : unitInterval) := tendsto_plumbedReceivingMap_endChart_of_ne hq (by linarith)
    (by decide) (by decide) (hγ₃ t)
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop hR (q := zero) (by decide) hδ₀
    (exists_isSmoothBasedCap_iff.1 hcn).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hR (q := one) (by decide) hδ₁
    (exists_isSmoothBasedCap_iff.1 hc₃).1
  have key₂ := tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom hR hδ₀ hδ₁
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
    (hasLoopLimit_plumbedReceivingMap_endChart_self hu hq hL0)
    (hasLoopLimit_plumbedReceivingMap_endChart_of_ne hq (by linarith) (by decide) (by decide) hg₃)
    (hasLoopLimit_plumbedReceivingMap_endChart_inf hg) (hω _) (hω _) (hω _) hcn hc₃
    (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h
    (pantsGlue (plumbedInsertedHom hu.continuousOn hq hL hγ₁ hγ₂)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₁) q₁)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₂) q₂)) q₃
  rw [glue₃_plumbedSphereHomLeft, plumbedReceivingHomLeft_def]
  convert (key₂.add key₁).congr' ?_ using 2
  · -- The area of the cap of the middle circle of the neck cancels.
    unfold plumbedNeckSeam plumbedReceivingSeam
    ring
  · filter_upwards [eventually_ge_atTop (L / 2)] with R hR
    exact (setIntegral_plumbedTruncation_eq_add (hσ.of_le (by norm_num)) hq hL
      (hu.of_le (by simp)) hR).symm

/-- **The area of a cap glued along the sphere plumbed at the input `1` is the limit of truncated
integrals.** This is `TauCeti.Floer.SphericalCapClass.`
`tendsto_setIntegral_plumbedTruncation_area_glue₃_plumbedSphereHomLeft` for the composition
`x₁ (x₂ x₃)`: `ψ` plumbs the output of the inserted pair of pants into the input `1` of the
receiving one, the loops of `u` along the input `0` and the output of the receiving pair of pants
converge to `γ₁` and `γ`, and those of `u ∘ ψ` along the inputs `0` and `1` of the inserted pair of
pants to `γ₂` and `γ₃`, and cap classes are glued along `TauCeti.Floer.plumbedSphereHomRight`. -/
theorem tendsto_setIntegral_plumbedTruncation_area_glue₃_plumbedSphereHomRight (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hg₁ : HasLoopLimit I (u ∘ endChart zero) g₁)
    (hg₂ : HasLoopLimit I (u ∘ realChart (one.plumbingMap L) ∘ endChart zero) g₂)
    (hg₃ : HasLoopLimit I (u ∘ realChart (one.plumbingMap L) ∘ endChart one) g₃)
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' one.plumbedTruncation L R,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop
      (𝓝 (area hσ hdσ (hω y) h
          (glue₃ (plumbedSphereHomRight hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
              (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide)
                (by decide) hγ₁ hγ) q₁)
              (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
                (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₂)
              (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₃).trans
                (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₃)) -
        area hσ hdσ (hω y₁) hc₁ q₁ - area hσ hdσ (hω y₂) hc₂ q₂ -
          area hσ hdσ (hω y₃) hc₃ q₃)) := by
  have hq : (one : Puncture) ≠ inf := by decide
  have hL0 : 0 < L := by linarith
  obtain ⟨hcn, key₁⟩ := exists_cap_and_tendsto_setIntegral_area_plumbedInsertedHom hq hL hu hγ₂ hγ₃
    hg₂ hg₃ hω hc₂ hc₃ q₂ q₃
  -- The input end `1` is eventually the constant neck loop, and the other ends are those of `u`.
  have hR := contMDiffOn_plumbedReceivingMap hu hq (by linarith)
  have hδ₀ (t : unitInterval) := tendsto_plumbedReceivingMap_endChart_of_ne hq (by linarith)
    (by decide) (by decide) (hγ₁ t)
  have hδ₁ := tendsto_plumbedReceivingMap_endChart_self hu.continuousOn hq hL0
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop hR (q := zero) (by decide) hδ₀
    (exists_isSmoothBasedCap_iff.1 hc₁).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hR (q := one) (by decide) hδ₁
    (exists_isSmoothBasedCap_iff.1 hcn).1
  have key₂ := tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom hR hδ₀ hδ₁
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
    (hasLoopLimit_plumbedReceivingMap_endChart_of_ne hq (by linarith) (by decide) (by decide) hg₁)
    (hasLoopLimit_plumbedReceivingMap_endChart_self hu hq hL0)
    (hasLoopLimit_plumbedReceivingMap_endChart_inf hg) (hω _) (hω _) (hω _) hc₁ hcn
    (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h q₁
    (pantsGlue (plumbedInsertedHom hu.continuousOn hq hL hγ₂ hγ₃)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₂) q₂)
      (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₃) q₃))
  rw [glue₃_plumbedSphereHomRight, plumbedReceivingHomRight_def]
  convert (key₂.add key₁).congr' ?_ using 2
  · -- The area of the cap of the middle circle of the neck cancels.
    unfold plumbedNeckSeam plumbedReceivingSeam
    ring
  · filter_upwards [eventually_ge_atTop (L / 2)] with R hR
    exact (setIntegral_plumbedTruncation_eq_add (hσ.of_le (by norm_num)) hq hL
      (hu.of_le (by simp)) hR).symm

end TauCeti.Floer.SphericalCapClass
