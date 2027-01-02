/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Automorphic convolution kernels

For a discrete subgroup `Γ` of a topological group `G`, the kernel of right convolution
by a continuous compactly supported function `f` is the sum of `f (x⁻¹ * γ * y)` over `γ ∈ Γ`.
It is a continuous function on the square of the left orbit quotient `Γ ∖ G`. Local finiteness
holds jointly in the two variables, even when the quotient has infinite volume.

When `Γ` is countable and its left action admits a fundamental domain, the kernel integral
against a continuous function on the quotient unfolds to the right convolution integral on
the group, using the quotient measure normalized by that domain. Inversion of the summation
index gives the adjoint kernel. The kernel of a convolution is the composition of the kernels.

## References

* J. Arthur, *An Introduction to the Trace Formula*, §4, equation (4.1).
-/

public noncomputable section

open Function MeasureTheory MulAction Set Topology

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] (Γ : Subgroup G)

section Algebra

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E]

/-- The automorphic kernel on `(Γ ∖ G) × (Γ ∖ G)`, obtained by summing the two-sided translates
of `f` over `Γ`. -/
def automorphicKernel (f : G → E) :
    orbitRel.Quotient Γ G → orbitRel.Quotient Γ G → E :=
  Quotient.lift (fun x ↦ automorphize (fun z ↦ f (x⁻¹ * z))) (by
    rintro _ x ⟨δ, rfl⟩
    funext q
    induction q using Quotient.inductionOn with
    | _ y =>
      simp only [automorphize_mk, Subgroup.smul_def, smul_eq_mul, mul_inv_rev]
      simpa [mul_assoc] using (Equiv.mulLeft δ⁻¹).tsum_eq (fun γ : Γ ↦ f (x⁻¹ * (γ * y))))

/-- Evaluation of the quotient kernel on representatives. -/
@[simp]
theorem automorphicKernel_mk (f : G → E) (x y : G) :
    Γ.automorphicKernel f ⟦x⟧ ⟦y⟧ = ∑' γ : Γ, f (x⁻¹ * γ * y) := by
  simp [automorphicKernel, automorphize_mk, Subgroup.smul_def, mul_assoc]

/-- Applying the involution to the test function after inversion gives the transpose of the
kernel with the involution applied entrywise. For complex values this is the conjugate transpose. -/
theorem automorphicKernel_star_inv [StarAddMonoid E] [ContinuousStar E] [T2Space E]
    (f : G → E) (x y : orbitRel.Quotient Γ G) :
    Γ.automorphicKernel (fun g ↦ star (f g⁻¹)) x y = star (Γ.automorphicKernel f y x) := by
  induction x using Quotient.inductionOn with | _ x
  induction y using Quotient.inductionOn with | _ y
  simp only [automorphicKernel_mk, mul_inv_rev, inv_inv, tsum_star]
  simpa [mul_assoc] using (Equiv.inv Γ).tsum_eq (fun γ : Γ ↦ star (f (y⁻¹ * γ * x)))

end Algebra

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology Γ]

/-- In a neighborhood of any pair of representatives, only finitely many subgroup elements
contribute to the kernel of a compactly supported function. -/
theorem locallyFinite_support_automorphicKernel {E : Type*} [Zero E] {f : G → E}
    (hf : HasCompactSupport f) :
    LocallyFinite fun γ : Γ ↦ support (fun p : G × G ↦ f (p.1⁻¹ * γ * p.2)) := by
  have : CompactSpace (tsupport f) := isCompact_iff_compactSpace.mp hf
  -- Write γ = x * k * y⁻¹. Projection forgets the compact support coordinate k.
  let t (p : (G × G) × tsupport f) := p.1.1 * (p.2 : G) * p.1.2⁻¹
  have ht : Continuous t :=
    (continuous_fst.fst.mul (continuous_subtypeVal.comp continuous_snd)).mul continuous_fst.snd.inv
  have hloc := Γ.locallyFinite_singleton.preimage_continuous ht
  have hproj := hloc.image_of_isClosedMap isClosedMap_fst_of_compactSpace
    (fun _ ↦ isProperMap_fst_of_compactSpace.isCompact_preimage isCompact_singleton)
  refine hproj.subset fun γ p hp ↦ ?_
  exact ⟨(p, ⟨_, subset_tsupport f hp⟩), by simp [t, mul_assoc], rfl⟩

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E]

/-- For a compactly supported function, the sum over the subgroup converges to the kernel
evaluated on the classes of the two representatives. -/
theorem hasSum_automorphicKernel {f : G → E} (hf : HasCompactSupport f) (x y : G) :
    HasSum (fun γ : Γ ↦ f (x⁻¹ * γ * y)) (Γ.automorphicKernel f ⟦x⟧ ⟦y⟧) := by
  rw [automorphicKernel_mk]
  exact (summable_of_hasFiniteSupport
    ((Γ.locallyFinite_support_automorphicKernel hf).point_finite (x, y))).hasSum

/-- On representatives, the kernel of a compactly supported function is a finite sum. -/
theorem automorphicKernel_mk_eq_finsum {f : G → E} (hf : HasCompactSupport f) (x y : G) :
    Γ.automorphicKernel f ⟦x⟧ ⟦y⟧ = ∑ᶠ γ : Γ, f (x⁻¹ * γ * y) :=
  (Γ.automorphicKernel_mk f x y).trans
    (tsum_eq_finsum ((Γ.locallyFinite_support_automorphicKernel hf).point_finite (x, y)))

/-- The automorphic kernel of a compactly supported continuous function is jointly continuous
on the two quotient variables. -/
theorem continuous_automorphicKernel [ContinuousAdd E] {f : G → E} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Continuous (Function.uncurry (Γ.automorphicKernel f)) := by
  have hq := isOpenQuotientMap_quotientMk (Γ := Γ) (T := G)
  apply (hq.prodMap hq).isQuotientMap.continuous_iff.mpr
  exact (continuous_finsum (fun γ : Γ ↦ hf.comp
    ((continuous_fst.inv.mul_const (γ : G)).mul continuous_snd))
    (Γ.locallyFinite_support_automorphicKernel hc)).congr fun p ↦
      (Γ.automorphicKernel_mk_eq_finsum hc p.1 p.2).symm

end Topology

section Integral

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MeasurableMul G] [DiscreteTopology Γ] [Countable Γ]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  [HasFundamentalDomain Γ G μ] (ν : Measure (orbitRel.Quotient Γ G))
  [QuotientMeasureEqMeasurePreimage μ ν]

/-- Right convolution by a compactly supported continuous test function is integration against
the automorphic kernel on the left quotient with its fundamental-domain measure. -/
theorem integral_mul_eq_integral_automorphicKernel {f : G → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) {u : orbitRel.Quotient Γ G → ℂ} (hu : Continuous u) (x : G) :
    (∫ g, f g * u ⟦x * g⟧ ∂μ) = ∫ y, Γ.automorphicKernel f ⟦x⟧ y * u y ∂ν := by
  let F (y : G) := f (x⁻¹ * y) * u ⟦y⟧
  have hF : Integrable F μ :=
    ((hf.comp (continuous_const_mul x⁻¹)).mul (hu.comp continuous_quot_mk))
      |>.integrable_of_hasCompactSupport (hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹)).mul_right
  have hmeas : Measurable fun q ↦ Γ.automorphicKernel f ⟦x⟧ q * u q := by
    apply measurable_from_quotient.mpr
    have hrow : Continuous fun y : G ↦ Γ.automorphicKernel f ⟦x⟧ ⟦y⟧ :=
      (Γ.continuous_automorphicKernel hf hc).comp
        ((continuous_const (y := (⟦x⟧ : orbitRel.Quotient Γ G))).prodMk continuous_quotient_mk')
    exact (hrow.mul (hu.comp continuous_quotient_mk')).measurable
  obtain ⟨D, hD⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  calc
    _ = ∫ y, F y ∂μ := by simpa [F] using integral_mul_left_eq_self (μ := μ) F x
    _ = ∫ y in D, ∑' γ : Γ, F (γ • y) ∂μ := hD.integral_eq_setIntegral_tsum hF
    _ = _ := by
      rw [hD.projection_respects_measure (μ := ν),
        integral_map measurable_quotient_mk''.aemeasurable
          (hD.projection_respects_measure (μ := ν) ▸ hmeas.aestronglyMeasurable)]
      apply setIntegral_congr_fun₀ hD.nullMeasurableSet
      intro y _
      simp only [automorphicKernel_mk, F, orbitRel.Quotient.quotient_smul_eq, tsum_mul_right]
      simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc]

/-- **The kernel of a convolution** is the composition of the kernels: for continuous compactly
supported `f₁` and `f₂`, `K_{f₁ ⋆ f₂}(x, z) = ∫ y, K_{f₁}(x, y) K_{f₂}(y, z)` over `Γ ∖ G`. -/
theorem automorphicKernel_mconvolution {f₁ f₂ : G → ℂ} (hf₁ : Continuous f₁)
    (hc₁ : HasCompactSupport f₁) (hf₂ : Continuous f₂) (hc₂ : HasCompactSupport f₂)
    (x z : orbitRel.Quotient Γ G) :
    Γ.automorphicKernel (f₁ ⋆ₘ[μ] f₂) x z =
      ∫ y, Γ.automorphicKernel f₁ x y * Γ.automorphicKernel f₂ y z ∂ν := by
  induction x using Quotient.inductionOn with | _ x
  induction z using Quotient.inductionOn with | _ z
  have hu : Continuous fun y ↦ Γ.automorphicKernel f₂ y ⟦z⟧ :=
    (Γ.continuous_automorphicKernel hf₂ hc₂).comp (continuous_id.prodMk continuous_const)
  rw [← Γ.integral_mul_eq_integral_automorphicKernel (μ := μ) ν hf₁ hc₁ hu x]
  -- only finitely many `γ` contribute, uniformly in the variable of integration
  have hK : IsCompact ({x} * (tsupport f₁ * tsupport f₂) * {z⁻¹}) :=
    (isCompact_singleton.mul (hc₁.isCompact.mul hc₂.isCompact)).mul isCompact_singleton
  have hs := Γ.finite_preimage_coe_of_isCompact hK
  have h_zero (g : G) (γ : Γ) (hγ : γ ∉ hs.toFinset) :
      f₁ g * f₂ (g⁻¹ * (x⁻¹ * γ * z)) = 0 := by
    contrapose! hγ
    refine hs.mem_toFinset.2 ⟨x * (g * (g⁻¹ * (x⁻¹ * γ * z))), mul_mem_mul rfl
      (mul_mem_mul (subset_tsupport _ (left_ne_zero_of_mul hγ))
        (subset_tsupport _ (right_ne_zero_of_mul hγ))), z⁻¹, rfl, by simp [mul_assoc]⟩
  have h_int (γ : Γ) : Integrable (fun g ↦ f₁ g * f₂ (g⁻¹ * (x⁻¹ * γ * z))) μ :=
    (hf₁.mul (by fun_prop)).integrable_of_hasCompactSupport hc₁.mul_right
  calc Γ.automorphicKernel (f₁ ⋆ₘ[μ] f₂) ⟦x⟧ ⟦z⟧
      = ∑ γ ∈ hs.toFinset, ∫ g, f₁ g * f₂ (g⁻¹ * (x⁻¹ * γ * z)) ∂μ := by
        simp only [automorphicKernel_mk, mconvolution_def]
        exact tsum_eq_sum fun γ hγ ↦ by simp only [h_zero _ γ hγ, integral_zero]
    _ = ∫ g, ∑ γ ∈ hs.toFinset, f₁ g * f₂ (g⁻¹ * (x⁻¹ * γ * z)) ∂μ :=
        (integral_finsetSum _ fun γ _ ↦ h_int γ).symm
    _ = _ := integral_congr_ae (.of_forall fun g ↦ by
        dsimp only
        rw [← tsum_eq_sum (L := .unconditional Γ) (h_zero g), tsum_mul_left, automorphicKernel_mk]
        simp only [mul_inv_rev, mul_assoc])

end Integral

end Subgroup
