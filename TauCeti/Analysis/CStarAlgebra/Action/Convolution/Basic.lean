/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Support
public import TauCeti.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.MeasureTheory.Group.Convolution.Norm

/-!
# Twisted convolution of compactly supported coefficient functions

For a point-norm continuous action `α` of a topological group `G` on a C⋆-algebra `A` and a
measure `μ` on `G`, the twisted convolution of compactly supported continuous functions
`f g : C_c(G, A)` is

`(f ⋆ g) s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ`.

This is the multiplication of the convolution algebra whose completions are the crossed products
of the C⋆-dynamical system `(A, G, α)`. We show that `f ⋆ g` is again continuous and compactly
supported, with `support (f ⋆ g) ⊆ support f * support g`, and bundle the product as a
`ℂ`-bilinear map. For a left-invariant measure we prove associativity and the `L¹` estimate
`∫ ‖f ⋆ g‖ ≤ (∫ ‖f‖) * ∫ ‖g‖`.

Neither local compactness, separability nor σ-finiteness of `μ` is assumed: the measure only has
to be finite on compact sets. Continuity of the parametric integrals comes from
`continuousOn_integral_of_compact_support`, and the order of integration is exchanged with
`integral_integral_swap_of_hasCompactSupport`, a Fubini theorem for compactly supported continuous
functions which needs no σ-finiteness.

The conventions follow Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2.

## Main definitions

* `TauCeti.CStarAction.twistedConvolutionFun`: the unbundled pointwise Bochner twisted
  convolution of arbitrary functions `G → A`.
* `TauCeti.CStarAction.convolution`: the twisted convolution as a `ℂ`-bilinear map on `C_c(G, A)`.

## Main statements

* `TauCeti.CStarAction.support_convolution_subset`: the support of a twisted convolution lies in
  the product of the supports.
* `TauCeti.CStarAction.smul_convolution`: left multiplication by a coefficient commutes with
  twisted convolution.
* `TauCeti.CStarAction.convolution_assoc`: twisted convolution is associative.
* `TauCeti.CStarAction.integral_norm_convolution_le`: the `L¹` norm is submultiplicative.
-/

public section

open MeasureTheory Function
open scoped CompactlySupported Pointwise

namespace TauCeti

namespace CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]

/-! ### Unbundled pointwise Bochner twisted convolution -/

section TwistedConvolutionFun

variable [MeasurableSpace G]

/-- Pointwise Bochner twisted convolution `(f ⋆ g) s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ` of two
coefficient functions `f g : G → A`. -/
noncomputable def twistedConvolutionFun (α : CStarAction G A) (μ : Measure G) (f g : G → A)
    (s : G) : A :=
  ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ

/-- Evaluation of `twistedConvolutionFun` at a group element. -/
theorem twistedConvolutionFun_apply (α : CStarAction G A) (μ : Measure G) (f g : G → A) (s : G) :
    α.twistedConvolutionFun μ f g s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ :=
  (rfl)

/-- Left zero law for `twistedConvolutionFun`. -/
@[simp]
theorem twistedConvolutionFun_zero_left (α : CStarAction G A) (μ : Measure G) (g : G → A) :
    α.twistedConvolutionFun μ 0 g = 0 := by
  ext s
  simp [twistedConvolutionFun_apply]

/-- Right zero law for `twistedConvolutionFun`. -/
@[simp]
theorem twistedConvolutionFun_zero_right (α : CStarAction G A) (μ : Measure G) (f : G → A) :
    α.twistedConvolutionFun μ f 0 = 0 := by
  ext s
  simp [twistedConvolutionFun_apply]

/-- Left scalar law for `twistedConvolutionFun`. -/
@[simp]
theorem twistedConvolutionFun_smul_left (α : CStarAction G A) (μ : Measure G)
    (c : ℂ) (f g : G → A) :
    α.twistedConvolutionFun μ (c • f) g = c • α.twistedConvolutionFun μ f g := by
  ext s
  simp [twistedConvolutionFun_apply, smul_mul_assoc, integral_smul]

/-- Right scalar law for `twistedConvolutionFun`. -/
@[simp]
theorem twistedConvolutionFun_smul_right (α : CStarAction G A) (μ : Measure G)
    (c : ℂ) (f g : G → A) :
    α.twistedConvolutionFun μ f (c • g) = c • α.twistedConvolutionFun μ f g := by
  ext s
  simp [twistedConvolutionFun_apply, mul_smul_comm, integral_smul]

/-- Pointwise left additivity for `twistedConvolutionFun` at `s` when both integrands are
integrable there. -/
theorem twistedConvolutionFun_add_left_apply (α : CStarAction G A) (μ : Measure G)
    {f₁ f₂ g : G → A} {s : G}
    (hf₁ : Integrable (fun r => f₁ r * α r (g (r⁻¹ * s))) μ)
    (hf₂ : Integrable (fun r => f₂ r * α r (g (r⁻¹ * s))) μ) :
    α.twistedConvolutionFun μ (f₁ + f₂) g s =
      α.twistedConvolutionFun μ f₁ g s + α.twistedConvolutionFun μ f₂ g s := by
  simp only [twistedConvolutionFun_apply, Pi.add_apply, add_mul]
  exact integral_add hf₁ hf₂

/-- Left additivity almost everywhere for `twistedConvolutionFun` under a.e.-integrability of the
integrands. -/
theorem twistedConvolutionFun_add_left_ae_eq (α : CStarAction G A) (μ : Measure G)
    {f₁ f₂ g : G → A}
    (hf₁ : ∀ᵐ s ∂μ, Integrable (fun r => f₁ r * α r (g (r⁻¹ * s))) μ)
    (hf₂ : ∀ᵐ s ∂μ, Integrable (fun r => f₂ r * α r (g (r⁻¹ * s))) μ) :
    α.twistedConvolutionFun μ (f₁ + f₂) g =ᵐ[μ]
      α.twistedConvolutionFun μ f₁ g + α.twistedConvolutionFun μ f₂ g := by
  filter_upwards [hf₁, hf₂] with s hs₁ hs₂
  exact α.twistedConvolutionFun_add_left_apply μ hs₁ hs₂

/-- Pointwise right additivity for `twistedConvolutionFun` at `s` when both integrands are
integrable there. -/
theorem twistedConvolutionFun_add_right_apply (α : CStarAction G A) (μ : Measure G)
    {f g₁ g₂ : G → A} {s : G}
    (hg₁ : Integrable (fun r => f r * α r (g₁ (r⁻¹ * s))) μ)
    (hg₂ : Integrable (fun r => f r * α r (g₂ (r⁻¹ * s))) μ) :
    α.twistedConvolutionFun μ f (g₁ + g₂) s =
      α.twistedConvolutionFun μ f g₁ s + α.twistedConvolutionFun μ f g₂ s := by
  simp only [twistedConvolutionFun_apply, Pi.add_apply, map_add, mul_add]
  exact integral_add hg₁ hg₂

/-- Right additivity almost everywhere for `twistedConvolutionFun` under a.e.-integrability of the
integrands. -/
theorem twistedConvolutionFun_add_right_ae_eq (α : CStarAction G A) (μ : Measure G)
    {f g₁ g₂ : G → A}
    (hg₁ : ∀ᵐ s ∂μ, Integrable (fun r => f r * α r (g₁ (r⁻¹ * s))) μ)
    (hg₂ : ∀ᵐ s ∂μ, Integrable (fun r => f r * α r (g₂ (r⁻¹ * s))) μ) :
    α.twistedConvolutionFun μ f (g₁ + g₂) =ᵐ[μ]
      α.twistedConvolutionFun μ f g₁ + α.twistedConvolutionFun μ f g₂ := by
  filter_upwards [hg₁, hg₂] with s hs₁ hs₂
  exact α.twistedConvolutionFun_add_right_apply μ hs₁ hs₂

end TwistedConvolutionFun

/-! ### The twisted integrand -/

section Integrand

variable (α : CStarAction G A) (f g : C_c(G, A))

/-- The twisted integrand `(s, r) ↦ f r * α r (g (r⁻¹ * s))` vanishes unless `r ∈ support f`
and `r⁻¹ * s ∈ support g`. -/
private theorem mem_support_of_integrand_ne_zero {s r : G}
    (hsr : f r * α r (g (r⁻¹ * s)) ≠ 0) : r ∈ support f ∧ r⁻¹ * s ∈ support g :=
  mem_support_and_inv_mul_mem_support hsr (by intro h; simp [h]) (by intro h; simp [h])

private theorem mem_tsupport_of_integrand_ne_zero {s r : G}
    (hsr : f r * α r (g (r⁻¹ * s)) ≠ 0) : r ∈ tsupport f ∧ r⁻¹ * s ∈ tsupport g :=
  mem_tsupport_and_inv_mul_mem_tsupport hsr (by intro h; simp [h]) (by intro h; simp [h])

variable [IsTopologicalGroup G]

private theorem continuous_integrand :
    Continuous (uncurry fun s r => f r * α r (g (r⁻¹ * s))) := by
  rw [uncurry_def]
  fun_prop

/-- The twisted convolution integrand is integrable against any measure finite on compact sets. -/
theorem integrable_integrand [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (s : G) : Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ :=
  ((continuous_integrand α f g).comp (.prodMk_right s)).integrable_of_hasCompactSupport
    (f.hasCompactSupport.mono' fun _ hr => (mem_tsupport_of_integrand_ne_zero α f g hr).1)

end Integrand

/-! ### The twisted convolution -/

variable [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (α : CStarAction G A) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f g h : C_c(G, A))

/-- The twisted convolution of two compactly supported coefficient functions, before bundling. -/
private noncomputable def convolutionAux : C_c(G, A) where
  toFun := α.twistedConvolutionFun μ f g
  continuous_toFun := continuous_integral_of_compact_support μ f.hasCompactSupport
    (continuous_integrand α f g) fun _ _ h => (mem_tsupport_of_integrand_ne_zero α f g h).1
  hasCompactSupport' := hasCompactSupport_integral_of_inv_mul_mem μ f.hasCompactSupport
    g.hasCompactSupport fun _ _ => mem_tsupport_of_integrand_ne_zero α f g

/-- The twisted convolution `(f ⋆ g) s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ` on `C_c(G, A)`, as a
`ℂ`-bilinear map. -/
noncomputable def convolution : C_c(G, A) →ₗ[ℂ] C_c(G, A) →ₗ[ℂ] C_c(G, A) :=
  LinearMap.mk₂ ℂ (convolutionAux α μ)
    (fun f₁ f₂ g => CompactlySupportedContinuousMap.ext fun s =>
      α.twistedConvolutionFun_add_left_apply μ (integrable_integrand α f₁ g μ s)
        (integrable_integrand α f₂ g μ s))
    (fun c f g => CompactlySupportedContinuousMap.ext fun s =>
      congrFun (α.twistedConvolutionFun_smul_left μ c f g) s)
    (fun f g₁ g₂ => CompactlySupportedContinuousMap.ext fun s =>
      α.twistedConvolutionFun_add_right_apply μ (integrable_integrand α f g₁ μ s)
        (integrable_integrand α f g₂ μ s))
    (fun c f g => CompactlySupportedContinuousMap.ext fun s =>
      congrFun (α.twistedConvolutionFun_smul_right μ c f g) s)

@[simp]
theorem convolution_apply (s : G) :
    α.convolution μ f g s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ :=
  (rfl)

/-- On compactly supported continuous functions, `twistedConvolutionFun` agrees with
`convolution`. -/
@[simp]
theorem twistedConvolutionFun_coe :
    α.twistedConvolutionFun μ f g = α.convolution μ f g :=
  (rfl)

/-- A twisted convolution is supported in the product of the supports. -/
theorem support_convolution_subset : support (α.convolution μ f g) ⊆ support f * support g :=
  support_integral_subset_mul μ fun _ _ => mem_support_of_integrand_ne_zero α f g

/-- Left multiplication by a coefficient commutes with twisted convolution:
`(a • f) ⋆ g = a • (f ⋆ g)`. -/
theorem smul_convolution (a : A) : α.convolution μ (a • f) g = a • α.convolution μ f g := by
  ext s
  simp only [convolution_apply, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul,
    mul_assoc]
  exact integral_const_mul_of_integrable (integrable_integrand α f g μ s)

/-! ### Left-invariant measures -/

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Twisted convolution with respect to a left-invariant measure is associative. -/
theorem convolution_assoc :
    α.convolution μ (α.convolution μ f g) h = α.convolution μ f (α.convolution μ g h) := by
  ext s
  simp only [convolution_apply]
  calc ∫ t, (∫ r, f r * α r (g (r⁻¹ * t)) ∂μ) * α t (h (t⁻¹ * s)) ∂μ
      = ∫ t, ∫ r, f r * α r (g (r⁻¹ * t)) * α t (h (t⁻¹ * s)) ∂μ ∂μ := by
        congr 1 with t
        exact (integral_mul_const_of_integrable (integrable_integrand α f g μ t)).symm
    _ = ∫ r, ∫ t, f r * α r (g (r⁻¹ * t)) * α t (h (t⁻¹ * s)) ∂μ ∂μ := by
        refine integral_integral_swap_of_hasCompactSupport ?_
          (hasCompactSupport_uncurry_of_inv_mul_mem f.hasCompactSupport g.hasCompactSupport
            fun t r htr =>
            mem_tsupport_of_integrand_ne_zero α f g (left_ne_zero_of_mul htr))
        rw [uncurry_def]
        fun_prop
    _ = ∫ r, f r * α r (∫ t, g t * α t (h (t⁻¹ * (r⁻¹ * s))) ∂μ) ∂μ := by
        congr 1 with r
        -- Substitute `t ↦ r * t` in the inner integral, then pull out `f r` and `α r`.
        rw [← integral_comp_comm, ← integral_const_mul_of_integrable, ← integral_mul_left_eq_self
          (fun t => f r * α r (g (r⁻¹ * t)) * α t (h (t⁻¹ * s))) r]
        · simp [mul_apply, mul_assoc]
        · simpa using
            (α.toContinuousLinearMap r).integrable_comp (integrable_integrand α g h μ (r⁻¹ * s))

/-- The `L¹` norm is submultiplicative for twisted convolution with respect to a left-invariant
measure. -/
theorem integral_norm_convolution_le :
    ∫ s, ‖α.convolution μ f g s‖ ∂μ ≤ (∫ s, ‖f s‖ ∂μ) * ∫ s, ‖g s‖ ∂μ :=
  integral_norm_le_mul_of_norm_le_integral μ (α.convolution μ f g) f g fun s =>
    norm_integral_le_of_norm_le
      ((by fun_prop : Continuous fun r => ‖f r‖ * ‖g (r⁻¹ * s)‖).integrable_of_hasCompactSupport
        f.hasCompactSupport.norm.mul_right)
      (.of_forall fun r => by
        simpa [StarAlgEquiv.norm_map] using norm_mul_le (f r) (α r (g (r⁻¹ * s))))

end CStarAction

end TauCeti
