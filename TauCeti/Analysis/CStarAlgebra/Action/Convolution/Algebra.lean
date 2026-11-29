/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.Involution
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported.L1.Basic

/-!
# The convolution ⋆-algebra of a C⋆-dynamical system

For a point-norm continuous action `α` of a locally compact group `G` on a C⋆-algebra `A` and a
left-invariant measure `μ` on `G`, the compactly supported continuous functions `C_c(G, A)` form
a complex ⋆-algebra under the twisted convolution

`(f ⋆ g) s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ`

and the twisted involution `f* s = c(s) • α s (star (f s⁻¹))`, where `c` is Mathlib's modular
character. This is the dense ⋆-algebra whose completions in the universal and regular norms are
the full and reduced crossed products of `(A, G, α)`.

The essential identity is that the twisted involution reverses twisted convolution,
`(f ⋆ g)* = g* ⋆ f*`, `twistedInvolution_convolution`. Its proof uses only left invariance of `μ`
and multiplicativity of `c`, so no relation between `μ` and `c` is needed here. The modular
character is matched with `μ` only when the involution is compared with the `L¹` norm.

The ⋆-algebra is the type `ConvolutionAlgebra α μ`, an abbreviation for
`TauCeti.CompactlySupportedL1 α A μ` wrapping `C_c(G, A)`.
A separate type is needed because `C_c(G, A)` already carries the pointwise product and star,
and because the product and star depend on `α` and `μ`. The maps `CompactlySupportedL1.ofFun` and
`CompactlySupportedL1.toFun` pass between the two types, following Mathlib's `WithConv`.
Distributivity and the scalar compatibilities hold for any measure finite on compacts.
Associativity, and hence the `NonUnitalRing` and `StarRing` structures, uses left invariance.
No unit, separability, or σ-finiteness is assumed.

The conventions follow Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2.

## Main definitions

* `TauCeti.CStarAction.ConvolutionAlgebra`: the convolution ⋆-algebra on `C_c(G, A)`.

## Main statements

* `TauCeti.CStarAction.twistedInvolution_convolution`: `(f ⋆ g)* = g* ⋆ f*`.
* `TauCeti.CStarAction.ConvolutionAlgebra.instNonUnitalRing`: twisted convolution makes
  `ConvolutionAlgebra α μ` a nonunital ring, and a complex algebra in the sense of
  `IsScalarTower` and `SMulCommClass`.
* `TauCeti.CStarAction.ConvolutionAlgebra.instStarRing`: the twisted involution makes it a ⋆-ring,
  and it is a ⋆-module over `ℂ`.
* `TauCeti.CStarAction.ConvolutionAlgebra.toFun_mul_smulRight_apply`: the formula for the right
  product `f ⋆ (φ ⊗ e)` with an elementary function, after the substitution `r = s * t⁻¹`.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]

/-! ### The involution reverses twisted convolution -/

section Involution

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul G] (α : CStarAction G A) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The twisted involution reverses twisted convolution with respect to a left-invariant measure:
`(f ⋆ g)* = g* ⋆ f*`. -/
theorem twistedInvolution_convolution (f g : C_c(G, A)) :
    α.twistedInvolution (α.convolution μ f g) =
      α.convolution μ (α.twistedInvolution g) (α.twistedInvolution f) := by
  ext s
  have hint : Integrable (fun r => f r * α r (g (r⁻¹ * s⁻¹))) μ :=
    (by fun_prop : Continuous fun r => f r * α r (g (r⁻¹ * s⁻¹))).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have hstar : star (∫ r, f r * α r (g (r⁻¹ * s⁻¹)) ∂μ) =
      ∫ r, star (f r * α r (g (r⁻¹ * s⁻¹))) ∂μ := by
    simpa using ((starL ℂ : A ≃L⋆[ℂ] A).toContinuousLinearMap.integral_comp_commSL
      (by simp) hint).symm
  have hc (r : G) : ((Measure.modularCharacter r : ℝ) : ℂ) *
      ((Measure.modularCharacter (r⁻¹ * s) : ℝ) : ℂ) = (Measure.modularCharacter s : ℝ) := by
    exact_mod_cast by rw [← map_mul, mul_inv_cancel_left]
  -- Collect the modular weights into `c(s)` and the automorphisms `α r ∘ α (r⁻¹ * s)` into
  -- `α s` on the right, then substitute `r ↦ s * r` there.
  simp only [twistedInvolution_apply, convolution_apply, map_smul, smul_mul_smul_comm, hc,
    ← mul_apply, mul_inv_cancel_left, mul_inv_rev, inv_inv]
  rw [integral_smul, ← integral_mul_left_eq_self
    (fun r => α r (star (g r⁻¹)) * α s (star (f (s⁻¹ * r)))) s]
  congr 1
  rw [hstar, ← integral_comp_comm]
  congr 1 with t
  simp [star_mul, mul_apply, map_star]

end Involution

/-! ### The convolution algebra -/

variable [MeasurableSpace G]

/-- The convolution ⋆-algebra of the C⋆-dynamical system `(A, G, α)` with respect to `μ`: the
compactly supported continuous functions `G → A`, with twisted convolution as product and the
twisted involution as star. Use `CompactlySupportedL1.ofFun` and `CompactlySupportedL1.toFun` to
pass to and from `C_c(G, A)`, whose own product and star are pointwise. -/
abbrev ConvolutionAlgebra (α : CStarAction G A) (μ : Measure G) : Type _ :=
  CompactlySupportedL1 α A μ

namespace ConvolutionAlgebra

variable {α : CStarAction G A} {μ : Measure G}

/-- The elementary function `s ↦ φ s • e` of a real compactly supported function `φ` and a
coefficient `e`, as an element of the convolution algebra. -/
def smulRight (φ : C_c(G, ℝ)) (e : A) : ConvolutionAlgebra α μ :=
  CompactlySupportedL1.ofFun (φ.compLeft (ContinuousLinearMap.toSpanSingleton ℝ e))

@[simp]
theorem toFun_smulRight_apply (φ : C_c(G, ℝ)) (e : A) (s : G) :
    (smulRight φ e : ConvolutionAlgebra α μ).toFun s = φ s • e := by
  simp [smulRight, CompactlySupportedContinuousMap.compLeft_apply]

/-! ### Convolution product -/

section Mul

variable [IsTopologicalGroup G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

instance : Mul (ConvolutionAlgebra α μ) where
  mul f g := CompactlySupportedL1.ofFun (α.convolution μ f.toFun g.toFun)

@[simp]
theorem toFun_mul (f g : ConvolutionAlgebra α μ) :
    (f * g).toFun = α.convolution μ f.toFun g.toFun :=
  (rfl)

@[simp]
theorem ofFun_convolution (f g : C_c(G, A)) :
    (CompactlySupportedL1.ofFun (α.convolution μ f g) : ConvolutionAlgebra α μ) =
      CompactlySupportedL1.ofFun f * CompactlySupportedL1.ofFun g :=
  (rfl)

instance : NonUnitalNonAssocRing (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.nonUnitalNonAssocRingOf (fun f g => α.convolution μ f g) toFun_mul
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp) (fun _ => by simp)

instance : IsScalarTower ℂ (ConvolutionAlgebra α μ) (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.isScalarTowerOf (fun f g => α.convolution μ f g) toFun_mul
    fun _ _ _ => by simp

instance : SMulCommClass ℂ (ConvolutionAlgebra α μ) (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.smulCommClassOf (fun f g => α.convolution μ f g) toFun_mul
    fun _ _ _ => by simp

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

instance instNonUnitalRing : NonUnitalRing (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.nonUnitalRingOf (fun f g => α.convolution μ f g) toFun_mul
    fun _ _ _ => by simp [convolution_assoc]

end Mul

/-! ### Products with elementary functions -/

section SMulRight

/-- The right product with an elementary function, after substituting `r = s * t⁻¹`:
`(f ⋆ (φ ⊗ e)) s = ∫ t, φ t • c(t) • (f (s * t⁻¹) * α (s * t⁻¹) e) ∂μ`. -/
theorem toFun_mul_smulRight_apply [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (f : ConvolutionAlgebra α μ) (φ : C_c(G, ℝ)) (e : A) (s : G) :
    (f * smulRight φ e).toFun s = ∫ t, φ t • (Measure.modularCharacter t : ℝ) •
      (f.toFun (s * t⁻¹) * α (s * t⁻¹) e) ∂μ := by
  set g := f.toFun
  have hinv := integral_inv_eq_integral_modularCharacter_smul (μ := μ)
    (f := fun t => φ t • (g (s * t⁻¹) * α (s * t⁻¹) e)) (by fun_prop)
    φ.hasCompactSupport.smul_right
  simp only [inv_inv] at hinv
  calc (f * smulRight φ e).toFun s = ∫ r, φ (r⁻¹ * s) • (g r * α r e) ∂μ := by
        simp only [toFun_mul, convolution_apply, toFun_smulRight_apply, g]
        congr 1 with r
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul, mul_smul_comm]
    _ = ∫ t, φ t⁻¹ • (g (s * t) * α (s * t) e) ∂μ := by
        rw [← integral_mul_left_eq_self _ s]
        simp [mul_inv_rev, mul_assoc]
    _ = _ := by rw [hinv]; simp_rw [smul_comm (Measure.modularCharacter _ : ℝ) (φ _)]

end SMulRight

/-! ### Twisted involution -/

section Star

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

instance : Star (ConvolutionAlgebra α μ) where
  star f := CompactlySupportedL1.ofFun (α.twistedInvolution f.toFun)

@[simp]
theorem toFun_star (f : ConvolutionAlgebra α μ) :
    (star f).toFun = α.twistedInvolution f.toFun :=
  (rfl)

@[simp]
theorem ofFun_twistedInvolution (f : C_c(G, A)) :
    (CompactlySupportedL1.ofFun (α.twistedInvolution f) : ConvolutionAlgebra α μ) =
      star (CompactlySupportedL1.ofFun f) :=
  (rfl)

instance : InvolutiveStar (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.involutiveStarOf α.twistedInvolution toFun_star fun _ => by simp

instance : StarModule ℂ (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.starModuleOf α.twistedInvolution toFun_star fun _ _ => by simp

variable [OpensMeasurableSpace G] [MeasurableMul G] [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant]

instance instStarRing : StarRing (ConvolutionAlgebra α μ) :=
  CompactlySupportedL1.starRingOf (fun f g => α.convolution μ f g) α.twistedInvolution toFun_mul
    toFun_star CompactlySupportedL1.toFun_add (fun _ _ => by simp) fun _ _ => by
      simp [twistedInvolution_convolution]

end Star

end ConvolutionAlgebra

end TauCeti.CStarAction
