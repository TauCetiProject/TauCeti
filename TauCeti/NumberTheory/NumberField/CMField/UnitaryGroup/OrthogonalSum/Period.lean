/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdeleMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.RationalFrameStabilizer

/-!
# Periods over the first summand of an orthogonal sum

Let `V`, `V′` be hermitian spaces with adelic frames of signs `s`, `s′`, and `Y` a function on the
adelic unitary group `G(Sum.elim s s′)` of `V ⊕ V′`. Its period over the first summand is

  `h ↦ ∫ Y(diag(g, g′) h) dg`, with `g` over `U(V)(E) \ U(V)(𝔸)`,

for a fixed `g′ ∈ G(s′)`. If `Y` is continuous and left invariant under the rational points of
`V ⊕ V′`, the period does not change when `h` is multiplied on the left by `diag(u, 1)`. These
elements form the stabilizer of the standard frame of the second summand, so the period at `h`
depends only on the image of that frame under `h⁻¹`, the right block of columns of `h⁻¹`.

## Main definitions

* `TauCeti.FramedHermitianSpace.sumPeriod`: the period over the first summand.

## Main results

* `TauCeti.FramedHermitianSpace.continuous_sumPeriod`: the period of a bounded continuous function
  is continuous.
* `TauCeti.FramedHermitianSpace.sumPeriod_eq_of_toCols₂_eq`: the period at `h` depends only on the
  right block of columns of `h⁻¹`.
* `TauCeti.FramedHermitianSpace.integral_mul_cutoffMeasure_rationalFrameStabilizer_eq`: an integral
  of `w Y` over the quotient by the rational stabilizer of the standard frame of `V′`, for a weight
  `w` left invariant under `G(s)`, is the integral of `w` times the period of `Y` over
  `G(s) \ G(Sum.elim s s′)`.

## Attribution

Adapted from `New.SiegelWeil.blockPeriod`, `New.SiegelWeil.continuous_blockPeriod`,
`New.SiegelWeil.blockPeriod_eq_of_movedFrame_eq` and the integration in stages in
`New.SiegelWeil.DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the spaces are definite standard spaces
and the period is over the second block; here the signs and the spaces are arbitrary.
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ}

namespace FramedHermitianSpace

section Period

variable [MeasurableSpace (adelicUnitaryGroup E s)] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **period over the first summand** of a function `Y` on the adelic unitary group of
`V ⊕ V′`: for `g′ ∈ G(s′)`, the function `h ↦ ∫ Y(diag(g, g′) h) dg` of `h ∈ G(Sum.elim s s′)`, with
`g` running over `U(V)(E) \ U(V)(𝔸)`. -/
def sumPeriod (V : FramedHermitianSpace E s) (μ : Measure (adelicUnitaryGroup E s))
    (Y : adelicUnitaryGroup E (Sum.elim s s') → F) (g' : adelicUnitaryGroup E s')
    (h : adelicUnitaryGroup E (Sum.elim s s')) : F :=
  ∫ g, Y (adelicUnitaryGroup.sumHom E s s' (g, g') * h) ∂V.rationalPoints.cutoffMeasure μ

variable (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
  {μ : Measure (adelicUnitaryGroup E s)} {Y : adelicUnitaryGroup E (Sum.elim s s') → F}

/-- The period over the first summand is `h ↦ ∫ Y(diag(g, g′) h) dg`. -/
theorem sumPeriod_apply (g' : adelicUnitaryGroup E s') (h : adelicUnitaryGroup E (Sum.elim s s')) :
    V.sumPeriod μ Y g' h =
      ∫ g, Y (adelicUnitaryGroup.sumHom E s s' (g, g') * h) ∂V.rationalPoints.cutoffMeasure μ :=
  (rfl)

variable [BorelSpace (adelicUnitaryGroup E s)]

/-- The period over the first summand of a bounded continuous function is continuous. -/
theorem continuous_sumPeriod [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hY : Continuous Y) {C : ℝ} (hC : ∀ h, ‖Y h‖ ≤ C) (g' : adelicUnitaryGroup E s') :
    Continuous (V.sumPeriod μ Y g') := by
  simp only [funext (V.sumPeriod_apply (μ := μ) (Y := Y) g')]
  exact continuous_of_dominated
    (fun h ↦ (hY.comp
      (adelicUnitaryGroup.continuous_sumHom_mul_const g' h)).aestronglyMeasurable)
    (fun h ↦ .of_forall fun g ↦ hC _) (integrable_const C) (.of_forall fun g ↦ by fun_prop)

variable [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- For a continuous function on `U(V ⊕ V′)(E) \ U(V ⊕ V′)(𝔸)`, the period over the first summand
does not change when its argument is multiplied on the left by `diag(u, 1)`. -/
theorem sumPeriod_sumHom_mul (hY : Continuous Y)
    (hY_inv : ∀ γ ∈ (V.sum V').rationalPoints, ∀ h, Y (γ * h) = Y h)
    (g' : adelicUnitaryGroup E s') (u : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E (Sum.elim s s')) :
    V.sumPeriod μ Y g' (adelicUnitaryGroup.sumHom E s s' (u, 1) * h) = V.sumPeriod μ Y g' h := by
  borelize F
  have hF : Continuous fun g ↦ Y (adelicUnitaryGroup.sumHom E s s' (g, g') * h) :=
    hY.comp (adelicUnitaryGroup.continuous_sumHom_mul_const g' h)
  have hF_inv (γ : V.rationalPoints) (g : adelicUnitaryGroup E s) :
      Y (adelicUnitaryGroup.sumHom E s s' (γ * g, g') * h) =
        Y (adelicUnitaryGroup.sumHom E s s' (g, g') * h) := by
    have hγ : adelicUnitaryGroup.sumHom E s s' (γ, 1) ∈ (V.sum V').rationalPoints :=
      V.map_sumHom_prod_rationalPoints_le V' ⟨(γ, 1), ⟨γ.property, one_mem _⟩, rfl⟩
    rw [← hY_inv _ hγ (adelicUnitaryGroup.sumHom E s s' (g, g') * h), ← mul_assoc, ← map_mul,
      Prod.mk_mul_mk, one_mul]
  rw [sumPeriod_apply, sumPeriod_apply,
    ← V.rationalPoints.integral_cutoffMeasure_mul_right u hF.measurable hF_inv]
  simp only [← mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_one]

/-- For a continuous function on `U(V ⊕ V′)(E) \ U(V ⊕ V′)(𝔸)`, the period over the first summand at
`h` depends only on the right block of columns of `h⁻¹`, that is, on the image under `h⁻¹` of the
standard frame of the second summand. -/
theorem sumPeriod_eq_of_toCols₂_eq (hY : Continuous Y)
    (hY_inv : ∀ γ ∈ (V.sum V').rationalPoints, ∀ h, Y (γ * h) = Y h)
    (g' : adelicUnitaryGroup E s') {a b : adelicUnitaryGroup E (Sum.elim s s')}
    (hab : (adelicUnitaryGroup.toAdeleMatrix E _ a⁻¹).toCols₂ =
      (adelicUnitaryGroup.toAdeleMatrix E _ b⁻¹).toCols₂) :
    V.sumPeriod μ Y g' a = V.sumPeriod μ Y g' b := by
  obtain ⟨u, hu⟩ :=
    (adelicUnitaryGroup.toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom _ _).1 hab
  rw [← V.sumPeriod_sumHom_mul V' hY hY_inv g' u b, ← hu, inv_inv, inv_mul_cancel_right]

end Period

section Stages

variable {V : FramedHermitianSpace E s} {V' : FramedHermitianSpace E s'}
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E (Sum.elim s s'))]
  [BorelSpace (adelicUnitaryGroup E (Sum.elim s s'))] {μ : Measure (adelicUnitaryGroup E s)}
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ν : Measure (adelicUnitaryGroup E (Sum.elim s s'))) [ν.IsHaarMeasure]

/-- **Integrating first over the first summand.** Let `w` be left invariant under the elements
`diag(u, 1)`, `u ∈ G(s)`, and `Y` left invariant under the rational points of `V ⊕ V′`. If `w Y` is
integrable over `Stab(ξ)(E) \ G(Sum.elim s s′)`, where `ξ` is the standard frame of `V′`, then
its integral there is the integral over `G(s) \ G(Sum.elim s s′)` of `w` times the period of `Y`
over the first summand. -/
theorem integral_mul_cutoffMeasure_rationalFrameStabilizer_eq
    {w Y : adelicUnitaryGroup E (Sum.elim s s') → ℂ} (hw : Measurable w) (hY : Measurable Y)
    (hw_inv : ∀ u h, w (adelicUnitaryGroup.sumHom E s s' (u, 1) * h) = w h)
    (hY_inv : ∀ γ ∈ (V.sum V').rationalPoints, ∀ h, Y (γ * h) = Y h)
    (h_int : Integrable (fun h ↦ w h * Y h)
      (((V.sum V').rationalFrameStabilizer (fromRows 0 1 : Matrix (ι ⊕ κ) κ E)).cutoffMeasure ν)) :
    let i := (adelicUnitaryGroup.sumHom E s s').comp (MonoidHom.inl _ _)
    Integrable (fun h ↦ w h * V.sumPeriod μ Y 1 h) (ν.cosetMeasure μ i) ∧
      ∫ h, w h * Y h ∂((V.sum V').rationalFrameStabilizer
          (fromRows 0 1 : Matrix (ι ⊕ κ) κ E)).cutoffMeasure ν =
        ∫ h, w h * V.sumPeriod μ Y 1 h ∂ν.cosetMeasure μ i := by
  intro i
  have hF_inv : ∀ γ ∈ V.rationalPoints.map i, ∀ h, w (γ * h) * Y (γ * h) = w h * Y h := by
    intro γ hγ h
    rw [hY_inv γ ((V.sum V').rationalFrameStabilizer_le_rationalPoints _
      (V.rationalFrameStabilizer_fromRows_zero_one V' ▸ hγ))]
    obtain ⟨u, -, rfl⟩ := hγ
    exact congrArg (· * Y h) (hw_inv u h)
  rw [rationalFrameStabilizer_fromRows_zero_one] at h_int ⊢
  have h := V.rationalPoints.integral_cutoffMeasure_eq_integral_cosetMeasure ν μ
    adelicUnitaryGroup.isClosedEmbedding_sumHom_comp_inl (hw.mul hY) hF_inv h_int
  simpa only [Pi.mul_apply, MonoidHom.comp_apply, MonoidHom.inl_apply, hw_inv,
    integral_const_mul, ← sumPeriod_apply] using h

end Stages

end FramedHermitianSpace

end TauCeti
