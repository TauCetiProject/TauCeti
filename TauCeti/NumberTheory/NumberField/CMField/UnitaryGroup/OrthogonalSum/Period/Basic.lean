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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.RationalFrameStabilizer

/-!
# Periods over the first summand of an orthogonal sum

Let `V`, `V′` be hermitian spaces with adelic frames of signs `s`, `s′`, and `Y` a function on the
adelic unitary group `G(Sum.elim s s′)` of `V ⊕ V′`. Its period over the first summand is

  `h ↦ ∫ Y(diag(g, 1) h) dg`, with `g` over `U(V)(E) \ U(V)(𝔸)`;

at `h = diag(1, g′)` this is `∫ Y(diag(g, g′)) dg`. If `Y` is left invariant under the rational
points of `V`, the period does not change when `h` is multiplied on the left by `diag(u, 1)`. These
elements form the stabilizer of the standard frame of the second summand, so the period at `h`
depends only on the image of that frame under `h⁻¹`, the right block of columns of `h⁻¹`.

A pairing `P(g, h)` of `g ∈ G(s)` and `h ∈ G(Sum.elim s s′)` has, for a fixed `v ∈ G(s′)`, the
*diagonal period*

  `h ↦ ∫ P(g, diag(g, v) h) dg`, with `g` over `U(V)(E) \ U(V)(𝔸)`.

If `P` is invariant under the simultaneous left action of the rational points of `V` on its two
arguments, this integral does not change when the first argument is multiplied on the right by a
point `u` of `G(s)` and `diag(u, 1)` is inserted before `h` in the second. For a finite point `u`
and a real point `h` the two commute, so both arguments are then translated on the right.

## Main definitions

* `TauCeti.FramedHermitianSpace.sumPeriod`: the period over the first summand.

## Main results

* `TauCeti.FramedHermitianSpace.sumPeriod_sumHom_one_mk_mul`: the period at `diag(1, g′) h` is
  `∫ Y(diag(g, g′) h) dg`.
* `TauCeti.FramedHermitianSpace.continuous_sumPeriod`: the period of a bounded continuous function
  is continuous.
* `TauCeti.FramedHermitianSpace.integral_cutoffMeasure_prodMk_sumHom_mul_right`: simultaneous
  translation of the arguments of a jointly rational-invariant pairing preserves its diagonal
  period.
* `TauCeti.FramedHermitianSpace.integral_cutoffMeasure_prodMk_sumHom_mul_ofFinite`: finite
  translation can be applied to both arguments after the archimedean translate.
* `TauCeti.FramedHermitianSpace.sumPeriod_eq_of_toCols₂_eq`: the period at `h` depends only on the
  right block of columns of `h⁻¹`.
* `integral_mul_cutoffMeasure_rationalFrameStabilizer_eq_integral_mul_sumPeriod`, in the same
  namespace: an integral of `w Y` over the quotient by the rational stabilizer of the standard frame
  of `V′`, for a weight `w` left invariant under `G(s)`, is the integral of `w` times the period of
  `Y` over `G(s) \ G(Sum.elim s s′)`.

## Attribution

Adapted from `New.SiegelWeil.blockPeriod`, `New.SiegelWeil.continuous_blockPeriod`,
`New.SiegelWeil.blockPeriod_eq_of_movedFrame_eq` and the integration in stages in
`New.SiegelWeil.DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the spaces are definite standard spaces
and the period is over the second block; here the signs and the spaces are arbitrary.

The simultaneous translation identity follows `New.Data.diagonalPeriodForm_formRep` in
`New/Determinant/AuxiliaryForms/GridFirstColumns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh)
(Apache 2.0), where it is used with the two grids and an added line.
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
`V ⊕ V′`: the function `h ↦ ∫ Y(diag(g, 1) h) dg` of `h ∈ G(Sum.elim s s′)`, with `g` running over
`U(V)(E) \ U(V)(𝔸)`. At `h = diag(1, g′)` it is `∫ Y(diag(g, g′)) dg`. -/
def sumPeriod (V : FramedHermitianSpace E s) (μ : Measure (adelicUnitaryGroup E s))
    (Y : adelicUnitaryGroup E (Sum.elim s s') → F) (h : adelicUnitaryGroup E (Sum.elim s s')) : F :=
  ∫ g, Y (adelicUnitaryGroup.sumHom E s s' (g, 1) * h) ∂V.rationalPoints.cutoffMeasure μ

variable (V : FramedHermitianSpace E s) {μ : Measure (adelicUnitaryGroup E s)}
  {Y : adelicUnitaryGroup E (Sum.elim s s') → F}

/-- The period over the first summand is `h ↦ ∫ Y(diag(g, 1) h) dg`. -/
theorem sumPeriod_apply (h : adelicUnitaryGroup E (Sum.elim s s')) :
    V.sumPeriod μ Y h =
      ∫ g, Y (adelicUnitaryGroup.sumHom E s s' (g, 1) * h) ∂V.rationalPoints.cutoffMeasure μ :=
  (rfl)

/-- The period at `diag(1, g′) h` is the integral of `Y(diag(g, g′) h)`. -/
theorem sumPeriod_sumHom_one_mk_mul (g' : adelicUnitaryGroup E s')
    (h : adelicUnitaryGroup E (Sum.elim s s')) :
    V.sumPeriod μ Y (adelicUnitaryGroup.sumHom E s s' (1, g') * h) =
      ∫ g, Y (adelicUnitaryGroup.sumHom E s s' (g, g') * h) ∂V.rationalPoints.cutoffMeasure μ := by
  simp only [sumPeriod_apply, ← mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

variable [BorelSpace (adelicUnitaryGroup E s)]

/-- The period over the first summand of a bounded continuous function is continuous. -/
theorem continuous_sumPeriod [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hY : Continuous Y) {C : ℝ} (hC : ∀ h, ‖Y h‖ ≤ C) : Continuous (V.sumPeriod μ Y) := by
  simp only [funext (V.sumPeriod_apply (μ := μ) (Y := Y))]
  exact continuous_of_dominated
    (fun h ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun h ↦ .of_forall fun g ↦ hC _) (integrable_const C) (.of_forall fun g ↦ by fun_prop)

variable [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [MeasurableSpace F]
  [BorelSpace F]

open adelicUnitaryGroup in
/-- The diagonal period `∫ P(g, diag(g, v) h) dg` of a pairing `P` is preserved by translating both
arguments if the pairing is measurable
and invariant under the simultaneous left action of rational points along the integration slice.
On the second argument the embedded point is inserted before the fixed translate `h`. -/
theorem integral_cutoffMeasure_prodMk_sumHom_mul_right
    {P : adelicUnitaryGroup E s × adelicUnitaryGroup E (Sum.elim s s') → F}
    (u : adelicUnitaryGroup E s) (v : adelicUnitaryGroup E s')
    (h : adelicUnitaryGroup E (Sum.elim s s'))
    (hP : Measurable fun g : adelicUnitaryGroup E s ↦ P (g, sumHom E s s' (g, v) * h))
    (hP_inv : ∀ (γ : V.rationalPoints) (g : adelicUnitaryGroup E s),
      P (γ.val * g, sumHom E s s' (γ, 1) * (sumHom E s s' (g, v) * h)) =
        P (g, sumHom E s s' (g, v) * h)) :
    (∫ g, P (g * u, sumHom E s s' (g, v) * (sumHom E s s' (u, 1) * h))
        ∂V.rationalPoints.cutoffMeasure μ) =
      ∫ g, P (g, sumHom E s s' (g, v) * h) ∂V.rationalPoints.cutoffMeasure μ := by
  have h_inv (γ : V.rationalPoints) (g : adelicUnitaryGroup E s) :
      P (γ.val * g, sumHom E s s' (γ.val * g, v) * h) = P (g, sumHom E s s' (g, v) * h) := by
    simpa only [← mul_assoc, ← map_mul, Prod.mk_mul_mk, one_mul] using hP_inv γ g
  simpa only [← mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_one] using
    V.rationalPoints.integral_cutoffMeasure_mul_right u hP h_inv

open adelicUnitaryGroup in
/-- For a pairing measurable and jointly rational-invariant along the integration slice,
translating the two arguments by a finite point and its first-summand image preserves the diagonal
period at an archimedean translate, with the point `v` on the second summand held fixed. -/
theorem integral_cutoffMeasure_prodMk_sumHom_mul_ofFinite
    {P : adelicUnitaryGroup E s × adelicUnitaryGroup E (Sum.elim s s') → F}
    (u : finiteAdelicUnitaryGroup E ι) (v : adelicUnitaryGroup E s')
    (h : infiniteAdelicUnitaryGroup E (Sum.elim s s'))
    (hP : Measurable fun g : adelicUnitaryGroup E s ↦
      P (g, sumHom E s s' (g, v) * ofInfinite E _ h))
    (hP_inv : ∀ (γ : V.rationalPoints) (g : adelicUnitaryGroup E s),
      P (γ.val * g, sumHom E s s' (γ, 1) * (sumHom E s s' (g, v) * ofInfinite E _ h)) =
        P (g, sumHom E s s' (g, v) * ofInfinite E _ h)) :
    (∫ g, P (g * ofFinite E s u, sumHom E s s' (g, v) * ofInfinite E _ h *
        sumHom E s s' (ofFinite E s u, 1)) ∂V.rationalPoints.cutoffMeasure μ) =
      ∫ g, P (g, sumHom E s s' (g, v) * ofInfinite E _ h) ∂V.rationalPoints.cutoffMeasure μ := by
  have hu : sumHom E s s' (ofFinite E s u, 1) =
      ofFinite E _ (finiteAdelicUnitaryGroup.sumHom E ι κ (u, 1)) := by
    simpa only [map_one] using sumHom_ofFinite (s := s) (s' := s') u 1
  simpa only [hu, mul_assoc, ofInfinite_mul_ofFinite] using
    V.integral_cutoffMeasure_prodMk_sumHom_mul_right (ofFinite E s u) v (ofInfinite E _ h) hP
      hP_inv

variable [MeasurableSpace (adelicUnitaryGroup E (Sum.elim s s'))]
  [BorelSpace (adelicUnitaryGroup E (Sum.elim s s'))]

/-- If `Y` is left invariant under the rational points of the first summand, its period does not
change when the argument is multiplied on the left by `diag(u, 1)`. -/
theorem sumPeriod_sumHom_mk_one_mul (hY : Measurable Y)
    (hY_inv : ∀ γ ∈ V.rationalPoints, ∀ h, Y (adelicUnitaryGroup.sumHom E s s' (γ, 1) * h) = Y h)
    (u : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E (Sum.elim s s')) :
    V.sumPeriod μ Y (adelicUnitaryGroup.sumHom E s s' (u, 1) * h) = V.sumPeriod μ Y h := by
  simp only [sumPeriod_apply]
  exact V.integral_cutoffMeasure_prodMk_sumHom_mul_right (P := fun q ↦ Y q.2) u 1 h
    (hY.comp (Continuous.measurable (by fun_prop))) (fun γ _ ↦ hY_inv γ γ.property _)

/-- If `Y` is left invariant under the rational points of the first summand, its period at `h`
depends only on the right block of columns of `h⁻¹`, that is, on the image under `h⁻¹` of the
standard frame of the second summand. -/
theorem sumPeriod_eq_of_toCols₂_eq (hY : Measurable Y)
    (hY_inv : ∀ γ ∈ V.rationalPoints, ∀ h, Y (adelicUnitaryGroup.sumHom E s s' (γ, 1) * h) = Y h)
    {a b : adelicUnitaryGroup E (Sum.elim s s')}
    (hab : (adelicUnitaryGroup.toAdeleMatrix E _ a⁻¹).toCols₂ =
      (adelicUnitaryGroup.toAdeleMatrix E _ b⁻¹).toCols₂) :
    V.sumPeriod μ Y a = V.sumPeriod μ Y b := by
  obtain ⟨u, hu⟩ :=
    (adelicUnitaryGroup.toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom _ _).1 hab
  rw [← V.sumPeriod_sumHom_mk_one_mul hY hY_inv u b, ← hu, inv_inv, inv_mul_cancel_right]

end Period

section Stages

variable {V : FramedHermitianSpace E s} {V' : FramedHermitianSpace E s'}
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E (Sum.elim s s'))]
  [BorelSpace (adelicUnitaryGroup E (Sum.elim s s'))] {μ : Measure (adelicUnitaryGroup E s)}
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ν : Measure (adelicUnitaryGroup E (Sum.elim s s'))) [ν.IsHaarMeasure]

/-- **Integrating first over the first summand.** Let `Stab(ξ)(E)` be the rational stabilizer of
the standard frame `ξ` of `V′`. Let `w` be left invariant under the elements `diag(u, 1)`,
`u ∈ G(s)`, and `Y` left invariant under `Stab(ξ)(E)`. If `w Y` is integrable over
`Stab(ξ)(E) \ G(Sum.elim s s′)`, then its integral there is the integral over
`G(s) \ G(Sum.elim s s′)` of `w` times the period of `Y` over the first summand. -/
theorem integral_mul_cutoffMeasure_rationalFrameStabilizer_eq_integral_mul_sumPeriod
    {w Y : adelicUnitaryGroup E (Sum.elim s s') → ℂ} (hw : Measurable w) (hY : Measurable Y)
    (hw_inv : ∀ u h, w (adelicUnitaryGroup.sumHom E s s' (u, 1) * h) = w h)
    (hY_inv : ∀ γ ∈ (V.sum V').rationalFrameStabilizer (fromRows 0 1 : Matrix (ι ⊕ κ) κ E),
      ∀ h, Y (γ * h) = Y h)
    (h_int : Integrable (fun h ↦ w h * Y h)
      (((V.sum V').rationalFrameStabilizer (fromRows 0 1 : Matrix (ι ⊕ κ) κ E)).cutoffMeasure ν)) :
    Integrable (fun h ↦ w h * V.sumPeriod μ Y h)
        (ν.cosetMeasure μ ((adelicUnitaryGroup.sumHom E s s').comp (MonoidHom.inl _ _))) ∧
      ∫ h, w h * Y h ∂((V.sum V').rationalFrameStabilizer
          (fromRows 0 1 : Matrix (ι ⊕ κ) κ E)).cutoffMeasure ν =
        ∫ h, w h * V.sumPeriod μ Y h
          ∂ν.cosetMeasure μ ((adelicUnitaryGroup.sumHom E s s').comp (MonoidHom.inl _ _)) := by
  rw [rationalFrameStabilizer_fromRows_zero_one] at hY_inv h_int ⊢
  have hF_inv : ∀ γ ∈ V.rationalPoints.map ((adelicUnitaryGroup.sumHom E s s').comp
      (MonoidHom.inl _ _)), ∀ h, w (γ * h) * Y (γ * h) = w h * Y h := by
    intro γ hγ h
    rw [hY_inv γ hγ]
    obtain ⟨u, -, rfl⟩ := hγ
    exact congrArg (· * Y h) (hw_inv u h)
  have h := V.rationalPoints.integral_cutoffMeasure_eq_integral_cosetMeasure ν μ
    adelicUnitaryGroup.isClosedEmbedding_sumHom_comp_inl (hw.mul hY) hF_inv h_int
  simpa only [Pi.mul_apply, MonoidHom.comp_apply, MonoidHom.inl_apply, hw_inv,
    integral_const_mul, ← sumPeriod_apply] using h

end Stages

end FramedHermitianSpace

end TauCeti
