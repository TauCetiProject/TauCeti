/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic

/-!
# Gluing a Floer cylinder to the output end of the pair of pants capped at `1`

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L ≥ 2`, gives a
Floer datum on the standard cylinder with components
`K_s = TauCeti.Floer.cappedCylinderComponent Hb L 1` and
`K_t = TauCeti.Floer.cappedCylinderComponent Hb L Complex.I`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`), which is `H_∞(t) dt` for `s ≤ -3`.
These are the data of the capping families that prove the unit property of the pair-of-pants
product. Their one-dimensional moduli spaces break at the output end: a Floer cylinder of `H_∞`
breaks off at `-∞`.

This file proves the linear part of gluing such a broken configuration back. Let `u` be a map of
the cylinder converging in `C¹` to a one-periodic orbit `x` of `H_∞` at `+∞`, with the cylindrical
datum `H_∞(t) dt` and almost complex structures `J_∞(t)`, and let `v` be a map converging to `x` at
`-∞`, with the capped datum and almost complex structures `J(s, t)` equal to `J_∞(t)` for large
`-s`. For every large `R` the pre-glued map `w_R` (`TauCeti.Floer.preglue`) carries the capped data
translated by `-R`.

* If the realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` have bounded
  right inverses `Q_u` and `Q_v`, then for every large `R` so does the realization along `w_R`,
  with norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue_cappedCylinderComponent`, in the
  namespace `TauCeti.SymplecticForm`).
* For a finite exponent `q`, if `D_u` and `D_v` are Fredholm, then for every large `R` so is the
  realization along `w_R`, with index `ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerSobolevOperator_preglue_cappedCylinderComponent`, in the
  namespace `TauCeti.SymplecticForm`).

Both are instances of the linear gluing theorems for domain-dependent data,
`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub` and
`TauCeti.SymplecticForm.eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_sub`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Filter Function ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev ThricePuncturedSphere.Puncture
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Hb : ThricePuncturedSphere.Puncture → ℝ → V → ℝ} {L : ℝ}
  {Jm : ℝ → V → V →L[ℝ] V} {J : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V}

omit [FiniteDimensional ℝ V] in
/-- For large `-s`, the capped data on the cylinder are the cylindrical data `(J_∞, 0, H_∞)`, when
the endomorphisms `J(s, t)` are `J_∞(t)` for large `-s`. -/
theorem eventually_cappedCylinderComponent_eq (hHb : Periodic (Hb inf) 1) (hL : 2 ≤ L)
    (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t) :
    ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t ∧ cappedCylinderComponent Hb L 1 (s, t) = 0 ∧
      cappedCylinderComponent Hb L Complex.I (s, t) = Hb inf t := by
  filter_upwards [hJm, eventually_le_atBot (-3)] with s hs hs₃ t
  refine ⟨hs t, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
    simp [cappedCylinderComponent_of_le_neg_three hHb hL (z := (s, t)) hs₃]

/-- **Uniformly bounded right inverses along a Floer cylinder glued to the output end of the
capped pair of pants.** Let `u` be a `C¹` map of the cylinder converging in `C¹` to a one-periodic
orbit `x` of `H_∞` at `+∞`, with the datum `H_∞(t) dt` and endomorphisms `J_∞(t)`, and `v` a `C¹`
map converging in `C¹` to `x` at `-∞`, with the capped datum of neck length `L ≥ 2` and
endomorphisms `J(s, t)` equal to `J_∞(t)` for large `-s`. If the realizations `D_u` and `D_v` from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` have bounded linear right inverses `Q_u` and `Q_v`, then
for every large `R` the realization along the pre-glued map `w_R`, for the capped data translated
by `-R`, has a bounded linear right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_cappedCylinderComponent
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hHb : Periodic (Hb inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb inf))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u).comp
      Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0))) (preglue x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) :=
  ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub hJs hHs hJp hHb hx hxp hu
    hv hux hdux hvx hdvx (eventually_cappedCylinderComponent_eq hHb hL hJm) hQu hQv

/-- **The index of a Floer cylinder glued to the output end of the capped pair of pants is
additive.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_cappedCylinderComponent` on `u` and
`v`, if the coefficients of the linearized operators along `u` and `v` are essentially
bounded and their realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`, for a
finite exponent `1 ≤ q`, are Fredholm, then for every large `R` the realization along the pre-glued
map `w_R`, for the capped data translated by `-R`, is Fredholm of index `ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue_cappedCylinderComponent
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb inf))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v) ∞ stripMeasure)
    (hDu : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
      u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
          (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
            (preglue x u v R)).index =
          (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
              u).index +
            (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
              (cappedCylinderComponent Hb L Complex.I) v).index :=
  ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_sub hq hJs hHs hJp hHb hx
    hxp hu hv hux hdux hvx hdvx (eventually_cappedCylinderComponent_eq hHb hL hJm) hMu hMv hDu hDv

end TauCeti.SymplecticForm
