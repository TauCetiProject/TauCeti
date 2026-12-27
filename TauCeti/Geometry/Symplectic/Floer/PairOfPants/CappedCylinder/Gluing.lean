/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing

/-!
# Glued solutions at the output end of the pair of pants capped at `1`

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives a
Floer datum on the standard cylinder with components
`K_s = TauCeti.Floer.cappedCylinderComponent Hb L 1` and
`K_t = TauCeti.Floer.cappedCylinderComponent Hb L Complex.I`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`), which is `H_∞(t) dt` for
`s ≤ -3`. These are the data of the capping family at `1`, whose counts compare the product with
the unit to continuation maps; its one-dimensional moduli spaces break at the output end, where a
Floer cylinder of `H_∞` splits off at `-∞`. The linear part of gluing such a broken configuration
back, uniformly bounded right inverses along the pre-glued maps, is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Pregluing`. This file proves the
nonlinear part.

Let `u` be a Floer cylinder of the datum `H_∞(t) dt` and almost complex structures `J_∞(t)`,
converging to a one-periodic orbit `x` of `H_∞` as `s → +∞`, and `v` a solution of the capped
datum with almost complex structures `J(s, t)` equal to `J_∞(t)` for large `-s`, converging to `x`
as `s → -∞`, both in `C¹` at the rate `e^{-κ |s|}`. Suppose that `u` and `v` are regular: their
linearized operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)`, `2 < p < ∞`, have bounded
right inverses `Q_u` and `Q_v`. For a gluing parameter `R` the pre-glued map `w_R`
(`TauCeti.Floer.preglue`) is an approximate solution of the capped data translated by `-R`.

* **Existence** (`exists_eventually_exists_floerOperator_eq_zero_preglue_cappedCylinderComponent`,
  in the namespace `TauCeti.SymplecticForm`): for `C^(ℓ+1)` Hamiltonians and `C^ℓ` structures,
  there is `C'` such that for every large `R` a `C^ℓ` cylinder of period one in `t` solves the
  Floer equation of the translated capped data everywhere, within `C' e^{-κ R}` of `w_R`.
* **Transversality** (`TauCeti.SymplecticForm.`
  `exists_eventually_rightInverse_fderiv_floerSection_preglue_cappedCylinderComponent`):
  there is `r > 0`, independent of `R`, such that the derivative of the Floer section of the
  translated capped data around `w_R` has a right inverse of norm at most `16 (‖Q_u‖ + ‖Q_v‖)` at
  every point of the ball of radius `r` of `W^{1,p}`, and some correction `ξ` with `w_R + ξ` a weak
  solution lies in that ball.
* **Local uniqueness** (`TauCeti.SymplecticForm.`
  `exists_eventually_rightInverse_eq_of_floerOperator_eq_zero_preglue_cappedCylinderComponent`):
  two cylinders of period one in `t` solving the Floer equation of the translated capped data,
  within `r` of `w_R` in `W^{1,p}` and with equal components in the kernel of `D_{w_R}`, are
  equal.

All three are instances of the gluing theorems for a Floer cylinder at the negative end of
domain-dependent data in `TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing`,
such as `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub`,
for the capped data, which are smooth jointly in the cylinder point and the target point for
neck lengths `L > 4` (`TauCeti.Floer.contDiff_uncurry_cappedCylinderComponent`), of period one in
`t` (`TauCeti.Floer.periodic_cappedCylinderComponent`) and cylindrical for `s ≤ -3`
(`TauCeti.Floer.eventually_cappedCylinderComponent_eq`). The bounds in the target point
on `J` and on the derivatives of `J` and of the zeroth-order term of the capped data are
hypotheses, as for the general theorems. The surjectivity of the gluing map is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Surjectivity`. The input end of the
cylinder and the transfer to a closed symplectic manifold are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev ThricePuncturedSphere.Puncture
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Hb : ThricePuncturedSphere.Puncture → ℝ → V → ℝ} {L : ℝ}
  {Jm : ℝ → V → V →L[ℝ] V} {J : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V}
  {C κ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Gluing a Floer cylinder to the output end of the pair of pants capped at `1`.** Let
`2 < p < ∞` and `1 ≤ ℓ`. Let the Hamiltonians `Hb` be `C^(ℓ+1)` and of period one in `t`, the neck
length `L > 4`, and `x` a one-periodic orbit of `H_∞`. Let `u` be a Floer cylinder of the datum
`H_∞(t) dt` and `J_∞(t)`, and `v` a solution of the capped datum on the cylinder with almost
complex structures `J(s, t)`, jointly `C^ℓ`, of period one in `t` and equal to `J_∞(t)` for large
`-s`. Suppose that `u` and `v` are `C^ℓ` and of
period one in `t`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as
`s → -∞`, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses. Suppose that `J` is
bounded, with derivatives in the target point of `J` and of the zeroth-order term of the capped
data that are bounded and Lipschitz. Then there is `C'` such that for every large `R` there is a
`C^ℓ` cylinder of period one in `t` solving the Floer equation of the capped data translated by
`-R` everywhere, within `C' e^{-κ R}` of the pre-glued map `w_R` at every point. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_cappedCylinderComponent
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ (ℓ + 1) (uncurry (Hb r)))
    (hL : 4 < L) (hJs : ContDiff ℝ ℓ (uncurry J)) (hJp : ∀ s t, J (s, t + 1) = J (s, t))
    (hJ2 : ∀ z y, J z y * J z y = -1) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _)
    {C₀ : ℝ} {K M LG N : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (fun z ↦ J (z - (R, 0)))
        (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
        (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0))) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) :=
  ω.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub hp hpt hℓ hx hxp hu hv hup hvp
    hκ hux hdux hvx hdvx huB hvB
    (eventually_cappedCylinderComponent_eq (hHb inf) (by linarith) hJm) huF hvF hQu hQv hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (fun s t ↦ ⟨hJp s t, periodic_cappedCylinderComponent Hb L 1 s t,
      periodic_cappedCylinderComponent Hb L Complex.I s t⟩)
    hJ2 hJC hJ' hJ'K hJ'L hG' hG'K hG'L

/-- **The glued solutions at the output end of the pair of pants capped at `1` are transversal.**
Let `2 < p < ∞`, the Hamiltonians `Hb` be `C²` and of period one in `t`, the neck length `L > 4`,
`J_∞` a family of endomorphisms of period one, and `x` a one-periodic orbit of `H_∞`. Let `u`
be a Floer cylinder of the datum `H_∞(t) dt` and `J_∞(t)`, and `v` a solution of the capped datum
on the cylinder with endomorphisms `J(s, t)`, jointly `C¹` and equal to `J_∞(t)` for large `-s`.
Suppose that `u` and `v` are `C¹`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as
`s → +∞` and `v` as `s → -∞`, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`, `Q_v`. Suppose
that `J` is bounded, with derivatives in the target point of `J` and of the zeroth-order term of
the capped data that are bounded and Lipschitz. Then there are `C'` and `r > 0` such that for
every large `R`, for the Floer section `S_R` of the capped data translated by `-R` around the
pre-glued map `w_R`:

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation of the translated capped data. -/
theorem exists_eventually_rightInverse_fderiv_floerSection_preglue_cappedCylinderComponent
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hL : 4 < L) (hJmp : Periodic Jm 1)
    (hJs : ContDiff ℝ 1 (uncurry J))
    (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _)
    {C₀ : ℝ} {K M LG N : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z)) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ J (z - (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
              (preglue x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (cappedCylinderComponent Hb L 1 (z - (R, 0)))
                (preglue x u v R z + continuousValue p ξ z) +
            J (z - (R, 0)) (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
                  (preglue x u v R z + continuousValue p ξ z)) =
            0 :=
  ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub hp
    hpt hJmp (hHb inf) hx hxp hu hv hκ hux hdux hvx hdvx hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (eventually_cappedCylinderComponent_eq (hHb inf) (by linarith) hJm) huF hvF hQu hQv huB hvB
    hJC hJ' hJ'K hJ'L hG' hG'K hG'L

/-- **Classical solutions near the glued solutions at the output end of the pair of pants capped at
`1` are determined by their kernel components.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_rightInverse_fderiv_floerSection_preglue_cappedCylinderComponent`,
with `u` and `v` of period one in `t`, there is `r > 0` such that for every large gluing parameter
`R` the linearized operator `D_{w_R}` of the capped data translated by `-R` along the pre-glued map
`w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let
`u₁` and `u₂` be differentiable cylinders of period one in `t` solving the Floer equation of the
translated capped data on the strip, and let `ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of
`u₁ - w_R` and `u₂ - w_R` almost everywhere, with `‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components
`ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then `u₁ = u₂`. -/
theorem exists_eventually_rightInverse_eq_of_floerOperator_eq_zero_preglue_cappedCylinderComponent
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hL : 4 < L) (hJmp : Periodic Jm 1)
    (hJs : ContDiff ℝ 1 (uncurry J))
    (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _)
    {C₀ : ℝ} {K M LG N : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0))) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0))) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun z ↦ J (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
            (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun z ↦ J (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
            (preglue x u v R) ξ₂) →
        u₁ = u₂ :=
  ω.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_sub hp hpt
    hJmp (hHb inf) hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (eventually_cappedCylinderComponent_eq (hHb inf) (by linarith) hJm) huF hvF hQu hQv huB hvB
    hJC hJ' hJ'K hJ'L hG' hG'K hG'L

end TauCeti.SymplecticForm
