/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.PositiveEnd
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity

/-!
# Gluing a Floer cylinder to the input end of the pair of pants capped at `1`

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L ≥ 2`, gives a
Floer datum on the standard cylinder with components
`K_s = TauCeti.Floer.cappedCylinderComponent Hb L 1` and
`K_t = TauCeti.Floer.cappedCylinderComponent Hb L Complex.I`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`), which is `H_0(t) dt` for `s ≥ 2`
(`TauCeti.Floer.cappedCylinderComponent_of_two_le`) and `H_∞(t) dt` for `s ≤ -3`. These are the
data of the capping family at `1`, whose counts compare the product with the unit to continuation
maps. Its one-dimensional moduli spaces break at both ends of the cylinder. At the output end a
Floer cylinder of `H_∞` splits off at `-∞`; the linear part of gluing it back is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Pregluing`. This file treats the
input end, where a Floer cylinder of `H_0` splits off at `+∞`.

Let `u` be a solution of the capped datum with almost complex structures `J(s, t)` equal to
`J_0(t)` for large `s`, converging to a one-periodic orbit `x` of `H_0` as `s → +∞`, and `v` a
Floer cylinder of the datum `H_0(t) dt` and structures `J_0(t)`, converging to `x` as `s → -∞`.
For a gluing parameter `R` the pre-glued map `w_R` (`TauCeti.Floer.preglue`) is `u(s + R, t)` for
`s ≤ -1` and `v(s - R, t)` for `s ≥ 1`; it carries the capped data translated by `R`, which are
`H_0(t) dt` beyond the neck for large `R`.

* **Uniformly bounded right inverses**
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue_cappedCylinderComponent_comp_add`,
  in the namespace `TauCeti.SymplecticForm`): if the realizations `D_u` and `D_v` from
  `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` have bounded right inverses `Q_u` and `Q_v`, then for
  every large `R` so does the realization along `w_R`, with norm at most `8 (‖Q_u‖ + ‖Q_v‖)`.
* **Additivity of the index**
  (`eventually_isFredholm_and_index_floerSobolevOperator_preglue_cappedCylinderComponent_comp_add`,
  in the same namespace): for a finite exponent `q`, if `D_u` and `D_v` are Fredholm, then for
  every large `R` so is the realization along `w_R`, with index `ind D_u + ind D_v`.
* **Existence of glued solutions**
  (`exists_eventually_exists_floerOperator_eq_zero_preglue_cappedCylinderComponent_comp_add`, in the
  same namespace): if `u` and `v` are regular on `W^{1,p}`, `2 < p < ∞`, and converge to `x` in
  `C¹` at the rate `e^{-κ |s|}`, then for `C^(ℓ+1)` Hamiltonians, `C^ℓ` structures and `L > 4` there
  is `C'` such that for every large `R` a `C^ℓ` cylinder of period one in `t` solves the Floer
  equation of the capped data translated by `R` everywhere, within `C' e^{-κ R}` of `w_R`.
* **Transversality** (`TauCeti.SymplecticForm.`
  `exists_eventually_rightInverse_fderiv_floerSection_preglue_cappedCylinderComponent_comp_add`):
  for regular `u` and `v` on `W^{1,p}`, `2 < p < ∞`, there is `r > 0`, independent of `R`, such
  that the derivative of the Floer section of the capped data translated by `R` around `w_R` has a
  right inverse of norm at most `16 (‖Q_u‖ + ‖Q_v‖)` at every point of the ball of radius `r` of
  `W^{1,p}`, and some correction `ξ` with `w_R + ξ` a weak solution lies in that ball.
* **Local uniqueness** (`TauCeti.SymplecticForm.`
  `exists_eventually_rightInverse_eq_of_floerOperator_eq_zero_preglue_cappedCylinderComponent_comp_add`):
  two cylinders of period one in `t` solving the Floer equation of the translated capped data,
  within `r` of `w_R` in `W^{1,p}` and with equal components in the kernel of `D_{w_R}`, are
  equal.
* **Surjectivity of gluing**, in the same namespace:
  `exists_pos_forall_eventually_rightInverse_ae_eq_jet_sub_preglue_cappedCylinderComponent_comp_add`
  says that solutions `w_k` of the capped data translated by `R_k → ∞` whose translates
  `w_k(s ∓ R_k, t)` converge in `C¹` to `u` and to `v`, with the neck and end bounds of the general
  theorem, are eventually the solutions near `w_{R_k}` determined by small elements of the kernel
  of the linearized operator along `w_{R_k}`.

All six are instances of the gluing theorems for a Floer cylinder at the positive end of
domain-dependent data in the namespace `TauCeti.SymplecticForm`,
`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add`,
`eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_add`,
`exists_eventually_exists_floerOperator_eq_zero_preglue_comp_add`,
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_add`,
`exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_add` and
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_add`, for the
capped data, which are smooth jointly in the cylinder point and the target point for neck lengths
`L > 4` (`TauCeti.Floer.contDiff_uncurry_cappedCylinderComponent`) and of period one in `t`
(`TauCeti.Floer.periodic_cappedCylinderComponent`). The bounds in the target point on `J` and on
the derivatives of `J` and of the zeroth-order term of the capped data are hypotheses, as for the
general theorems, and the neck and end bounds on `w_k` are hypotheses of the surjectivity
theorem. The target is a symplectic vector space.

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
  {C κ : ℝ}

/-- **Uniformly bounded right inverses along a Floer cylinder glued to the input end of the capped
pair of pants.** Let `u` be a `C¹` map of the cylinder converging in `C¹` to a one-periodic orbit
`x` of `H_0` at `+∞`, with the capped datum of neck length `L ≥ 2` and endomorphisms `J(s, t)` equal
to `J_0(t)` for large `s`, and `v` a `C¹` map converging in `C¹` to `x` at `-∞`, with the datum
`H_0(t) dt` and endomorphisms `J_0(t)`. If the realizations `D_u` and `D_v` from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` have bounded linear right inverses `Q_u` and `Q_v`, then
for every large `R` the realization along the pre-glued map `w_R`, for the capped data translated
by `R`, has a bounded linear right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_cappedCylinderComponent_comp_add
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hHb : Periodic (Hb zero) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb zero))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0))) (preglue x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) :=
  ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add hJs hHs hJp hHb hx hxp hu
    hv hux hdux hvx hdvx (eventually_atTop_cappedCylinderComponent_eq hHb hL hJm) hQu hQv

/-- **The index of a Floer cylinder glued to the input end of the capped pair of pants is
additive.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_cappedCylinderComponent_comp_add` on
`u` and `v`, if the coefficients of the linearized operators along `u` and `v` are essentially
bounded and their realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`, for a
finite exponent `1 ≤ q`, are Fredholm, then for every large `R` the realization along the pre-glued
map `w_R`, for the capped data translated by `R`, is Fredholm of index `ind D_u + ind D_v`. -/
theorem
    eventually_isFredholm_and_index_floerSobolevOperator_preglue_cappedCylinderComponent_comp_add
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb zero) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb zero))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v) ∞
      stripMeasure)
    (hDu : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
          (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
            (preglue x u v R)).index =
          (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
              (cappedCylinderComponent Hb L Complex.I) u).index +
            (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
              v).index :=
  ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_add hq hJs hHs hJp hHb hx
    hxp hu hv hux hdux hvx hdvx (eventually_atTop_cappedCylinderComponent_eq hHb hL hJm) hMu hMv
    hDu hDv

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Gluing a Floer cylinder to the input end of the pair of pants capped at `1`.** Let
`2 < p < ∞` and `1 ≤ ℓ`. Let the Hamiltonians `Hb` be `C^(ℓ+1)` and of period one in `t`, the neck
length `L > 4`, and `x` a one-periodic orbit of `H_0`. Let `u` be a solution of the capped datum on
the cylinder with almost complex structures `J(s, t)`, jointly `C^ℓ`, of period one in `t` and
equal to `J_0(t)` for large `s`, and `v` a Floer cylinder of the datum `H_0(t) dt` and `J_0(t)`.
Suppose that `u` and `v` are `C^ℓ` and of period one in `t`, converge to `x` in `C¹` at the rate
`e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, have bounded `t`-derivatives, and that their
linearized operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses.
Suppose that `J` is bounded, with derivatives in the target point of `J` and of the zeroth-order
term of the capped data that are bounded and Lipschitz. Then there is `C'` such that for every
large `R` there is a `C^ℓ` cylinder of period one in `t` solving the Floer equation of the capped
data translated by `R` everywhere, within `C' e^{-κ R}` of the pre-glued map `w_R` at every
point. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue_cappedCylinderComponent_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ (ℓ + 1) (uncurry (Hb r)))
    (hL : 4 < L) (hJs : ContDiff ℝ ℓ (uncurry J)) (hJp : ∀ s t, J (s, t + 1) = J (s, t))
    (hJ2 : ∀ z y, J z y * J z y = -1) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _)
    {C₀ : ℝ} {K M LG N : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (fun z ↦ J (z + (R, 0)))
        (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
        (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0))) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) :=
  ω.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_add hp hpt hℓ hx hxp hu hv hup hvp
    hκ hux hdux hvx hdvx huB hvB
    (eventually_atTop_cappedCylinderComponent_eq (hHb zero) (by linarith) hJm) huF hvF hQu hQv hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (fun s t ↦ ⟨hJp s t, periodic_cappedCylinderComponent Hb L 1 s t,
      periodic_cappedCylinderComponent Hb L Complex.I s t⟩)
    hJ2 hJC hJ' hJ'K hJ'L hG' hG'K hG'L

/-- **The glued solutions at the input end of the pair of pants capped at `1` are transversal.**
Let `2 < p < ∞`, the Hamiltonians `Hb` be `C²` and of period one in `t`, the neck length `L > 4`,
`J_0` a family of endomorphisms of period one, and `x` a one-periodic orbit of `H_0`. Let `u` be a
solution of the capped datum on the cylinder with endomorphisms `J(s, t)`, jointly `C¹` and equal
to `J_0(t)` for large `s`, and `v` a Floer cylinder of the datum `H_0(t) dt` and `J_0(t)`. Suppose
that `u` and `v` are `C¹`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and
`v` as `s → -∞`, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`, `Q_v`. Suppose
that `J` is bounded, with derivatives in the target point of `J` and of the zeroth-order term of
the capped data that are bounded and Lipschitz. Then there are `C'` and `r > 0` such that for
every large `R`, for the Floer section `S_R` of the capped data translated by `R` around the
pre-glued map `w_R`:

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation of the translated capped data. -/
theorem
    exists_eventually_rightInverse_fderiv_floerSection_preglue_cappedCylinderComponent_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hL : 4 < L) (hJmp : Periodic Jm 1)
    (hJs : ContDiff ℝ 1 (uncurry J)) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _)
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
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ J (z + (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
              (preglue x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (cappedCylinderComponent Hb L 1 (z + (R, 0)))
                (preglue x u v R z + continuousValue p ξ z) +
            J (z + (R, 0)) (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
                  (preglue x u v R z + continuousValue p ξ z)) =
            0 :=
  ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_add hp
    hpt hJmp (hHb zero) hx hxp hu hv hκ hux hdux hvx hdvx hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (eventually_atTop_cappedCylinderComponent_eq (hHb zero) (by linarith) hJm) huF hvF hQu hQv
    huB hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L

/-- **Classical solutions near the glued solutions at the input end of the pair of pants capped at
`1` are determined by their kernel components.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_rightInverse_fderiv_floerSection_preglue_cappedCylinderComponent_comp_add`,
with `u` and `v` of period one in `t`, there is `r > 0` such that for every large gluing parameter
`R` the linearized operator `D_{w_R}` of the capped data translated by `R` along the pre-glued map
`w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let
`u₁` and `u₂` be differentiable cylinders of period one in `t` solving the Floer equation of the
translated capped data on the strip, and let `ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of
`u₁ - w_R` and `u₂ - w_R` almost everywhere, with `‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components
`ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then `u₁ = u₂`. -/
theorem
exists_eventually_rightInverse_eq_of_floerOperator_eq_zero_preglue_cappedCylinderComponent_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hL : 4 < L) (hJmp : Periodic Jm 1)
    (hJs : ContDiff ℝ 1 (uncurry J)) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _)
    {C₀ : ℝ} {K M LG N : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0))) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0))) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun z ↦ J (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
            (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun z ↦ J (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
            (preglue x u v R) ξ₂) →
        u₁ = u₂ :=
  ω.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_add hp hpt
    hJmp (hHb zero) hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (eventually_atTop_cappedCylinderComponent_eq (hHb zero) (by linarith) hJm) huF hvF hQu hQv
    huB hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L

/-- **Solutions converging to a broken configuration at the input end of the pair of pants capped
at `1` are glued solutions.** Let `2 < p < ∞`, the Hamiltonians `Hb` be `C²` and of period one in
`t`, the neck length `L > 4`, `J_0` a family of endomorphisms of period one, and `x` a one-periodic
orbit of `H_0`. Let `u` be a `C²` solution of the capped datum on the cylinder with endomorphisms
`J(s, t)`, jointly `C¹` and equal to `J_0(t)` for large `s`, and `v` a `C²` Floer cylinder of the
datum `H_0(t) dt` and `J_0(t)`, both of period one in `t`. Suppose that `u` and `v` converge to `x`
in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, and to orbits `x₋` and `x₊`
at their other ends, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`, `Q_v`. Suppose
that `J` is bounded, with derivatives in the target point of `J` and of the zeroth-order term of
the capped data that are bounded and Lipschitz. Let `R_k → ∞` and `w_k` be `C²` cylinders of
period one in `t` solving the Floer equation of the capped data translated by `R_k`, whose
translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally uniformly, within
`C e^{-κ (R_k - |s|)}` in `C¹` of the stationary cylinder over `x` on the neck `|s| ≤ R_k - ρ` and
within `C e^{-κ (|s| - R_k)}` of those over `x₋` and `x₊` beyond `∓(R_k + ρ)`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` of the
translated capped data along the pre-glued map, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The class
`ξ ∈ W^{1,p}(ℝ × S¹, V)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` is a weak solution of the Floer
equation, and `ξ` is the only weak solution of norm at most `r` with that kernel component. So for
every large `k`, `w_k` is the solution near `w_{R_k}` determined by a small element of the kernel
of `D_{w_{R_k}}`. -/
theorem
    exists_pos_forall_eventually_rightInverse_ae_eq_jet_sub_preglue_cappedCylinderComponent_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {xm xp : ℝ → V} {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {ρ : ℝ} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hL : 4 < L) (hJmp : Periodic Jm 1)
    (hJs : ContDiff ℝ 1 (uncurry J)) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * Real.exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * Real.exp (-(κ * s)))
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _)
    {C₀ : ℝ} {K M LG N : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z + (R k, 0)))
      (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R k, 0)))
      (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R k, 0))) (w k) z = 0)
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (hwx : ∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * Real.exp (-(κ * (R k - |s|))))
    (hwm : ∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤
        C * Real.exp (κ * (s + R k)))
    (hwp : ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C * Real.exp (-(κ * (s - R k)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ J (z + (R k, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R k, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R k, 0)))
          (preglue x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (fun z ↦ J (z + (R k, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R k, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R k, 0)))
            (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (cappedCylinderComponent Hb L 1 (z + (R k, 0)))
                (preglue x u v (R k) z + continuousValue p ξ z) +
            J (z + (R k, 0)) (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (cappedCylinderComponent Hb L Complex.I (z + (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (cappedCylinderComponent Hb L 1 (z + (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p η z) +
              J (z + (R k, 0)) (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (cappedCylinderComponent Hb L Complex.I (z + (R k, 0)))
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (fun z ↦ J (z + (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R k, 0)))
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (fun z ↦ J (z + (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R k, 0)))
              (preglue x u v (R k)) ξ) →
          η = ξ :=
  ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_add hp hpt hJmp
    (hHb zero) hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hum hvxp hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (eventually_atTop_cappedCylinderComponent_eq (hHb zero) (by linarith) hJm) huF hvF hQu hQv huB
    hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L hR hw hwper hwF hwu hdwu hwv hdwv hwx hwm hwp

end TauCeti.SymplecticForm
