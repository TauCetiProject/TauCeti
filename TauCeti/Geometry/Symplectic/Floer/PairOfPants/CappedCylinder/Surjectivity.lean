/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity

/-!
# Solutions converging to a broken configuration at the output end of the capped pair of pants

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives a
Floer datum on the standard cylinder with components
`K_s = TauCeti.Floer.cappedCylinderComponent Hb L 1` and
`K_t = TauCeti.Floer.cappedCylinderComponent Hb L Complex.I`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`), which is `H_∞(t) dt` for
`s ≤ -3`. These are the data of the capping family at `1`, whose counts compare the product with
the unit to continuation maps. Its one-dimensional moduli spaces break at the output end, where a
Floer cylinder of `H_∞` splits off at `-∞`.

Let `u` be a Floer cylinder of the datum `H_∞(t) dt` and almost complex structures `J_∞(t)`,
converging to a one-periodic orbit `x` of `H_∞` as `s → +∞`, and `v` a solution of the capped
datum with almost complex structures `J(s, t)` equal to `J_∞(t)` for large `-s`, converging to `x`
as `s → -∞`, both regular. Gluing them produces, for every large gluing parameter `R`, solutions of
the capped data translated by `-R` near the pre-glued map `w_R` (`TauCeti.Floer.preglue`), and near
`w_R` solutions are determined by their components in the kernel of the linearized operator
`D_{w_R}` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Gluing`). This file
proves the converse: solutions of the translated capped data converging to the broken configuration
`(u, v)` are eventually in the image of the gluing construction.

Let `w_k` be `C²` cylinders of period one in `t` solving the Floer equation of the capped data
translated by `-R_k`, `R_k → ∞`, whose translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in
`C¹`, locally uniformly, and which are exponentially close in `C¹` to the stationary cylinder over
`x` on the neck and to those over the outer orbits `x₋` of `u` and `x₊` of `v` beyond the neck.
Then the classes `ξ_k` of the jets of `w_k - w_{R_k}` in `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, and
their kernel components tend to zero, and `ξ_k` is the only weak solution in the ball of radius
`r` of the gluing theorem with its kernel component
(`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_cappedCylinderComponent`,
in the namespace `TauCeti.SymplecticForm`). So for every large `k`, `w_k` is the solution near
`w_{R_k}` determined by a small element of the kernel of `D_{w_{R_k}}`.

This is an instance of the surjectivity of gluing a Floer cylinder to the negative end of
domain-dependent data, `TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`, for the capped
data, which are smooth jointly in the cylinder point and the target point for
neck lengths `L > 4` (`TauCeti.Floer.contDiff_uncurry_cappedCylinderComponent`) and cylindrical
for `s ≤ -3` (`TauCeti.Floer.eventually_cappedCylinderComponent_eq`). The bounds in the target
point on `J` and on the derivatives of `J` and of the zeroth-order term of the capped data are
hypotheses, as for the gluing theorems. The neck and end bounds on `w_k` are assumed, as in the
general theorem. The input end of the cylinder and the transfer to a closed symplectic manifold are
not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev ThricePuncturedSphere.Puncture
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Hb : ThricePuncturedSphere.Puncture → ℝ → V → ℝ} {L : ℝ}
  {Jm : ℝ → V → V →L[ℝ] V} {J : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V}
  {C κ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Solutions converging to a broken configuration at the output end of the pair of pants capped
at `1` are glued solutions.** Let `2 < p < ∞`, the Hamiltonians `Hb` be `C²` and of period one in
`t`, the neck length `L > 4`, `J_∞` a family of endomorphisms of period one, and `x` a one-periodic
orbit of `H_∞`. Let `u` be a `C²` Floer cylinder of the datum `H_∞(t) dt` and `J_∞(t)`, and `v` a
`C²` solution of the capped datum on the cylinder with endomorphisms `J(s, t)`, jointly `C¹` and
equal to `J_∞(t)` for large `-s`, both of period one in `t`. Suppose that `u` and `v` converge to
`x` in `C¹` at the rate `e^{-κ |s|}`, `u` as `s → +∞` and `v` as `s → -∞`, and to orbits `x₋` and
`x₊` at their other ends, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`, `Q_v`. Suppose
that `J` is bounded, with derivatives in the target point of `J` and of the zeroth-order term of
the capped data that are bounded and Lipschitz. Let `R_k → ∞` and `w_k` be `C²` cylinders of
period one in `t` solving the Floer equation of the capped data translated by `-R_k`, whose
translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally uniformly, within
`C e^{-κ (R_k - |s|)}` in `C¹` of the stationary cylinder over `x` on the neck `|s| ≤ R_k - ρ` and
within `C e^{-κ (|s| - R_k)}` of those over `x₋` and `x₊` beyond `∓(R_k + ρ)`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` of the
translated capped data along the pre-glued map, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The class
`ξ ∈ W^{1,p}(ℝ × S¹, V)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` is a weak solution of the Floer
equation, and `ξ` is the only weak solution of norm at most `r` with that kernel component. -/
theorem
  exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_cappedCylinderComponent
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {xm xp : ℝ → V} {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {ρ : ℝ} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hL : 4 < L) (hJmp : Periodic Jm 1)
    (hJs : ContDiff ℝ 1 (uncurry J)) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * Real.exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * Real.exp (-(κ * s)))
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
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z - (R k, 0)))
      (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R k, 0)))
      (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R k, 0))) (w k) z = 0)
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
      (ω.floerSobolevOperator p (fun z ↦ J (z - (R k, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R k, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R k, 0)))
          (preglue x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (fun z ↦ J (z - (R k, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R k, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R k, 0)))
            (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (cappedCylinderComponent Hb L 1 (z - (R k, 0)))
                (preglue x u v (R k) z + continuousValue p ξ z) +
            J (z - (R k, 0)) (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (cappedCylinderComponent Hb L Complex.I (z - (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (cappedCylinderComponent Hb L 1 (z - (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p η z) +
              J (z - (R k, 0)) (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (cappedCylinderComponent Hb L Complex.I (z - (R k, 0)))
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (fun z ↦ J (z - (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R k, 0)))
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (fun z ↦ J (z - (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R k, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R k, 0)))
              (preglue x u v (R k)) ξ) →
          η = ξ :=
  ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub hp hpt hJmp
    (hHb inf) hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hum hvxp hJs
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I)
    (eventually_cappedCylinderComponent_eq (hHb inf) (by linarith) hJm) huF hvF hQu hQv huB hvB
    hJC hJ' hJ'K hJ'L hG' hG'K hG'L hR hw hwper hwF hwu hdwu hwv hdwv hwx hwm hwp

end TauCeti.SymplecticForm
