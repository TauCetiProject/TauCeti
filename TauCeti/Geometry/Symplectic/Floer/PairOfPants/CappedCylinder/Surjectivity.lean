/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Surjectivity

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
general theorem.

**Without assumed neck and end bounds.** The capped data are also cylindrical for `s ≥ 2`, where
they are `H_0(t) dt` (`TauCeti.Floer.cappedCylinderComponent_of_two_le`). So when the structures
`J(s, t)` are almost complex structures `J_∞(t)` for `s ≤ -S₀` and `J_0(t)` for `s ≥ S₀`, the
solutions `w_k` solve the Floer equations of `H_∞(t) dt` and of `H_0(t) dt` beyond their necks, and
the neck and end bounds follow from the convergence of `w_k` and of the actions of its loops at the
ends, with loops in a compact set where the structures are tame and the orbits of `H_∞` and `H_0`
nondegenerate (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_cappedCylinder_of_tendsto`,
an instance of
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub_of_tendsto`).

The input end of the cylinder and the transfer to a closed symplectic manifold are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev ThricePuncturedSphere.Puncture
open StripSobolev (stripMeasure jet)

section RightInverse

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

end RightInverse

section Convergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Capped pairs of pants converging to a broken configuration at the output end are glued
solutions, without assumed neck and end bounds.** Let `2 < p < ∞`, the Hamiltonians `Hb` be `C²`
and of period one in `t`, with `H_∞` and `H_0` of class `C³`, and the neck length `L > 4`. Let
`J_∞`, `J_0` be families of almost complex structures of period one, `C²` on open sets
`W_∞, W_0 ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, such that the suspensions of the
Hamiltonian vector fields of `H_∞` and `H_0` are globally Lipschitz and every one-periodic orbit of
`H_∞` or of `H_0` in `K` is nondegenerate. Let the endomorphisms `J(s, t)` be jointly `C¹`, equal
to `J_∞(t)` for `s ≤ -S₀` and to `J_0(t)` for `s ≥ S₀`, for some `S₀ ≥ 3`, bounded, with
derivatives in the target point of `J` and of the zeroth-order term of the capped data that are
bounded and Lipschitz.

Let `u` be a `C²` Floer cylinder of `H_∞(t) dt` and `J_∞(t)`, and `v` a `C²` solution of the capped
datum with endomorphisms `J`, both of period one in `t`, regular, with bounded `t`-derivatives. Let
`x`, `x₋` be one-periodic orbits of `H_∞` and `x₊` one of `H_0`, all in `K`, such that in `C¹` at
the rate `e^{-κ |s|}`, `u` converges to `x` as `s → +∞` and to `x₋` as `s → -∞`, and `v` to `x` as
`s → -∞` and to `x₊` as `s → +∞`. Let `R_k → ∞` and `w_k` be `C³` cylinders of period one in `t`
solving the Floer equation of the capped data translated by `-R_k`, with loops in `K` for
`s < R_k - S₀` and for `s > R_k + S₀`, such that the translates `w_k(s ∓ R_k, t)` converge to `u`
and to `v` in `C¹`, locally uniformly, and for all large `k` the actions of the loops of `w_k` tend
to `A_{H_∞}(x₋)` as `s → -∞` and to `A_{H_0}(x₊)` as `s → ∞`.

Then the conclusion of
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_cappedCylinderComponent`
holds: there is `r > 0` such that for every `ε > 0` and every large `k`, `w_k` is `w_{R_k} + ξ` for
the solution `ξ` of norm at most `ε` determined by its kernel component, of norm at most `ε`, for
some right inverse of `D_{w_{R_k}}` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The neck and end bounds on
`w_k` that the theorem cited assumes follow here from the convergence of `w_k` and of its end
actions, since the capped data are `H_∞(t) dt` for `s ≤ -3` and `H_0(t) dt` for `s ≥ 2`
(`TauCeti.Floer.cappedCylinderComponent_of_le_neg_three`,
`TauCeti.Floer.cappedCylinderComponent_of_two_le`). This is
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub_of_tendsto` for
the capped data. -/
theorem
  exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_cappedCylinder_of_tendsto
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {K : Set V}
    {Hb : ThricePuncturedSphere.Puncture → ℝ → V → ℝ} {L : ℝ} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) (hHinf : ContDiff ℝ 3 (uncurry (Hb inf)))
    (hHzero : ContDiff ℝ 3 (uncurry (Hb zero))) (hL : 4 < L)
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)} (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    {Λm : ℝ≥0} (hLm : LipschitzWith Λm (ω.timeDependentHamiltonianSuspension (Hb inf)))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hb inf t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (Hb inf) hLm 0 1) (y 0))
    (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    {Λp : ℝ≥0} (hLp : LipschitzWith Λp (ω.timeDependentHamiltonianSuspension (Hb zero)))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hb zero t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (Hb zero) hLp 0 1) (y 0))
    (hK : IsCompact K) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hb inf t) (xm t)) t)
    (hxmper : Periodic xm 1) (hxmK : ∀ t, xm t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hb zero t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (xm t))‖ ≤
        C * Real.exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (xp t))‖ ≤
        C * Real.exp (-(κ * s)))
    {J : ℝ × ℝ → V → V →L[ℝ] V} {S₀ : ℝ} (hS₀ : 3 ≤ S₀) (hJs : ContDiff ℝ 1 (uncurry J))
    (hJJm : ∀ z : ℝ × ℝ, z.1 ≤ -S₀ → J z = fun y ↦ (Jm z.2 y).toLinearMap.toContinuousLinearMap)
    (hJJp : ∀ z : ℝ × ℝ, S₀ ≤ z.1 → J z = fun y ↦ (Jp z.2 y).toLinearMap.toContinuousLinearMap)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator
      (fun z y ↦ (Jm z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun z ↦ Hb inf z.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun z y ↦ (Jm z.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ Hb inf z.2) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {M₁ M₂ N₁ N₂ : ℝ≥0} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJC : ∀ z y, ‖J z y‖ ≤ C₀)
    (hJ' : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ M₁)
    (hJ'L : ∀ z, LipschitzWith M₂ (J' z))
    (hG' : ∀ z y, HasFDerivAt (ω.floerZerothOrder J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ N₁) (hG'L : ∀ z, LipschitzWith N₂ (G' z))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwKp : ∀ k, ∀ s ∈ Ioi (R k + S₀), ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ J (z - (R k, 0)))
      (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R k, 0)))
      (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R k, 0))) (w k) z = 0)
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (Hb inf) xm)))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ w k (s, t)))
      atTop (𝓝 (ω.hamiltonianAction (Hb zero) xp)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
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
          η = ξ := by
  -- The capped data are `H_∞(t) dt` for `s ≤ -3` and `H_0(t) dt` for `s ≥ 2`.
  have hL₂ : (2 : ℝ) ≤ L := by linarith
  refine
    ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub_of_tendsto
    hp hpt hHinf (hHb inf) hWm hJm hJmper hKWm hJmt hLm hndm hHzero (hHb zero) hWp hJp hJpper hKWp
    hJpt hLp hndp hK hx hxper hxK hxm hxmper hxmK hxp hxpper hxpK hu hv hup hvp hκ hux hvx hum
    hvxp hJs (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) huF hvF hQu hQv huB hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L hR hw hwper hwKm hwKp
    hwF hAwm hAwp hwu hdwu hwv hdwv
  · have h := cappedCylinderComponent_of_le_neg_three (hHb inf) hL₂ (z := z) (by linarith)
    exact ⟨hJJm z hz, funext fun y ↦ by simp [h], funext fun y ↦ by simp [h]⟩
  · have h := cappedCylinderComponent_of_two_le (hHb zero) hL₂ (z := z) (by linarith)
    exact ⟨hJJp z hz, funext fun y ↦ by simp [h], funext fun y ↦ by simp [h]⟩

end Convergence

end TauCeti.SymplecticForm
