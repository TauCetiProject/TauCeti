/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Transversality and local uniqueness at the ends of domain-dependent Floer data

Let `(V, ω)` be a finite-dimensional symplectic vector space, `J_t` a family of endomorphisms and
`H_t` a Hamiltonian, both of period one in `t`, and `x` a one-periodic orbit of `X_{H_t}`. Let
`D = (J_D, K_s^D, K_t^D)` be domain-dependent Floer data on the cylinder that are the cylindrical
data `(J_t, 0, H_t)` near one end, such as a continuation cylinder or the pair of pants capped at
one input by a PSS plane and read on the cylinder (`TauCeti.Floer.cappedCylinderComponent`). The
one-dimensional moduli spaces of such data break at that end, where a Floer cylinder of the datum
`K = H_t dt` splits off. Gluing it back along a neck of length `R` gives the pre-glued map `w_R`
(`TauCeti.Floer.preglue`), which carries the translated data: `D(s - R, t)` when `D` is
cylindrical for large `-s` and the Floer cylinder `u` sits at `-∞`, and `D(s + R, t)` when `D` is
cylindrical for large `s` and the Floer cylinder `v` sits at `+∞`.

`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing` proves that for regular `u`
and `v` there are glued solutions near `w_R`, and that for general data `(J_R, K_s^R, K_t^R)` along
`w_R` these solutions are transversal and locally unique. This file states the last two for the
translated data at either end, under hypotheses on `u`, `v` and `D` alone: the bounds asked of the
cylindrical data are those of `D` at a large `∓ s`
(`TauCeti.SymplecticForm.cylindrical_bounds_of_eventually_eq`).

* **Transversality**
  (`TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub`,
  `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_add`):
  there is `r > 0`, independent of `R`, such that for every large `R` the derivative of the Floer
  section of the translated data around `w_R` (`TauCeti.SymplecticForm.floerSection`) has a right
  inverse of norm at most `16 (‖Q_u‖ + ‖Q_v‖)` at every point of the ball of radius `r` of
  `W^{1,p}`, and some correction `ξ` of norm `O(e^{-κ R})` in that ball makes `w_R + ξ` a weak
  solution.
* **Local uniqueness**
  (`TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_sub`,
  `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_add`):
  two cylinders of period one in `t` solving the Floer equation of the translated data, within `r`
  of `w_R` in `W^{1,p}` and with equal components in the kernel of `D_{w_R}`, are equal.

Together with existence, these are ingredients of the local description of the moduli space near
the broken configuration at that end, which also needs surjectivity of gluing: that every solution
near the broken configuration is one of the glued solutions. Surjectivity and the transfer to a
closed symplectic manifold are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.5
  and Chapter 10, on the Newton iteration near an approximate solution and on gluing.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {C κ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The negative end of domain-dependent data -/

/-- **The cylinders glued to the negative end of domain-dependent data are transversal.** Let
`2 < p < ∞`. Let `J` be a family of endomorphisms and `H` a Hamiltonian, both of period one in `t`,
and `x` an orbit of `X_{H_t}` of period one. Let `u` be a Floer cylinder of the datum
`K = H_t dt` and `v` a solution of the Floer equation of data `D = (J_v, K_s^v, K_t^v)` that are
the cylindrical data `(J_t, 0, H_t)` for large `-s`, with `J_v` jointly `C¹` and `K_s^v`, `K_t^v`
jointly `C²`. Suppose that `u` and `v` are `C¹`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`,
`u` as `s → +∞` and `v` as `s → -∞`, have bounded `t`-derivatives, and that their linearized
operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`,
`Q_v`. Suppose that `J_v` is bounded, with derivatives `J'_v` of `J_v` and `G'_v` of the
zeroth-order term `G_v = -X_{K_s^v} - J_v X_{K_t^v}` in the target point that are bounded and
Lipschitz. Then there are `C'` and `r > 0` such that for every large `R`, for the Floer section
`S_R` of the translated data `D(s - R, t)` around the pre-glued map `w_R`
(`TauCeti.SymplecticForm.floerSection`):

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation of the translated data. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K)
    (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z)) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ Jv (z - (R, 0)))
              (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)) y).comp Q =
            ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksv (z - (R, 0)))
                (preglue x u v R z + continuousValue p ξ z) +
            Jv (z - (R, 0)) (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktv (z - (R, 0)))
                  (preglue x u v R z + continuousValue p ξ z)) =
            0 := by
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdv
  obtain ⟨hJuC, hJu'K, hJv'K, hJu'L, hJv'L, hGu'K, hGv'K, hGu'L, hGv'L⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdv hJvC hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL
  -- Along `w_R` the translated data `D(s - R, t)` are the cylindrical data on `s < 0`.
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq
    hp hpt (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (Jg := fun R z ↦ Jv (z - (R, 0))) (Ksg := fun R z ↦ Ksv (z - (R, 0)))
    (Ktg := fun R z ↦ Ktv (z - (R, 0))) hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx
    (hJ hJv).uncurry_comp_snd contDiff_const (hH hKtv).uncurry_comp_snd hJv hKsv hKtv
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K
    hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L

/-- **Classical cylinders glued to the negative end of domain-dependent data are determined by
their kernel components.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_sub`, with
`u` and `v` of period one in `t`, there is `r > 0` such that for every large gluing parameter `R`
the linearized operator `D_{w_R}` of the translated data `D(s - R, t)` along the pre-glued map
`w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let
`u₁` and `u₂` be differentiable cylinders of period one in `t` solving the Floer equation of the
translated data on the strip, and let `ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of `u₁ - w_R`
and `u₂ - w_R` almost everywhere, with `‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components
`ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then `u₁ = u₂`. -/
theorem exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K)
    (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
            (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
            (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R) ξ₂) →
        u₁ = u₂ := by
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdv
  obtain ⟨hJuC, hJu'K, hJv'K, hJu'L, hJv'L, hGu'K, hGv'K, hGu'L, hGv'L⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdv hJvC hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL
  -- Along `w_R` the translated data `D(s - R, t)` are the cylindrical data on `s < 0`.
  exact
    ω.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq
    hp hpt (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (Jg := fun R z ↦ Jv (z - (R, 0))) (Ksg := fun R z ↦ Ksv (z - (R, 0)))
    (Ktg := fun R z ↦ Ktv (z - (R, 0))) hJp hHp hx hxp hu hv hup hvp hκ hux hdux hvx hdvx
    (hJ hJv).uncurry_comp_snd contDiff_const (hH hKtv).uncurry_comp_snd hJv hKsv hKtv
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K
    hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L

/-! ### The positive end of domain-dependent data -/

/-- **The cylinders glued to the positive end of domain-dependent data are transversal.** Let
`2 < p < ∞`. Let `J` be a family of endomorphisms and `H` a Hamiltonian, both of period one in `t`,
and `x` an orbit of `X_{H_t}` of period one. Let `u` be a solution of the Floer equation of data
`D = (J_u, K_s^u, K_t^u)` that are the cylindrical data `(J_t, 0, H_t)` for large `s`, with `J_u`
jointly `C¹` and `K_s^u`, `K_t^u` jointly `C²`, and `v` a Floer cylinder of the datum `K = H_t dt`.
Suppose that `u` and `v` are `C¹`, converge to `x` in `C¹` at the rate `e^{-κ |s|}`, `u` as
`s → +∞` and `v` as `s → -∞`, have bounded `t`-derivatives, and that their linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`, `Q_v`. Suppose
that `J_u` is bounded, with derivatives `J'_u` of `J_u` and `G'_u` of the zeroth-order term
`G_u = -X_{K_s^u} - J_u X_{K_t^u}` in the target point that are bounded and Lipschitz. Then there
are `C'` and `r > 0` such that for every large `R`, for the Floer section `S_R` of the translated
data `D(s + R, t)` around the pre-glued map `w_R` (`TauCeti.SymplecticForm.floerSection`):

* at every `y ∈ W^{1,p}` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right inverse
  of norm at most `16 (‖Q_u‖ + ‖Q_v‖)`;
* some `ξ ∈ W^{1,p}` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a weak solution of the
  Floer equation of the translated data. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'u : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'u : ℝ × ℝ → V → V →L[ℝ] V} (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀)
    (hJu' : ∀ z y, HasFDerivAt (Ju z) (J'u z y) y) (hJ'uK : ∀ z y, ‖J'u z y‖ ≤ K)
    (hJ'uL : ∀ z, LipschitzWith M (J'u z))
    (hGu' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Ju Ksu Ktu z) (G'u z y) y)
    (hG'uK : ∀ z y, ‖G'u z y‖ ≤ L) (hG'uL : ∀ z, LipschitzWith N (G'u z)) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ Ju (z + (R, 0)))
              (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)) y).comp Q =
            ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksu (z + (R, 0)))
                (preglue x u v R z + continuousValue p ξ z) +
            Ju (z + (R, 0)) (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktu (z + (R, 0)))
                  (preglue x u v R z + continuousValue p ξ z)) =
            0 := by
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdu
  obtain ⟨hJC, hJK, hJuK, hJL, hJuL, hGK, hGuK, hGL, hGuL⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdu hJuC hJu' hJ'uK hJ'uL hGu' hG'uK hG'uL
  -- Along `w_R` the translated data `D(s + R, t)` are the cylindrical data on `s ≥ 0`.
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq
    hp hpt (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    (Jg := fun R z ↦ Ju (z + (R, 0))) (Ksg := fun R z ↦ Ksu (z + (R, 0)))
    (Ktg := fun R z ↦ Ktu (z + (R, 0))) hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx
    hJu hKsu hKtu (hJ hJu).uncurry_comp_snd contDiff_const (hH hKtu).uncurry_comp_snd
    hdu (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_forall_nonneg_comp_add_eq hdu) huF hvF hQu hQv huB hvB hJuC hJC hJuK hJK
    hJuL hJL hGuK hGK hGuL hGL

/-- **Classical cylinders glued to the positive end of domain-dependent data are determined by
their kernel components.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue_comp_add`, with
`u` and `v` of period one in `t`, there is `r > 0` such that for every large gluing parameter `R`
the linearized operator `D_{w_R}` of the translated data `D(s + R, t)` along the pre-glued map
`w_R` has a right inverse `Q` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)` with the following property. Let
`u₁` and `u₂` be differentiable cylinders of period one in `t` solving the Floer equation of the
translated data on the strip, and let `ξ₁, ξ₂ ∈ W^{1,p}(ℝ × S¹, V)` have the jets of `u₁ - w_R`
and `u₂ - w_R` almost everywhere, with `‖ξ₁‖, ‖ξ₂‖ ≤ r`. If the kernel components
`ξ_i - Q (D_{w_R} ξ_i) ∈ ker D_{w_R}` agree, then `u₁ = u₂`. -/
theorem exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'u : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'u : ℝ × ℝ → V → V →L[ℝ] V} (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀)
    (hJu' : ∀ z y, HasFDerivAt (Ju z) (J'u z y) y) (hJ'uK : ∀ z y, ‖J'u z y‖ ≤ K)
    (hJ'uL : ∀ z, LipschitzWith M (J'u z))
    (hGu' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Ju Ksu Ktu z) (G'u z y) y)
    (hG'uK : ∀ z y, ‖G'u z y‖ ≤ L) (hG'uL : ∀ z, LipschitzWith N (G'u z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] W1p V p,
      (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
          (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Ju (z + (R, 0)))
          (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Ju (z + (R, 0)))
          (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
            (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
            (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R) ξ₂) →
        u₁ = u₂ := by
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdu
  obtain ⟨hJC, hJK, hJuK, hJL, hJuL, hGK, hGuK, hGL, hGuL⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdu hJuC hJu' hJ'uK hJ'uL hGu' hG'uK hG'uL
  -- Along `w_R` the translated data `D(s + R, t)` are the cylindrical data on `s ≥ 0`.
  exact
    ω.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq
    hp hpt (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    (Jg := fun R z ↦ Ju (z + (R, 0))) (Ksg := fun R z ↦ Ksu (z + (R, 0)))
    (Ktg := fun R z ↦ Ktu (z + (R, 0))) hJp hHp hx hxp hu hv hup hvp hκ hux hdux hvx hdvx
    hJu hKsu hKtu (hJ hJu).uncurry_comp_snd contDiff_const (hH hKtu).uncurry_comp_snd
    hdu (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_forall_nonneg_comp_add_eq hdu) huF hvF hQu hQv huB hvB hJuC hJC hJuK hJK
    hJuL hJL hGuK hGK hGuL hGL

end TauCeti.SymplecticForm
