/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.DetLine

/-!
# The glued orientation at the ends of the pair of pants capped at `1`

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L ≥ 2`, gives a
Floer datum on the standard cylinder with components
`K_s = TauCeti.Floer.cappedCylinderComponent Hb L 1` and
`K_t = TauCeti.Floer.cappedCylinderComponent Hb L Complex.I`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`), which is `H_0(t) dt` for `s ≥ 2`
and `H_∞(t) dt` for `s ≤ -3`. These are the data of the capping family behind the unit property
of the pair-of-pants product. Counting the boundary of its one-dimensional moduli spaces with signs
needs the orientation of the solutions glued near a configuration broken at an end to be the
product of the orientations of the pieces, through the gluing isomorphism of determinant lines

`det D_u ⊗ det D_v ≃ det D_{w_R}`

of cylinders glued at a neck (`TauCeti.SymplecticForm.preglueDetLineEquiv`), along the pre-glued
map `w_R = TauCeti.Floer.preglue x u v R` with the capped data translated to its side of the neck.

This file proves, in the namespace `TauCeti.SymplecticForm`, that at both ends this glued
orientation is well defined for long necks: for finite-dimensional stabilizers supported away from
the neck that make the linearized operators of the pieces onto, every bound `C` and every large
`R`, the gluing maps of the kernels along right inverses of norm at most `C` are bijective, and
the isomorphisms built from any two pairs of such right inverses differ by a positive factor.

* **The output end**
  (`eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_cappedCylinderComponent`). A
  Floer cylinder `u` of `H_∞` breaks off at `-∞` from a solution `v` of the capped data; along
  `w_R` the data are the capped data translated by `-R`.
* **The input end**
  `eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_cappedCylinderComponent_comp_add`.
  A Floer cylinder `v` of `H_0` breaks off at `+∞` from a solution `u` of the capped data; along
  `w_R` the data are the capped data translated by `R`.

Both are instances of the statement for domain-dependent data,
`eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_of_eventually_eq` in the namespace
`TauCeti.SymplecticForm`, since the capped data are cylindrical near the two ends
(`TauCeti.Floer.eventually_cappedCylinderComponent_eq`,
`TauCeti.Floer.eventually_atTop_cappedCylinderComponent_eq`). The target is a symplectic vector
space.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Filter Function ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev ThricePuncturedSphere.Puncture
open StripSobolev (stripMeasure gluedStabilizer projGluingKerMap)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Hb : ThricePuncturedSphere.Puncture → ℝ → V → ℝ} {L : ℝ}
  {Jm : ℝ → V → V →L[ℝ] V} {J : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
  [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂]
  {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}

/-- **For long necks the glued orientation at the output end of the capped pair of pants does not
depend on the right inverses.** Let `u` be a `C¹` map of the cylinder converging in `C¹` to a
one-periodic orbit `x` of `H_∞` at `+∞`, with the datum `H_∞(t) dt` and endomorphisms `J_∞(t)`,
and `v` a `C¹` map converging to `x` at `-∞`, with the capped data and endomorphisms `J(s, t)`
equal to `J_∞(t)` for large `-s`, along which the coefficients of the linearized operators are
essentially bounded. For a finite exponent `1 ≤ q`, let the realizations `D_u` and `D_v` have
finite-dimensional kernels, and stabilize them by finite-dimensional maps `ιᵢ` whose sections
vanish for `s > T` and for `s < -T` respectively, so that the stabilized operators have bounded
right inverses. Fix a bound `C`. Then for every large `R`, and any two pairs `(Q, Q')` and
`(P, P')` of right inverses of norm at most `C` of the stabilized operator of the glued coefficient
field and of the stabilized operator along `w_R = preglue x u v R` for the capped data translated
by `-R`, the gluing maps of the kernels along both pairs are bijective, and the isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` they induce (`TauCeti.SymplecticForm.preglueDetLineEquiv`)
differ by a positive factor. -/
theorem eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_cappedCylinderComponent
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb inf) 1)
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
      (cappedCylinderComponent Hb L Complex.I) v) ∞ stripMeasure) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
      u).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).coprod ι₂).comp Q₂ =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0)
      (fun p ↦ Hb inf p.2) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q P : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u))
          (curry (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
            (cappedCylinderComponent Hb L Complex.I) v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (hP : Function.RightInverse P (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u))
          (curry (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
            (cappedCylinderComponent Hb L Complex.I) v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' P' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)))
        (hP' : Function.RightInverse P' ((ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖P‖ ≤ C → ‖Q'‖ ≤ C → ‖P'‖ ≤ C →
        ∃ (h : Function.Bijective (projGluingKerMap hQ hQ'))
          (h' : Function.Bijective (projGluingKerMap hP hP')) (c : ℝ), 0 < c ∧
          ∀ t, ω.preglueDetLineEquiv hP hP' (rightInverse_of_comp hQ₁).surjective
              (rightInverse_of_comp hQ₂).surjective h' t =
            c • ω.preglueDetLineEquiv hQ hQ' (rightInverse_of_comp hQ₁).surjective
              (rightInverse_of_comp hQ₂).surjective h t :=
  ω.eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_of_eventually_eq hq
    (Jg := fun R z ↦ J (z - (R, 0))) (Ksg := fun R z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
    (Ktg := fun R z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
    hJs hHs hJp hHb hx hxp hu hv hux hdux hvx hdvx (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cappedCylinderComponent_eq hHb hL hJm)
    (eventually_forall_lt_zero_comp_sub_eq (eventually_cappedCylinderComponent_eq hHb hL hJm))
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv hι₁ hι₂ hQ₁ hQ₂ C

/-- **For long necks the glued orientation at the input end of the capped pair of pants does not
depend on the right inverses.** Let `u` be a `C¹` map of the cylinder converging in `C¹` to a
one-periodic orbit `x` of `H_0` at `+∞`, with the capped data and endomorphisms `J(s, t)` equal to
`J_0(t)` for large `s`, and `v` a `C¹` map converging to `x` at `-∞`, with the datum `H_0(t) dt`
and endomorphisms `J_0(t)`, along which the coefficients of the linearized operators are
essentially bounded. For a finite exponent `1 ≤ q`, let the realizations `D_u` and `D_v` have
finite-dimensional kernels, and stabilize them by finite-dimensional maps `ιᵢ` whose sections
vanish for `s > T` and for `s < -T` respectively, so that the stabilized operators have bounded
right inverses. Fix a bound `C`. Then for every large `R`, and any two pairs `(Q, Q')` and
`(P, P')` of right inverses of norm at most `C` of the stabilized operator of the glued coefficient
field and of the stabilized operator along `w_R = preglue x u v R` for the capped data translated
by `R`, the gluing maps of the kernels along both pairs are bijective, and the isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` they induce (`TauCeti.SymplecticForm.preglueDetLineEquiv`)
differ by a positive factor. -/
theorem
    eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_cappedCylinderComponent_comp_add
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb zero) 1)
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
      stripMeasure) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).coprod ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0)
      (fun p ↦ Hb zero p.2) v).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q P : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
            (cappedCylinderComponent Hb L Complex.I) u))
          (curry (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v))
            R))).comp (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (hP : Function.RightInverse P (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
            (cappedCylinderComponent Hb L Complex.I) u))
          (curry (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v))
            R))).comp (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' P' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)))
        (hP' : Function.RightInverse P' ((ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖P‖ ≤ C → ‖Q'‖ ≤ C → ‖P'‖ ≤ C →
        ∃ (h : Function.Bijective (projGluingKerMap hQ hQ'))
          (h' : Function.Bijective (projGluingKerMap hP hP')) (c : ℝ), 0 < c ∧
          ∀ t, ω.preglueDetLineEquiv hP hP' (rightInverse_of_comp hQ₁).surjective
              (rightInverse_of_comp hQ₂).surjective h' t =
            c • ω.preglueDetLineEquiv hQ hQ' (rightInverse_of_comp hQ₁).surjective
              (rightInverse_of_comp hQ₂).surjective h t :=
  ω.eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_of_eventually_eq hq
    (Jg := fun R z ↦ J (z + (R, 0))) (Ksg := fun R z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
    (Ktg := fun R z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
    hJs hHs hJp hHb hx hxp hu hv hux hdux hvx hdvx
    (eventually_atTop_cappedCylinderComponent_eq hHb hL hJm)
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_forall_nonneg_comp_add_eq (eventually_atTop_cappedCylinderComponent_eq hHb hL hJm))
    hMu hMv hι₁ hι₂ hQ₁ hQ₂ C

end TauCeti.SymplecticForm
