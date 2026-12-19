/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Glued.Nearby
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic

/-!
# The determinant line along cylinders with domain-dependent Floer data glued at a neck

Let `u` and `v` be maps of the cylinder converging to a one-periodic orbit `x` of `X_{H_t}` at
`+∞` and at `-∞` respectively, carrying Floer data `(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)`
that are the cylindrical data `(J_t, 0, H_t)` near the glued ends, such as a Floer cylinder, a
continuation cylinder, or the pair of pants capped at one input by a PSS plane, read on the
cylinder (`TauCeti.Floer.cappedCylinderComponent`). At the boundary of a one-dimensional moduli
space, a configuration broken at `x` is glued back along the pre-glued maps
`w_R = TauCeti.Floer.preglue x u v R`, with data `(J_R, K_s^R, K_t^R)` equal to those of `u`
translated by `R` on `s < 0` and to those of `v` translated by `-R` on `s ≥ 0`. The orientation of
the glued solutions must then be the product of the orientations of the pieces: an isomorphism of
determinant lines

`det D_u ⊗ det D_v ≃ det D_{w_R}`

for the realizations `D_u`, `D_v` and `D_{w_R}` of the linearized operators from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`.

* **The isomorphism** (`TauCeti.SymplecticForm.preglueDetLineEquiv`). Stabilize `D_u` and `D_v`
  by finite-dimensional maps `ιᵢ : Sᵢ → L^q` so that the stabilized operators are onto; for
  regular pieces the stabilizers can be the zero maps on `Unit`. For right inverses `Q` of the
  stabilized operator `A_R` of the glued coefficient field and `Q'` of the stabilized operator
  `A'_R (ξ, σ₁, σ₂) = D_{w_R} ξ + j_R (σ₁, σ₂)` along `w_R`, such that the gluing map onto the
  kernel of `A'_R` (`TauCeti.StripSobolev.projGluingKerMap`) is bijective, the isomorphism is the
  gluing isomorphism onto a nearby operator (`TauCeti.StripSobolev.projGluingDetLineEquiv`), read
  on `det D_u` and `det D_v` through the identification of the realizations with the operators of
  their coefficient fields (`TauCeti.SymplecticForm.floerSobolevOperator_def`).
* **Well defined for long necks**
  (`eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_of_eventually_eq`, in the
  namespace `TauCeti.SymplecticForm`). For a finite exponent `q`, essentially bounded coefficients
  along `u` and `v`, stabilizers supported away from the glued ends and every bound `C`, for every
  large `R` the gluing map is bijective along all right inverses of norm at most `C`, and the
  isomorphisms built from any two pairs of such right inverses differ by a positive factor. So the
  orientation of `det D_{w_R}` glued from orientations of `det D_u` and `det D_v` depends on no
  choice of right inverse. This is the independence of the right inverses of gluing onto a nearby
  operator (`TauCeti.StripSobolev.exists_pos_projGluingDetLineEquiv_apply_eq_smul`), whose
  bijectivity hypothesis holds for long necks by the gluing of the kernels along `w_R`
  (`eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq`).

For a Floer cylinder glued to the negative end of domain-dependent data, the data along `w_R`
are those of `v` translated by `-R` (`eventually_forall_lt_zero_comp_sub_eq`), and for a Floer
cylinder glued to the positive end those of `u` translated by `R`
(`eventually_forall_nonneg_comp_add_eq`); these are the two ends of the pair of pants capped at
`1` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.DetLine`).

## Main definitions

* `TauCeti.SymplecticForm.preglueDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` of cylinders glued at a neck.

## Main results

* `eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_of_eventually_eq`, in the
  namespace `TauCeti.SymplecticForm`: for long necks the glued orientation does not depend on the
  right inverses.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory TensorProduct
open scoped ENNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure gluedStabilizer gluingKerMap projGluingKerMap
  projGluingDetLineEquiv)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
  [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂]
  {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}

/-- The operator of the coefficient field along `u` has a finite-dimensional kernel when its
realization `D_u` does, by `TauCeti.SymplecticForm.floerSobolevOperator_def`. -/
private theorem finiteDimensional_ker_jetOperator_floerJetCoeff {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    [FiniteDimensional ℝ (ω.floerSobolevOperator q J Ks Kt u).ker] :
    FiniteDimensional ℝ
      ((jetOperator q stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p V q).subtypeL).ker := by
  rw [← floerSobolevOperator_def]
  infer_instance

attribute [local instance] finiteDimensional_ker_jetOperator_floerJetCoeff

/-- The operator of the coefficient field along `u`, stabilized by `ι`, is onto when the
stabilized realization `D_u` is, by `TauCeti.SymplecticForm.floerSobolevOperator_def`. -/
theorem surjective_jetOperator_floerJetCoeff_coprod {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] {ι : S →L[ℝ] Lp V q stripMeasure}
    (h : Function.Surjective ((ω.floerSobolevOperator q J Ks Kt u).coprod ι)) :
    Function.Surjective
      (((jetOperator q stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p V q).subtypeL).coprod
        ι) := by
  rwa [← floerSobolevOperator_def]

/-- **The determinant-line isomorphism of cylinders glued at a neck.** Let `D_u` and `D_v` be the
realizations from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` of the linearized operators along `u`
and `v` for their Floer data, with finite-dimensional kernels, stabilized by finite-dimensional maps
`ι₁` and `ι₂` so that the stabilized operators are onto. Let `D_w` be the realization along a map
`w` for data `(J', K'_s, K'_t)`, such as the pre-glued map `w_R = preglue x u v R` for the data of
`u` and `v` translated to the two sides of the neck. For right inverses `Q` of the stabilized
operator `A_R` of the glued coefficient field and `Q'` of `A' (ξ, σ₁, σ₂) = D_w ξ + j_R (σ₁, σ₂)`,
such that the gluing map onto the kernel of `A'` (`TauCeti.StripSobolev.projGluingKerMap`) is
bijective, as it is along `w_R` for long necks and right inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq`), this is
the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of gluing onto the nearby operator `D_w` (`TauCeti.StripSobolev.projGluingDetLineEquiv`), after the
identifications of `det D_u` and `det D_v` with the determinant lines of the operators of their
coefficient fields. -/
noncomputable def preglueDetLineEquiv (ω : SymplecticForm V) {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks' Kt' : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {R : ℝ}
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker]
    {Q Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
      (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp
        (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q J' Ks' Kt' w).coprod
      (gluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁))
    (h₂ : Function.Surjective ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂))
    (h : Function.Bijective (projGluingKerMap hQ hQ')) :
    ((ω.floerSobolevOperator q Ju Ksu Ktu u : W1p V q →L[ℝ] Lp V q stripMeasure) :
        W1p V q →ₗ[ℝ] Lp V q stripMeasure).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator q Jv Ksv Ktv v : W1p V q →L[ℝ] Lp V q stripMeasure) :
        W1p V q →ₗ[ℝ] Lp V q stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerSobolevOperator q J' Ks' Kt' w : W1p V q →L[ℝ] Lp V q stripMeasure) :
        W1p V q →ₗ[ℝ] Lp V q stripMeasure).detLine :=
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq
        (congrArg ContinuousLinearMap.toLinearMap (floerSobolevOperator_def ω q Ju Ksu Ktu u)))
      (LinearMap.detLineCongrOfEq
        (congrArg ContinuousLinearMap.toLinearMap
          (floerSobolevOperator_def ω q Jv Ksv Ktv v)))).trans
    (projGluingDetLineEquiv hQ hQ' (surjective_jetOperator_floerJetCoeff_coprod h₁)
      (surjective_jetOperator_floerJetCoeff_coprod h₂) h)

/-- `TauCeti.SymplecticForm.preglueDetLineEquiv` is the gluing isomorphism onto a nearby operator
(`TauCeti.StripSobolev.projGluingDetLineEquiv`) after the identifications of `det D_u` and `det D_v`
with the determinant lines of the operators of their coefficient fields. -/
theorem preglueDetLineEquiv_apply (ω : SymplecticForm V) {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks' Kt' : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {R : ℝ}
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker]
    [FiniteDimensional ℝ
      ((jetOperator q stripMeasure (ω.floerJetCoeff Ju Ksu Ktu u)).comp (W1p V q).subtypeL).ker]
    [FiniteDimensional ℝ
      ((jetOperator q stripMeasure (ω.floerJetCoeff Jv Ksv Ktv v)).comp (W1p V q).subtypeL).ker]
    {Q Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
      (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp
        (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q J' Ks' Kt' w).coprod
      (gluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁))
    (h₂ : Function.Surjective ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂))
    (h : Function.Bijective (projGluingKerMap hQ hQ'))
    (t : ((ω.floerSobolevOperator q Ju Ksu Ktu u : W1p V q →L[ℝ] Lp V q stripMeasure) :
        W1p V q →ₗ[ℝ] Lp V q stripMeasure).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator q Jv Ksv Ktv v : W1p V q →L[ℝ] Lp V q stripMeasure) :
        W1p V q →ₗ[ℝ] Lp V q stripMeasure).detLine) :
    ω.preglueDetLineEquiv hQ hQ' h₁ h₂ h t =
      projGluingDetLineEquiv hQ hQ' (surjective_jetOperator_floerJetCoeff_coprod h₁)
        (surjective_jetOperator_floerJetCoeff_coprod h₂) h
        (TensorProduct.congr
          (LinearMap.detLineCongrOfEq
            (congrArg ContinuousLinearMap.toLinearMap (floerSobolevOperator_def ω q Ju Ksu Ktu u)))
          (LinearMap.detLineCongrOfEq
            (congrArg ContinuousLinearMap.toLinearMap (floerSobolevOperator_def ω q Jv Ksv Ktv v)))
          t) :=
  (rfl)

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod in
/-- **For long necks the glued orientation of cylinders with domain-dependent data does not depend
on the right inverses.** Let `J` be a `C¹` family of endomorphisms and `H` a `C²` Hamiltonian, both
of period one in `t`, and `x` a one-periodic orbit of `X_{H_t}`. Let `u` and `v` be `C¹` maps of
the cylinder converging to `x` in `C¹`, uniformly in `t`, as `s → +∞` and as `s → -∞`, with data
`(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)` that are the cylindrical data `(J_t, 0, H_t)` for
large `s` along `u` and for large `-s` along `v`, along which the coefficients of the linearized
operators are essentially bounded, and let the data `(J_R, K_s^R, K_t^R)` along the pre-glued map
`w_R = preglue x u v R` be those of `u` translated by `R` on `s < 0` and those of `v` translated by
`-R` on `s ≥ 0`, for large `R`. For a finite exponent `1 ≤ q`, let the realizations `D_u` and `D_v`
have finite-dimensional kernels, and stabilize them by finite-dimensional maps `ιᵢ : Sᵢ → L^q`
whose sections vanish for `s > T` and for `s < -T` respectively, so that the stabilized operators
have bounded right inverses `Q₁` and `Q₂`. Fix a bound `C`. Then for every large `R`, and any two
pairs `(Q, Q')` and `(P, P')` of right inverses of norm at most `C` of the stabilized operator `A_R`
of the glued coefficient field and of the stabilized operator `A'_R` along `w_R`, the gluing maps
onto the kernel of `A'_R` along both pairs are bijective, and the isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` they induce (`TauCeti.SymplecticForm.preglueDetLineEquiv`)
differ by a positive factor. So the glued orientation of `det D_{w_R}` does not depend on the
right inverses. -/
theorem eventually_forall_exists_pos_preglueDetLineEquiv_apply_eq_smul_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞) {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q P : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (hP : Function.RightInverse P (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' P' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R)
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)))
        (hP' : Function.RightInverse P' ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R)
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖P‖ ≤ C → ‖Q'‖ ≤ C → ‖P'‖ ≤ C →
        ∃ (h : Function.Bijective (projGluingKerMap hQ hQ'))
          (h' : Function.Bijective (projGluingKerMap hP hP')) (c : ℝ), 0 < c ∧
          ∀ t, ω.preglueDetLineEquiv hP hP' (rightInverse_of_comp hQ₁).surjective
              (rightInverse_of_comp hQ₂).surjective h' t =
            c • ω.preglueDetLineEquiv hQ hQ' (rightInverse_of_comp hQ₁).surjective
              (rightInverse_of_comp hQ₂).surjective h t := by
  -- For long necks the gluing map onto the kernel along `w_R` is bijective for all right inverses
  -- of norm at most `C`.
  filter_upwards
    [ω.eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq hq
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv hι₁ hι₂ hQ₁ hQ₂ C]
    with R hR Q P hQ hP Q' P' hQ' hP' hQC hPC hQ'C hP'C
  have hC : ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂)) (hQ : Function.RightInverse Q
      (((jetOperator q stripMeasure (uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
        (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp (W1p V q).subtypeL).coprod
          (gluedStabilizer ι₁ ι₂ R)))
      (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂)) (hQ' : Function.RightInverse Q'
        ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).coprod
          (gluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C → ‖Q'‖ ≤ C → Function.Bijective (projGluingKerMap hQ hQ') :=
    fun Q hQ Q' hQ' hQC hQ'C ↦ by
      -- `hR` is bijectivity of the unfolded map `k ↦ projKerOfRightInverse Q' (gluingKerMap Q k)`.
      -- The body of `projGluingKerMap` is not exposed to this module, so the two functions are
      -- identified pointwise by `projGluingKerMap_apply` rather than by unfolding.
      convert hR Q hQ Q' hQ' hQC hQ'C using 1
      exact funext (StripSobolev.projGluingKerMap_apply hQ hQ')
  obtain ⟨c, hc, ht⟩ := StripSobolev.exists_pos_projGluingDetLineEquiv_apply_eq_smul
    (surjective_jetOperator_floerJetCoeff_coprod (rightInverse_of_comp hQ₁).surjective)
    (surjective_jetOperator_floerJetCoeff_coprod (rightInverse_of_comp hQ₂).surjective)
    hC hQ hP hQ' hP' hQC hPC hQ'C hP'C
  refine ⟨hC Q hQ Q' hQ' hQC hQ'C, hC P hP P' hP' hPC hP'C, c, hc, fun t ↦ ?_⟩
  rw [preglueDetLineEquiv_apply, preglueDetLineEquiv_apply, ht]

end TauCeti.SymplecticForm
