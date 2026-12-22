/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.EllipticCurve.Modularity.SwitchParameter.Open
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedSection

/-!
# The marked twist family over the switch parameter open

Let `E` be a Weierstrass curve over a commutative ring `R` and `n` a natural number. The switch
parameter open `U = WeierstrassCurve.switchParameterOpen E n` of the affine line is the
nonvanishing locus of `P = ΨSq₂ₙ ΨSqₙ₋₁ ΨSqₙ₊₁`, so it is the spectrum of the localization
`R[X][1/P]`, `WeierstrassCurve.switchParameterRing`; write `t` for the coordinate
`WeierstrassCurve.switchParameterCoord`. The **marked twist family**
`WeierstrassCurve.markedTwistFamily` is the twist of `E` at `t`,

  `Ψ₂Sq(t) y² = Ψ₂Sq(x)`, in the model `y² = x³ + d b₂ x² + 8d² b₄ x + 16d³ b₆`, `d = Ψ₂Sq(t)`,

a Weierstrass curve over `R[X][1/P]`. When `E` is elliptic and `2` is invertible in `R` it is an
elliptic curve over `U`, with the marked section `R = (t, 1)` of
`WeierstrassCurve.quadraticTwistAtSection`, here `WeierstrassCurve.markedTwistFamilySection`, and
`S = R ^ n`. Over every point of `U` the five sections `O, R, -R, S, -S` are pairwise distinct
(`WeierstrassCurve.nodup_markedTwistFamilySection`).

Over a field `F` of characteristic other than `2`, the `F`-points of `U` are the switch parameters
of `E⁄F` (`WeierstrassCurve.switchParameterRingAlgHomEquiv`), and the fibre of the family at such a
point `t` is the twist of `E⁄F` at `t` (`WeierstrassCurve.map_markedTwistFamily`), with the marked
section specialising to its marked point
(`WeierstrassCurve.cast_pointsPullback_quadraticTwistAtSection`).

## Main definitions and results

* `WeierstrassCurve.switchParameterRing`, `WeierstrassCurve.switchParameterCoord`: the coordinate
  ring of the switch parameter open and its coordinate.
* `WeierstrassCurve.opensRange_SpecMap_algebraMap_switchParameterRing`,
  `WeierstrassCurve.switchParameterOpenIsoSpec`: its spectrum is the switch parameter open.
* `WeierstrassCurve.switchParameterRingAlgHomEquiv`: its points with values in a field.
* `WeierstrassCurve.markedTwistFamily`: the marked twist family, elliptic for `E` elliptic and `2`
  invertible.
* `WeierstrassCurve.map_markedTwistFamily`: its fibres.
* `WeierstrassCurve.markedTwistFamilySection`: its marked section.
* `WeierstrassCurve.nodup_markedTwistFamilySection`: the five sections `O, R, -R, S, -S` are
  pairwise distinct over every point.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026, §3,
  before Lemma 3.1, p. 5.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Polynomial TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (E : WeierstrassCurve R) (n : ℕ)

/-! ### The coordinate ring of the switch parameter open -/

/-- **The coordinate ring of the switch parameter open**: the localization of `R[X]` away from
`switchParameterPolynomial`, whose spectrum is `switchParameterOpen`
(`opensRange_SpecMap_algebraMap_switchParameterRing`). -/
abbrev switchParameterRing : Type u :=
  Localization.Away (E.switchParameterPolynomial n)

/-- **The coordinate of the switch parameter open**, the image of `X`. -/
noncomputable def switchParameterCoord : E.switchParameterRing n :=
  algebraMap R[X] (E.switchParameterRing n) X

/-- Evaluating a polynomial at the coordinate gives its image in the coordinate ring. -/
@[simp]
theorem aeval_switchParameterCoord (p : R[X]) :
    aeval (E.switchParameterCoord n) p = algebraMap R[X] (E.switchParameterRing n) p := by
  rw [switchParameterCoord, aeval_algebraMap_apply, aeval_X_left_apply]

/-- The spectrum of the coordinate ring is the switch parameter open of the affine line. -/
theorem opensRange_SpecMap_algebraMap_switchParameterRing :
    (Spec.map (CommRingCat.ofHom (algebraMap R[X] (E.switchParameterRing n)))).opensRange =
      E.switchParameterOpen n := by
  rw [switchParameterOpen_def]
  exact Scheme.Hom.opensRange_localizationAway (R := .of R[X]) _

/-- **The switch parameter open is the spectrum of its coordinate ring.** -/
noncomputable def switchParameterOpenIsoSpec :
    (E.switchParameterOpen n).toScheme ≅ Spec (.of (E.switchParameterRing n)) :=
  Scheme.isoOfEq _ (E.switchParameterOpen_def n) ≪≫ basicOpenIsoSpecAway (R := .of R[X]) _

/-- `switchParameterOpenIsoSpec` is compatible with the inclusions into the affine line. -/
@[reassoc (attr := simp)]
theorem switchParameterOpenIsoSpec_hom_SpecMap :
    (E.switchParameterOpenIsoSpec n).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R[X] (E.switchParameterRing n))) =
      (E.switchParameterOpen n).ι := by
  rw [switchParameterOpenIsoSpec, Iso.trans_hom, Category.assoc,
    basicOpenIsoSpecAway_hom_SpecMap (R := .of R[X])]
  exact Scheme.isoOfEq_hom_ι _ (E.switchParameterOpen_def n)

/-- Over a field `F` of characteristic other than `2`, the image of the coordinate under an
`R`-algebra map is a switch parameter of `E⁄F`. -/
theorem algHom_switchParameterCoord_mem {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)]
    [Algebra R F] (φ : E.switchParameterRing n →ₐ[R] F) :
    φ (E.switchParameterCoord n) ∈ (E.baseChange F).switchParameterSet n := by
  rw [mem_switchParameterSet_iff_eval_ne_zero, eval_baseChange_switchParameterPolynomial,
    aeval_algHom_apply, aeval_switchParameterCoord]
  exact ((IsLocalization.Away.algebraMap_isUnit _).map φ).ne_zero

/-- **The points of the switch parameter open with values in a field are the switch
parameters**: over a field `F` of characteristic other than `2`, an `R`-algebra map from the
coordinate ring to `F` is determined by the image `t` of the coordinate, and `t` can be any switch
parameter of `E⁄F`. -/
noncomputable def switchParameterRingAlgHomEquiv (F : Type*) [Field F] [DecidableEq F]
    [NeZero (2 : F)] [Algebra R F] :
    (E.switchParameterRing n →ₐ[R] F) ≃ (E.baseChange F).switchParameterSet n where
  toFun φ := ⟨φ (E.switchParameterCoord n), E.algHom_switchParameterCoord_mem n φ⟩
  invFun t := IsLocalization.Away.liftAlgHom (E.switchParameterPolynomial n)
    (f := aeval (t : F)) <| by
      have ht := mem_switchParameterSet_iff_eval_ne_zero.mp t.property
      rwa [eval_baseChange_switchParameterPolynomial, ← isUnit_iff_ne_zero] at ht
  left_inv φ := AlgHom.toRingHom_injective <|
    IsLocalization.ringHom_ext (.powers (E.switchParameterPolynomial n)) <| RingHom.ext fun p ↦ by
      simp [aeval_algHom_apply]
  right_inv t := Subtype.ext <| by simp [switchParameterCoord]

/-- `switchParameterRingAlgHomEquiv` sends an `R`-algebra map to the image of the coordinate. -/
@[simp]
theorem coe_switchParameterRingAlgHomEquiv_apply (F : Type*) [Field F] [DecidableEq F]
    [NeZero (2 : F)] [Algebra R F] (φ : E.switchParameterRing n →ₐ[R] F) :
    (E.switchParameterRingAlgHomEquiv n F φ : F) = φ (E.switchParameterCoord n) :=
  (rfl)

/-- The `R`-algebra map that `switchParameterRingAlgHomEquiv` attaches to a switch parameter `t`
sends the coordinate to `t`. -/
@[simp]
theorem switchParameterRingAlgHomEquiv_symm_apply_switchParameterCoord (F : Type*) [Field F]
    [DecidableEq F] [NeZero (2 : F)] [Algebra R F] (t : (E.baseChange F).switchParameterSet n) :
    (E.switchParameterRingAlgHomEquiv n F).symm t (E.switchParameterCoord n) = t := by
  rw [← coe_switchParameterRingAlgHomEquiv_apply, Equiv.apply_symm_apply]

/-! ### The marked twist family -/

/-- **The marked twist family**: the twist of `E` at the coordinate `t` of the switch parameter
open, the curve `Ψ₂Sq(t) y² = Ψ₂Sq(x)` over its coordinate ring. It is elliptic when `E` is and `2`
is invertible, and its fibre at a switch parameter is the twist of `E` there
(`map_markedTwistFamily`). -/
noncomputable abbrev markedTwistFamily : WeierstrassCurve (E.switchParameterRing n) :=
  (E.baseChange (E.switchParameterRing n)).quadraticTwistAt (E.switchParameterCoord n)

/-- Unfolding `markedTwistFamily`. -/
theorem markedTwistFamily_def : E.markedTwistFamily n =
    (E.baseChange (E.switchParameterRing n)).quadraticTwistAt (E.switchParameterCoord n) :=
  (rfl)

/-- Evaluating the base change of a polynomial at the coordinate gives its image. -/
private theorem eval_baseChange_switchParameterCoord (p : R[X]) :
    (p.map (algebraMap R (E.switchParameterRing n))).eval (E.switchParameterCoord n) =
      algebraMap R[X] (E.switchParameterRing n) p := by
  rw [eval_map_algebraMap, aeval_switchParameterCoord]

/-- **The fibres of the marked twist family**: along an `R`-algebra map `φ` to a ring `B`, the
marked twist family becomes the twist of `E⁄B` at the image of the coordinate. -/
theorem map_markedTwistFamily {B : Type*} [CommRing B] [Algebra R B]
    (φ : E.switchParameterRing n →ₐ[R] B) :
    (E.markedTwistFamily n).map (φ : E.switchParameterRing n →+* B) =
      (E.baseChange B).quadraticTwistAt (φ (E.switchParameterCoord n)) := by
  rw [markedTwistFamily_def, quadraticTwistAt_def, quadraticTwistAt_def, map_quadraticTwistOf,
    map_zero, map_neg, map_baseChange]
  congr 2
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_Ψ₂Sq, map_Ψ₂Sq,
    eval_map_algebraMap, eval_map_algebraMap, RingHom.coe_coe, aeval_algHom_apply]

variable [E.IsElliptic] [Invertible (2 : R)]

/-- The marked twist family is elliptic: `4` and `Ψ₂Sq(t)` are units of the coordinate ring, as
`Ψ₂Sq` divides `switchParameterPolynomial`. -/
instance isElliptic_markedTwistFamily : (E.markedTwistFamily n).IsElliptic := by
  rw [markedTwistFamily_def, isElliptic_quadraticTwistAt_iff]
  refine ⟨IsUnit.mul ?_ ?_, inferInstance⟩
  · have h2 := (isUnit_of_invertible (2 : R)).map (algebraMap R (E.switchParameterRing n))
    rw [map_ofNat] at h2
    convert h2.mul h2 using 1
    norm_num
  · rw [WeierstrassCurve.baseChange, map_Ψ₂Sq, eval_baseChange_switchParameterCoord]
    exact IsLocalization.Away.isUnit_of_dvd _ (E.Ψ₂Sq_dvd_switchParameterPolynomial n)

/-- **The marked section `R` of the marked twist family**: the section `(t, 1)` of the model
`Ψ₂Sq(t) y² = Ψ₂Sq(x)`, that is, the marked section `quadraticTwistAtSection` of the twist of `E`
at the coordinate `t`. Its `n`-th power is the second section `S = R ^ n`. -/
noncomputable def markedTwistFamilySection :
    𝟙_ (Over (Spec (.of (E.switchParameterRing n)))) ⟶
      Over.mk (E.markedTwistFamily n).toEllipticCurveGeom.structureMap :=
  (E.baseChange (E.switchParameterRing n)).quadraticTwistAtSection (E.switchParameterCoord n)

/-- Unfolding `markedTwistFamilySection`. -/
theorem markedTwistFamilySection_def : E.markedTwistFamilySection n =
    (E.baseChange (E.switchParameterRing n)).quadraticTwistAtSection (E.switchParameterCoord n) :=
  (rfl)

/-- **The five sections are pairwise distinct over every point**: at every point of the switch
parameter open, the values of the zero section, the marked section `R`, `-R`, `S = R ^ n` and `-S`
are pairwise distinct. -/
theorem nodup_markedTwistFamilySection (s : Spec (.of (E.switchParameterRing n))) :
    [(E.markedTwistFamily n).toEllipticCurveGeom.zero s, (E.markedTwistFamilySection n).left s,
      (E.markedTwistFamilySection n)⁻¹.left s, (E.markedTwistFamilySection n ^ n).left s,
      (E.markedTwistFamilySection n ^ n)⁻¹.left s].Nodup := by
  -- each factor of `switchParameterPolynomial` is a unit at the coordinate
  have hP (m : ℕ) (h : E.ΨSq m ∣ E.switchParameterPolynomial n) :
      ((E.baseChange (E.switchParameterRing n)).ΨSq m).eval (E.switchParameterCoord n) ∉
        s.asIdeal := by
    rw [WeierstrassCurve.baseChange, map_ΨSq, eval_baseChange_switchParameterCoord]
    exact fun hm ↦ s.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hm (IsLocalization.Away.isUnit_of_dvd _ h))
  rw [markedTwistFamilySection_def]
  exact (nodup_quadraticTwistAtSection_iff _ _ n s).mpr
    ⟨hP _ (by rw [switchParameterPolynomial_def]; exact (dvd_mul_right _ _).mul_right _),
      hP _ (by rw [switchParameterPolynomial_def]; exact (dvd_mul_left _ _).mul_right _),
      hP _ (by rw [switchParameterPolynomial_def]; exact dvd_mul_left _ _)⟩

end WeierstrassCurve
