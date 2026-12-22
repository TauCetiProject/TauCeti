/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AffineSection
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel

/-!
# The marked section of a relative quadratic twist

Let `E` be a Weierstrass curve over a commutative ring `A` and `t : A`, and suppose that the
twist `E.quadraticTwistAt t` of `E` by `d = Ψ₂Sq(t)` is elliptic, that is, that `E` is elliptic and
`4d` is a unit (`WeierstrassCurve.isElliptic_quadraticTwistAt_iff`). Its marked point `(4dt, 4d²)`
is then a section `R` of the elliptic curve of the twist over `Spec A`,
`WeierstrassCurve.quadraticTwistAtSection`. For `E : y² = h(x)` this is, up to a change of
variables, the relative curve `h(t) y² = h(x)` over `Spec A` with its section `(t, 1)`.

The multiple `mR` meets the zero section over exactly the points of `Spec A` at which the division
polynomial `ΨSqₘ` of `E` vanishes at `t`. So the five sections `O, R, -R, nR, -nR` are pairwise
distinct over exactly the points at which `ΨSq₂ₙ(t)`, `ΨSqₙ₋₁(t)` and `ΨSqₙ₊₁(t)` are all nonzero.

If `t` is the abscissa of a point `(t, y)` of `E` over `A`, then `s = 2y + a₁t + a₃` is a square
root of `d` and the twist becomes isomorphic to `E`, by an isomorphism that carries `(t, y)` to the
marked section and commutes with multiplication by every integer
(`WeierstrassCurve.quadraticTwistAtIso`).

## Main definitions and results

* `WeierstrassCurve.quadraticTwistAtSection`: the marked section.
* `WeierstrassCurve.cast_pointsPullback_quadraticTwistAtSection`: over a field-valued point of
  `Spec A` it is the marked point `WeierstrassCurve.quadraticTwistAtPoint`.
* `WeierstrassCurve.quadraticTwistAtSection_pow_left_apply_eq_zero_iff`: where its multiples meet
  the zero section.
* `WeierstrassCurve.nodup_quadraticTwistAtSection_iff`: where the five sections are pairwise
  distinct.
* `WeierstrassCurve.quadraticTwistAtIso`: the isomorphism with `E` given by a point of `E` of
  abscissa `t`; it lies over `Spec A`, preserves the zero sections, commutes with multiplication
  by integers (`WeierstrassCurve.mulBy_left_quadraticTwistAtIso_hom`) and carries the point to the
  marked section (`WeierstrassCurve.affineSection_left_quadraticTwistAtIso_hom`).

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026, §3,
  before Lemma 3.1, p. 5.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.§2 and X.§5.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Polynomial TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {A : Type u} [CommRing A] (E : WeierstrassCurve A) (t : A)
  [(E.quadraticTwistAt t).IsElliptic]

/-- **The marked section of the relative twist**: the section with affine coordinates
`(4dt, 4d²)`, for `d = Ψ₂Sq(t)`, of the elliptic curve over `Spec A` of the twist of `E` at `t`. It
is the section `(t, 1)` of the model `d y² = Ψ₂Sq(x)` of the twist. -/
noncomputable def quadraticTwistAtSection :
    𝟙_ (Over (Spec (.of A))) ⟶ Over.mk (E.quadraticTwistAt t).toEllipticCurveGeom.structureMap :=
  (E.quadraticTwistAt t).affineSection (E.equation_quadraticTwistAt t)

/-- The marked section has affine coordinates `(4dt, 4d²)`, with `d = Ψ₂Sq(t)`. -/
theorem quadraticTwistAtSection_def : E.quadraticTwistAtSection t =
    (E.quadraticTwistAt t).affineSection (E.equation_quadraticTwistAt t) :=
  (rfl)

/-- **The marked section specialises to the marked point.** For a field `F` over `A`, the pullback
of the marked section to `Spec F` is the marked point of the twist of `E⁄F` at the image of `t`,
through the identification `map_quadraticTwistAt` of the two curves. -/
theorem cast_pointsPullback_quadraticTwistAtSection {F : Type u} [Field F] [DecidableEq F]
    [NeZero (2 : F)] [Algebra A F] (ht : (E.baseChange F).Ψ₂Sq.eval (algebraMap A F t) ≠ 0) :
    AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) (E.map_quadraticTwistAt t F)
        (((E.quadraticTwistAt t).map (algebraMap A F)).toEllipticCurveGeomPointsMulEquiv
          (EllipticCurveGeom.pointsPullback
            ((E.quadraticTwistAt t).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange _)
            ((E.quadraticTwistAt t).zero_toEllipticCurveGeomIso_hom_projModelBaseChange _)
            (E.quadraticTwistAtSection t))).toAdd =
      (E.baseChange F).quadraticTwistAtPoint ht := by
  have h := (E.equation_quadraticTwistAt t).map (algebraMap A F)
  rw [quadraticTwistAtSection_def, pointsPullback_affineSection,
    toEllipticCurveGeomPointsMulEquiv_affineSection _ (Affine.equation_iff_nonsingular.mp h),
    toAdd_ofAdd, AddEquiv.cast_apply, Affine.Point.cast_some (E.map_quadraticTwistAt t F),
    quadraticTwistAtPoint_def, Affine.Point.some.injEq, eval_baseChange_Ψ₂Sq]
  simp only [map_mul, map_pow, map_ofNat, and_self]

/-- **Where the multiples of the marked section meet the zero section**: over a point `s` of
`Spec A`, the `m`-th multiple of the marked section meets the zero section exactly when the division
polynomial `ΨSqₘ` of `E` vanishes at `t` modulo `s`. -/
theorem quadraticTwistAtSection_pow_left_apply_eq_zero_iff (m : ℕ) (s : Spec (.of A)) :
    (E.quadraticTwistAtSection t ^ m).left s = (E.quadraticTwistAt t).toEllipticCurveGeom.zero s ↔
      (E.ΨSq m).eval t ∈ s.asIdeal := by
  have := s.isPrime
  let κ := s.asIdeal.ResidueField
  -- `4 Ψ₂Sq(t)` is a unit of `A`, so its image in the residue field `κ` of `s` is nonzero
  have h4 : algebraMap A κ (4 * E.Ψ₂Sq.eval t) ≠ 0 :=
    (((E.isElliptic_quadraticTwistAt_iff t).mp inferInstance).1.map _).ne_zero
  rw [map_mul, map_ofNat, mul_ne_zero_iff, ← eval_baseChange_Ψ₂Sq] at h4
  have : NeZero (2 : κ) := ⟨fun h ↦ h4.1 <| by linear_combination (2 : κ) * h⟩
  have key := eval_ΨSq_quadraticTwistAt_eq_zero_iff h4.2 m
  rw [eval_baseChange_Ψ₂Sq, ← baseChange_quadraticTwistAt, ← map_ofNat (algebraMap A κ), ← map_mul,
    ← map_mul, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_ΨSq, map_ΨSq,
    eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply, aeval_algebraMap_apply,
    coe_aeval_eq_eval, coe_aeval_eq_eval, Ideal.algebraMap_residueField_eq_zero,
    Ideal.algebraMap_residueField_eq_zero] at key
  rw [quadraticTwistAtSection_def, affineSection_pow_left_apply_eq_zero_iff, key]

/-- **Where the five sections are pairwise distinct**: over a point `s` of `Spec A`, the values of
the zero section, the marked section `R`, `-R`, `nR` and `-nR` are pairwise distinct exactly when
none of the division polynomials `ΨSq₂ₙ`, `ΨSqₙ₋₁` and `ΨSqₙ₊₁` of `E` vanishes at `t` modulo
`s`. -/
theorem nodup_quadraticTwistAtSection_iff (n : ℕ) (s : Spec (.of A)) :
    [(E.quadraticTwistAt t).toEllipticCurveGeom.zero s, (E.quadraticTwistAtSection t).left s,
        (E.quadraticTwistAtSection t)⁻¹.left s, (E.quadraticTwistAtSection t ^ n).left s,
        (E.quadraticTwistAtSection t ^ n)⁻¹.left s].Nodup ↔
      (E.ΨSq (2 * n : ℕ)).eval t ∉ s.asIdeal ∧ (E.ΨSq (n - 1 : ℕ)).eval t ∉ s.asIdeal ∧
        (E.ΨSq (n + 1 : ℕ)).eval t ∉ s.asIdeal := by
  simp only [EllipticCurveGeom.nodup_left_apply_iff, ne_eq,
    quadraticTwistAtSection_pow_left_apply_eq_zero_iff]

/-! ### The isomorphism with `E` given by a point of abscissa `t` -/

section Iso

variable {E t} {y : A}

/-- On a point `(t, y)` of `E`, twice `ψ₂(t, y) = 2y + a₁t + a₃` is a unit, as its square is
`4 Ψ₂Sq(t)` and the twist at `t` is elliptic. -/
private theorem isUnit_two_mul_evalEval_ψ₂ (h : E.toAffine.Equation t y) :
    IsUnit (2 * E.ψ₂.evalEval t y) := by
  rw [← isUnit_pow_iff two_ne_zero, mul_pow, E.evalEval_ψ₂_sq h,
    show (2 : A) ^ 2 = 4 by norm_num]
  exact ((E.isElliptic_quadraticTwistAt_iff t).mp inferInstance).1

/-- The change of variables from the twist at `t` to `E` given by a point `(t, y)` of `E`. -/
private noncomputable def twistVariableChange (h : E.toAffine.Equation t y) : VariableChange A :=
  E.quadraticTwistOfVariableChange 1 0 (isUnit_two_mul_evalEval_ψ₂ h).unit (-E.ψ₂.evalEval t y)

private theorem twistVariableChange_smul (h : E.toAffine.Equation t y) :
    twistVariableChange h • E.quadraticTwistAt t = E := by
  rw [twistVariableChange, quadraticTwistAt_def, ← E.evalEval_ψ₂_sq h, ← neg_sq,
    quadraticTwistOfVariableChange_smul_quadraticTwistOf_zero_neg_sq _ (by simp)]

/-- The isomorphism `quadraticTwistAtIso` on projective models. -/
private noncomputable def twistProjIso (h : E.toAffine.Equation t y) :
    E.projModel ≅ (E.quadraticTwistAt t).projModel :=
  eqToIso (congrArg projModel (twistVariableChange_smul h).symm) ≪≫
    (E.quadraticTwistAt t).projModelVariableChangeIso (twistVariableChange h)

omit [(E.quadraticTwistAt t).IsElliptic] in
/-- The zero sections of equal Weierstrass curves agree through the identification of their
projective models. -/
private theorem projModelZero_eqToHom {W W' : WeierstrassCurve A} (hW : W = W') :
    W.projModelZero ≫ eqToHom (congrArg projModel hW) = W'.projModelZero := by
  subst hW
  simp

private theorem twistProjIso_hom_projModelOver (h : E.toAffine.Equation t y) :
    (twistProjIso h).hom ≫ (E.quadraticTwistAt t).projModelOver = E.projModelOver := by
  rw [twistProjIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    projModelVariableChangeIso_hom_projModelOver,
    eqToHom_projModelOver (twistVariableChange_smul h).symm]

private theorem projModelZero_twistProjIso_hom (h : E.toAffine.Equation t y) :
    E.projModelZero ≫ (twistProjIso h).hom = (E.quadraticTwistAt t).projModelZero := by
  rw [twistProjIso, Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    projModelZero_eqToHom (twistVariableChange_smul h).symm,
    projModelZero_projModelVariableChangeIso_hom]

variable [E.IsElliptic]

/-- **The twist at `t` is isomorphic to `E` over a point of `E` of abscissa `t`**: a point `(t, y)`
of `E` over `A` gives an isomorphism from the elliptic curve of `E` over `Spec A` to that of its
twist at `t`. It lies over `Spec A` (`quadraticTwistAtIso_hom_structureMap`), preserves the zero
sections (`zero_quadraticTwistAtIso_hom`) and carries `(t, y)` to the marked section
(`affineSection_left_quadraticTwistAtIso_hom`). -/
noncomputable def quadraticTwistAtIso (h : E.toAffine.Equation t y) :
    E.toEllipticCurveGeom.carrier ≅ (E.quadraticTwistAt t).toEllipticCurveGeom.carrier :=
  toEllipticCurveGeomIso E ≪≫ twistProjIso h ≪≫ (toEllipticCurveGeomIso _).symm

/-- `quadraticTwistAtIso` lies over `Spec A`. -/
@[reassoc (attr := simp)]
theorem quadraticTwistAtIso_hom_structureMap (h : E.toAffine.Equation t y) :
    (quadraticTwistAtIso h).hom ≫ (E.quadraticTwistAt t).toEllipticCurveGeom.structureMap =
      E.toEllipticCurveGeom.structureMap := by
  simp [quadraticTwistAtIso, twistProjIso_hom_projModelOver,
    ← toEllipticCurveGeomIso_hom_projModelOver]

/-- `quadraticTwistAtIso` preserves the zero sections. -/
@[reassoc (attr := simp)]
theorem zero_quadraticTwistAtIso_hom (h : E.toAffine.Equation t y) :
    E.toEllipticCurveGeom.zero ≫ (quadraticTwistAtIso h).hom =
      (E.quadraticTwistAt t).toEllipticCurveGeom.zero := by
  rw [quadraticTwistAtIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    reassoc_of% (zero_toEllipticCurveGeomIso_hom E),
    reassoc_of% (projModelZero_twistProjIso_hom h), Iso.comp_inv_eq,
    zero_toEllipticCurveGeomIso_hom]

/-- `quadraticTwistAtIso` commutes with multiplication by every integer. -/
@[reassoc]
theorem mulBy_left_quadraticTwistAtIso_hom (h : E.toAffine.Equation t y) (m : ℤ) :
    (E.toEllipticCurveGeom.mulBy m).left ≫ (quadraticTwistAtIso h).hom =
      (quadraticTwistAtIso h).hom ≫ ((E.quadraticTwistAt t).toEllipticCurveGeom.mulBy m).left :=
  EllipticCurveGeom.mulBy_left_comp_of_isPullback (f := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by simp⟩) (by simp) m

-- Not `@[simp]`: `simp` rewrites its left side with `affineSection_left` first.
/-- `quadraticTwistAtIso` carries the point `(t, y)` of `E` to the marked section. -/
@[reassoc]
theorem affineSection_left_quadraticTwistAtIso_hom (h : E.toAffine.Equation t y) :
    (E.affineSection h).left ≫ (quadraticTwistAtIso h).hom =
      (E.quadraticTwistAtSection t).left := by
  have hψ : E.ψ₂.evalEval t y = 2 * y + E.a₁ * t + E.a₃ := by
    rw [ψ₂, Affine.evalEval_polynomialY]
  have hC := twistVariableChange_smul h
  rw [quadraticTwistAtSection_def, affineSection_left, affineSection_left, quadraticTwistAtIso,
    twistProjIso]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [projModelAffinePoint_eqToHom_assoc _ hC.symm,
    projModelAffinePoint_projModelVariableChangeIso_hom_assoc, cancel_mono,
    projModelAffinePoint_inj]
  simp only [twistVariableChange, quadraticTwistOfVariableChange_u,
    quadraticTwistOfVariableChange_r, quadraticTwistOfVariableChange_s,
    quadraticTwistOfVariableChange_t, IsUnit.unit_spec, ← E.evalEval_ψ₂_sq h, hψ]
  constructor <;> ring

end Iso

end WeierstrassCurve
