/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Naturality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Sections of an elliptic curve given by affine coordinates

Let `W` be an elliptic Weierstrass curve over a commutative ring `R`. A solution `(x, y)` of its
affine equation over `R` gives the section `[x : y : 1]` of the elliptic curve
`W.toEllipticCurveGeom` over `Spec R`, `WeierstrassCurve.affineSection`, an element of its group of
sections. Its formation commutes with extension of the coefficients, and over a field it is the
point `(x, y)` of Mathlib's group `W.toAffine.Point`. The multiples of the section are controlled by
the division polynomials: `m` times the section meets the zero section over exactly those points
of `Spec R` at which `ΨSqₘ(x)` vanishes.

## Main definitions and results

* `WeierstrassCurve.affineSection W h`: the section `[x : y : 1]`.
* `WeierstrassCurve.exists_eq_affineSection`: a section meeting the zero section nowhere is given by
  affine coordinates.
* `WeierstrassCurve.pointsPullback_affineSection`: base change of `[x : y : 1]` along `f` is
  `[f x : f y : 1]`.
* `WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_affineSection`: over a field, it is the point
  `(x, y)`.
* `WeierstrassCurve.affineSection_inv`: its inverse is `[x : -y - a₁x - a₃ : 1]`.
* `WeierstrassCurve.affineSection_left_apply_eq_iff`: two sections given by coordinates meet over
  the points of `Spec R` at which their coordinates are congruent.
* `WeierstrassCurve.affineSection_zpow_left`: its multiples, on the projective model.
* `WeierstrassCurve.affineSection_zpow_left_apply_eq_zero_iff`: where its multiples meet the zero
  section.
* `WeierstrassCurve.affineSection_zpow_eq_one_iff`: over a reduced ring, which of its multiples are
  zero.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1–2.2.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] {x y : R}

/-- **The section with affine coordinates `(x, y)`**: a solution `(x, y)` over `R` of the affine
equation of `W` gives the section `[x : y : 1]` of the elliptic curve of `W` over `Spec R`. -/
noncomputable def affineSection (h : W.toAffine.Equation x y) :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
  Over.homMk (W.projModelAffinePoint h ≫ (toEllipticCurveGeomIso W).inv) <| by
    simp [← toEllipticCurveGeomIso_hom_projModelOver]

/-- The morphism underlying `affineSection` is `projModelAffinePoint`, read through
`toEllipticCurveGeomIso`. -/
@[simp]
theorem affineSection_left (h : W.toAffine.Equation x y) :
    (W.affineSection h).left = W.projModelAffinePoint h ≫ (toEllipticCurveGeomIso W).inv :=
  (rfl)

/-- The section with affine coordinates `(x, y)` determines `x` and `y`. -/
@[simp]
theorem affineSection_inj {x' y' : R} {h : W.toAffine.Equation x y}
    {h' : W.toAffine.Equation x' y'} :
    W.affineSection h = W.affineSection h' ↔ x = x' ∧ y = y' := by
  rw [Over.OverMorphism.ext_iff, affineSection_left, affineSection_left, cancel_mono,
    projModelAffinePoint_inj]

/-- **Where two sections given by coordinates meet**: the sections `[x : y : 1]` and `[x' : y' : 1]`
have the same value at a prime `s` of `R` exactly when `x ≡ x'` and `y ≡ y'` modulo `s`. -/
theorem affineSection_left_apply_eq_iff {x' y' : R} (h : W.toAffine.Equation x y)
    (h' : W.toAffine.Equation x' y') (s : Spec (.of R)) :
    (W.affineSection h).left s = (W.affineSection h').left s ↔
      x - x' ∈ s.asIdeal ∧ y - y' ∈ s.asIdeal := by
  have hinj : Function.Injective (toEllipticCurveGeomIso W).inv :=
    (toEllipticCurveGeomIso W).inv.homeomorph.injective
  rw [affineSection_left, affineSection_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact hinj.eq_iff.trans (W.projModelAffinePoint_apply_eq_iff h h' s)

/-- **A section meeting the zero section nowhere is given by affine coordinates**: if `P` meets the
zero section over no point of `Spec R`, then it is `[x : y : 1]` for a solution `(x, y)` over `R` of
the affine equation of `W`. -/
theorem exists_eq_affineSection
    {P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap}
    (hP : ∀ s, P.left s ≠ W.toEllipticCurveGeom.zero s) :
    ∃ (x y : R) (h : W.toAffine.Equation x y), P = W.affineSection h := by
  have hinj : Function.Injective W.toEllipticCurveGeomIso.hom :=
    W.toEllipticCurveGeomIso.hom.homeomorph.injective
  obtain ⟨x, y, h, hxy⟩ := W.exists_eq_projModelAffinePoint
    (P := P.left ≫ W.toEllipticCurveGeomIso.hom)
    (by rw [Category.assoc, toEllipticCurveGeomIso_hom_projModelOver,
      EllipticCurveGeom.left_comp_structureMap])
    fun s ↦ by
      rw [← zero_toEllipticCurveGeomIso_hom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        hinj.ne_iff]
      exact hP s
  exact ⟨x, y, h, Over.OverMorphism.ext (by rw [affineSection_left, ← hxy]; simp)⟩

/-- **Base change of a section given by coordinates**: along `f : R →+* R'`, the section
`[x : y : 1]` of the curve of `W` pulls back to the section `[f x : f y : 1]` of the curve of
`W.map f`. -/
@[simp]
theorem pointsPullback_affineSection {R' : Type u} [CommRing R'] (f : R →+* R')
    (h : W.toAffine.Equation x y) :
    EllipticCurveGeom.pointsPullback (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f)
        (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f) (W.affineSection h) =
      (W.map f).affineSection (h.map f) :=
  ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr <| by
    simp only [affineSection_left, Category.assoc, Iso.inv_hom_id_assoc]
    exact W.projModelAffinePoint_projModelBaseChange_assoc f h _).symm

/-- **Over a field, the section with affine coordinates `(x, y)` is the point `(x, y)`.** -/
@[simp]
theorem toEllipticCurveGeomPointsMulEquiv_affineSection {K : Type u} [Field K] [DecidableEq K]
    (V : WeierstrassCurve K) [V.IsElliptic] {x y : K} (h : V.toAffine.Nonsingular x y) :
    V.toEllipticCurveGeomPointsMulEquiv (V.affineSection h.1) = .ofAdd (.some x y h) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_toEllipticCurveGeomPointsMulEquiv, toAdd_ofAdd,
    ← V.projModelPointsEquiv_projModelAffinePoint h]
  congr 2
  simp

/-- **The inverse of a section given by coordinates**: the inverse of `[x : y : 1]` in the group of
sections is `[x : -y - a₁x - a₃ : 1]`. -/
@[simp]
theorem affineSection_inv (h : W.toAffine.Equation x y) :
    (W.affineSection h)⁻¹ = W.affineSection ((W.toAffine.equation_neg x y).mpr h) := by
  ext1
  rw [EllipticCurveGeom.hom_inv_left, ← cancel_mono (toEllipticCurveGeomIso W).hom, Category.assoc,
    neg_toEllipticCurveGeomIso_hom]
  simp

/-- On the projective model, the `m`-th multiple of `[x : y : 1]` is `projModelAffinePoint` followed
by `projModelMulBy m`. -/
theorem affineSection_zpow_left (h : W.toAffine.Equation x y) (m : ℤ) :
    (W.affineSection h ^ m).left =
      W.projModelAffinePoint h ≫ W.projModelMulBy m ≫ (toEllipticCurveGeomIso W).inv := by
  rw [← EllipticCurveGeom.comp_mulBy, Over.comp_left, affineSection_left,
    projModelMulBy_eq]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Over a point `s` of `Spec R`, the `m`-th multiple of `[x : y : 1]` meets the zero section
exactly when it does so on the projective model. -/
theorem affineSection_zpow_left_apply_eq_zero_iff_eq_projModelZero (h : W.toAffine.Equation x y)
    (m : ℤ) (s : Spec (.of R)) :
    (W.affineSection h ^ m).left s = W.toEllipticCurveGeom.zero s ↔
      (W.projModelAffinePoint h ≫ W.projModelMulBy m) s = W.projModelZero s := by
  have hinj : Function.Injective (toEllipticCurveGeomIso W).hom :=
    (toEllipticCurveGeomIso W).hom.homeomorph.injective
  rw [← hinj.eq_iff, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, affineSection_zpow_left,
    zero_toEllipticCurveGeomIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Where the multiples of a section meet the zero section**: over a point `s` of `Spec R`, the
`m`-th multiple of `[x : y : 1]` meets the zero section exactly when `ΨSqₘ(x)` vanishes at `s`. -/
theorem affineSection_zpow_left_apply_eq_zero_iff (h : W.toAffine.Equation x y) (m : ℤ)
    (s : Spec (.of R)) :
    (W.affineSection h ^ m).left s = W.toEllipticCurveGeom.zero s ↔
      (W.ΨSq m).eval x ∈ s.asIdeal := by
  rw [affineSection_zpow_left_apply_eq_zero_iff_eq_projModelZero, ← not_iff_not, ← ne_eq,
    projModelAffinePoint_projModelMulBy_ne_projModelZero_iff, ← evalEval_Ψ_sq_eq_eval_ΨSq W h,
    ← evalEval_ψ_eq_evalEval_Ψ W h, s.isPrime.pow_mem_iff_mem 2 two_pos]

/-- **When a section given by coordinates is torsion**: over a reduced ring, the `m`-th multiple of
`[x : y : 1]` is the zero section exactly when `ΨSqₘ(x) = 0`. -/
theorem affineSection_zpow_eq_one_iff [_root_.IsReduced R] (h : W.toAffine.Equation x y) (m : ℤ) :
    W.affineSection h ^ m = 1 ↔ (W.ΨSq m).eval x = 0 := by
  have h1 (s : Spec (.of R)) : (1 : 𝟙_ (Over (Spec (.of R))) ⟶
      Over.mk W.toEllipticCurveGeom.structureMap).left s = W.toEllipticCurveGeom.zero s := by
    simp [EllipticCurveGeom.hom_one_left]
  rw [eq_iff_forall_left_apply_eq]
  simp only [h1, affineSection_zpow_left_apply_eq_zero_iff]
  rw [← isNilpotent_iff_eq_zero, nilpotent_iff_mem_prime]
  exact ⟨fun H p hp ↦ H ⟨p, hp⟩, fun H s ↦ H _ s.isPrime⟩

end WeierstrassCurve
