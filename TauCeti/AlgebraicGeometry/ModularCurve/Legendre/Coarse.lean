/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Legendre.Invariants
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
import TauCeti.AlgebraicGeometry.ModularCurve.InvariantExt

/-!
# The universal property of the relative j-line

Over a reduced ring in which 2 is invertible and 6 is regular, every natural invariant of
elliptic curves with values in a scheme factors uniquely through the j-line. This is the
Legendre case of the coarse j-line target in ModularCurves §6.5.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §§8.1.3–8.2.1.
* J. Igusa, *Fiber systems of Jacobian varieties III*, §2.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.EllObj

universe u

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

local notation "A" => LegendreRing R
local notation "B" => Spec (CommRingCat.of R)
local notation "π" => Spec.map (CommRingCat.ofHom (algebraMap R[X] A))
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "L" => (EllObj.mk (Spec (CommRingCat.of A)) s₀ (legendreCurve R))

/-- Rescaling the quotient coordinate u by 256 identifies it with j. -/
private theorem exists_legendre_rescaling :
    ∃ e : Spec (.of R[X]) ≅ Spec (.of R[X]), π ≫ e.hom = (legendreCurve R).toJLine s₀ := by
  have hu : IsUnit (256 : R) := by
    convert (isUnit_of_invertible (2 : R)).pow 8 using 1
    norm_num
  let := hu.invertible
  let e := algEquivCMulXAddC (256 : R) 0
  let φ := e.toRingEquiv.toCommRingCatIso.hom
  refine ⟨asIso (Spec.map φ), ?_⟩
  rw [asIso_hom, ← Spec.map_comp]
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R[X])).inv).mp
  rw [← Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    refine Eq.trans ?_ ((legendreCurve R).toJLine_appTop s₀ (C x)).symm
    rw [eval₂_C]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) x)
    apply congrArg (fun z ↦ (Scheme.ΓSpecIso (.of A)).inv z)
    -- The ring hom of the composite applies e before the scalar map.
    change algebraMap R[X] A (e (algebraMap R R[X] x)) = algebraMap R A x
    rw [e.commutes, IsScalarTower.algebraMap_apply R R[X] A]
  · refine Eq.trans ?_ ((legendreCurve R).toJLine_appTop s₀ X).symm
    rw [eval₂_X, legendreCurve_j]
    apply congrArg (fun z ↦ (Scheme.ΓSpecIso (.of A)).inv z)
    -- Evaluate the same composite ring hom on X.
    change algebraMap R[X] A (e X) = _
    simp only [e, algEquivCMulXAddC_apply, aeval_X, map_zero, add_zero, map_mul, map_ofNat]

variable [Nontrivial R] {T : Scheme.{u}}

/-- Agreement on the Legendre family gives agreement at every geometric point. -/
private theorem toJLine_comp_eq_of_isAlgClosed
    (t : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (e : Spec (.of R[X]) ≅ Spec (.of R[X])) (he : π ≫ e.hom = (legendreCurve R).toJLine s₀)
    (k : Spec (.of R[X]) ⟶ T) (hk : (legendreCurve R).toJLine s₀ ≫ k = t L)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B)
    (E : EllipticCurveGeom (Spec (.of K))) : E.toJLine s ≫ k = t ⟨_, s, E⟩ := by
  obtain ⟨g, hg⟩ := legendre_geometricPoints_surjective R K (E.toJLine s ≫ e.inv)
  dsimp only at hg
  have hv : g ≫ (legendreCurve R).toJLine s₀ = E.toJLine s := by
    rw [← he, ← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs : g ≫ s₀ = s := by
    simpa only [Category.assoc, EllipticCurveGeom.toJLine_comp] using
      congrArg (· ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X]))) hv
  have hj : ((legendreCurve R).baseChange g).j = E.j := by
    have h := congrArg (fun f ↦ f.appTop ((Scheme.ΓSpecIso (.of R[X])).inv X)) hv
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, EllipticCurveGeom.toJLine_appTop,
      EllipticCurveGeom.toJLine_appTop, eval₂_X, eval₂_X] at h
    exact (EllipticCurveGeom.j_baseChange _ _).trans h
  let ρ := (L).baseChangeHom (T := Over.mk s) (Over.homMk g hs)
  have hρ := ht ρ
  rw [baseChangeHom_base] at hρ
  rw [← hv, Category.assoc, hk]
  exact hρ.trans (invariant_eq_of_j_eq t ht s hj)

/-- The universal property of the coarse j-line for elliptic curves over R-schemes. -/
theorem existsUnique_toJLine_desc [IsReduced R]
    (t : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (h6 : (6 : R) ∈ nonZeroDivisors R) :
    ∃! k : Spec (.of R[X]) ⟶ T, ∀ X : EllObj B, X.curve.toJLine X.structureMap ≫ k = t X := by
  obtain ⟨e, he⟩ := exists_legendre_rescaling R
  obtain ⟨l, hl, hu⟩ := existsUnique_invariant_legendre_desc R h6 t ht
  let k := e.inv ≫ l
  have hkl : e.hom ≫ k = l := e.hom_inv_id_assoc l
  have hk : (legendreCurve R).toJLine s₀ ≫ k = t L := by
    rw [← he, Category.assoc, hkl, hl]
  refine ⟨k, ?_, fun v hv ↦ ?_⟩
  · apply invariant_ext_of_isAlgClosed (fun X ↦ X.curve.toJLine X.structureMap ≫ k) t _ ht
      (toJLine_comp_eq_of_isAlgClosed R t ht e he k hk)
    intro W X f
    rw [← Category.assoc, EllipticCurveGeom.comp_toJLine X.structureMap f.isPullback
      f.zero_total, f.base_structureMap]
  · apply (cancel_epi e.hom).mp
    rw [hkl]
    apply hu
    rw [← Category.assoc, he]
    exact hv L

end TauCeti.AlgebraicGeometry.EllObj
