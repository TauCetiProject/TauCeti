/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.LocalProperties.Reduced
public import TauCeti.AlgebraicGeometry.ModularCurve.ReducedInvariants
public import TauCeti.AlgebraicGeometry.ModularCurve.Legendre.Line
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty

/-!
# Natural invariants on the Legendre family

Every scheme-valued natural invariant of elliptic curves restricts on the Legendre family
to a function of `u = j / 256`, the coordinate on the quotient of the λ-line.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 8.2.1.
* J. Igusa, *Fiber systems of Jacobian varieties III*, §2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

open LegendreRing

universe u

variable (R : Type u) [CommRing R]

local notation "A" => LegendreRing R
local notation "B" => Spec (CommRingCat.of R)

/-- The Legendre curve over the λ-line. -/
noncomputable def legendreCurve [Invertible (2 : R)] : EllipticCurveGeom (Spec (.of A)) :=
  (freyCurve (1 : A) (-lambda R)).toEllipticCurveGeom

/-- The j-invariant of the Legendre family is 256 times the quotient coordinate. -/
@[simp] theorem legendreCurve_j [Invertible (2 : R)] :
    (legendreCurve R).j = (Scheme.ΓSpecIso (.of A)).inv (256 * algebraMap R[X] A X) := by
  rw [legendreCurve, j_toEllipticCurveGeom, freyCurve_one_neg_lambda_j]

local notation "L" => (EllObj.mk (Spec (CommRingCat.of A))
  (Spec.map (CommRingCat.ofHom (algebraMap R A))) (legendreCurve R))

/-- The value of a natural invariant on the Legendre family is fixed by every
anharmonic substitution of λ. -/
theorem EllObj.invariant_legendre [Invertible (2 : R)] [IsReduced R]
    {T : Scheme.{u}}
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (σ : anharmonicGroup R) :
    Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom) ≫ t L =
      t L := by
  let e := (MvPolynomial.uniqueAlgEquiv R Unit).symm
  have : IsReduced R[X] := isReduced_of_injective e e.injective
  have : IsReduced A := isReduced_of_injective (equivLocalization R) (equivLocalization R).injective
  let f := Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom)
  let s : Spec (.of A) ⟶ B := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let E := legendreCurve R
  have hs : f ≫ s = s := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    -- The composite acts on coefficients through the underlying automorphism.
    change σ.val (algebraMap R A x) = algebraMap R A x
    rw [IsScalarTower.algebraMap_apply R R[X] A, σ.val.commutes]
  have hj : (E.baseChange f).j = E.j := by
    rw [EllipticCurveGeom.j_baseChange]
    simp only [E, legendreCurve_j]
    have hh := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom)
    have hh' := ConcreteCategory.congr_hom hh (256 * algebraMap R[X] A X)
    refine hh'.symm.trans ?_
    apply congrArg ((Scheme.ΓSpecIso (.of A)).inv ·)
    -- The underlying ring map of the bundled automorphism acts by σ.val.
    change σ.val (256 * algebraMap R[X] A X) = _
    rw [map_mul, map_ofNat, σ.val.commutes]
  let ρ := (L).baseChangeHom (T := Over.mk s) (Over.homMk f hs)
  have hρ := ht ρ
  rw [baseChangeHom_base] at hρ
  exact hρ.trans (invariant_eq_of_j_eq t ht s hj)

/-- On the Legendre family every scheme-valued natural invariant factors uniquely
through the coordinate `u = j / 256` on the affine line. -/
theorem EllObj.existsUnique_invariant_legendre_desc [Invertible (2 : R)] [IsReduced R]
    [Nontrivial R] (h6 : (6 : R) ∈ nonZeroDivisors R)
    {T : Scheme.{u}}
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : Spec (.of R[X]) ⟶ T,
      Spec.map (CommRingCat.ofHom (algebraMap R[X] A)) ≫ k = t L := by
  let G := anharmonicGroup R
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := R[X]) (by
    rw [finrank_legendreRing]; decide)
  have : Algebra.IsInvariant R[X] A G := isInvariant_anharmonicGroup R h6
  let e := TauCeti.Algebra.IsInvariant.ringEquivFixedPoints R[X] A G
  let i := Spec.map e.toCommRingCatIso.hom
  let π := AffineInvariantQuotient.projection A G
  have hπ : π ≫ i = Spec.map (CommRingCat.ofHom (algebraMap R[X] A)) := by
    dsimp only [π, i]
    rw [AffineInvariantQuotient.projection_def, ← Spec.map_comp]
    exact congrArg Spec.map <| CommRingCat.hom_ext
      (TauCeti.Algebra.IsInvariant.algebraMap_comp_ringEquivFixedPoints R[X] A G)
  obtain ⟨l, hl, huniq⟩ := AffineInvariantQuotient.existsUnique_desc_of_finite
    (t L) (fun σ : G ↦ by
      rw [AffineInvariantQuotient.specComap_def]
      exact invariant_legendre R t ht σ)
  refine ⟨inv i ≫ l, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [← hπ, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hl
  · apply (cancel_epi i).mp
    rw [IsIso.hom_inv_id_assoc]
    apply huniq
    -- The quotient projection is π by definition.
    change π ≫ i ≫ k = _
    rwa [← Category.assoc, hπ]

/-- Every geometric point of the `u`-line lifts to the Legendre line. -/
theorem legendre_geometricPoints_surjective [Nontrivial R]
    (K : Type u) [Field K] [IsAlgClosed K] :
    Function.Surjective (fun f : Spec (.of K) ⟶ Spec (.of A) ↦
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap R[X] A))) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := R[X]) (by
    rw [finrank_legendreRing]; decide)
  let i := Spec.map (CommRingCat.ofHom (algebraMap R[X] A))
  have : IsFinite i := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Surjective i := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  intro v
  obtain ⟨x, -⟩ := (pullback.snd i v).surjective default
  obtain ⟨g, hg, -⟩ := (pullback.snd i v).exists_comp_eq_and_apply_eq_of_isAlgClosed (Ω := K) x
  refine ⟨g ≫ pullback.fst i v, ?_⟩
  -- The map of the u-line is the second leg of this pullback square.
  change (g ≫ pullback.fst i v) ≫ i = v
  rw [Category.assoc, pullback.condition, ← Category.assoc, hg]
  simp

end TauCeti.AlgebraicGeometry
