/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CyclicCover.AffineChart
public import TauCeti.AlgebraicGeometry.CyclicCover.Point
public import TauCeti.FieldTheory.FunctionField.Divisor.Transport
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Degree-zero divisor classes on a cyclic cover

For the cyclic cover `y ^ n = f(x)` with `n` coprime to the degree of `f`, suppose the
coordinate ring `R` is Dedekind. Removing the unique rational place at infinity identifies
the degree-zero divisor classes of the function field with the ideal classes of `R`.
The inverse sends a prime of degree `d` to its place minus `d` copies of infinity.

A ring automorphism acts covariantly on ideals. The point map whose pullback is
`y ↦ ζ y` therefore acts by the **inverse** on ideal classes. This distinction matters
when computing the endomorphism `1 - ζ` in descent.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.6.5(c).
* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial IsDedekindDomain
open scoped RatFunc

namespace TauCeti.CyclicCover

open AlgebraicGeometry WeilDivisor

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]} {a b : K}

variable [IsDedekindDomain (CoordinateRing K n f)]

local notation "𝓡" => CoordinateRing K n f
local notation "𝓕" => FractionRing (CoordinateRing K n f)

/-- The place of the function field at the affine rational point `(a, b)`. -/
noncomputable def pointPlace (h : b ^ n = f.eval a) : Place K 𝓕 :=
  Place.ofPrime K 𝓕 (R := 𝓡) ⟨pointIdeal h, inferInstance, pointIdeal_ne_bot h⟩

/-- The place at `(a, b)` is the adic place of its point ideal. -/
theorem pointPlace_def (h : b ^ n = f.eval a) :
    pointPlace h = Place.ofPrime K 𝓕 (R := 𝓡)
      ⟨pointIdeal h, inferInstance, pointIdeal_ne_bot h⟩ := (rfl)

/-- Two affine rational points give the same place exactly when both coordinates agree. -/
@[simp]
theorem pointPlace_inj (h : b ^ n = f.eval a) {a' b' : K} (h' : b' ^ n = f.eval a') :
    pointPlace h = pointPlace h' ↔ a = a' ∧ b = b' := by
  rw [pointPlace_def, pointPlace_def, (Place.ofPrime_injective K 𝓕).eq_iff,
    HeightOneSpectrum.ext_iff]
  exact pointIdeal_inj h h'

/-- An affine rational point gives a place of degree one. -/
@[simp]
theorem degree_pointPlace (h : b ^ n = f.eval a) : (pointPlace h).degree = 1 := by
  rw [pointPlace_def, Place.degree_ofPrime]
  exact finrank_quotient_pointIdeal h

/-- On places of rational points, inverse transport by the pullback `y ↦ ζ y`
is the geometric point map `(a, b) ↦ (a, ζ b)`. -/
theorem equivOfRingEquiv_symm_pointPlace (σ : 𝓡 ≃ₐ[K[X]] 𝓡)
    {ζ : K} (hσ : σ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _)
    (h : b ^ n = f.eval a) (h' : (ζ * b) ^ n = f.eval a) :
    let τ : 𝓕 ≃ₐ[K] 𝓕 := IsFractionRing.algEquivOfAlgEquiv (σ.restrictScalars K)
    (Place.equivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv τ.commutes).symm (pointPlace h) =
      pointPlace h' := by
  intro τ
  rw [Equiv.symm_apply_eq, pointPlace_def, pointPlace_def,
    Place.equivOfRingEquiv_ofPrime (RingEquiv.refl K) τ.toRingEquiv τ.commutes σ.toRingEquiv
      (IsFractionRing.algEquivOfAlgEquiv_algebraMap (σ.restrictScalars K))]
  apply congrArg (Place.ofPrime K 𝓕 (R := 𝓡))
  apply HeightOneSpectrum.ext
  rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  dsimp only
  rw [← comap_pointIdeal h σ hσ h', Ideal.map_comap_eq_self_of_equiv]

variable [NeZero n]

/-- The place of an affine rational point does not lie above infinity. -/
@[simp]
theorem restrict_pointPlace_ne_infty (h : b ^ n = f.eval a) :
    (pointPlace h).restrict K (RatFunc K) ≠ Place.infty K := by
  rw [← forall_algebraMap_mem_integers_iff, pointPlace_def]
  exact Place.algebraMap_mem_integers_ofPrime _ _ _

/-- Restriction away from infinity identifies degree-zero divisor classes on
`y ^ n = f(x)` with ideal classes of its affine coordinate ring. -/
noncomputable def degreeZeroClassGroupEquiv (hc : n.Coprime f.natDegree) :
    (Divisor.degreeClass (isFunctionField_fractionRing (K := K) (n := n) (f := f))).ker ≃+
      Additive (ClassGroup 𝓡) :=
  let h := (existsUnique_restrict_eq_infty (K := K) hc).choose_spec
  Divisor.degreeZeroClassGroupEquiv 𝓡 isFunctionField_fractionRing
    (setOf_exists_notMem_integers_eq_singleton hc h.1) h.2.1

/-- The equivalence is the affine restriction map on the underlying divisor class. -/
@[simp]
theorem degreeZeroClassGroupEquiv_apply (hc : n.Coprime f.natDegree)
    (c : (Divisor.degreeClass (isFunctionField_fractionRing (K := K) (n := n) (f := f))).ker) :
    degreeZeroClassGroupEquiv hc c =
      Divisor.classGroupHom 𝓡 isFunctionField_fractionRing c.val := by
  rw [degreeZeroClassGroupEquiv]
  exact Divisor.degreeZeroClassGroupEquiv_apply _ _ _ _ _

/-- The prime ideal class at a closed point corresponds to its divisor class
corrected at infinity by its residue degree. -/
theorem coe_degreeZeroClassGroupEquiv_symm_classGroupMk (hc : n.Coprime f.natDegree)
    {P : Place K 𝓕} (hP : P.restrict K (RatFunc K) = Place.infty K)
    (v : HeightOneSpectrum 𝓡) :
    ((degreeZeroClassGroupEquiv hc).symm (Additive.ofMul v.classGroupMk)).val =
      (Place.orderSystem isFunctionField_fractionRing).divisorClass
        (ofPoint (Place.ofPrime K 𝓕 v) - (Place.ofPrime K 𝓕 v).degree • ofPoint P) := by
  have h := (existsUnique_restrict_eq_infty (K := K) hc).choose_spec
  rw [h.2.2 P hP, degreeZeroClassGroupEquiv]
  exact Divisor.coe_degreeZeroClassGroupEquiv_symm_classGroupMk _ _ _ _ v

/-- The inverse equivalence sends the ideal class of an affine rational point
to its class based at infinity. -/
theorem coe_degreeZeroClassGroupEquiv_symm_mk0_pointIdeal (hc : n.Coprime f.natDegree)
    {P : Place K 𝓕} (hP : P.restrict K (RatFunc K) = Place.infty K)
    (h : b ^ n = f.eval a) :
    ((degreeZeroClassGroupEquiv hc).symm
      (Additive.ofMul (ClassGroup.mk0 ⟨pointIdeal h, pointIdeal_mem_nonZeroDivisors h⟩))).val =
      (Place.orderSystem isFunctionField_fractionRing).divisorClass
        (ofPoint (pointPlace h) - ofPoint P) := by
  have hv := coe_degreeZeroClassGroupEquiv_symm_classGroupMk hc hP
    ⟨pointIdeal h, inferInstance, pointIdeal_ne_bot h⟩
  rw [HeightOneSpectrum.classGroupMk_eq_mk0, ← pointPlace_def, degree_pointPlace, one_smul] at hv
  exact hv

/-- If `σ` is the pullback on functions, pushing degree-zero classes forward along
the point map corresponds to applying the inverse of `σ` on ideal classes. -/
theorem degreeZeroClassGroupEquiv_degreeZeroClassGroupEquivOfRingEquiv_symm
    (hc : n.Coprime f.natDegree)
    (σ : 𝓡 ≃ₐ[K] 𝓡)
    (c : (Divisor.degreeClass (isFunctionField_fractionRing (K := K) (n := n) (f := f))).ker) :
    let τ : 𝓕 ≃ₐ[K] 𝓕 := IsFractionRing.algEquivOfAlgEquiv σ
    degreeZeroClassGroupEquiv hc
      ((Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl K) τ.toRingEquiv
        τ.commutes isFunctionField_fractionRing isFunctionField_fractionRing).symm c) =
      (ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.symm (degreeZeroClassGroupEquiv hc c) := by
  intro τ
  have h := (existsUnique_restrict_eq_infty (K := K) hc).choose_spec
  have hP := setOf_exists_notMem_integers_eq_singleton hc h.1
  rw [AddEquiv.eq_symm_apply, degreeZeroClassGroupEquiv,
    ← Divisor.degreeZeroClassGroupEquiv_degreeZeroClassGroupEquivOfRingEquiv
      (RingEquiv.refl K) τ.toRingEquiv τ.commutes σ.toRingEquiv
      (IsFractionRing.algEquivOfAlgEquiv_algebraMap σ) isFunctionField_fractionRing
      isFunctionField_fractionRing hP h.2.1 hP h.2.1, AddEquiv.apply_symm_apply]

end TauCeti.CyclicCover
