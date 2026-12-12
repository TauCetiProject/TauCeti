/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Order
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Subgroup.Basic
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.MvPolynomial.Laurent.FractionRing

/-!
# Specialization of subtraction-free Laurent expressions

A subtraction-free rational function that represents an integral Laurent polynomial can
be evaluated in two ways at elements of an addition-closed subgroup of units. Both give
the same ambient value. Clearing a nonzero natural-coefficient denominator gives an
identity of Laurent polynomials, and the denominator evaluates to a unit.

`TauCeti.LaurentRing.specializeCoeff` specializes the second block of variables of an
integral Laurent polynomial into `LaurentRing (MonoidAlgebra ℤ P) I`.

The coefficient semifield is the one of Fomin and Zelevinsky, *Cluster algebras IV:
Coefficients*, Definition 2.1.
-/

public section

namespace TauCeti

variable {K R : Type*} [CommRing R]

namespace QsfZero

/-- Under any specialization of the subtraction-free rational functions, evaluating an
integral Laurent representative at the specialized variables gives the same value. -/
theorem aeval_eq_of_toFractionRing_eq (φ : QsfZero K →+* R)
    {p : LaurentRing ℤ K} {a : QsfZero K}
    (h : LaurentRing.toPolynomialFractionRing p = toFractionRing K a) :
    LaurentRing.aeval (fun i ↦ Units.map φ (Qsf.X i)) p = φ a := by
  let castLaurent : MvPolynomial K ℕ →+* LaurentRing ℤ K :=
    MvPolynomial.toLaurent.toRingHom.comp (MvPolynomial.map (Nat.castRingHom ℤ))
  let evalLaurent : LaurentRing ℤ K →ₐ[ℤ] R :=
    LaurentRing.aeval fun i ↦ Units.map φ (Qsf.X i)
  have heval : evalLaurent.toRingHom.comp castLaurent =
      φ.comp (algebraMap (MvPolynomial K ℕ) (QsfZero K)) :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp [castLaurent])
      (fun i ↦ by simp [castLaurent, evalLaurent, Qsf.val_X])
  have heval_apply (q : MvPolynomial K ℕ) :
      evalLaurent (castLaurent q) = φ (algebraMap (MvPolynomial K ℕ) _ q) :=
    DFunLike.congr_fun heval q
  obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (regulars (MvPolynomial K ℕ)) a
  have hclear : p * castLaurent den = castLaurent num := by
    apply LaurentRing.toPolynomialFractionRing_injective
    simpa [castLaurent, ← h] using congrArg (toFractionRing K) hfrac
  -- Cancel the evaluated denominator, which is a unit already in the source localization.
  have hunit := (IsLocalization.map_units (QsfZero K) den).map φ
  apply hunit.mul_left_injective
  calc
    evalLaurent p * φ (algebraMap (MvPolynomial K ℕ) _ den) =
        evalLaurent (p * castLaurent den) := by
      rw [map_mul, heval_apply]
    _ = φ (algebraMap (MvPolynomial K ℕ) _ num) := by
      rw [hclear, heval_apply]
    _ = φ a * φ (algebraMap (MvPolynomial K ℕ) _ den) := by rw [← map_mul, hfrac]

/-- A ring homomorphism out of the integral Laurent ring that agrees with a specialization `φ`
on the variables sends every integral Laurent representative to the specialized value. -/
theorem apply_eq_of_toFractionRing_eq (g : LaurentRing ℤ K →+* R) (φ : QsfZero K →+* R)
    (hg : ∀ i, g (LaurentRing.X i) = φ (X i)) {p : LaurentRing ℤ K} {a : QsfZero K}
    (h : LaurentRing.toPolynomialFractionRing p = toFractionRing K a) :
    g p = φ a := by
  have hcomp : g.toIntAlgHom = LaurentRing.aeval fun i ↦ Units.map φ (Qsf.X i) :=
    LaurentRing.algHom_ext fun i ↦ (hg i).trans (by simp [Qsf.val_X])
  exact (DFunLike.congr_fun hcomp p).trans (aeval_eq_of_toFractionRing_eq φ h)

/-- A ring homomorphism out of the integral polynomial ring that agrees with a specialization `φ`
on the variables sends every integral polynomial representative to the specialized value. -/
theorem apply_eq_of_toFractionRing_toLaurent_eq (f : MvPolynomial K ℤ →+* R)
    (φ : QsfZero K →+* R) (hf : ∀ i, f (MvPolynomial.X i) = φ (X i)) {q : MvPolynomial K ℤ}
    {a : QsfZero K}
    (h : LaurentRing.toPolynomialFractionRing (MvPolynomial.toLaurent q) = toFractionRing K a) :
    f q = φ a := by
  have hcomp : f = (LaurentRing.aeval fun i ↦ Units.map φ (Qsf.X i)).toRingHom.comp
      MvPolynomial.toLaurent.toRingHom :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ by simpa [Qsf.val_X] using hf i
  rw [hcomp]
  exact aeval_eq_of_toFractionRing_eq φ h

/-- An integral Laurent polynomial agreeing with a subtraction-free rational function in the
polynomial fraction field also agrees with its image in the Laurent fraction field. -/
theorem algebraMap_eq_toLaurentFractionRing_of_toPolynomialFractionRing_eq
    {p : LaurentRing ℤ K} {a : QsfZero K}
    (h : LaurentRing.toPolynomialFractionRing p = toFractionRing K a) :
    algebraMap (LaurentRing ℤ K) (FractionRing (LaurentRing ℤ K)) p = toLaurentFractionRing a := by
  -- Use the ℤ-algebra instance from aeval_eq_of_toFractionRing_eq.
  let : Algebra ℤ (FractionRing (LaurentRing ℤ K)) := Ring.toIntAlgebra _
  let incl : LaurentRing ℤ K →ₐ[ℤ] FractionRing (LaurentRing ℤ K) :=
    { algebraMap (LaurentRing ℤ K) (FractionRing (LaurentRing ℤ K)) with
      commutes' := fun r ↦ by
        -- Expose the underlying ring homomorphism application for map_intCast.
        change algebraMap (LaurentRing ℤ K) _ (algebraMap ℤ (LaurentRing ℤ K) r) = _
        rw [eq_intCast (algebraMap ℤ (LaurentRing ℤ K)), map_intCast]
        exact (eq_intCast (algebraMap ℤ (FractionRing (LaurentRing ℤ K))) r).symm }
  have heval :
      LaurentRing.aeval (fun i ↦ Units.map toLaurentFractionRing.toMonoidHom (Qsf.X i)) = incl := by
    apply LaurentRing.algHom_ext
    intro i
    simp [Qsf.val_X, incl]
  exact (DFunLike.congr_fun heval p).symm.trans
    (aeval_eq_of_toFractionRing_eq toLaurentFractionRing h)

end QsfZero

namespace Qsf

variable {G : Subgroup Rˣ} [G.IsAddClosed]

/-- If a subtraction-free rational function represents an integral Laurent polynomial, its
semifield evaluation in an addition-closed subgroup agrees with Laurent evaluation in the
ambient ring. -/
theorem aeval_eq_eval (x : K → G) {p : LaurentRing ℤ K} {a : Qsf K}
    (h : LaurentRing.toPolynomialFractionRing p = QsfZero.toFractionRing K a) :
    LaurentRing.aeval (fun i ↦ (x i : Rˣ)) p = ((eval x a : Rˣ) : R) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let incl : WithZero G →+* R :=
    G.withZeroSubsemiring.subtype.comp G.withZeroSubsemiringEquiv.toRingHom
  let φ : QsfZero K →+* R :=
    incl.comp (QsfZero.eval fun i ↦ CoefficientSemifield.unitsWithZeroRingEquiv.symm (x i))
  have hx (i : K) : Units.map φ (X i) = (x i : Rˣ) := by
    ext
    simp [φ, incl]
  calc
    _ = φ a := by
      rw [← funext hx]
      exact QsfZero.aeval_eq_of_toFractionRing_eq φ h
    _ = _ := by simp [φ, incl, ← coe_eval_apply]

/-- The Laurent evaluation of a nonzero subtraction-free rational function takes unit values
on an addition-closed subgroup, and hence is nonzero in a nontrivial ambient ring. -/
theorem isUnit_aeval (x : K → G) {p : LaurentRing ℤ K} {a : Qsf K}
    (h : LaurentRing.toPolynomialFractionRing p = QsfZero.toFractionRing K a) :
    IsUnit (LaurentRing.aeval (fun i ↦ (x i : Rˣ)) p) :=
  aeval_eq_eval x h ▸ (eval x a : Rˣ).isUnit

end Qsf

namespace LaurentRing

/-- Specialize the second block of variables of an integral Laurent polynomial
`ℤ[x_i^{±1}, u_j^{±1}]` into the group-ring Laurent ring `ℤ[P][x_i^{±1}]` by mapping
`Sum.inl i` to `unitX i` and `Sum.inr j` to `MonoidAlgebra.of ℤ P (y j)`. -/
noncomputable def specializeCoeff {P I J : Type*} [CommGroup P] (y : J → P) :
    LaurentRing ℤ (I ⊕ J) →ₐ[ℤ] LaurentRing (MonoidAlgebra ℤ P) I :=
  aeval (R := ℤ) (Sum.elim unitX fun j ↦
    Units.map (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) I)).toMonoidHom
      ((MonoidAlgebra.of ℤ P).toHomUnits (y j)))

/-- `specializeCoeff` fixes the first-block Laurent variables `Sum.inl i`. -/
@[simp]
theorem specializeCoeff_X_inl {P I J : Type*} [CommGroup P] (y : J → P) (i : I) :
    specializeCoeff (I := I) y (X (Sum.inl i)) = X i := by
  simp [specializeCoeff]

/-- `specializeCoeff` sends each second-block variable `Sum.inr j` to the group-ring element
`MonoidAlgebra.of ℤ P (y j)`. -/
@[simp]
theorem specializeCoeff_X_inr {P I J : Type*} [CommGroup P] (y : J → P) (j : J) :
    specializeCoeff (I := I) y (X (Sum.inr j)) =
      algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) I)
        (MonoidAlgebra.of ℤ P (y j)) := by
  simp [specializeCoeff]

/-- Coefficientwise group-ring maps commute with `specializeCoeff`. -/
@[simp]
theorem mapRingHom_specializeCoeff {P Q I J : Type*} [CommGroup P] [CommGroup Q]
    (φ : P →* Q) (y : J → P) (p : LaurentRing ℤ (I ⊕ J)) :
    AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ)
        (specializeCoeff (I := I) y p) =
      specializeCoeff (I := I) (φ ∘ y) p := by
  let F : LaurentRing (MonoidAlgebra ℤ P) I →ₐ[ℤ] LaurentRing (MonoidAlgebra ℤ Q) I :=
    { AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ) with
      commutes' := fun n ↦ by
        change AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ)
          (algebraMap ℤ _ n) = algebraMap ℤ _ n
        rw [eq_intCast, map_intCast, eq_intCast] }
  have hcomp : F.comp (specializeCoeff (I := I) y) = specializeCoeff (I := I) (φ ∘ y) := by
    apply LaurentRing.algHom_ext
    rintro (i | j)
    · simp [F]
    · simp only [AlgHom.comp_apply, specializeCoeff_X_inr, Function.comp_apply]
      change AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ)
          (algebraMap (MonoidAlgebra ℤ P) _ (MonoidAlgebra.of ℤ P (y j))) = _
      rw [← RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_comp_algebraMap, RingHom.comp_apply]
      simp [MonoidAlgebra.of_apply]
  exact AlgHom.congr_fun hcomp p

end LaurentRing

end TauCeti
