/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.Cluster.Laurent.Positive
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.Data.Nat.Cast.ZeroSumFree

/-!
# Subtraction-free rational functions with formal coefficients

The total quotient `PosZero P I` uses polynomials in the coordinates with coefficients in the
formal monoid semiring `ℕ[P]`. For a commutative monoid `P` with unique products, it is a
zero-sum-free semifield and its unit group `Pos P I` is a coefficient semifield. The formal
sum of two coefficient monomials remains a sum in `ℕ[P]`, independently of the auxiliary
addition on a coefficient semifield `P`.

Evaluation sends the formal coefficient monomials and the variables to prescribed units in a
zero-sum-free semifield and commutes with renaming on both `PosZero` and `Pos`. For a
commutative monoid with unique products, `PosZero` embeds in the fraction field of the
integral Laurent ring.

This extends the localization, evaluation, renaming, and integral comparison of `QsfZero`
and the evaluation on units of `Qsf` in
`TauCeti.Algebra.Cluster.CoefficientSemifield.Universal` to formal coefficients.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, §5, for coefficient
  semifields and the formal group ring.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §2, for
  subtraction-free rational functions and their evaluation.
-/

public section

noncomputable section

namespace TauCeti

/-- The total quotient of the polynomial semiring with coefficients in `MonoidAlgebra ℕ P`
and variables indexed by `I`. -/
abbrev PosZero (P I : Type*) [CommMonoid P] :=
  TotalQuotient (MvPolynomial I (MonoidAlgebra ℕ P))

/-- The unit group of the total quotient `PosZero P I`. -/
abbrev Pos (P I : Type*) [CommMonoid P] := (PosZero P I)ˣ

namespace PosZero

variable {P I J : Type*}

section Coefficients

variable [CommGroup P]

/-- The coefficient monomial as a unit in the positive total quotient. -/
def coefficient (I : Type*) : P →* Pos P I :=
  ((algebraMap (MonoidAlgebra ℕ P) (PosZero P I)).toMonoidHom.comp
    (MonoidAlgebra.of ℕ P)).toHomUnits

theorem val_coefficient (p : P) :
    (coefficient I p : PosZero P I) =
      algebraMap (MonoidAlgebra ℕ P) _ (MonoidAlgebra.of ℕ P p) := by
  simp only [coefficient, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

end Coefficients

/-- A positive coordinate as a unit in the positive total quotient. -/
def X [CommMonoid P] (i : I) : Pos P I :=
  TotalQuotient.polynomialX i

theorem val_X [CommMonoid P] (i : I) :
    ((X i : Pos P I) : PosZero P I) =
      algebraMap (MvPolynomial I (MonoidAlgebra ℕ P)) _ (MvPolynomial.X i) :=
  TotalQuotient.val_polynomialX i

section Eval

variable {S T : Type*} [Semifield S] [Subsingleton (AddUnits S)]

section Monoid

variable [CommMonoid P]

/-- Evaluate a subtraction-free rational function by specializing each formal coefficient
monomial by `φ` and each variable by `x`. -/
def eval (φ : P →* Sˣ) (x : I → Sˣ) : PosZero P I →+* S :=
  TotalQuotient.polynomialEval
    (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom
    (fun p ↦ (p.lift_eq_zero_iff ((Units.coeHom S).comp φ)
      (fun m ↦ (φ m).isUnit.mem_nonZeroDivisors.2) (fun _ ↦ natCast_eq_zero_iff.mp)).mp) x

@[simp]
theorem eval_algebraMap (φ : P →* Sˣ) (x : I → Sˣ) (p : MvPolynomial I (MonoidAlgebra ℕ P)) :
    eval φ x (algebraMap (MvPolynomial I (MonoidAlgebra ℕ P)) _ p) =
      MvPolynomial.eval₂ (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom
        (fun i ↦ (x i : S)) p :=
  TotalQuotient.polynomialEval_algebraMap _ _ _ p

/-- Evaluation sends a polynomial fraction to the quotient of the specialized polynomials. -/
theorem eval_mk' (φ : P →* Sˣ) (x : I → Sˣ) (p : MvPolynomial I (MonoidAlgebra ℕ P))
    (q : regulars (MvPolynomial I (MonoidAlgebra ℕ P))) :
    eval φ x (IsLocalization.mk' (PosZero P I) p q) =
      MvPolynomial.eval₂ (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom
        (fun i ↦ (x i : S)) p /
      MvPolynomial.eval₂ (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom
        (fun i ↦ (x i : S)) (q : MvPolynomial I (MonoidAlgebra ℕ P)) :=
  TotalQuotient.polynomialEval_mk' _ _ _ p q

@[simp]
theorem eval_X (φ : P →* Sˣ) (x : I → Sˣ) (i : I) : eval φ x (X i : Pos P I) = x i :=
  TotalQuotient.polynomialEval_X _ _ _ i

/-- Evaluation sends a formal coefficient monomial to its prescribed value. -/
@[simp]
theorem eval_algebraMap_single_one (φ : P →* Sˣ) (x : I → Sˣ) (p : P) :
    eval φ x (algebraMap (MonoidAlgebra ℕ P) (PosZero P I) (MonoidAlgebra.single p 1)) = φ p := by
  rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P)
    (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I), MvPolynomial.algebraMap_eq]
  simp

private theorem hom_ext_of [Semiring T] {f g : PosZero P I →+* T}
    (hcoeff : ∀ p : P, f (algebraMap (MonoidAlgebra ℕ P) (PosZero P I) (MonoidAlgebra.of ℕ P p)) =
      g (algebraMap (MonoidAlgebra ℕ P) (PosZero P I) (MonoidAlgebra.of ℕ P p)))
    (hX : ∀ i : I, f (X i : Pos P I) = g (X i : Pos P I)) : f = g := by
  refine TotalQuotient.polynomial_hom_ext ?_ hX
  have h : f.comp (algebraMap (MonoidAlgebra ℕ P) (PosZero P I)) =
      g.comp (algebraMap (MonoidAlgebra ℕ P) (PosZero P I)) :=
    MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext hcoeff)
  exact RingHom.congr_fun h

/-- Evaluation is natural under semiring maps of zero-sum-free semifields. -/
@[simp]
theorem map_eval [Semifield T] [Subsingleton (AddUnits T)] (f : S →+* T)
    (φ : P →* Sˣ) (x : I → Sˣ) (a : PosZero P I) :
    f (eval φ x a) =
      eval ((Units.map f.toMonoidHom).comp φ) (fun i ↦ Units.map f.toMonoidHom (x i)) a := by
  rw [← RingHom.comp_apply]
  refine RingHom.congr_fun (hom_ext_of (fun p ↦ ?_) (fun i ↦ by simp)) a
  simp only [RingHom.comp_apply, MonoidAlgebra.of_apply, eval_algebraMap_single_one,
    MonoidHom.comp_apply, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- Evaluation commutes with composition by a semiring map of zero-sum-free semifields. -/
theorem comp_eval [Semifield T] [Subsingleton (AddUnits T)] (f : S →+* T)
    (φ : P →* Sˣ) (x : I → Sˣ) :
    f.comp (eval φ x) =
      eval ((Units.map f.toMonoidHom).comp φ) (fun i ↦ Units.map f.toMonoidHom (x i)) :=
  RingHom.ext (map_eval f φ x)

end Monoid

variable [CommGroup P]

@[simp]
theorem eval_coefficient (φ : P →* Sˣ) (x : I → Sˣ) (p : P) :
    eval φ x (coefficient I p) = φ p := by
  simp [val_coefficient]

/-- The formal coefficient monomials and variables determine every semiring homomorphism
out of the positive total quotient. -/
@[ext]
theorem hom_ext [Semiring T] {f g : PosZero P I →+* T}
    (hcoeff : ∀ p : P, f (coefficient I p) = g (coefficient I p))
    (hX : ∀ i : I, f (X i : Pos P I) = g (X i : Pos P I)) : f = g :=
  hom_ext_of (fun p ↦ by simpa only [val_coefficient] using hcoeff p) hX

/-- The universal property of the positive total quotient for semiring maps into a
zero-sum-free semifield: such a map is specified by the multiplicative images of the
coefficient group and the unit values of the variables. -/
def evalEquiv : ((P →* Sˣ) × (I → Sˣ)) ≃ (PosZero P I →+* S) where
  toFun v := eval v.1 v.2
  invFun f := ((Units.map f.toMonoidHom).comp (coefficient I),
    fun i ↦ Units.map f.toMonoidHom (X i))
  left_inv v := by
    refine Prod.ext (MonoidHom.ext fun p ↦ Units.ext ?_) (funext fun i ↦ Units.ext ?_)
    · simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, eval_coefficient]
    · simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eval_X]
  right_inv f := by
    apply hom_ext
    · intro p
      simp
    · intro i
      simp

@[simp]
theorem evalEquiv_apply (φ : P →* Sˣ) (x : I → Sˣ) :
    evalEquiv (φ, x) = eval φ x :=
  (rfl)

/-- The inverse universal property extracts the coefficient and variable images. -/
@[simp]
theorem evalEquiv_symm_apply (f : PosZero P I →+* S) :
    evalEquiv.symm f = ((Units.map f.toMonoidHom).comp (coefficient I),
      fun i ↦ Units.map f.toMonoidHom (X i)) :=
  (rfl)

variable [UniqueProds P]

/-- Evaluating in the original positive coordinates and formal coefficient units is the identity. -/
@[simp]
theorem eval_self : eval (coefficient (P := P) I) (X : I → Pos P I) = RingHom.id _ := by
  apply hom_ext <;> simp

end Eval

section Rename

variable [CommMonoid P] [UniqueProds P]

/-- Renaming the coordinate variables in a subtraction-free rational function. -/
def rename (r : I → J) : PosZero P I →+* PosZero P J :=
  TotalQuotient.polynomialRename r

@[simp]
theorem rename_X (r : I → J) (i : I) :
    rename (P := P) r (X i : Pos P I) = (X (P := P) (r i) : Pos P J) :=
  TotalQuotient.polynomialRename_X r i

@[simp]
theorem rename_algebraMap (r : I → J) (p : MvPolynomial I (MonoidAlgebra ℕ P)) :
    rename r (algebraMap (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I) p) =
      algebraMap (MvPolynomial J (MonoidAlgebra ℕ P)) (PosZero P J) (MvPolynomial.rename r p) :=
  TotalQuotient.polynomialRename_algebraMap r p

@[simp]
theorem rename_id : rename (P := P) (id : I → I) = RingHom.id (PosZero P I) :=
  TotalQuotient.polynomialRename_id

/-- Evaluating after renaming is evaluation at the pulled-back coordinate family. -/
@[simp]
theorem eval_rename {S : Type*} [Semifield S] [Subsingleton (AddUnits S)]
    (r : I → J) (φ : P →* Sˣ) (x : J → Sˣ) (a : PosZero P I) :
    eval φ x (rename r a) = eval φ (x ∘ r) a :=
  TotalQuotient.polynomialEval_polynomialRename r _ _ x a

/-- Evaluation as a homomorphism commutes with renaming. -/
@[simp]
theorem eval_comp_rename {S : Type*} [Semifield S] [Subsingleton (AddUnits S)]
    (r : I → J) (φ : P →* Sˣ) (x : J → Sˣ) :
    (eval φ x).comp (rename r) = eval φ (x ∘ r) :=
  RingHom.ext (eval_rename r φ x)

/-- Renaming respects composition of index maps. -/
theorem rename_comp_rename {L : Type*} (r : I → J) (s : J → L) :
    (rename s : PosZero P J →+* _).comp (rename r) = rename (s ∘ r) :=
  TotalQuotient.polynomialRename_comp_polynomialRename r s

/-- Renaming twice composes the index maps. -/
@[simp]
theorem rename_rename {L : Type*} (r : I → J) (s : J → L) (a : PosZero P I) :
    rename s (rename r a) = rename (s ∘ r) a :=
  TotalQuotient.polynomialRename_polynomialRename r s a

end Rename

section RenameGroup

variable [CommGroup P] [UniqueProds P]

@[simp]
theorem rename_coefficient (r : I → J) (p : P) :
    rename r (coefficient I p) = (coefficient J p : PosZero P J) := by
  simp only [rename, val_coefficient, TotalQuotient.polynomialRename_algebraMap_C]

end RenameGroup

section Laurent

variable [CommMonoid P]

/-- The initial Laurent chart in the positive total quotient. -/
def laurentChart : LaurentRing (MonoidAlgebra ℕ P) I →ₐ[MonoidAlgebra ℕ P] PosZero P I :=
  LaurentRing.aeval (X : I → Pos P I)

/-- The positive Laurent chart evaluates at the canonical units of the polynomial total
quotient. -/
theorem laurentChart_eq_aeval_polynomialX :
    laurentChart (P := P) (I := I) =
      LaurentRing.aeval (TotalQuotient.polynomialX (R := MonoidAlgebra ℕ P) (I := I)) :=
  (rfl)

@[simp]
theorem laurentChart_X (i : I) :
    laurentChart (LaurentRing.X i) = ((X i : Pos P I) : PosZero P I) :=
  LaurentRing.aeval_X _ i

/-- Along `MvPolynomial.toLaurent`, the chart is the canonical map from the polynomial
semiring into its total quotient. -/
@[simp]
theorem laurentChart_toLaurent (p : MvPolynomial I (MonoidAlgebra ℕ P)) :
    laurentChart (MvPolynomial.toLaurent p) = algebraMap (MvPolynomial I (MonoidAlgebra ℕ P)) _ p :=
  AlgHom.congr_fun LaurentRing.aeval_polynomialX_comp_toLaurent p

/-- The formal Laurent monomials remain independent in the positive total quotient. -/
theorem laurentChart_injective :
    Function.Injective (laurentChart (P := P) (I := I)) := by
  apply (LaurentRing.aeval_injective_iff (X : I → Pos P I)).mpr
  intro p q hpq
  apply FaithfulSMul.algebraMap_injective (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I)
  rw [← laurentChart_toLaurent, ← laurentChart_toLaurent]
  simpa only [laurentChart, LaurentRing.aeval_toLaurent] using hpq

end Laurent

section FractionRing

variable [CommMonoid P] [UniqueProds P]

omit [UniqueProds P] in
private def integralPolynomial :
    MvPolynomial I (MonoidAlgebra ℕ P) →+* FractionRing (LaurentRing (MonoidAlgebra ℤ P) I) :=
  (algebraMap _ _).comp ((LaurentRing.natCoeffMap P I).comp MvPolynomial.toLaurent.toRingHom)

omit [UniqueProds P] in
private theorem integralPolynomial_injective :
    Function.Injective (integralPolynomial (P := P) (I := I)) :=
  (IsFractionRing.injective (LaurentRing (MonoidAlgebra ℤ P) I)
    (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I))).comp
    (LaurentRing.natCoeffMap_injective.comp (MvPolynomial.toLaurent_injective
      (R := MonoidAlgebra ℕ P) (K := I)))

variable (P I) in
/-- The embedding of positive rational functions into the fraction field of the integral
Laurent ring, induced by inclusion of the natural coefficients into the integers. -/
def toFractionRing :
    PosZero P I →+* FractionRing (LaurentRing (MonoidAlgebra ℤ P) I) :=
  TotalQuotient.liftToSemifield integralPolynomial fun _ ↦
    (map_eq_zero_iff _ integralPolynomial_injective).mp

/-- The integral comparison is injective on the whole positive ambient semifield. -/
theorem toFractionRing_injective :
    Function.Injective (toFractionRing P I) :=
  TotalQuotient.liftToSemifield_injective _ integralPolynomial_injective

@[simp]
theorem toFractionRing_algebraMap (p : MvPolynomial I (MonoidAlgebra ℕ P)) :
    toFractionRing P I (algebraMap (MvPolynomial I (MonoidAlgebra ℕ P)) _ p) =
      algebraMap _ (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I))
        (LaurentRing.natCoeffMap P I (MvPolynomial.toLaurent p)) :=
  TotalQuotient.liftToSemifield_algebraMap _ _ p

/-- The integral comparison sends a fraction to the quotient of the integral images of its
numerator and denominator. -/
theorem toFractionRing_mk' (p : MvPolynomial I (MonoidAlgebra ℕ P))
    (q : regulars (MvPolynomial I (MonoidAlgebra ℕ P))) :
    toFractionRing P I (IsLocalization.mk' (PosZero P I) p q) =
      algebraMap _ (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I))
        (LaurentRing.natCoeffMap P I (MvPolynomial.toLaurent p)) /
      algebraMap _ (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I))
        (LaurentRing.natCoeffMap P I
          (MvPolynomial.toLaurent (q : MvPolynomial I (MonoidAlgebra ℕ P)))) := by
  rw [TotalQuotient.mk'_eq_div, map_div₀, toFractionRing_algebraMap, toFractionRing_algebraMap]

/-- The integral comparison on the initial Laurent chart is the inclusion of its
natural coefficients into the integers. -/
@[simp]
theorem toFractionRing_laurentChart (p : LaurentRing (MonoidAlgebra ℕ P) I) :
    toFractionRing P I (laurentChart p) =
      algebraMap _ (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I))
        (LaurentRing.natCoeffMap P I p) := by
  have he : (toFractionRing P I).comp laurentChart.toRingHom =
      (algebraMap _ _).comp (LaurentRing.natCoeffMap P I) := by
    apply IsLocalization.ringHom_ext (S := LaurentRing (MonoidAlgebra ℕ P) I)
      (Submonoid.closure (Set.range (MvPolynomial.X : I → MvPolynomial I (MonoidAlgebra ℕ P))))
    exact RingHom.ext fun q ↦ by simp
  exact RingHom.congr_fun he p

/-- The integral comparison sends an initial coordinate to the corresponding Laurent variable. -/
@[simp]
theorem toFractionRing_X (i : I) :
    toFractionRing P I (X i : Pos P I) = algebraMap (LaurentRing (MonoidAlgebra ℤ P) I) _
      (LaurentRing.X i) := by
  simp [val_X]

/-- The integral comparison sends a formal coefficient unit to the corresponding formal
coefficient monomial in the fraction field. -/
@[simp]
theorem toFractionRing_coefficient {P : Type*} [CommGroup P] [UniqueProds P] (p : P) :
    toFractionRing P I (coefficient I p) =
      algebraMap (MonoidAlgebra ℤ P) (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I))
        (MonoidAlgebra.of ℤ P p) := by
  rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) I)]
  simp [val_coefficient, ← laurentChart.commutes, MonoidAlgebra.of_apply]

end FractionRing

section Subsingleton

variable [CommMonoid P] [Subsingleton P]

/-- With a one-element formal coefficient monoid, the positive total quotient is the
semifield of subtraction-free rational functions with natural coefficients. -/
def equivQsfZero : PosZero P I ≃+* QsfZero I :=
  let e := MvPolynomial.mapEquiv I (MonoidAlgebra.uniqueRingEquiv (R := ℕ) P)
  IsLocalization.ringEquivOfRingEquiv
    (M := regulars (MvPolynomial I (MonoidAlgebra ℕ P))) (T := regulars (MvPolynomial I ℕ))
    (PosZero P I) (QsfZero I) e (by
      have he : e.toMonoidHom = (e : MvPolynomial I (MonoidAlgebra ℕ P) →* MvPolynomial I ℕ) :=
        MonoidHom.ext fun _ ↦ rfl
      rw [he]
      exact map_regulars e)

/-- On polynomials, the one-element coefficient comparison applies the trivial monoid
algebra equivalence to the coefficients. -/
@[simp]
theorem equivQsfZero_algebraMap (p : MvPolynomial I (MonoidAlgebra ℕ P)) :
    equivQsfZero (algebraMap (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I) p) =
      algebraMap (MvPolynomial I ℕ) (QsfZero I)
        (MvPolynomial.map (MonoidAlgebra.uniqueRingEquiv (R := ℕ) P) p) := by
  rw [equivQsfZero, IsLocalization.ringEquivOfRingEquiv_eq, MvPolynomial.mapEquiv_apply]

/-- The one-element coefficient comparison preserves the initial variables. -/
@[simp]
theorem equivQsfZero_X (i : I) :
    equivQsfZero ((X i : Pos P I) : PosZero P I) = QsfZero.X i := by
  simp [val_X]

/-- Evaluating after the one-element coefficient comparison is specialization with trivial
coefficient values. -/
@[simp]
theorem eval_equivQsfZero {S : Type*} [Semifield S] [Subsingleton (AddUnits S)]
    (x : I → Sˣ) (a : PosZero P I) :
    QsfZero.eval x (equivQsfZero a) = eval 1 x a := by
  have h : (QsfZero.eval x).comp equivQsfZero.toRingHom = eval (1 : P →* Sˣ) x := by
    apply hom_ext_of
    · intro p
      simp only [Subsingleton.elim p 1, map_one]
    · intro i
      simp
  exact RingHom.congr_fun h a

end Subsingleton

end PosZero

namespace Pos

open CoefficientSemifield

section Rename

variable {P I J : Type*} [CommMonoid P] [UniqueProds P]

/-- Rename the variables of a nonzero subtraction-free rational function. -/
def rename (r : I → J) : CoefficientSemifieldHom (Pos P I) (Pos P J) :=
  (PosZero.rename r).mapUnits

@[simp]
theorem val_rename (r : I → J) (a : Pos P I) :
    (rename r a : PosZero P J) = PosZero.rename r a :=
  RingHom.val_mapUnits _ a

@[simp]
theorem rename_X (r : I → J) (i : I) :
    rename (P := P) r (PosZero.X i) = PosZero.X (r i) :=
  Units.ext <| by simp

/-- Renaming by the identity leaves every nonzero rational function unchanged. -/
@[simp]
theorem rename_id : rename (P := P) (id : I → I) = CoefficientSemifieldHom.id (Pos P I) :=
  CoefficientSemifieldHom.ext fun a ↦ Units.ext <| by simp [CoefficientSemifieldHom.id_apply]

/-- Two successive renamings act by the composite variable map on nonzero rational functions. -/
@[simp]
theorem rename_rename {K : Type*} (r : I → J) (s : J → K) (a : Pos P I) :
    rename s (rename r a) = rename (s ∘ r) a :=
  Units.ext <| by simp

end Rename

section Monoid

variable {P Q : Type*} [CommMonoid P] [UniqueProds P] [CoefficientSemifield Q] {I J : Type*}

/-- Evaluation of nonzero subtraction-free rational functions in a coefficient semifield,
for a multiplicative map on formal coefficients and a family of coordinate values. -/
def eval (φ : P →* Q) (x : I → Q) : CoefficientSemifieldHom (Pos P I) Q :=
  (PosZero.eval ((unitsWithZeroRingEquiv (P := Q)).symm.toMulEquiv.toMonoidHom.comp φ)
    fun i ↦ unitsWithZeroRingEquiv.symm (x i)).mapUnitsWithZero

/-- Evaluation in a coefficient semifield agrees with semiring evaluation after adjoining zero. -/
theorem coe_eval_apply (φ : P →* Q) (x : I → Q) (p : Pos P I) :
    (eval φ x p : WithZero Q) =
      PosZero.eval ((unitsWithZeroRingEquiv (P := Q)).symm.toMulEquiv.toMonoidHom.comp φ)
        (fun i ↦ unitsWithZeroRingEquiv.symm (x i)) p := by
  simp [eval]

@[simp]
theorem eval_X (φ : P →* Q) (x : I → Q) (i : I) : eval φ x (PosZero.X i) = x i := by
  apply WithZero.coe_injective
  simp [coe_eval_apply]

/-- Evaluating a renamed nonzero rational function pulls back the coordinate values. -/
@[simp]
theorem eval_rename (r : I → J) (φ : P →* Q) (x : J → Q) (a : Pos P I) :
    eval φ x (rename r a) = eval φ (x ∘ r) a := by
  apply WithZero.coe_injective
  simp [coe_eval_apply, Function.comp_def]

/-- A homomorphism applied to an evaluation specializes the coefficients and variables
to their images under that homomorphism. -/
@[simp]
theorem map_eval {T : Type*} [CoefficientSemifield T] (f : CoefficientSemifieldHom Q T)
    (φ : P →* Q) (x : I → Q) (a : Pos P I) :
    f (eval φ x a) = eval (f.toMonoidHom.comp φ) (f ∘ x) a := by
  have h (q : Q) : Units.map f.withZeroMap.toMonoidHom (unitsWithZeroRingEquiv.symm q) =
      unitsWithZeroRingEquiv.symm (f q) := Units.ext <| by simp
  apply WithZero.coe_injective
  rw [← CoefficientSemifieldHom.withZeroMap_coe, coe_eval_apply, coe_eval_apply, PosZero.map_eval]
  congr 2
  · exact MonoidHom.ext fun p ↦ h (φ p)
  · exact funext fun i ↦ h (x i)

end Monoid

section Group

variable {P Q : Type*} [CommGroup P] [UniqueProds P] [CoefficientSemifield Q] {I J : Type*}

@[simp]
theorem rename_coefficient (r : I → J) (p : P) :
    rename r (PosZero.coefficient I p) = PosZero.coefficient J p :=
  Units.ext <| by simp

@[simp]
theorem eval_coefficient (φ : P →* Q) (x : I → Q) (p : P) :
    eval φ x (PosZero.coefficient I p) = φ p := by
  apply WithZero.coe_injective
  simp [coe_eval_apply]

/-- A homomorphism out of the positive coefficient semifield is determined by the
formal coefficient monomials and the variables. -/
@[ext]
theorem hom_ext {f g : CoefficientSemifieldHom (Pos P I) Q}
    (hcoeff : ∀ p : P, f (PosZero.coefficient I p) = g (PosZero.coefficient I p))
    (hX : ∀ i : I, f (PosZero.X i) = g (PosZero.X i)) : f = g := by
  apply CoefficientSemifieldHom.withZeroMap_injective
  have h : f.withZeroMap.comp (withZeroUnitsRingEquiv (PosZero P I)).symm.toRingHom =
      g.withZeroMap.comp (withZeroUnitsRingEquiv (PosZero P I)).symm.toRingHom :=
    PosZero.hom_ext (fun p ↦ by simpa using congrArg WithZero.coe (hcoeff p))
      (fun i ↦ by simpa using congrArg WithZero.coe (hX i))
  simpa [RingHom.comp_assoc] using
    congrArg (·.comp (withZeroUnitsRingEquiv (PosZero P I)).toRingHom) h

/-- Restricting positive semiring evaluation to units gives evaluation in the coefficient
semifield of units. -/
theorem mapUnits_posZeroEval {S : Type*} [Semifield S] [Subsingleton (AddUnits S)]
    (φ : P →* Sˣ) (x : I → Sˣ) :
    (PosZero.eval φ x).mapUnits = eval φ x := by
  apply hom_ext
  · intro p
    apply Units.ext
    simp
  · intro i
    apply Units.ext
    simp

/-- Evaluation at the original formal coefficient units and variables is the identity. -/
@[simp]
theorem eval_self :
    eval (PosZero.coefficient (P := P) I) (PosZero.X : I → Pos P I) =
      CoefficientSemifieldHom.id (Pos P I) := by
  apply hom_ext <;> simp

/-- Renaming is evaluation at the renamed variables with the formal coefficients fixed. -/
theorem rename_eq_eval (r : I → J) :
    rename (P := P) r = eval (PosZero.coefficient (P := P) J) (fun i ↦ PosZero.X (r i)) := by
  apply hom_ext <;> simp

end Group

end Pos

end TauCeti
