/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.RingTheory.Localization.TotalQuotient

import TauCeti.Algebra.MvPolynomial.ZeroSumFree
import TauCeti.Algebra.MonoidAlgebra.ZeroSumFree

/-!
# Total quotients of multivariate polynomial semirings

The variables become units in the total quotient over any commutative coefficient semiring.
Evaluation into a zero-sum-free semifield extends to the total quotient when the coefficient
map reflects zero and the variables are sent to units. This also gives renaming over a
zero-sum-free, additively cancellative semiring domain, even along a noninjective map of variable
sets.
-/

public section

noncomputable section

namespace TauCeti.TotalQuotient

variable {R S T I J K : Type*} [CommSemiring R]

/-- The unit of the total quotient corresponding to a polynomial variable. -/
def polynomialX (i : I) : (TotalQuotient (MvPolynomial I R))ˣ :=
  (IsLocalization.map_units _ (⟨MvPolynomial.X i, mem_regulars.mpr MvPolynomial.isRegular_X⟩ :
    regulars (MvPolynomial I R))).unit

theorem val_polynomialX (i : I) :
    (polynomialX (R := R) i : TotalQuotient (MvPolynomial I R)) =
      algebraMap (MvPolynomial I R) _ (MvPolynomial.X i) :=
  IsUnit.unit_spec _

/-- The coefficients and variables determine a homomorphism out of the total quotient. -/
theorem polynomial_hom_ext [Semiring T] {f g : TotalQuotient (MvPolynomial I R) →+* T}
    (hC : ∀ a : R, f (algebraMap R (TotalQuotient (MvPolynomial I R)) a) = g (algebraMap R _ a))
    (hX : ∀ i : I, f (polynomialX (R := R) i) = g (polynomialX (R := R) i)) : f = g := by
  apply IsLocalization.ringHom_ext (regulars (MvPolynomial I R))
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
  · simpa only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] using hC a
  · simpa only [RingHom.comp_apply, val_polynomialX] using hX i

variable [Semifield S] [Subsingleton (AddUnits S)]

/-- Evaluate a polynomial fraction at units, along a coefficient map that reflects zero. -/
def polynomialEval (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) (x : I → Sˣ) :
    TotalQuotient (MvPolynomial I R) →+* S :=
  liftToSemifield (MvPolynomial.eval₂Hom f fun i ↦ (x i : S)) fun p ↦ by
    rw [MvPolynomial.coe_eval₂Hom]
    exact (MvPolynomial.eval₂_eq_zero_iff hf fun i ↦ (x i).isUnit.mem_nonZeroDivisors).mp

@[simp]
theorem polynomialEval_algebraMap (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0)
    (x : I → Sˣ) (p : MvPolynomial I R) :
    polynomialEval f hf x (algebraMap (MvPolynomial I R) _ p) =
      MvPolynomial.eval₂ f (fun i ↦ (x i : S)) p := by
  rw [polynomialEval, liftToSemifield_algebraMap, MvPolynomial.coe_eval₂Hom]

@[simp]
theorem polynomialEval_algebraMap_C (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) (x : I → Sˣ)
    (a : R) :
    polynomialEval f hf x (algebraMap R _ a) = f a := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial I R) (TotalQuotient (MvPolynomial I R)),
    MvPolynomial.algebraMap_eq]
  simp

@[simp]
theorem polynomialEval_X (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) (x : I → Sˣ) (i : I) :
    polynomialEval f hf x (polynomialX (R := R) i) = x i := by
  simp [val_polynomialX]

/-- Evaluation of a fraction is the quotient of the evaluations of its numerator and denominator. -/
theorem polynomialEval_mk' (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) (x : I → Sˣ)
    (p : MvPolynomial I R) (q : regulars (MvPolynomial I R)) :
    polynomialEval f hf x (IsLocalization.mk' (TotalQuotient (MvPolynomial I R)) p q) =
      MvPolynomial.eval₂ f (fun i ↦ (x i : S)) p /
        MvPolynomial.eval₂ f (fun i ↦ (x i : S)) (q : MvPolynomial I R) := by
  simp only [polynomialEval, liftToSemifield_mk', MvPolynomial.coe_eval₂Hom]

section Rename

variable [IsDomain R] [IsCancelAdd R] [Subsingleton (AddUnits R)]

/-- Rename the variables of a polynomial fraction over a zero-sum-free, additively cancellative
semiring domain. -/
def polynomialRename (r : I → J) :
    TotalQuotient (MvPolynomial I R) →+* TotalQuotient (MvPolynomial J R) :=
  polynomialEval (S := TotalQuotient (MvPolynomial J R)) (algebraMap R _) (fun a ha ↦ by
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial J R) (TotalQuotient (MvPolynomial J R)),
      MvPolynomial.algebraMap_eq,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (MvPolynomial J R) _)] at ha
    exact MvPolynomial.C_eq_zero.mp ha) fun i ↦ polynomialX (r i)

@[simp]
theorem polynomialRename_X (r : I → J) (i : I) :
    polynomialRename (R := R) r (polynomialX (R := R) i) = polynomialX (R := R) (r i) := by
  rw [polynomialRename, polynomialEval_X]

@[simp]
theorem polynomialRename_algebraMap_C (r : I → J) (a : R) :
    polynomialRename r (algebraMap R (TotalQuotient (MvPolynomial I R)) a) =
      algebraMap R (TotalQuotient (MvPolynomial J R)) a := by
  rw [polynomialRename, polynomialEval_algebraMap_C]

@[simp]
theorem polynomialRename_algebraMap (r : I → J) (p : MvPolynomial I R) :
    polynomialRename r (algebraMap (MvPolynomial I R) (TotalQuotient (MvPolynomial I R)) p) =
      algebraMap (MvPolynomial J R) (TotalQuotient (MvPolynomial J R))
        (MvPolynomial.rename r p) := by
  have h : (polynomialRename (R := R) r).comp (algebraMap (MvPolynomial I R) _) =
      (algebraMap (MvPolynomial J R) (TotalQuotient (MvPolynomial J R))).comp
        (MvPolynomial.rename r).toRingHom :=
    MvPolynomial.ringHom_ext (fun a ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
        polynomialRename_algebraMap_C]) fun i ↦ by
      simp [← val_polynomialX]
  exact RingHom.congr_fun h p

/-- Renaming by the identity leaves every polynomial fraction unchanged. -/
@[simp]
theorem polynomialRename_id :
    polynomialRename (R := R) (id : I → I) = RingHom.id (TotalQuotient (MvPolynomial I R)) :=
  polynomial_hom_ext (fun a ↦ by simp) (fun i ↦ by simp)

/-- Renaming respects composition of variable maps. -/
theorem polynomialRename_comp_polynomialRename (r : I → J) (s : J → K) :
    (polynomialRename (R := R) s).comp (polynomialRename r) = polynomialRename (s ∘ r) :=
  polynomial_hom_ext (fun a ↦ by simp) (fun i ↦ by simp)

/-- Two successive renamings act by the composite variable map. -/
@[simp]
theorem polynomialRename_polynomialRename (r : I → J) (s : J → K)
    (a : TotalQuotient (MvPolynomial I R)) :
    polynomialRename s (polynomialRename r a) = polynomialRename (s ∘ r) a :=
  RingHom.congr_fun (polynomialRename_comp_polynomialRename r s) a

/-- After renaming, evaluation uses the coordinate family pulled back along the renaming map. -/
@[simp]
theorem polynomialEval_polynomialRename (r : I → J) (f : R →+* S)
    (hf : ∀ a, f a = 0 → a = 0) (x : J → Sˣ) (p : TotalQuotient (MvPolynomial I R)) :
    polynomialEval f hf x (polynomialRename r p) = polynomialEval f hf (x ∘ r) p := by
  rw [← RingHom.comp_apply]
  exact RingHom.congr_fun (polynomial_hom_ext (fun a ↦ by simp) (fun i ↦ by simp)) p

end Rename

end TauCeti.TotalQuotient
