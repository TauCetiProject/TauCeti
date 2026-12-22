/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Valuation
public import TauCeti.Algebra.MvPolynomial.Laurent.Partial

/-!
# Order in a Laurent variable

The order in a Laurent variable is the least exponent of that variable in the support.
This defines an additive valuation on the fraction field, with value `⊤` at zero.
Testing this valuation in each variable outside the inverted set characterizes the
partially Laurent subalgebra inside the full Laurent ring.
-/

public section

noncomputable section

namespace TauCeti.LaurentRing

variable {R K F : Type*} [CommRing R] [IsDomain R] [Field F]
  [Algebra (LaurentRing R K) F] [IsFractionRing (LaurentRing R K) F]

variable (R) in
/-- The order on the fraction field in the variable indexed by `i`. -/
def variableOrder (i : K) : AddValuation F (WithTop ℤ) :=
  AddMonoidAlgebra.fractionWeightValuation R (FunLike.evalAddMonoidHom (K →₀ ℤ) i)

/-- The order of a Laurent polynomial is the least exponent in its finite support. -/
theorem variableOrder_algebraMap (i : K) (p : LaurentRing R K) :
    variableOrder R i (algebraMap (LaurentRing R K) F p) =
      p.coeff.support.inf (fun m ↦ (m i : WithTop ℤ)) := by
  rw [variableOrder, AddMonoidAlgebra.fractionWeightValuation_algebraMap,
    AddMonoidAlgebra.weightValuation_apply]
  simp [AddMonoidAlgebra.infDegree, FunLike.evalAddMonoidHom_apply]

/-- A nonzero Laurent monomial has order its exponent in the selected variable. -/
@[simp]
theorem variableOrder_algebraMap_single (i : K) (m : K →₀ ℤ) {r : R} (hr : r ≠ 0) :
    variableOrder R i (algebraMap (LaurentRing R K) F (AddMonoidAlgebra.single m r)) = m i := by
  rw [variableOrder, AddMonoidAlgebra.fractionWeightValuation_algebraMap,
    AddMonoidAlgebra.weightValuation_single _ _ hr, FunLike.evalAddMonoidHom_apply]

/-- The order of a Laurent generator is its exponent in the selected variable. -/
@[simp]
theorem variableOrder_algebraMap_X (i j : K) :
    variableOrder R i (algebraMap (LaurentRing R K) F (X j)) = Finsupp.single j (1 : ℤ) i := by
  rw [X_def, variableOrder_algebraMap_single _ _ one_ne_zero]

/-- The order of a polynomial in a variable is the least exponent of that variable in its
support. -/
theorem variableOrder_algebraMap_toLaurent (i : K) (p : MvPolynomial K R) :
    variableOrder R i (algebraMap (LaurentRing R K) F (MvPolynomial.toLaurent p)) =
      p.support.inf (fun m ↦ ((m i : ℤ) : WithTop ℤ)) := by
  classical
  rw [variableOrder_algebraMap, MvPolynomial.support_toLaurent, Finset.inf_image]
  simp [Function.comp_def]

variable (F) in
/-- A Laurent polynomial is partially Laurent precisely when its orders in the uninverted
variables are nonnegative. -/
theorem mem_partiallyLaurent_iff_variableOrder_nonneg (p : LaurentRing R K) (S : Set K) :
    p ∈ partiallyLaurent R S ↔ ∀ i ∉ S,
      0 ≤ variableOrder R i (algebraMap (LaurentRing R K) F p) := by
  simp only [mem_partiallyLaurent_iff, variableOrder_algebraMap, Finset.le_inf_iff,
    ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact ⟨fun h i hi m hm ↦ h m hm i hi, fun h m hm i hi ↦ h i hi m hm⟩

end TauCeti.LaurentRing
