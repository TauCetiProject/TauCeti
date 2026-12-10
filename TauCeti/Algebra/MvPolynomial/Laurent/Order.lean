/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Valuation
public import TauCeti.Algebra.MvPolynomial.Laurent.Sum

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
  AddMonoidAlgebra.fractionWeightValuation R (Finsupp.applyAddHom i)

/-- The order of a Laurent polynomial is the least exponent in its finite support. -/
theorem variableOrder_algebraMap (i : K) (p : LaurentRing R K) :
    variableOrder R i (algebraMap (LaurentRing R K) F p) =
      p.coeff.support.inf (fun m ↦ (m i : WithTop ℤ)) := by
  rw [variableOrder, AddMonoidAlgebra.fractionWeightValuation_algebraMap,
    AddMonoidAlgebra.weightValuation_apply]
  simp [AddMonoidAlgebra.infDegree, Finsupp.applyAddHom_apply]

/-- A nonzero Laurent monomial has order its exponent in the selected variable. -/
@[simp]
theorem variableOrder_algebraMap_single (i : K) (m : K →₀ ℤ) {r : R} (hr : r ≠ 0) :
    variableOrder R i (algebraMap (LaurentRing R K) F (AddMonoidAlgebra.single m r)) = m i := by
  rw [variableOrder, AddMonoidAlgebra.fractionWeightValuation_algebraMap,
    AddMonoidAlgebra.weightValuation_single _ _ hr, Finsupp.applyAddHom_apply]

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

/-- If the inverse regrouping has nonnegative order in the uninverted left variables,
then the Laurent polynomial already has nonnegative exponents in those variables. -/
theorem mem_partiallyLaurent_of_variableOrder_partiallyLaurentSumAlgEquiv_symm_nonneg
    {J : Type*} {T : Set J} {S : Set K} {p : LaurentRing (partiallyLaurent R T) K}
    (h : ∀ i ∉ S, 0 ≤ variableOrder R (Sum.inl i : K ⊕ J)
      (algebraMap (LaurentRing R (K ⊕ J)) (FractionRing (LaurentRing R (K ⊕ J)))
        ((partiallyLaurentSumAlgEquiv R K T).symm p : LaurentRing R (K ⊕ J)))) :
    p ∈ partiallyLaurent (partiallyLaurent R T) S := by
  classical
  rw [mem_partiallyLaurent_iff]
  intro a ha i hi
  let q := (partiallyLaurentSumAlgEquiv R K T).symm p
  have hord := h i hi
  rw [variableOrder_algebraMap, Finset.le_inf_iff] at hord
  have ha0 : (p.coeff a : LaurentRing R J).coeff ≠ 0 :=
    fun hc ↦ Finsupp.mem_support_iff.mp ha (Subtype.ext (AddMonoidAlgebra.coeff_injective hc))
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr ha0
  let n : (K ⊕ J) →₀ ℤ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)
  have hcoeff : (q : LaurentRing R (K ⊕ J)).coeff n = (p.coeff a : LaurentRing R J).coeff b := by
    simpa only [q, AlgEquiv.apply_symm_apply, n] using
      (coeff_coeff_partiallyLaurentSumAlgEquiv q a b).symm
  have hn : n ∈ (q : LaurentRing R (K ⊕ J)).coeff.support := by
    rw [Finsupp.mem_support_iff, hcoeff]
    exact Finsupp.mem_support_iff.mp hb
  have hn0 := hord n hn
  have hcoord : n (Sum.inl i) = a i := by simp [n]
  exact hcoord ▸ WithTop.coe_le_coe.mp hn0

end TauCeti.LaurentRing
