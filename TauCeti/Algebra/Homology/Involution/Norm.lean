/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.HomotopyFixedPoints
public import TauCeti.Algebra.Homology.Involution.HomotopyOrbits
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The norm map from homotopy orbits to homotopy fixed points

Let `T` be an involution of a chain complex `X`. The **transfer** `X_{hC₂} ⟶ X`
(`ChainComplex.homotopyOrbitsTransfer`) sends `x ⊗ e₀` to `x + T x` and `x ⊗ e_s` to `0` for
`s > 0`. Its values are strictly invariant under `T`, so it lifts to the **norm map**
`X_{hC₂} ⟶ X^{hC₂}` (`ChainComplex.homotopyOrbitsNorm`), which sends `x ⊗ e₀` to the element with
coefficients `(x + T x, 0, 0, …)`.

For the complex `Hom_R(DC, C)` of a complex `C` of finitely generated projective modules, with the
involution transposing a map, the norm map is Ranicki's symmetrization map `1 + T : Q_n(C) ⟶ Qⁿ(C)`
from quadratic to symmetric structures.

## Main definitions

* `ChainComplex.homotopyOrbitsTransfer`: the transfer `X_{hC₂} ⟶ X`.
* `ChainComplex.homotopyOrbitsNorm`: the norm map `X_{hC₂} ⟶ X^{hC₂}`.

## Main results

* `ChainComplex.homotopyOrbitsIncl_zero_homotopyOrbitsNorm_f`,
  `ChainComplex.homotopyOrbitsIncl_succ_homotopyOrbitsNorm_f`: the norm map on the summands.
* `ChainComplex.homotopyOrbitsNorm_comp_homotopyFixedPointsπ`: the norm map lifts the transfer.
* `ChainComplex.homotopyOrbitsι_comp_homotopyOrbitsTransfer`: on `X` the transfer is `1 + T`.
* `ChainComplex.homotopyOrbitsMap_comp_homotopyOrbitsNorm`: the norm map is natural.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape HomologicalComplex

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]
  {X Y : ChainComplex C ℤ} {T : X ⟶ X} {hT : T ≫ T = 𝟙 X} {T' : Y ⟶ Y} {hT' : T' ≫ T' = 𝟙 Y}

variable (X T hT) in
/-- The **transfer** `X_{hC₂} ⟶ X`, which sends `x ⊗ e₀` to `x + T x` and `x ⊗ e_s` to `0` for
`s > 0`. -/
def homotopyOrbitsTransfer : X.homotopyOrbits T hT ⟶ X where
  f n := X.homotopyOrbitsDesc T hT fun s p h ↦
    if hs : s = 0 then (𝟙 _ + T.f p) ≫ (X.XIsoOfEq (by subst hs; simpa using h)).hom else 0
  comm' n m h := by
    simp only [ComplexShape.down_Rel] at h
    ext s p hp
    rcases s with _ | _ | s
    · obtain rfl : p = n := by simpa using hp
      rw [homotopyOrbitsIncl_zero_d_assoc X T hT hp (show m + (0 : ℕ) = m by simp)]
      simp [Preadditive.add_comp, Preadditive.comp_add]
    · obtain rfl : p = m := by push_cast at hp; omega
      rw [homotopyOrbitsIncl_succ_d_assoc X T hT 0 hp (q := p - 1) (by simp) (by simp)]
      simp [Preadditive.add_comp, f_comp_f_of_comp_eq_id hT p]
      abel
    · rw [homotopyOrbitsIncl_succ_d_assoc X T hT (s + 1) hp (q := p - 1) (by omega)
        (by push_cast at hp ⊢; omega)]
      simp

/-- The transfer sends `x ⊗ e₀` to `x + T x`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsIncl_zero_homotopyOrbitsTransfer_f {p n : ℤ} (h : p + (0 : ℕ) = n) :
    X.homotopyOrbitsIncl T hT 0 h ≫ (X.homotopyOrbitsTransfer T hT).f n =
      (𝟙 _ + T.f p) ≫ (X.XIsoOfEq (by simpa using h)).hom := by
  simp [homotopyOrbitsTransfer]

/-- The transfer sends `x ⊗ e_{s + 1}` to `0`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsIncl_succ_homotopyOrbitsTransfer_f (s : ℕ) {p n : ℤ} (h : p + (s + 1 : ℕ) = n) :
    X.homotopyOrbitsIncl T hT (s + 1) h ≫ (X.homotopyOrbitsTransfer T hT).f n = 0 := by
  simp [homotopyOrbitsTransfer]

/-- The composite `X ⟶ X_{hC₂} ⟶ X` of the inclusion and the transfer is `1 + T`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsι_comp_homotopyOrbitsTransfer :
    X.homotopyOrbitsι T hT ≫ X.homotopyOrbitsTransfer T hT = 𝟙 X + T := by
  ext n
  simp

/-- The transfer is natural. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsMap_comp_homotopyOrbitsTransfer (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    homotopyOrbitsMap hT hT' f hf ≫ Y.homotopyOrbitsTransfer T' hT' =
      X.homotopyOrbitsTransfer T hT ≫ f := by
  have hfp (p : ℤ) : T.f p ≫ f.f p = f.f p ≫ T'.f p := by
    rw [← comp_f, hf, comp_f]
  ext n s p h
  rcases s with _ | s
  · obtain rfl : p = n := by simpa using h
    simp [Preadditive.add_comp, Preadditive.comp_add, hfp p]
  · simp

/-- In each degree the transfer factors through `1 + T`: it is `g ≫ (1 + T)` for some morphism `g`
from the term of `X_{hC₂}` to that of `X`. -/
lemma exists_homotopyOrbitsTransfer_f_eq (n : ℤ) :
    ∃ g : (X.homotopyOrbits T hT).X n ⟶ X.X n,
      (X.homotopyOrbitsTransfer T hT).f n = g ≫ (𝟙 _ + T.f n) := by
  refine ⟨X.homotopyOrbitsDesc T hT fun s p h ↦
    if hs : s = 0 then (X.XIsoOfEq (by subst hs; simpa using h)).hom else 0, ?_⟩
  ext s p h
  rcases s with _ | s
  · obtain rfl : p = n := by simpa using h
    simp
  · simp

/-- The transfer takes values in the invariants of the involution. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsTransfer_comp_involution :
    X.homotopyOrbitsTransfer T hT ≫ T = X.homotopyOrbitsTransfer T hT := by
  ext n s p h
  rcases s with _ | s
  · obtain rfl : p = n := by simpa using h
    simp [Preadditive.add_comp, f_comp_f_of_comp_eq_id hT p, add_comm]
  · simp

/-! ### The norm map -/

variable [HasProductsOfShape ℕ C]

variable (X T hT) in
/-- The **norm map** `X_{hC₂} ⟶ X^{hC₂}`, which sends `x ⊗ e₀` to the element with coefficients
`(x + T x, 0, 0, …)` and `x ⊗ e_s` to `0` for `s > 0`. It is a chain map because the values of the
transfer are invariant under `T`. -/
def homotopyOrbitsNorm : X.homotopyOrbits T hT ⟶ X.homotopyFixedPoints T hT where
  f n := (X.homotopyOrbitsTransfer T hT).f n ≫ X.homotopyFixedPointsι T hT n
  comm' n m h := by
    have key : (X.homotopyOrbitsTransfer T hT).f n ≫ (𝟙 _ - T.f n) = 0 := by
      rw [Preadditive.comp_sub, ← comp_f,
        homotopyOrbitsTransfer_comp_involution, Category.comp_id, sub_self]
    rw [Category.assoc, homotopyFixedPointsι_d h, Preadditive.comp_add, Linear.comp_units_smul,
      reassoc_of% key, zero_comp, smul_zero, add_zero, Hom.comm_assoc]

/-- In each degree the norm map is the transfer followed by the inclusion `x ↦ (x, 0, 0, …)`. -/
lemma homotopyOrbitsNorm_f (n : ℤ) :
    (X.homotopyOrbitsNorm T hT).f n =
      (X.homotopyOrbitsTransfer T hT).f n ≫ X.homotopyFixedPointsι T hT n :=
  (rfl)

/-- The coefficient of the norm map in position `0` is the transfer. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsNorm_f_coeff_zero (n : ℤ) :
    (X.homotopyOrbitsNorm T hT).f n ≫ X.homotopyFixedPointsCoeff T hT n 0 =
      (X.homotopyOrbitsTransfer T hT).f n ≫ (X.XIsoOfEq (by simp)).hom := by
  simp [homotopyOrbitsNorm_f]

/-- The coefficients of the norm map in positive positions vanish. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsNorm_f_coeff_succ (n : ℤ) (s : ℕ) :
    (X.homotopyOrbitsNorm T hT).f n ≫ X.homotopyFixedPointsCoeff T hT n (s + 1) = 0 := by
  simp [homotopyOrbitsNorm_f]

/-- The norm map sends `x ⊗ e₀` to the element with coefficients `(x + T x, 0, 0, …)`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsIncl_zero_homotopyOrbitsNorm_f {p n : ℤ} (h : p + (0 : ℕ) = n) :
    X.homotopyOrbitsIncl T hT 0 h ≫ (X.homotopyOrbitsNorm T hT).f n =
      (𝟙 _ + T.f p) ≫ (X.XIsoOfEq (by simpa using h)).hom ≫ X.homotopyFixedPointsι T hT n := by
  simp [homotopyOrbitsNorm_f]

/-- The norm map sends `x ⊗ e_{s + 1}` to `0`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsIncl_succ_homotopyOrbitsNorm_f (s : ℕ) {p n : ℤ} (h : p + (s + 1 : ℕ) = n) :
    X.homotopyOrbitsIncl T hT (s + 1) h ≫ (X.homotopyOrbitsNorm T hT).f n = 0 := by
  simp [homotopyOrbitsNorm_f]

/-- The norm map lifts the transfer along `X^{hC₂} ⟶ X`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsNorm_comp_homotopyFixedPointsπ :
    X.homotopyOrbitsNorm T hT ≫ X.homotopyFixedPointsπ T hT = X.homotopyOrbitsTransfer T hT := by
  ext n : 1
  simp

/-- The norm map is natural. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsMap_comp_homotopyOrbitsNorm (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    homotopyOrbitsMap hT hT' f hf ≫ Y.homotopyOrbitsNorm T' hT' =
      X.homotopyOrbitsNorm T hT ≫ homotopyFixedPointsMap hT hT' f hf := by
  ext n : 1
  simp only [comp_f, homotopyOrbitsNorm_f, Category.assoc,
    homotopyFixedPointsι_homotopyFixedPointsMap_f]
  simp only [← Category.assoc, ← comp_f, homotopyOrbitsMap_comp_homotopyOrbitsTransfer]

end ChainComplex
