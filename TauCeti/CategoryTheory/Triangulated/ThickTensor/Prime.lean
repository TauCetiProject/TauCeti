/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal

/-!
# Prime thick tensor ideals

A proper thick tensor ideal `P` is prime if `X ⊗ Y ∈ P` implies `X ∈ P` or `Y ∈ P`. These are the
points of the Balmer spectrum. This file proves that there are enough of them. As for a commutative
ring, a thick tensor ideal that does not meet a tensor-multiplicative class of objects is contained
in a prime that does not meet it. So a proper ideal is contained in a prime, and the objects common
to all primes above an ideal are those with a tensor power in the ideal.

The existence of primes needs a braiding and the exactness of the functors `X ⊗ -`. The octahedral
axiom is not needed. Without a braiding, the ideals of this file are left ideals.

## Main declarations

* `CategoryTheory.ObjectProperty.IsPrimeThickTensorIdeal`: prime thick tensor ideals;
* `CategoryTheory.ObjectProperty.isPrimeThickTensorIdeal_eventually`: the limit of a family of
  primes along an ultrafilter is prime;
* `CategoryTheory.ObjectProperty.isPrimeThickTensorIdeal_of_maximal_disjoint`: an ideal that is
  maximal among those disjoint from a multiplicative class is prime;
* `CategoryTheory.ObjectProperty.exists_le_isPrimeThickTensorIdeal_disjoint`: existence of primes;
* `CategoryTheory.ObjectProperty.forall_isPrimeThickTensorIdeal_iff_exists_tensorPow`: the
  intersection of the primes above an ideal.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Definition 2.1, Lemma 2.2, Proposition 2.3 and Corollary 2.4.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated TauCeti

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- A thick tensor ideal is prime if it is not the whole category and contains one of the factors
of every tensor product that it contains. -/
class IsPrimeThickTensorIdeal (P : ObjectProperty C) : Prop extends P.IsThickTensorIdeal where
  ne_top : P ≠ ⊤
  prop_or_prop {X Y : C} : P (X ⊗ Y) → P X ∨ P Y

section Basic

variable (P : ObjectProperty C)

/-- A thick tensor ideal is the whole category exactly when it contains the tensor unit. -/
lemma eq_top_iff_prop_unit [P.IsThickTensorIdeal] : P = ⊤ ↔ P (𝟙_ C) :=
  ⟨fun h ↦ h ▸ trivial, P.eq_top_of_prop_unit⟩

/-- A prime thick tensor ideal does not contain the tensor unit. -/
lemma not_prop_unit [P.IsPrimeThickTensorIdeal] : ¬ P (𝟙_ C) :=
  fun h ↦ IsPrimeThickTensorIdeal.ne_top (P.eq_top_of_prop_unit h)

/-- A prime thick tensor ideal that contains a tensor power of an object contains the object. -/
lemma prop_of_prop_tensorPow [P.IsPrimeThickTensorIdeal] {X : C} {n : ℕ}
    (h : P (tensorPow X n)) : P X := by
  induction n with
  | zero => exact (P.not_prop_unit h).elim
  | succ n ih => exact (IsPrimeThickTensorIdeal.prop_or_prop h).elim id ih

/-- The inverse image of a prime thick tensor ideal along a monoidal triangle functor is prime. -/
instance {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
    [P.IsPrimeThickTensorIdeal] (F : D ⥤ C) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] :
    (P.inverseImage F).IsPrimeThickTensorIdeal where
  ne_top h := P.not_prop_unit <| P.prop_of_iso (Functor.Monoidal.εIso F).symm <|
    (P.inverseImage F).eq_top_iff_prop_unit.mp h
  prop_or_prop {X Y} h := IsPrimeThickTensorIdeal.prop_or_prop (P := P)
    (P.prop_of_iso (Functor.Monoidal.μIso F X Y).symm h)

/-- The union of a nonempty directed family of thick tensor ideals is a thick tensor ideal. -/
lemma isThickTensorIdeal_sSup {c : Set (ObjectProperty C)} (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : ∀ Q ∈ c, Q.IsThickTensorIdeal) :
    (sSup c).IsThickTensorIdeal := by
  have mem (X : C) : sSup c X ↔ ∃ Q ∈ c, Q X := by simp [sSup_apply]
  have : (sSup c).IsStableUnderRetracts := ⟨fun r hY ↦ by
    obtain ⟨Q, hQ, hY⟩ := (mem _).mp hY
    have := h Q hQ
    exact (mem _).mpr ⟨Q, hQ, Q.prop_of_retract r hY⟩⟩
  have : (sSup c).IsTriangulated :=
    { exists_zero := by
        obtain ⟨Q, hQ⟩ := hc
        have := h Q hQ
        obtain ⟨Z, hZ, hZQ⟩ := Q.exists_prop_of_containsZero
        exact ⟨Z, hZ, (mem _).mpr ⟨Q, hQ, hZQ⟩⟩
      isStableUnderShiftBy := fun a ↦ ⟨fun X hX ↦ by
        obtain ⟨Q, hQ, hX⟩ := (mem _).mp hX
        have := h Q hQ
        exact (mem _).mpr ⟨Q, hQ, Q.le_shift a X hX⟩⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
        obtain ⟨Q₁, hQ₁, h₁⟩ := (mem _).mp h₁
        obtain ⟨Q₃, hQ₃, h₃⟩ := (mem _).mp h₃
        obtain ⟨Q, hQ, le₁, le₃⟩ := hdir Q₁ hQ₁ Q₃ hQ₃
        have := h Q hQ
        exact (mem _).mpr ⟨Q, hQ, Q.ext_of_isTriangulatedClosed₂ T hT (le₁ _ h₁) (le₃ _ h₃)⟩ }
  refine .mk' _ fun X Y hY ↦ ?_
  obtain ⟨Q, hQ, hY⟩ := (mem _).mp hY
  have := h Q hQ
  exact (mem _).mpr ⟨Q, hQ, prop_tensor_of_tensorLE_top X hY⟩

section Filter

variable {ι : Type*} (P : ι → ObjectProperty C)

/-- For a family of thick tensor ideals and a filter on the index type, the objects that belong to
eventually all members of the family form a thick tensor ideal. -/
lemma isThickTensorIdeal_eventually (F : Filter ι) [∀ i, (P i).IsThickTensorIdeal] :
    IsThickTensorIdeal fun X : C ↦ ∀ᶠ i in F, P i X :=
  have : IsStableUnderRetracts fun X : C ↦ ∀ᶠ i in F, P i X :=
    ⟨fun r h ↦ h.mono fun i ↦ (P i).prop_of_retract r⟩
  { exists_zero := ⟨_, isZero_zero C, .of_forall fun i ↦ (P i).prop_zero⟩
    isStableUnderShiftBy := fun a ↦ ⟨fun X h ↦ h.mono fun i ↦ (P i).le_shift a X⟩
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ (h₁.and h₃).mono fun i h ↦
      (P i).ext_of_isTriangulatedClosed₂ T hT h.1 h.2
    prop_tensor := fun X _ _ h ↦ h.mono fun _ ↦ prop_tensor_of_tensorLE_top X }

/-- For a family of prime thick tensor ideals and an ultrafilter on the index type, the objects
that belong to eventually all members of the family form a prime thick tensor ideal. -/
theorem isPrimeThickTensorIdeal_eventually (F : Ultrafilter ι)
    [∀ i, (P i).IsPrimeThickTensorIdeal] :
    IsPrimeThickTensorIdeal fun X : C ↦ ∀ᶠ i in F, P i X where
  toIsThickTensorIdeal := isThickTensorIdeal_eventually P F
  ne_top h := by
    have hF : ∀ᶠ i in F, P i (𝟙_ C) := (congr_fun h (𝟙_ C)).mpr trivial
    obtain ⟨i, hi⟩ := hF.exists
    exact (P i).not_prop_unit hi
  prop_or_prop h := Ultrafilter.eventually_or.mp <|
    h.mono fun _ ↦ IsPrimeThickTensorIdeal.prop_or_prop

end Filter

end Basic

section Braided

variable [BraidedCategory C] (P : ObjectProperty C)

/-- In a braided category a thick tensor ideal also absorbs tensor products on the right. -/
lemma prop_tensor_right [P.IsThickTensorIdeal] {X : C} (hX : P X) (Y : C) : P (X ⊗ Y) :=
  P.prop_of_iso (β_ Y X) (prop_tensor_of_tensorLE_top Y hX)

/-- A prime thick tensor ideal contains a tensor product exactly when it contains a factor. -/
lemma prop_tensor_iff [P.IsPrimeThickTensorIdeal] {X Y : C} : P (X ⊗ Y) ↔ P X ∨ P Y :=
  ⟨IsPrimeThickTensorIdeal.prop_or_prop,
    fun h ↦ h.elim (fun h ↦ P.prop_tensor_right h Y) (prop_tensor_of_tensorLE_top X)⟩

/-- The ideal quotient of a thick tensor ideal by an object `X`, the class of all `Y` with `X ⊗ Y`
in the ideal, is a thick tensor ideal. -/
instance isThickTensorIdeal_inverseImage_tensorLeft [P.IsThickTensorIdeal] (X : C)
    [(tensorLeft X).CommShift ℤ] [(tensorLeft X).IsTriangulated] :
    (P.inverseImage (tensorLeft X)).IsThickTensorIdeal :=
  .mk' _ fun Y Z hZ ↦ P.prop_of_iso
    ((α_ Y X Z).symm ≪≫ whiskerRightIso (β_ Y X) Z ≪≫ α_ X Y Z)
    (prop_tensor_of_tensorLE_top Y hZ)

variable [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]

/-- A thick tensor ideal that is maximal among those disjoint from a class of objects containing
the unit and closed under tensor products is prime. -/
theorem isPrimeThickTensorIdeal_of_maximal_disjoint (S : ObjectProperty C) [S.IsMonoidal]
    (h : Maximal (fun Q : ObjectProperty C ↦ Q.IsThickTensorIdeal ∧ Disjoint Q S) P) :
    P.IsPrimeThickTensorIdeal := by
  have hP := h.prop.1
  have disj {X : C} (hX : P X) (hS : S X) : False :=
    Prop.disjoint_iff.mp (Pi.disjoint_iff.mp h.prop.2 X) ⟨hX, hS⟩
  -- An ideal strictly above `P` meets `S`.
  have meets {X : C} (hX : ¬ P X) :
      ∃ Z, S Z ∧ (P ⊔ singleton X).thickTensorIdealClosure Z := by
    by_contra! hZ
    refine hX (h.le_of_ge ⟨inferInstance, Pi.disjoint_iff.mpr fun Z ↦ Prop.disjoint_iff.mpr ?_⟩
      (le_sup_left.trans (le_thickTensorIdealClosure _)) X
      (le_thickTensorIdealClosure _ X (Or.inr ((singleton_iff _ _).mpr rfl))))
    exact fun h ↦ hZ Z h.2 h.1
  refine { ne_top := fun h ↦ disj (h ▸ trivial) S.prop_unit, prop_or_prop := fun {X Y} hXY ↦ ?_ }
  by_contra! hne
  obtain ⟨s, hs, hsX⟩ := meets hne.1
  obtain ⟨t, ht, htY⟩ := meets hne.2
  -- Enlarge the two factors of `X ⊗ Y` one after the other, through the ideal quotients of `P`.
  have enlarge {Z W V : C} (hZW : P (Z ⊗ W))
      (hV : (P ⊔ singleton W).thickTensorIdealClosure V) : P (Z ⊗ V) :=
    (thickTensorIdealClosure_le_iff (Q := P.inverseImage (tensorLeft Z)) _).mpr
      (sup_le (fun _ ↦ prop_tensor_of_tensorLE_top Z) (singleton_le_iff.mpr hZW)) V hV
  have hts : P (t ⊗ s) := enlarge (P.prop_of_iso (β_ X t) (enlarge hXY htY)) hsX
  exact disj hts (prop_tensor ht hs)

/-- **Existence of primes.** A thick tensor ideal that is disjoint from a class of objects
containing the unit and closed under tensor products is contained in a prime thick tensor ideal
that is disjoint from this class. -/
theorem exists_le_isPrimeThickTensorIdeal_disjoint (J S : ObjectProperty C) [J.IsThickTensorIdeal]
    [S.IsMonoidal] (h : Disjoint J S) :
    ∃ P : ObjectProperty C, P.IsPrimeThickTensorIdeal ∧ J ≤ P ∧ Disjoint P S := by
  obtain ⟨P, hJP, hP⟩ := zorn_le_nonempty₀
    {Q : ObjectProperty C | Q.IsThickTensorIdeal ∧ Disjoint Q S}
    (fun c hc hchain Q hQ ↦ ⟨sSup c,
      ⟨isThickTensorIdeal_sSup ⟨Q, hQ⟩ hchain.directedOn fun Q hQ ↦ (hc hQ).1,
        sSup_disjoint_iff.mpr fun Q hQ ↦ (hc hQ).2⟩, fun _ ↦ le_sSup⟩) J ⟨inferInstance, h⟩
  exact ⟨P, isPrimeThickTensorIdeal_of_maximal_disjoint P S hP, hJP, hP.prop.2⟩

/-- An object lies in every prime thick tensor ideal containing the thick tensor ideal `J` exactly
when one of its tensor powers lies in `J`. -/
theorem forall_isPrimeThickTensorIdeal_iff_exists_tensorPow (J : ObjectProperty C)
    [J.IsThickTensorIdeal] (X : C) :
    (∀ P : ObjectProperty C, P.IsPrimeThickTensorIdeal → J ≤ P → P X) ↔
      ∃ n : ℕ, J (tensorPow X n) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ P _ hJP ↦ P.prop_of_prop_tensorPow (hJP _ hn)⟩
  by_contra! hJ
  let S : ObjectProperty C := fun Y ↦ ∃ n : ℕ, Nonempty (Y ≅ tensorPow X n)
  have : S.IsMonoidal :=
    { prop_unit := ⟨0, ⟨Iso.refl _⟩⟩
      prop_tensor := by
        rintro _ _ ⟨m, ⟨e⟩⟩ ⟨n, ⟨e'⟩⟩
        exact ⟨n + m, ⟨(e ⊗ᵢ e') ≪≫ tensorPowAddIso X m n⟩⟩ }
  obtain ⟨P, hP, hJP, hPS⟩ := exists_le_isPrimeThickTensorIdeal_disjoint J S <|
    Pi.disjoint_iff.mpr fun Y ↦ Prop.disjoint_iff.mpr
      fun ⟨hY, n, ⟨e⟩⟩ ↦ hJ n (J.prop_of_iso e hY)
  exact Prop.disjoint_iff.mp (Pi.disjoint_iff.mp hPS X) ⟨h P hP hJP, 1, ⟨(ρ_ X).symm⟩⟩

/-- A proper thick tensor ideal is contained in a prime thick tensor ideal. -/
theorem exists_le_isPrimeThickTensorIdeal (J : ObjectProperty C) [J.IsThickTensorIdeal]
    (h : J ≠ ⊤) : ∃ P : ObjectProperty C, P.IsPrimeThickTensorIdeal ∧ J ≤ P := by
  by_contra hJ
  obtain ⟨n, hn⟩ := (forall_isPrimeThickTensorIdeal_iff_exists_tensorPow J (𝟙_ C)).mp
    fun P hP hJP ↦ (hJ ⟨P, hP, hJP⟩).elim
  exact h (J.eq_top_of_prop_unit (J.prop_of_iso (tensorPowUnitIso n) hn))

/-- A maximal proper thick tensor ideal is prime. -/
theorem isPrimeThickTensorIdeal_of_maximal
    (h : Maximal (fun Q : ObjectProperty C ↦ Q.IsThickTensorIdeal ∧ Q ≠ ⊤) P) :
    P.IsPrimeThickTensorIdeal := by
  have := h.prop.1
  obtain ⟨Q, hQ, hPQ⟩ := exists_le_isPrimeThickTensorIdeal P h.prop.2
  rwa [h.eq_of_le ⟨inferInstance, hQ.ne_top⟩ hPQ]

end Braided

end CategoryTheory.ObjectProperty
