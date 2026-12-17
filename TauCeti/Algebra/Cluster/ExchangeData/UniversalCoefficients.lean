/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Partial

/-!
# Universal coefficients for polynomial exchange

For prescribed degrees `r k`, take one integer polynomial variable for each coefficient
of each exchange polynomial and invert the two endpoint variables in each direction.
This partially Laurent ring is a domain. A family of exchange polynomials of those
degrees over any commutative ring determines a unique specialization, since its endpoints
are units.

Evaluating all coefficient variables at one shows that the sum of coefficients in each
formal polynomial is nonzero. The corresponding universal exchange data can therefore
be used over a domain even when the exchange matrix has a zero column.
-/

public section

namespace TauCeti

namespace UniversalCoefficientRing

variable {K : Type*}

/-- The coefficient variables to invert are those of degree zero or of the specified top degree. -/
def endpoints (r : K → ℕ) : Set (Σ k, Fin (r k + 1)) :=
  {i | i.2.val = 0 ∨ i.2.val = r i.1}

/-- A coefficient index is selected for inversion exactly at either endpoint. -/
@[simp]
theorem mem_endpoints {r : K → ℕ} (i : Σ k, Fin (r k + 1)) :
    i ∈ endpoints r ↔ i.2.val = 0 ∨ i.2.val = r i.1 :=
  (Iff.rfl)

end UniversalCoefficientRing

/-- The integral polynomial ring on the exchange coefficients with the endpoint variables
inverted. The degrees and mutable directions specify its variables. -/
abbrev UniversalCoefficientRing {K : Type*} (r : K → ℕ) : Type _ :=
  ↥(LaurentRing.partiallyLaurent ℤ (UniversalCoefficientRing.endpoints r))

namespace UniversalCoefficientRing

open LaurentRing

variable {K : Type*} {r : K → ℕ}

/-- The variable for a coefficient of the exchange polynomial in direction `k`. -/
noncomputable def X (k : K) (l : Fin (r k + 1)) : UniversalCoefficientRing r :=
  toPartiallyLaurent (MvPolynomial.X ⟨k, l⟩)

/-- A coefficient variable is the image of the corresponding polynomial variable. -/
theorem X_def (k : K) (l : Fin (r k + 1)) :
    X k l = toPartiallyLaurent (MvPolynomial.X ⟨k, l⟩) :=
  (rfl)

/-- In the full Laurent ring, a coefficient variable is the corresponding Laurent variable. -/
@[simp]
theorem coe_X (k : K) (l : Fin (r k + 1)) :
    (X k l : LaurentRing ℤ (Σ k, Fin (r k + 1))) = LaurentRing.X ⟨k, l⟩ := by
  rw [X_def, coe_toPartiallyLaurent, MvPolynomial.toLaurent_X]

/-- The two endpoint variables of each polynomial are units. -/
theorem isUnit_X (k : K) (l : Fin (r k + 1))
    (hl : l.val = 0 ∨ l.val = r k) : IsUnit (X (r := r) k l) :=
  isUnit_toPartiallyLaurent_X ((mem_endpoints ⟨k, l⟩).2 hl)

/-- The universal exchange polynomial of the prescribed degree in direction `k`. -/
noncomputable def polynomial (r : K → ℕ) (hr : ∀ k, 0 < r k) (k : K) :
    ExchangePolynomial (UniversalCoefficientRing r) :=
  ExchangePolynomial.ofCoefficients (hr k) (X k)
    (isUnit_X k 0 (Or.inl rfl)) (isUnit_X k (Fin.last (r k)) (Or.inr rfl))

/-- The formal polynomial has the specified degree. -/
@[simp]
theorem degree_polynomial (hr : ∀ k, 0 < r k) (k : K) :
    (polynomial r hr k).degree = r k := by
  simp [polynomial]

/-- Each coefficient through the specified degree is its corresponding variable. -/
@[simp]
theorem coeff_polynomial (hr : ∀ k, 0 < r k) (k : K) (l : Fin (r k + 1)) :
    (polynomial r hr k).coeff l = X k l := by
  exact ExchangePolynomial.coeff_ofCoefficients _ _ _ _ l

section Specialization

/-- A ring homomorphism is determined by the images of the coefficient variables. -/
@[ext]
theorem ringHom_ext {C : Type*} [Ring C] {f g : UniversalCoefficientRing r →+* C}
    (h : ∀ k l, f (X k l) = g (X k l)) : f = g := by
  apply RingHom.toIntAlgHom_injective
  apply partialAlgHom_ext
  rintro ⟨k, l⟩
  exact h k l

variable {C D : Type*} [CommRing C] [CommRing D]

/-- Send each universal coefficient to the corresponding coefficient in a family of the
prescribed degrees over `C`. The two endpoint evaluations are units in `C`. -/
noncomputable def specialize (H : K → ExchangePolynomial C)
    (hH : ∀ k, (H k).degree = r k) : UniversalCoefficientRing r →+* C :=
  (partialAeval (R := ℤ) (fun i ↦ (H i.1).coeff i.2.val) (by
    rintro ⟨k, l⟩ hl
    have h : l.val = 0 ∨ l.val = r k := (mem_endpoints ⟨k, l⟩).1 hl
    rcases h with h | h
    · exact h.symm ▸ (H k).isUnit_coeff_zero
    · exact (h.trans (hH k).symm).symm ▸ (H k).isUnit_coeff_degree)).toRingHom

/-- The scalar algebra on the coefficient ring `C` induced by coefficient specialization. -/
noncomputable abbrev specializationAlgebra (H : K → ExchangePolynomial C)
    (hdeg : ∀ k, (H k).degree = r k) : Algebra (UniversalCoefficientRing r) C :=
  (specialize H hdeg).toAlgebra

/-- Specialization sends a coefficient variable to the prescribed coefficient. -/
@[simp]
theorem specialize_X (H : K → ExchangePolynomial C)
    (hH : ∀ k, (H k).degree = r k) (k : K) (l : Fin (r k + 1)) :
    specialize H hH (X k l) = (H k).coeff l := by
  simp [specialize, X_def]

/-- Specializing the formal polynomial gives the chosen polynomial, including the prescribed
degree. -/
@[simp]
theorem map_polynomial_specialize (hr : ∀ k, 0 < r k) (H : K → ExchangePolynomial C)
    (hH : ∀ k, (H k).degree = r k) (k : K) :
    (polynomial r hr k).map (specialize H hH).toMonoidWithZeroHom = H k := by
  apply ExchangePolynomial.ext (by simpa using (hH k).symm)
  intro l hl
  have hl' : l < r k + 1 := Nat.lt_succ_of_le (by simpa using hl)
  rw [ExchangePolynomial.coeff_map, coeff_polynomial hr k ⟨l, hl'⟩]
  exact specialize_X H hH k ⟨l, hl'⟩

/-- The universal property in terms of exchange polynomials. -/
theorem existsUnique_map_polynomial (hr : ∀ k, 0 < r k)
    (H : K → ExchangePolynomial C) (hH : ∀ k, (H k).degree = r k) :
    ∃! f : UniversalCoefficientRing r →+* C,
      ∀ k, (polynomial r hr k).map f.toMonoidWithZeroHom = H k := by
  refine ⟨specialize H hH, map_polynomial_specialize hr H hH, ?_⟩
  intro f hf
  apply ringHom_ext
  intro k l
  simpa using congrArg (fun p : ExchangePolynomial C ↦ p.coeff l) (hf k)

/-- Specialization commutes with a homomorphism of the receiving scalar rings. -/
theorem comp_specialize (f : C →+* D) (H : K → ExchangePolynomial C)
    (hH : ∀ k, (H k).degree = r k) :
    f.comp (specialize H hH) =
      specialize (fun k ↦ (H k).map f.toMonoidWithZeroHom) (fun k ↦ by simpa using hH k) := by
  apply ringHom_ext
  intro k l
  simp

end Specialization

section ExchangeData

variable {I : Type*} {row : K ↪ I}

/-- The universal polynomials on a fixed extended exchange matrix with divisible columns. -/
noncomputable def exchangeData (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    ExchangeData (UniversalCoefficientRing r) row :=
  ExchangeData.ofCoefficients B r hr hd X
    (fun k ↦ isUnit_X k 0 (Or.inl rfl))
    (fun k ↦ isUnit_X k (Fin.last (r k)) (Or.inr rfl))

/-- The universal datum has the prescribed extended exchange matrix. -/
@[simp]
theorem exchangeData_exchange (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) : (exchangeData B r hr hd).exchange = B := by
  simp [exchangeData]

/-- The universal datum uses the formal polynomial in each direction. -/
@[simp]
theorem exchangeData_polynomial (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (k : K) :
    (exchangeData B r hr hd).polynomial k = polynomial r hr k := by
  simp [exchangeData, polynomial]

/-- Every scalar exchange datum is the coefficientwise image of the universal datum with its
matrix and degrees. -/
@[simp]
theorem map_exchangeData_specialize {K I C : Type*} [CommRing C] {row : K ↪ I}
    (d : ExchangeData C row) (r : K → ℕ) (hdeg : ∀ k, (d.polynomial k).degree = r k) :
    (exchangeData d.exchange r (fun k ↦ hdeg k ▸ (d.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ d.degree_dvd i k)).map
        (specialize d.polynomial hdeg).toMonoidWithZeroHom = d := by
  apply ExchangeData.ext
  · simp
  · funext k
    rw [ExchangeData.map_polynomial, exchangeData_polynomial]
    exact map_polynomial_specialize _ d.polynomial hdeg k

/-- Evaluating a universal exchange polynomial at one gives a nonzero scalar, including
when the exchange column is zero. -/
theorem valueAtOne_exchangeData_ne_zero (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (k : K) :
    (exchangeData B r hr hd).valueAtOne (CoefficientSystem.trivial _) k ≠ 0 := by
  let f : UniversalCoefficientRing r →ₐ[ℤ] ℤ :=
    partialAeval (fun _ ↦ 1) (fun _ _ ↦ isUnit_one)
  have heval (l : Fin (r k + 1)) : f (X k l) = 1 := by simp [f, X_def]
  have hsum : f ((exchangeData B r hr hd).valueAtOne (CoefficientSystem.trivial _) k) =
      (r k : ℤ) + 1 := by
    rw [ExchangeData.valueAtOne_def, map_sum]
    simp only [exchangeData_polynomial, degree_polynomial, CoefficientSystem.trivial_toScalar]
    trans ∑ _l ∈ Finset.range (r k + 1), (1 : ℤ)
    · apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      simpa only [MonoidWithZeroHom.id_apply, coeff_polynomial hr k ⟨l, hl'⟩] using heval ⟨l, hl'⟩
    · simp
  intro h
  rw [h, map_zero] at hsum
  omega

end ExchangeData

end UniversalCoefficientRing

end TauCeti
