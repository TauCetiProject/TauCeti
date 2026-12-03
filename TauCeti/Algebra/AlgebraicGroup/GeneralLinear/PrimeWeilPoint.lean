/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.PrimeWeilPoint
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Character

/-!
# Prime-Weil points of `GLₙ`

A point of `GLₙ` acts on the standard representation by the invertible matrix it names, so the
characteristic polynomial of the action is the characteristic polynomial of that matrix
(`TauCeti.GeneralLinear.charpoly_endOfPoint_standardComodule`). Since the standard representation
is faithful, a rational point of `GLₙ` is an `l`-Weil point exactly when every complex root of the
characteristic polynomial of its matrix is an `l`-Weil number
(`TauCeti.GeneralLinear.isPrimeWeilPoint_iff_charpoly`); for a diagonal matrix these roots are the
diagonal entries (`TauCeti.GeneralLinear.isPrimeWeilPoint_diagGL_iff`).

For instance `diag(l, 1)` is an `l`-Weil point, with eigenvalues of weights `2` and `0`
(`TauCeti.GeneralLinear.isPrimeWeilPoint_diagGL_natCast_one`), while for a prime `q` not dividing
`l` the scalar `q ∈ GL₁(ℚ)` is not, although it is a Weil `q`-number of weight `2`: it is not a unit
at `q` (`TauCeti.GeneralLinear.not_isPrimeWeilPoint_diagGL_natCast`).

## Main declarations

* `TauCeti.GeneralLinear.charpoly_endOfPoint_standardComodule`: the characteristic polynomial of a
  point on the standard representation is that of its matrix.
* `TauCeti.GeneralLinear.isPrimeWeilPoint_iff_charpoly`: the `l`-Weil point condition on `GLₙ` in
  terms of the characteristic polynomial of the matrix.
* `TauCeti.GeneralLinear.isPrimeWeilPoint_diagGL_iff`: a diagonal matrix is an `l`-Weil point
  exactly when its diagonal entries are `l`-Weil numbers.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.2.1.
-/

public section

open WithConv Polynomial TauCeti.HopfAlgebra

namespace TauCeti.GeneralLinear

universe u

/-- A point of `GLₙ` acts on the standard representation with the characteristic polynomial of
the invertible matrix it names. -/
theorem charpoly_endOfPoint_standardComodule {R : Type u} [CommRing R] {n : ℕ} {A : Type*}
    [CommRing A] [Algebra R A] (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    letI := standardComodule R n
    (Comodule.endOfPoint (Fin n → R) g.ofConv).charpoly =
      (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A).charpoly := by
  let _ := standardComodule R n
  rw [← Comodule.map_charpoly, Comodule.charpoly_eq_charpoly_coefficientMatrix (Pi.basisFun R _),
    coefficientMatrix_basisFun, ← Matrix.charpoly_map,
    ← map_genericMatrix_eq_coe_pointToGeneralLinear, AlgHom.coe_toRingHom]

variable {n l : ℕ}

/-- **Prime-Weil points of `GLₙ`.** For `l > 1`, a rational point of `GLₙ` is an `l`-Weil point
exactly when every complex root of the characteristic polynomial of its matrix is an `l`-Weil
number. -/
theorem isPrimeWeilPoint_iff_charpoly (hl : 1 < l)
    {γ : WithConv (coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℚ)} :
    IsPrimeWeilPoint l γ ↔
      ∀ α ∈ (pointToGeneralLinear n γ : Matrix (Fin n) (Fin n) ℚ).charpoly.aroots ℂ,
        ∃ w : ℤ, IsPrimeWeilNumber l w α := by
  let _ := standardComodule ℚ n
  rw [isPrimeWeilPoint_iff_of_isFaithful (isFaithful_standardComodule ℚ n) hl,
    charpoly_endOfPoint_standardComodule]

/-- **Diagonal prime-Weil points.** For `l > 1`, an invertible diagonal matrix over `ℚ` is an
`l`-Weil point of `GLₙ` exactly when each diagonal entry is an `l`-Weil number. -/
theorem isPrimeWeilPoint_diagGL_iff (hl : 1 < l) {d : Fin n → ℚˣ} :
    IsPrimeWeilPoint l (generalLinearToPoint (R := ℚ) n (diagGL d)) ↔
      ∀ i, ∃ w : ℤ, IsPrimeWeilNumber l w (d i : ℚ) := by
  rw [isPrimeWeilPoint_iff_charpoly hl, pointToGeneralLinear_generalLinearToPoint, diagGL_coe,
    Matrix.charpoly_diagonal]
  -- The complex roots of `∏ (X - dᵢ)` are the entries `dᵢ`.
  have hroots (α : ℂ) : α ∈ (∏ i, (X - C (d i : ℚ))).aroots ℂ ↔ ∃ i, α = algebraMap ℚ ℂ (d i) := by
    have hne : ∏ i, (X - C (d i : ℚ)) ≠ 0 :=
      (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (d i : ℚ)).ne_zero
    rw [mem_aroots, map_prod, Finset.prod_eq_zero_iff]
    simp [hne, sub_eq_zero]
  simp only [hroots, forall_exists_index, forall_eq_apply_imp_iff, isPrimeWeilNumber_map_iff]

/-- `diag(l, 1)` is an `l`-Weil point of `GL₂`, with eigenvalue weights `2` and `0`. -/
theorem isPrimeWeilPoint_diagGL_natCast_one (hl : 1 < l) {u : ℚˣ} (hu : (u : ℚ) = l) :
    IsPrimeWeilPoint l (generalLinearToPoint (R := ℚ) 2 (diagGL ![u, 1])) := by
  rw [isPrimeWeilPoint_diagGL_iff hl]
  intro i
  fin_cases i
  · exact ⟨2, by simpa [hu] using isPrimeWeilNumber_natCast (K := ℚ) hl⟩
  · exact ⟨0, by simpa using isPrimeWeilNumber_one (K := ℚ) hl⟩

/-- For a prime `q` not dividing `l`, the scalar `q` of `GL₁(ℚ)` is not an `l`-Weil point: it is
not a unit at `q`. -/
theorem not_isPrimeWeilPoint_diagGL_natCast {q : ℕ} (hq : q.Prime) (hql : ¬q ∣ l) {u : ℚˣ}
    (hu : (u : ℚ) = q) : ¬IsPrimeWeilPoint l (generalLinearToPoint (R := ℚ) 1 (diagGL ![u])) := by
  intro h
  rw [isPrimeWeilPoint_diagGL_iff h.one_lt] at h
  obtain ⟨w, hw⟩ := h 0
  exact not_isPrimeWeilNumber_natCast hq hql (by simpa [hu] using hw)

end TauCeti.GeneralLinear
