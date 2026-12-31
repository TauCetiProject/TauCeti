/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Indicator
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Sparse systems of Laurent polynomials

Let `A = (A_j)_{j ∈ ι}` be a family of finite sets of exponents in the variables `K`. The **sparse
system** `TauCeti.LaurentRing.sparseSystem A c` with supports `A_j` and coefficient vector
`c = (c_{j,α})`, `α ∈ A_j`, consists of the Laurent polynomials `f_j = ∑_{α ∈ A_j} c_{j,α} x^α`.
Every system of Laurent polynomials whose supports lie in the `A_j` is of this form
(`TauCeti.LaurentRing.sparseSystem_coeff`).

The supports are prescribed only as upper bounds: the exponent `α ∈ A_j` occurs in `f_j` exactly
when `c_{j,α} ≠ 0`.

## Main definitions

* `TauCeti.LaurentRing.sparseSystem A c`: the system with supports `A j` and coefficients `c`.

## Main results

* `TauCeti.LaurentRing.sparseSystem_apply`: the system as a family of sums of monomials.
* `TauCeti.LaurentRing.coeff_sparseSystem`, `TauCeti.LaurentRing.coeff_sparseSystem_of_notMem`: the
  coefficients of a sparse system at the exponents in and outside the prescribed supports.
* `TauCeti.LaurentRing.mem_support_sparseSystem_iff`,
  `TauCeti.LaurentRing.support_sparseSystem_subset`, `TauCeti.LaurentRing.support_sparseSystem`: the
  supports of a sparse system.
* `TauCeti.LaurentRing.sparseSystem_coeff`: every system is sparse for sets containing its supports.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R K ι : Type*} [Semiring R]

/-- The **sparse system** with supports `A j` and coefficients `c`: the Laurent polynomials
`f j = ∑_{α ∈ A j} c_{j,α} x^α`. -/
noncomputable def sparseSystem (A : ι → Finset (K →₀ ℤ)) (c : (Σ j, A j) → R) :
    ι → LaurentRing R K :=
  fun j ↦ ofCoeff (Finsupp.indicator (A j) fun α hα ↦ c ⟨j, α, hα⟩)

variable {A : ι → Finset (K →₀ ℤ)} {c : (Σ j, A j) → R} {j : ι} {α : K →₀ ℤ}

/-- A sparse system as a family of sums of monomials. -/
theorem sparseSystem_apply (A : ι → Finset (K →₀ ℤ)) (c : (Σ j, A j) → R) (j : ι) :
    sparseSystem A c j = ∑ α : A j, single (α : K →₀ ℤ) (c ⟨j, α⟩) := by
  rw [sparseSystem, Finsupp.indicator_eq_sum_attach_single, ofCoeff_sum]
  simp only [Finset.univ_eq_attach, ofCoeff_single]

/-- The coefficients of a sparse system at the exponents of its supports are the prescribed ones. -/
@[simp]
theorem coeff_sparseSystem (α : A j) : (sparseSystem A c j).coeff α = c ⟨j, α⟩ :=
  Finsupp.indicator_of_mem α.property _

/-- The coefficients of a sparse system outside its prescribed supports vanish. -/
@[simp]
theorem coeff_sparseSystem_of_notMem (hα : α ∉ A j) : (sparseSystem A c j).coeff α = 0 :=
  Finsupp.indicator_of_notMem hα _

/-- The exponents occurring in a sparse system are those of the prescribed supports with nonzero
prescribed coefficient. -/
theorem mem_support_sparseSystem_iff :
    α ∈ (sparseSystem A c j).coeff.support ↔ ∃ hα : α ∈ A j, c ⟨j, α, hα⟩ ≠ 0 := by
  classical
  simp [sparseSystem]

/-- A sparse system has no exponents outside its supports. -/
theorem support_sparseSystem_subset : (sparseSystem A c j).coeff.support ⊆ A j :=
  Finsupp.support_indicator_subset _ _

/-- If no prescribed coefficient of `f j` vanishes, its support is the whole prescribed support. -/
theorem support_sparseSystem (hc : ∀ α : A j, c ⟨j, α⟩ ≠ 0) :
    (sparseSystem A c j).coeff.support = A j :=
  support_sparseSystem_subset.antisymm fun α hα ↦
    mem_support_sparseSystem_iff.2 ⟨hα, hc ⟨α, hα⟩⟩

/-- Every system of Laurent polynomials is sparse for any family of finite sets containing its
supports, with its own coefficients. -/
theorem sparseSystem_coeff {f : ι → LaurentRing R K} (hf : ∀ j, (f j).coeff.support ⊆ A j) :
    sparseSystem A (fun p ↦ (f p.1).coeff p.2) = f :=
  funext fun j ↦ congrArg ofCoeff ((Finsupp.eq_indicator_self_iff _).2 (hf j)).symm

end TauCeti.LaurentRing
