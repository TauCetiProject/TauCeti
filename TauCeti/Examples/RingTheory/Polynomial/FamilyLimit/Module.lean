/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module

import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.RingTheory.Ideal.Operations

/-!
# Inverse limits of module quotients along a family of polynomials: checks

Over `ℤ`, for the polynomial module `ℤ[q]` of `M = ℤ` and the powers `(q - 1) ^ n`:

* the vector `q - 1` lies in `(q - 1) ℤ[q]` but not in `(q - 1) ^ 2 ℤ[q]`, so the quotient modulo
  `q - 1` kills it and identifies the vectors `q` and `1`, while modulo `(q - 1) ^ 2` it stays
  nonzero;
* the compatible families admit the truncated geometric jets `∑_{k < n} (q - 1) ^ k`, and reject
  the constants `n` modulo `(q - 1) ^ n`, which disagree at nested powers, and the isolated first
  jet `q - 1` at `(q - 1) ^ 2`, although all its root values agree;
* in the action of the limit of the rings `ℤ[q]/(q - 1) ^ n` on the limit of the modules, the
  image of the polynomial constant `2` under `PolyFamilyLimit.fromPoly` sends the image of the
  constant vector `3` to the image of `6`;
* an element of the limit whose coordinate modulo `(q - 1) ^ n` vanishes is `(q - 1) ^ n` times an
  element of the limit, as the product of two powers is a power and the monic `(q - 1) ^ n` acts
  injectively on `ℤ[q]`.
* the map of limits induced by multiplication by `q` on `ℤ[q]` sends the image of the constant
  vector `3` to the image of the degree-one vector `3q`.

For any family, `simp`, given the divisibility `g i ∣ g j`, computes the reduction of the
coordinate at `j` of a scalar multiple `a • x` as the product of the coordinates of `a` and `x` at
`i`, and the elements with a vanishing coordinate form a submodule over the limit ring.

For the identity of `ℤ[q]`, the identification of `ℤ[q]/(q - 1)` with the quotient of the module
`ℤ[q]` by `q - 1` sends the residue of `q` to the class of `q`, and for any family, the
identification of the limit ring with the limit of the module `ℤ[q]` sends the image of a polynomial
to the image of the same polynomial.
-/

public section

open Polynomial PolynomialModule

namespace TauCeti.Examples

/-- The vector `q - 1` of `ℤ[q]` lies in `(q - 1) ℤ[q]`: it is `q - 1` times the constant
vector `1`. -/
theorem single_one_sub_single_zero_mem_span_smul_top :
    (single ℤ 1 1 - single ℤ 0 1 : PolynomialModule ℤ ℤ) ∈
      Ideal.span {(X - 1 : ℤ[X])} • (⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)) :=
  Submodule.mem_span_singleton_smul_top_iff.2
    ⟨single ℤ 0 1, equivPolynomialSelf.injective <| by simp [monomial_one_one_eq_X]⟩

/-- The vector `q - 1` of `ℤ[q]` does not lie in `(q - 1) ^ 2 ℤ[q]`, as `(q - 1) ^ 2` does not
divide `q - 1`. -/
theorem single_one_sub_single_zero_notMem_span_sq_smul_top :
    (single ℤ 1 1 - single ℤ 0 1 : PolynomialModule ℤ ℤ) ∉
      Ideal.span {((X - 1) ^ 2 : ℤ[X])} • (⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)) := by
  intro hmem
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton_smul_top_iff.1 hmem
  have hX : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  have hu : ¬IsUnit (X - 1 : ℤ[X]) := by simpa using not_isUnit_X_sub_C (1 : ℤ)
  -- In `ℤ[q]`, the equation reads `(q - 1) ^ 1 = (q - 1) ^ 2 * y`.
  have hdvd : (X - 1 : ℤ[X]) ^ 2 ∣ (X - 1) ^ 1 := ⟨equivPolynomialSelf y, by
    simpa [monomial_one_one_eq_X] using congrArg equivPolynomialSelf hy.symm⟩
  exact absurd ((pow_dvd_pow_iff hX hu).1 hdvd) (by decide)

/-- Modulo `q - 1`, the vector `q - 1` vanishes. -/
example : Submodule.Quotient.mk
    (p := (Ideal.span {(X - 1 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
    (single ℤ 1 1 - single ℤ 0 1) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 single_one_sub_single_zero_mem_span_smul_top

/-- Modulo `q - 1`, the vector `q` equals the constant vector `1`. -/
example : Submodule.Quotient.mk
    (p := (Ideal.span {(X - 1 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
    (single ℤ 1 1) = Submodule.Quotient.mk (single ℤ 0 1) :=
  (Submodule.Quotient.eq _).2 single_one_sub_single_zero_mem_span_smul_top

/-- Modulo `(q - 1) ^ 2`, the vector `q - 1` is nonzero. -/
example : Submodule.Quotient.mk
    (p := (Ideal.span {((X - 1) ^ 2 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
    (single ℤ 1 1 - single ℤ 0 1) ≠ 0 := fun h ↦
  single_one_sub_single_zero_notMem_span_sq_smul_top ((Submodule.Quotient.mk_eq_zero _).1 h)

/-- The truncated geometric jets `∑_{k < n} (q - 1) ^ k`, modulo the powers `(q - 1) ^ n`, form a
compatible family. -/
example : (fun n : ℕ ↦
      (Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)).mkQ
        ((∑ k ∈ Finset.range n, (X - 1 : ℤ[X]) ^ k) • single ℤ 0 (1 : ℤ))) ∈
    polyFamilyModuleCompat (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ) := by
  have hX : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  have hu : ¬IsUnit (X - 1 : ℤ[X]) := by simpa using not_isUnit_X_sub_C (1 : ℤ)
  -- The geometric tail: the jets of lengths `i + d` and `i` differ by a multiple of `(q - 1) ^ i`.
  have htail (i d : ℕ) : ∑ k ∈ Finset.range (i + d), (X - 1 : ℤ[X]) ^ k -
      ∑ k ∈ Finset.range i, (X - 1) ^ k = (X - 1) ^ i * ∑ k ∈ Finset.range d, (X - 1) ^ k := by
    simp_rw [Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum, pow_add]
  refine mem_polyFamilyModuleCompat.2 fun i j hij ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((pow_dvd_pow_iff hX hu).1 hij)
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← sub_smul, htail, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The compatible families reject the constants `n` modulo `(q - 1) ^ n`: modulo `q - 1`, the
constant `2` does not reduce to the constant `1`, as their values at `q = 1` differ. -/
example : (fun n : ℕ ↦
      (Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)).mkQ
        (single ℤ 0 (n : ℤ))) ∉
    polyFamilyModuleCompat (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ) := by
  intro h
  have h12 := mem_polyFamilyModuleCompat.1 h 1 2 (pow_dvd_pow _ one_le_two)
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_span_singleton_smul_top_iff] at h12
  obtain ⟨y, hy⟩ := h12
  simpa using congrArg (PolynomialModule.eval (1 : ℤ)) hy

/-- The isolated first jet, the vector `q - 1` modulo `(q - 1) ^ 2` and `0` modulo the other
powers, has all its root values `0`: its reductions modulo `q - 1` vanish. -/
example (n : ℕ) (hn : (X - 1 : ℤ[X]) ^ 1 ∣ (X - 1) ^ n) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hn ⊤)
      ((Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)).mkQ
        (if n = 2 then single ℤ 1 1 - single ℤ 0 1 else 0)) = 0 := by
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pow_one]
  split_ifs
  · exact single_one_sub_single_zero_mem_span_smul_top
  · exact zero_mem _

/-- The compatible families reject the isolated first jet: modulo `(q - 1) ^ 2`, the vector `q - 1`
is not the reduction of `0` modulo `(q - 1) ^ 3`. -/
example : (fun n : ℕ ↦
      (Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)).mkQ
        (if n = 2 then single ℤ 1 1 - single ℤ 0 1 else 0)) ∉
    polyFamilyModuleCompat (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ) := by
  intro h
  have h32 : (3 : ℕ) ≠ 2 := by decide
  have h23 := mem_polyFamilyModuleCompat.1 h 2 3 (pow_dvd_pow _ (by decide))
  simp only [h32, ↓reduceIte, map_zero, Submodule.mkQ_apply] at h23
  exact single_one_sub_single_zero_notMem_span_sq_smul_top
    ((Submodule.Quotient.mk_eq_zero _).1 h23.symm)

/-- In the limit of `ℤ[q]/(q - 1) ^ n` acting on the limit of the modules, the image of the
polynomial constant `2` under `PolyFamilyLimit.fromPoly` sends the image of the constant vector `3`
to the image of `6`. -/
example : PolyFamilyLimit.fromPoly (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) 2 •
      PolyFamilyLimitModule.of (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ)
        (single ℤ 0 3) =
    PolyFamilyLimitModule.of _ _ (single ℤ 0 6) := by
  rw [PolyFamilyLimitModule.fromPoly_smul, ← _root_.map_smul]
  congr 1
  apply equivPolynomialSelf.injective
  rw [_root_.map_smul]
  norm_num

/-- Along the powers of `q - 1`, an element of the limit whose coordinate modulo `(q - 1) ^ n`
vanishes is `(q - 1) ^ n` times an element of the limit. -/
example (n : ℕ)
    (x : PolyFamilyLimitModule (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ))
    (hx : PolyFamilyLimitModule.proj n x = 0) : ∃ y, ((X - 1) ^ n : ℤ[X]) • y = x :=
  (PolyFamilyLimitModule.proj_eq_zero_iff_of_isSMulRegular (fun m ↦ ⟨n + m, pow_add _ _ _⟩)
    (PolynomialModule.isSMulRegular_of_monic <| by simpa using (monic_X_sub_C (1 : ℤ)).pow n)
    x).1 hx

/-- Along the powers of `q - 1`, the map of limits induced by multiplication by `q` on `ℤ[q]` sends
the image of the constant vector `3` to the image of the degree-one vector `3q`. -/
example : PolyFamilyLimitModule.map (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X]))
      (LinearMap.lsmul ℤ[X] (PolynomialModule ℤ ℤ) X)
      (PolyFamilyLimitModule.of _ _ (single ℤ 0 3)) =
    PolyFamilyLimitModule.of _ _ (single ℤ 1 3) := by
  rw [PolyFamilyLimitModule.map_of, LinearMap.lsmul_apply, ← monomial_one_one_eq_X,
    monomial_smul_single, one_smul]

/-- Reducing the coordinate of `a • x` at `j` modulo `g i ∣ g j` gives the product of the
coordinates of `a` and `x` at `i`. The simplifier needs the divisibility, which the reduction map
carries only inside a proof. -/
example {R ι : Type*} [CommRing R] {g : ι → R[X]} {N : Type*} [AddCommGroup N] [Module R[X] N]
    {i j : ι} (hij : g i ∣ g j) (a : PolyFamilyLimit g) (x : PolyFamilyLimitModule g N) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤)
        (PolyFamilyLimitModule.proj j (a • x)) =
      PolyFamilyLimit.proj i a • PolyFamilyLimitModule.proj i x := by
  simp [hij]

/-- The elements of the limit whose coordinate at `i` vanishes form a submodule over the limit
ring: the kernel of the semilinear projection. -/
example {R ι : Type*} [CommRing R] {g : ι → R[X]} {N : Type*} [AddCommGroup N] [Module R[X] N]
    (i : ι) (a : PolyFamilyLimit g) {x : PolyFamilyLimitModule g N}
    (hx : PolyFamilyLimitModule.proj i x = 0) :
    a • x ∈ LinearMap.ker (PolyFamilyLimitModule.projSemilinearMap (N := N) i) :=
  Submodule.smul_mem _ a (by simpa using hx)

/-- For the identity of `ℤ[q]`, the identification of `ℤ[q]/(q - 1)` with the quotient of the
module `ℤ[q]` by `q - 1` sends the residue of `q` to the class of `q`. -/
example :
    (LinearEquiv.refl ℤ[X] ℤ[X]).quotientSMulTopEquiv (X - 1) (AdjoinRoot.mk (X - 1) X) =
      Submodule.Quotient.mk X := by
  rw [LinearEquiv.quotientSMulTopEquiv_mk, LinearEquiv.refl_apply]

/-- For the identity of `ℤ[q]`, the identification of the limit ring with the limit of the module
`ℤ[q]` sends the image of a polynomial to the image of the same polynomial. -/
example {ι : Type*} (g : ι → ℤ[X]) (p : ℤ[X]) :
    (LinearEquiv.refl ℤ[X] ℤ[X]).polyFamilyLimitModuleEquiv (PolyFamilyLimit.fromPoly g p) =
      PolyFamilyLimitModule.of g ℤ[X] p := by
  simp

end TauCeti.Examples
