/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.Polynomial.Module.Basic
import TauCeti.LinearAlgebra.Finsupp.CoordinateInclusion
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Division by a monic polynomial in a polynomial module

For an `R`-module `M`, the polynomial vectors of degree less than `n` in the polynomial module
`M[q] = PolynomialModule R M` form the submodule `PolynomialModule.degreeLT R M n`, the
polynomial-module form of Mathlib's `Polynomial.degreeLT`. Its coordinates
`PolynomialModule.degreeLTEquiv R M n : M[q]_n ≃ M^n` are the coefficients: the coordinate maps
`Finsupp.coordinateRestriction` and `Finsupp.coordinateInclusion` transported along the
coefficients `M[q] ≃ ℕ →₀ M`. A polynomial `p` of degree less than `n` sends the constant vector `m`
to a polynomial vector of degree less than `n`.

For a monic polynomial `f` of degree `d`, division with remainder extends from polynomials to
polynomial vectors: every polynomial vector is uniquely the sum of a polynomial vector of degree
less than `d` and a multiple of `f` (`PolynomialModule.isCompl_degreeLT_span_smul_top`). No
torsion-freeness of `M` is needed, as the leading coefficient of `f` is one. Hence the quotient
`M[q] ⧸ f M[q]` is `M^d` (`PolynomialModule.quotientSMulTopEquivPi`): the class of a polynomial
vector goes to the coefficients of its remainder, its unique representative of degree less than
`d`. The class of the vector `q ^ n m` has the coordinates `(q ^ n %ₘ f).coeff i • m`, and the
coordinates are natural in `M`.

This is the finite input to the exactness of Habiro's cyclotomic completion of polynomial modules:
its quotients `M[q] ⧸ f M[q]` at the monic cyclotomic indices `f` are finite products of copies of
`M`.

## Main definitions

* `PolynomialModule.degreeLT R M n`: the polynomial vectors of degree less than `n`.
* `PolynomialModule.degreeLTEquiv R M n`: their coefficients `M[q]_n ≃ M^n`.
* `PolynomialModule.quotientSMulTopEquivPi M hf`: for `f` monic of degree `d`, the coordinates
  `M[q] ⧸ f M[q] ≃ M^d` of the quotient.

## Main results

* `PolynomialModule.degreeLTEquiv_apply`, `PolynomialModule.coe_degreeLTEquiv_symm_apply`: the
  coordinates of a polynomial vector of degree less than `n` are its coefficients, and the vector
  with coordinates `c` is `∑ i, q ^ i c_i`.
* `PolynomialModule.smul_single_zero_mem_degreeLT`: a polynomial of degree less than `n` sends
  constant vectors to polynomial vectors of degree less than `n`.
* `PolynomialModule.mem_degreeLT_of_smul_mem_degreeLT`: if the leading coefficient of `f` acts
  injectively on `M`, then `f • y` has degree less than `deg f + k` only if `y` has degree less
  than `k`.
* `PolynomialModule.isCompl_degreeLT_span_smul_top`: division by a monic polynomial.
* `PolynomialModule.quotientSMulTopEquivPi_mk_of_mem`,
  `PolynomialModule.quotientSMulTopEquivPi_mk_single`,
  `PolynomialModule.quotientSMulTopEquivPi_symm_apply`: the coordinates of a class.
* `PolynomialModule.quotientSMulTopEquivPi_mk_map`: the coordinates are natural in `M`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.3,
  and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial

namespace PolynomialModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section DegreeLT

variable (R M) in
/-- The polynomial vectors of degree less than `n`, those whose coefficients vanish in every degree
`i ≥ n`: the polynomial-module form of Mathlib's `Polynomial.degreeLT`. -/
noncomputable def degreeLT (n : ℕ) : Submodule R (PolynomialModule R M) :=
  (Finsupp.supported M R (Set.Iio n)).comap (coeffLinearEquiv R R).toLinearMap

theorem mem_degreeLT {n : ℕ} {x : PolynomialModule R M} :
    x ∈ degreeLT R M n ↔ ∀ i, n ≤ i → x.coeff i = 0 := by
  simp [degreeLT, Finsupp.mem_supported']

@[simp]
theorem degreeLT_zero : degreeLT R M 0 = ⊥ := by
  rw [degreeLT, Submodule.comap_equiv_eq_map_symm, show Set.Iio (0 : ℕ) = ∅ by simp,
    Finsupp.supported_empty, Submodule.map_bot]

theorem single_mem_degreeLT {n i : ℕ} (hi : i < n) (m : M) : single R i m ∈ degreeLT R M n := by
  rw [degreeLT, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply,
    coeff_single]
  exact Finsupp.single_mem_supported R m hi

theorem degreeLT_mono {m n : ℕ} (hmn : m ≤ n) : degreeLT R M m ≤ degreeLT R M n :=
  Submodule.comap_mono (Finsupp.supported_mono (Set.Iio_subset_Iio hmn))

/-- A polynomial of degree at most `d` sends the polynomial vectors of degree less than `k` to
polynomial vectors of degree less than `d + k`. -/
theorem smul_mem_degreeLT_of_natDegree_le {p : R[X]} {d k : ℕ} (hp : p.natDegree ≤ d)
    {x : PolynomialModule R M} (hx : x ∈ degreeLT R M k) : p • x ∈ degreeLT R M (d + k) := by
  refine mem_degreeLT.2 fun i hi ↦ ?_
  rw [smul_apply]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
  simp only [Finset.mem_antidiagonal] at hab
  rcases lt_or_ge d a with ha | ha
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt ha), zero_smul]
  · rw [mem_degreeLT.1 hx b (by lia), smul_zero]

/-- A polynomial `p` of degree less than `n` sends the constant vector `m` to the polynomial vector
`p • m` of degree less than `n`. -/
theorem smul_single_zero_mem_degreeLT {p : R[X]} {n : ℕ} (hp : p ∈ Polynomial.degreeLT R n)
    (m : M) : p • single R 0 m ∈ degreeLT R M n :=
  mem_degreeLT.2 fun i hi ↦ by
    simp [smul_single_apply,
      coeff_eq_zero_of_degree_lt ((Polynomial.mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))]

variable (R M) in
/-- The coordinates of the polynomial vectors of degree less than `n`, their coefficients: the
polynomial-module form of Mathlib's `Polynomial.degreeLTEquiv`. These are the coordinate maps
`Finsupp.coordinateRestriction` and `Finsupp.coordinateInclusion` transported along the
coefficients `M[q] ≃ ℕ →₀ M`. -/
noncomputable def degreeLTEquiv (n : ℕ) : degreeLT R M n ≃ₗ[R] Fin n → M where
  toFun x := Finsupp.coordinateRestriction (R := R) n (coeffLinearEquiv R R x)
  invFun c := ⟨(coeffLinearEquiv R R).symm (Finsupp.coordinateInclusion (R := R) n c), by
    rw [degreeLT, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      ← Finsupp.range_coordinateInclusion]
    exact LinearMap.mem_range_self _ c⟩
  map_add' x y := by simp
  map_smul' r x := by simp
  left_inv x := by
    refine Subtype.ext <| (coeffLinearEquiv R R).symm_apply_eq.2 <|
      Finsupp.coordinateInclusion_coordinateRestriction ?_
    rw [Finset.coe_range]
    exact Submodule.mem_comap.1 x.property
  right_inv c := funext fun i ↦ by simp

@[simp]
theorem degreeLTEquiv_apply {n : ℕ} (x : degreeLT R M n) (i : Fin n) :
    degreeLTEquiv R M n x i = (x : PolynomialModule R M).coeff i := by
  simp [degreeLTEquiv]

/-- The polynomial vector with coordinates `c` is `∑ i, q ^ i c_i`. -/
@[simp]
theorem coe_degreeLTEquiv_symm_apply {n : ℕ} (c : Fin n → M) :
    ((degreeLTEquiv R M n).symm c : PolynomialModule R M) = ∑ i : Fin n, single R i (c i) := by
  refine coeff_injective ?_
  simp [degreeLTEquiv, Finsupp.coordinateInclusion_eq_sum]

/-- If the leading coefficient of `f` acts injectively on `M`, for instance if `f` is monic, then
`f • y` has degree less than `deg f + k` only if `y` has degree less than `k`: the top coefficient
of `y` survives in `f • y`. -/
theorem mem_degreeLT_of_smul_mem_degreeLT {f : R[X]} (hf : IsSMulRegular M f.leadingCoeff)
    {k : ℕ} {y : PolynomialModule R M} (h : f • y ∈ degreeLT R M (f.natDegree + k)) :
    y ∈ degreeLT R M k := by
  refine mem_degreeLT.2 fun i hki ↦ ?_
  by_contra hi
  set s := y.coeff.support.filter (k ≤ ·)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hi, hki⟩⟩
  obtain ⟨he, hke⟩ := Finset.mem_filter.1 (s.max'_mem hs)
  have htop := coeff_smul_add_of_forall_lt (f := f) (x := y) (l := f.natDegree) (d := s.max' hs)
    (fun j hj ↦ by rw [coeff_eq_zero_of_natDegree_lt hj, zero_smul]) fun j hj ↦ by
      by_contra hne
      exact (s.le_max' j (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, by lia⟩)).not_gt hj
  rw [mem_degreeLT.1 h _ (by lia), ← smul_zero f.leadingCoeff] at htop
  exact Finsupp.mem_support_iff.1 he (hf htop.symm)

end DegreeLT

section Monic

variable {f : R[X]}

/-- The vector `q ^ n m` is `(q ^ n %ₘ f) m` plus `f` times `(q ^ n /ₘ f) m`. -/
private theorem single_eq_modByMonic_add (n : ℕ) (m : M) :
    single R n m = (X ^ n %ₘ f) • single R 0 m + f • ((X ^ n /ₘ f) • single R 0 m) := by
  have h := congrArg (· • single R 0 m) (modByMonic_add_div (X ^ n) f)
  simp only [add_smul, mul_smul] at h
  rw [h, X_pow_eq_monomial, monomial_smul_single, add_zero, one_smul]

/-- **Division by a monic polynomial.** For `f` monic of degree `d`, every polynomial vector is
uniquely the sum of a polynomial vector of degree less than `d` and a multiple of `f`. -/
theorem isCompl_degreeLT_span_smul_top (hf : f.Monic) :
    IsCompl (degreeLT R M f.natDegree)
      ((Ideal.span {f} • ⊤ : Submodule R[X] (PolynomialModule R M)).restrictScalars R) := by
  constructor
  · refine Submodule.disjoint_def.2 fun x hx hfx ↦ ?_
    obtain ⟨y, rfl⟩ :=
      Submodule.mem_span_singleton_smul_top_iff.1 ((Submodule.restrictScalars_mem R _ _).1 hfx)
    have hy : y ∈ degreeLT R M 0 :=
      mem_degreeLT_of_smul_mem_degreeLT (by rw [hf.leadingCoeff]; exact .one M) (by simpa using hx)
    rw [degreeLT_zero, Submodule.mem_bot] at hy
    rw [hy, smul_zero]
  · refine codisjoint_iff.2 <| Submodule.eq_top_iff'.2 fun x ↦ ?_
    induction x using induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single n m =>
      rw [single_eq_modByMonic_add]
      exact Submodule.add_mem_sup (smul_single_zero_mem_degreeLT (modByMonic_mem_degreeLT hf _) m)
        ((Submodule.restrictScalars_mem R _ _).2
          (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f) Submodule.mem_top))

variable (M) in
/-- For `f` monic of degree `d`, the coordinates `M[q] ⧸ f M[q] ≃ M^d` of the quotient: the class of
a polynomial vector goes to the coefficients of its remainder on division by `f`, its unique
representative of degree less than `d`. -/
noncomputable def quotientSMulTopEquivPi (hf : f.Monic) :
    (PolynomialModule R M ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] (PolynomialModule R M))) ≃ₗ[R]
      (Fin f.natDegree → M) :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm ≪≫ₗ
    Submodule.quotientEquivOfIsCompl _ _ (isCompl_degreeLT_span_smul_top hf).symm ≪≫ₗ
      degreeLTEquiv R M _

/-- The inverse coordinates send `c` to the class of the vector `∑ i, q ^ i c_i`. -/
@[simp]
theorem quotientSMulTopEquivPi_symm_apply (hf : f.Monic) (c : Fin f.natDegree → M) :
    (quotientSMulTopEquivPi M hf).symm c =
      Submodule.Quotient.mk (∑ i : Fin f.natDegree, single R i (c i)) := by
  simp [quotientSMulTopEquivPi]

/-- The coordinates of the class of a polynomial vector of degree less than `deg f` are its
coefficients. -/
theorem quotientSMulTopEquivPi_mk_of_mem (hf : f.Monic) {x : PolynomialModule R M}
    (hx : x ∈ degreeLT R M f.natDegree) :
    quotientSMulTopEquivPi M hf (Submodule.Quotient.mk x) =
      fun i : Fin f.natDegree ↦ x.coeff i := by
  ext i
  simp only [quotientSMulTopEquivPi, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk]
  rw [Submodule.quotientEquivOfIsCompl_apply_mk_right _ ⟨x, hx⟩, degreeLTEquiv_apply]

/-- The class of the vector `q ^ n m` has the coordinates `(q ^ n %ₘ f).coeff i • m`. -/
@[simp]
theorem quotientSMulTopEquivPi_mk_single (hf : f.Monic) (n : ℕ) (m : M) :
    quotientSMulTopEquivPi M hf (Submodule.Quotient.mk (single R n m)) =
      fun i : Fin f.natDegree ↦ (X ^ n %ₘ f).coeff i • m := by
  have hmk : (Submodule.Quotient.mk (single R n m) :
      PolynomialModule R M ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] (PolynomialModule R M))) =
      Submodule.Quotient.mk ((X ^ n %ₘ f) • single R 0 m) := by
    rw [Submodule.Quotient.eq, single_eq_modByMonic_add, add_sub_cancel_left]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f) Submodule.mem_top
  rw [hmk, quotientSMulTopEquivPi_mk_of_mem hf
    (smul_single_zero_mem_degreeLT (modByMonic_mem_degreeLT hf _) m)]
  ext i
  simp

/-- The coordinates are natural in `M`: mapping along an `R`-linear map `φ : M → M'` applies `φ` to
every coordinate. -/
theorem quotientSMulTopEquivPi_mk_map {M' : Type*} [AddCommGroup M'] [Module R M']
    (hf : f.Monic) (φ : M →ₗ[R] M') (x : PolynomialModule R M) :
    quotientSMulTopEquivPi M' hf (Submodule.Quotient.mk (map R φ x)) =
      fun i ↦ φ (quotientSMulTopEquivPi M hf (Submodule.Quotient.mk x) i) := by
  induction x using induction_linear with
  | zero => ext; simp
  | add x y hx hy =>
    ext i
    simp only [map_add, Submodule.Quotient.mk_add, Pi.add_apply] at hx hy ⊢
    rw [congrFun hx i, congrFun hy i]
  | single n m =>
    ext i
    simp

end Monic

end PolynomialModule
