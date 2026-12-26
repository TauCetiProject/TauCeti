/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Power substitutions in Laurent polynomials

For every positive natural number `n`, the substitution `T ↦ Tⁿ` is integral over any
commutative coefficient ring. Together with injectivity of the exponent map, lying over
therefore makes the corresponding morphism of spectra surjective. This applies even when
`n` vanishes in the coefficient ring, as in inseparable power maps of the multiplicative group.

The substitutions for all `n > 0` form an action of the multiplicative monoid of positive integers
on the ring of Laurent polynomials (`LaurentPolynomial.expandMonoidHom`). Evaluation at a unit `u`
after `T ↦ Tⁿ` is evaluation at `uⁿ` (`LaurentPolynomial.eval₂_expandMonoidHom`).

The image of the substitution consists of the Laurent polynomials whose exponents are multiples of
`n` (`LaurentPolynomial.mem_range_mapDomainAlgHom_mulRight_iff`).

By contrast, over a nonzero coefficient ring `R` no power `T n` with `n ≠ 0` is integral over `R`
(`LaurentPolynomial.not_isIntegral_T`).

A ring homomorphism between algebras over Laurent polynomial rings that sends `T` to `Tⁿ` sends
`T ^ m` to `T ^ (n m)` (`LaurentPolynomial.map_algebraMap_T`) and is semilinear for the monomials
(`LaurentPolynomial.map_T_smul`). For `n > 0`, division of the exponent by `n` reduces the action of
every monomial on the image to that of the `T ^ k`, `k < n` (`LaurentPolynomial.exists_T_smul_eq`),
and these are independent over the image of `T ↦ Tⁿ`
(`LaurentPolynomial.eq_zero_of_sum_mapDomain_mul_T`).
-/

public section

namespace LaurentPolynomial

open scoped LaurentPolynomial Polynomial

/-- The substitutions `T ↦ Tⁿ` as an action of the multiplicative monoid of positive integers on
`R[T;T⁻¹]` by ring endomorphisms. -/
noncomputable def expandMonoidHom (R : Type*) [CommSemiring R] :
    ℕ+ →* (R[T;T⁻¹] →+* R[T;T⁻¹]) where
  toFun n := AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight (n : ℤ))
  map_one' := LaurentPolynomial.ringHom_ext'
    (RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_coe, C_eq_algebraMap, AlgHom.commutes,
        RingHom.one_def, RingHom.id_apply])
    (by rw [RingHom.coe_coe, mapDomainAlgHom_mulRight_T, PNat.one_coe, Nat.cast_one, mul_one,
      RingHom.one_def, RingHom.id_apply])
  map_mul' m n := LaurentPolynomial.ringHom_ext'
    (RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_coe, C_eq_algebraMap, AlgHom.commutes,
        RingHom.mul_def])
    (by simp only [RingHom.mul_def, RingHom.comp_apply, RingHom.coe_coe,
      mapDomainAlgHom_mulRight_T, PNat.mul_coe, Nat.cast_mul, mul_assoc, mul_comm (n : ℤ)])

section Expand

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

theorem expandMonoidHom_apply (n : ℕ+) (p : R[T;T⁻¹]) :
    expandMonoidHom R n p =
      AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.mulRight (n : ℤ)) p :=
  (rfl)

/-- The substitution `T ↦ Tⁿ` sends `Tᵐ` to `T^{mn}`. -/
@[simp]
theorem expandMonoidHom_T (n : ℕ+) (m : ℤ) :
    expandMonoidHom R n (T m) = T (m * (n : ℕ)) := by
  rw [expandMonoidHom_apply, mapDomainAlgHom_mulRight_T]

/-- The substitution `T ↦ Tⁿ` fixes the constants. -/
@[simp]
theorem expandMonoidHom_C (n : ℕ+) (a : R) : expandMonoidHom R n (C a) = C a := by
  rw [expandMonoidHom_apply, C_eq_algebraMap, AlgHom.commutes]

/-- The substitution `T ↦ Tⁿ` sends the generic unit to its `n`-th power. -/
theorem expandMonoidHom_genericUnit (n : ℕ+) :
    expandMonoidHom R n (genericUnit R : R[T;T⁻¹]) = (genericUnit R : R[T;T⁻¹]) ^ (n : ℕ) := by
  rw [genericUnit_val, expandMonoidHom_T, T_pow, mul_comm]

/-- Evaluation at `u` after the substitution `T ↦ Tⁿ` is evaluation at `uⁿ`. -/
@[simp]
theorem eval₂_expandMonoidHom (f : R →+* S) (u : Sˣ) (n : ℕ+) (p : R[T;T⁻¹]) :
    eval₂ f u (expandMonoidHom R n p) = eval₂ f (u ^ (n : ℕ)) p := by
  let := f.toAlgebra
  have h := DFunLike.congr_fun
    (TauCeti.laurentEval_comp_mapDomainAlgHom_mulRight (R := R) u (n : ℤ)) p
  rwa [AlgHom.comp_apply, ← expandMonoidHom_apply, TauCeti.laurentEval_eq_eval₂,
    TauCeti.laurentEval_eq_eval₂, zpow_natCast, RingHom.algebraMap_toAlgebra] at h

end Expand

/-- Substituting `Tⁿ` for `T` is integral when `n > 0`, with no assumption on the
characteristic or reducedness of the coefficient ring. -/
theorem isIntegral_mapDomain_mulRight (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulRight (n : ℤ))).IsIntegral := by
  let f := AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulRight (n : ℤ))
  let := f.toAlgebra
  have hC (a : R) : IsIntegral R[T;T⁻¹] (C a : R[T;T⁻¹]) := by
    simpa only [RingHom.algebraMap_toAlgebra, f, ← single_eq_C,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero] using
      (isIntegral_algebraMap (R := R[T;T⁻¹]) (A := R[T;T⁻¹]) (x := C a))
  have hT (m : ℤ) : IsIntegral R[T;T⁻¹] (T m : R[T;T⁻¹]) := by
    apply IsIntegral.of_pow hn
    rw [T_pow]
    simpa only [RingHom.algebraMap_toAlgebra, f, T,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidHom.coe_mulRight, mul_comm] using
      (isIntegral_algebraMap (R := R[T;T⁻¹]) (A := R[T;T⁻¹]) (x := T m))
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact IsIntegral.add hp hq
  | C_mul_T m a => exact (hC a).mul (hT m)

/-- A Laurent polynomial is in the image of the substitution `T ↦ Tⁿ` if and only if every exponent
at which it has a nonzero coefficient is a multiple of `n`. -/
theorem mem_range_mapDomainAlgHom_mulRight_iff {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {n : ℤ} {f : A[T;T⁻¹]} :
    f ∈ (AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n)).range ↔
      ∀ m, f.coeff m = 0 ∨ n ∣ m := by
  simp only [AlgHom.mem_range, AddMonoidAlgebra.mapDomainAlgHom_apply]
  rw [← Set.mem_range, AddMonoidAlgebra.mem_range_mapDomain_iff]
  refine forall_congr' fun m ↦ ?_
  rw [Finsupp.mem_support_iff, or_iff_not_imp_left, dvd_iff_exists_eq_mul_left]
  simp only [Set.mem_range, AddMonoidHom.coe_mulRight, eq_comm (b := m), ne_eq]

/-- Over a nonzero ring `R`, the Laurent monomial `T n` with `n ≠ 0` is not integral over `R`. -/
theorem not_isIntegral_T {R : Type*} [CommRing R] [Nontrivial R] {n : ℤ} (hn : n ≠ 0) :
    ¬ IsIntegral R (T n : R[T;T⁻¹]) := by
  have hX : ¬ IsIntegral R (Polynomial.X : R[X]) := fun ⟨p, hp, h⟩ ↦ hp.ne_zero (by simpa using h)
  have h1 : ¬ IsIntegral R (T 1 : R[T;T⁻¹]) := by
    rwa [← Polynomial.toLaurent_X, ← Polynomial.toLaurentAlg_apply,
      isIntegral_algHom_iff _ Polynomial.toLaurent_injective]
  obtain ⟨m, hm, rfl | rfl⟩ : ∃ m : ℕ, 0 < m ∧ (n = m ∨ n = -m) :=
    ⟨n.natAbs, Int.natAbs_pos.2 hn, Int.natAbs_eq n⟩
  · exact fun h ↦ h1 (.of_pow hm (by rwa [T_pow, mul_one]))
  · rw [← invert_T, isIntegral_algEquiv]
    exact fun h ↦ h1 (.of_pow hm (by rwa [T_pow, mul_one]))

/-! ### Homomorphisms with `T ↦ Tⁿ` -/

section Map

variable {A A' Q₀ Q : Type*} [CommSemiring A] [CommSemiring A'] [Semiring Q₀] [Algebra A[T;T⁻¹] Q₀]
  [Semiring Q] [Algebra A'[T;T⁻¹] Q] {n : ℤ}

/-- A ring homomorphism that sends `T` to `Tⁿ` sends `T ^ m` to `T ^ (n m)`. -/
theorem map_algebraMap_T {ψ : Q₀ →+* Q}
    (h : ψ (algebraMap A[T;T⁻¹] Q₀ (T 1)) = algebraMap A'[T;T⁻¹] Q (T n)) (m : ℤ) :
    ψ (algebraMap A[T;T⁻¹] Q₀ (T m)) = algebraMap A'[T;T⁻¹] Q (T (n * m)) := by
  have hu : Units.map (ψ.comp (algebraMap A[T;T⁻¹] Q₀) : A[T;T⁻¹] →* Q) (genericUnit A) =
      Units.map (algebraMap A'[T;T⁻¹] Q : A'[T;T⁻¹] →* Q) (genericUnit A' ^ n) :=
    Units.ext (by
      rw [Units.coe_map, Units.coe_map, genericUnit_val, genericUnit_zpow_val]
      exact h)
  have hm := congrArg (fun u : Qˣ => ((u ^ m : Qˣ) : Q)) hu
  simpa only [← map_zpow, ← zpow_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.comp_apply,
    genericUnit_zpow_val] using hm

/-- A ring homomorphism that sends `T` to `Tⁿ` turns the action of `T ^ m` into that of
`T ^ (n m)`. -/
theorem map_T_smul {ψ : Q₀ →+* Q}
    (h : ψ (algebraMap A[T;T⁻¹] Q₀ (T 1)) = algebraMap A'[T;T⁻¹] Q (T n)) (m : ℤ) (x : Q₀) :
    ψ ((T m : A[T;T⁻¹]) • x) = (T (n * m) : A'[T;T⁻¹]) • ψ x := by
  rw [Algebra.smul_def, map_mul, map_algebraMap_T h, ← Algebra.smul_def]

/-- The inverse of a ring isomorphism that sends `T` to `Tⁿ` turns the action of `T ^ (n m)` into
that of `T ^ m`. -/
theorem symm_T_smul {e : Q₀ ≃+* Q}
    (h : e (algebraMap A[T;T⁻¹] Q₀ (T 1)) = algebraMap A'[T;T⁻¹] Q (T n)) (m : ℤ) (x : Q) :
    e.symm ((T (n * m) : A'[T;T⁻¹]) • x) = (T m : A[T;T⁻¹]) • e.symm x := by
  have hm := map_T_smul (ψ := (e : Q₀ →+* Q)) h m (e.symm x)
  rw [RingEquiv.symm_apply_eq]
  simpa using hm.symm

/-- Division of the exponent by `c > 0`, for a ring homomorphism `ψ` that sends `T` to `T ^ c`: the
action of `T ^ n` on `ψ x` is that of `T ^ k` on `ψ (T ^ q x)`, where `n = c q + k` and `k < c`. -/
theorem exists_T_smul_eq {c : ℕ} [NeZero c] {ψ : Q₀ →+* Q}
    (h : ψ (algebraMap A[T;T⁻¹] Q₀ (T 1)) = algebraMap A'[T;T⁻¹] Q (T c)) (n : ℤ) :
    ∃ (k : Fin c) (q : ℤ), n = c * q + ((k : ℕ) : ℤ) ∧ ∀ x,
      (T n : A'[T;T⁻¹]) • ψ x = (T ((k : ℕ) : ℤ) : A'[T;T⁻¹]) • ψ ((T q : A[T;T⁻¹]) • x) := by
  obtain ⟨⟨q, k⟩, rfl⟩ := (Int.divModEquiv c).symm.surjective n
  have hn : (Int.divModEquiv c).symm (q, k) = c * q + ((k : ℕ) : ℤ) := by
    rw [Int.divModEquiv_symm_apply, mul_comm]
  refine ⟨k, q, hn, fun x => ?_⟩
  rw [map_T_smul h, smul_smul, ← T_add, hn, add_comm]

end Map

/-- The monomials `T ^ k`, `k < c`, are independent over the image of the substitution `T ↦ T ^ c`,
for any coefficients. -/
theorem eq_zero_of_sum_mapDomain_mul_T {A : Type*} [Semiring A] {c : ℕ} {b : Fin c → A[T;T⁻¹]}
    (h : ∑ k : Fin c, AddMonoidAlgebra.mapDomainRingHom A (AddMonoidHom.mulRight (c : ℤ)) (b k) *
      T ((k : ℕ) : ℤ) = 0) : b = 0 := by
  funext k
  have : NeZero c := ⟨by have := k.pos; omega⟩
  have hc : (c : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne c
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => ?_)
  have h' := congrArg (fun p : A[T;T⁻¹] => p.coeff (m * c + ((k : ℕ) : ℤ))) h
  simp only [AddMonoidAlgebra.coeff_sum, sum_apply, coeff_mul_T] at h'
  rw [Finset.sum_eq_single k] at h'
  · rw [add_sub_cancel_right] at h'
    exact (Finsupp.mapDomain_apply_of_injective (mul_left_injective₀ hc) _ m).symm.trans h'
  · intro j _ hj
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨n, hn⟩
    rw [AddMonoidHom.coe_mulRight, eq_sub_iff_add_eq] at hn
    have hnj : (Int.divModEquiv c).symm (n, j) = (Int.divModEquiv c).symm (m, k) := by
      simpa only [Int.divModEquiv_symm_apply] using hn
    exact hj (congrArg Prod.snd ((Int.divModEquiv c).symm.injective hnj))
  · simp

end LaurentPolynomial
