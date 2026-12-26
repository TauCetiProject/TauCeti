/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import TauCeti.NumberTheory.MulChar.Basic

/-!
# Root-indexed multiplicative characters for Green's cuspidal functions

Given a multiplicative character `T : MulChar K ℂ` and a positive root order `n : ℕ`, every `n`-th
root of unity `x ∈ K` maps under `T` to an `n`-th root of unity in `ℂ`, hence to a power
`exp (2πi / n) ^ e`. Defining `T.thetaChar n x := T ^ e` produces a symmetric pairing on `n`-th
roots of unity used to parameterize Green's cuspidal functions `τ_P` on `GL_n(k)` by irreducible
polynomials `P` (with `n = Q - 1`).

* `MulChar.thetaExponent`: the unique natural number `j < n` with
  `T x = exp (2πi / n) ^ j` (when `x ^ n = 1`).
* `MulChar.thetaExponent_lt`: `T.thetaExponent n x < n` for `n ≠ 0` and `x ^ n = 1`.
* `MulChar.apply_eq_exp_pow_thetaExponent`: `T x = exp (2πi / n) ^ T.thetaExponent n x`
  for `n ≠ 0` and `x ^ n = 1`.
* `MulChar.thetaExponent_eq_iff`: uniqueness characterization `T.thetaExponent n x = j ↔
  T x = exp (2πi / n) ^ j` for `x ^ n = 1` and `j < n`.
* `MulChar.thetaExponent_one`, `MulChar.thetaChar_one`: values at the identity root `x = 1`.
* `MulChar.thetaExponent_compLocalHom`, `MulChar.thetaChar_compLocalHom`: compatibility of
  `thetaExponent` and `thetaChar` with restriction along a local monoid homomorphism.
* `MulChar.thetaChar`: the multiplicative character `T ^ T.thetaExponent n x`.
* `MulChar.thetaChar_def`: defining equation `T.thetaChar n x = T ^ T.thetaExponent n x`.
* `MulChar.thetaChar_apply_pow`: symmetry `T.thetaChar n x (z ^ m) = (T ^ a) x`.
* `MulChar.thetaChar_comm`: root-pairing symmetry `T.thetaChar n x z = T.thetaChar n z x`.
* `MulChar.thetaChar_mul`: multiplicativity in the indexing root `x`.
* `MulChar.thetaChar_eq_apply_norm_pow`: base-change formula relating `Q - 1` and `Q ^ r - 1`
  via the norm exponent `∑ i ∈ Finset.range r, Q ^ i`.
* `MulChar.thetaChar_pow_apply_eq_apply_pow`: `θ_{x ^ a} z = θ_x (z ^ a)` for `n`-th roots of
  unity `x` and `z`.
* `MulChar.thetaChar_map_apply_eq_apply_map`: `θ_{f x} z = θ_x (f z)` for a monoid endomorphism
  `f` of an integral domain and `n`-th roots of unity `x` and `z`.
* `MulChar.eq_of_forall_thetaChar_apply_eq`: if `T` is injective on the `n`-th roots of unity,
  then `θ_x` determines `x` already on a group of `n`-th roots of unity of order `n`, such as the
  units of a finite field with `n + 1` elements.
* `MulChar.expect_conj_thetaChar_mul_thetaChar`: the orthogonality relation
  `𝔼 g, conj (θ_x g) θ_y g = [x = y]` over such a group.
* `MulChar.expect_units_conj_thetaChar_mul_thetaChar`: the orthogonality relation over the units
  of a finite field `L` embedded in `K`, with `n = |L| - 1`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.thetaExponent`,
  `New.apply_eq_exp_pow_thetaExponent`, `New.thetaChar`, `New.thetaChar_apply_pow`,
  `New.thetaChar_mul`, `New.thetaChar_eq_apply_norm_pow`).
* The orthogonality relation follows the step `finMean_conj_mul_eq_ite` of `New.rankInner_greenTau`
  in the same file; there the characters are named through `New.charName`, while here `θ_x` is
  shown to determine `x` from the order of `T` at a generator.
-/

public section

open Complex Finset

namespace MulChar

variable {K : Type*} [CommMonoid K] (T : MulChar K ℂ) {n m Q : ℕ} {x y z : K}

/-- The canonical natural number `j < n` with `T x = exp (2πi / n) ^ j`
(arbitrary if none exists). -/
noncomputable def thetaExponent (n : ℕ) (x : K) : ℕ :=
  Classical.epsilon fun j : ℕ ↦ j < n ∧ T x = exp (2 * Real.pi * I / (n : ℕ)) ^ j

private lemma thetaExponent_spec (hn : n ≠ 0) (hx : x ^ n = 1) :
    T.thetaExponent n x < n ∧
      T x = exp (2 * Real.pi * I / (n : ℕ)) ^ T.thetaExponent n x := by
  have : NeZero n := ⟨hn⟩
  have h_root : T x ^ n = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨j, hj_lt, hj⟩ :=
    (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h_root
  exact Classical.epsilon_spec (p := fun j : ℕ ↦ j < n ∧ T x = _ ^ j) ⟨j, hj_lt, hj.symm⟩

/-- If `n ≠ 0` and `x ^ n = 1`, then `T.thetaExponent n x < n`. -/
theorem thetaExponent_lt (hn : n ≠ 0) (hx : x ^ n = 1) :
    T.thetaExponent n x < n :=
  (T.thetaExponent_spec hn hx).1

/-- If `n ≠ 0` and `x ^ n = 1`, then `T x = exp (2πi / n) ^ T.thetaExponent n x`. -/
theorem apply_eq_exp_pow_thetaExponent (hn : n ≠ 0) (hx : x ^ n = 1) :
    T x = exp (2 * Real.pi * I / (n : ℕ)) ^ T.thetaExponent n x :=
  (T.thetaExponent_spec hn hx).2

/-- Uniqueness characterization of `MulChar.thetaExponent`: for `x ^ n = 1` and
`j < n`, `T.thetaExponent n x = j` iff `T x = exp (2πi / n) ^ j`. -/
theorem thetaExponent_eq_iff (hx : x ^ n = 1) {j : ℕ} (hj : j < n) :
    T.thetaExponent n x = j ↔ T x = exp (2 * Real.pi * I / (n : ℕ)) ^ j := by
  have hn : n ≠ 0 := by omega
  refine ⟨by rintro rfl; exact T.apply_eq_exp_pow_thetaExponent hn hx, fun h ↦ ?_⟩
  exact (Complex.isPrimitiveRoot_exp n hn).injOn_pow
    (mem_coe.mpr (mem_range.mpr (T.thetaExponent_lt hn hx)))
    (mem_coe.mpr (mem_range.mpr hj))
    ((T.apply_eq_exp_pow_thetaExponent hn hx).symm.trans h)

/-- At the identity `1`, the canonical exponent is `0`. -/
@[simp]
theorem thetaExponent_one (hn : n ≠ 0) : T.thetaExponent n 1 = 0 :=
  (T.thetaExponent_eq_iff (one_pow _) (Nat.pos_of_ne_zero hn)).mpr (by simp)

/-- The multiplicative character `θ_x = T ^ (T.thetaExponent n x)`. -/
noncomputable def thetaChar (n : ℕ) (x : K) : MulChar K ℂ :=
  T ^ T.thetaExponent n x

/-- Defining equation for `MulChar.thetaChar`. -/
theorem thetaChar_def (n : ℕ) (x : K) :
    T.thetaChar n x = T ^ T.thetaExponent n x := (rfl)

/-- At the identity root `1`, `T.thetaChar n 1` is the trivial multiplicative character `1`. -/
@[simp]
theorem thetaChar_one (hn : n ≠ 0) : T.thetaChar n 1 = 1 := by
  rw [thetaChar_def, T.thetaExponent_one hn, pow_zero]

/-- Restricting a character along a local monoid homomorphism preserves `thetaExponent`. -/
@[simp]
theorem thetaExponent_compLocalHom {S F : Type*} [CommMonoid S] [FunLike F S K]
    [MonoidHomClass F S K] (f : F) [IsLocalHom f] (n : ℕ) (x : S) :
    (T.compLocalHom f).thetaExponent n x = T.thetaExponent n (f x) := by
  simp only [thetaExponent, compLocalHom_apply]

/-- Restricting a character along a local monoid homomorphism commutes with `thetaChar`. -/
@[simp]
theorem thetaChar_compLocalHom {S F : Type*} [CommMonoid S] [FunLike F S K]
    [MonoidHomClass F S K] (f : F) [IsLocalHom f] (n : ℕ) (x : S) :
    (T.compLocalHom f).thetaChar n x = (T.thetaChar n (f x)).compLocalHom f := by
  ext y
  rw [compLocalHom_apply, thetaChar_def, thetaChar_def, thetaExponent_compLocalHom]
  have h := MulChar.map_pow_apply_of_map_apply (f := MulHom.id ℂ) (χ := T.compLocalHom f)
    (χ' := T) (a := (y : S)) (b := f (y : S))
    (by rw [MulHom.id_apply]; exact T.compLocalHom_apply f (y : S)) (T.thetaExponent n (f x))
  rwa [MulHom.id_apply] at h

/-- Core symmetry for `MulChar.thetaChar`: if `x ^ n = 1`, `N = n * m ≠ 0`, and
`T z = exp (2πi / N) ^ a`, then `T.thetaChar n x (z ^ m) = (T ^ a) x`. -/
theorem thetaChar_apply_pow (hx : x ^ n = 1) {a N : ℕ} (hN : N ≠ 0)
    (hN_eq : N = n * m) (hTz : T z = exp (2 * Real.pi * I / N) ^ a) :
    T.thetaChar n x (z ^ m) = (T ^ a) x := by
  have hn : n ≠ 0 := left_ne_zero_of_mul (hN_eq.symm.trans_ne hN)
  obtain ⟨x, rfl⟩ : IsUnit x := IsUnit.of_pow_eq_one hx hn
  obtain ⟨z, rfl⟩ : IsUnit z :=
    T.apply_ne_zero_iff.mp (hTz.trans_ne (pow_ne_zero a (exp_ne_zero _)))
  have hTx := T.apply_eq_exp_pow_thetaExponent hn hx
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hN_eq.symm.trans_ne hN))
  rw [thetaChar_def, map_pow, MulChar.pow_apply_coe, MulChar.pow_apply_coe, hTz, hTx, hN_eq]
  have h_exp :
      (m : ℂ) * ((T.thetaExponent n (x : K) : ℂ) *
          (a * (2 * Real.pi * I / ((n : ℕ) * m)))) =
        a * ((T.thetaExponent n (x : K) : ℂ) * (2 * Real.pi * I / (n : ℕ))) := by
    field_simp
  simp only [← exp_nsmul, nsmul_eq_mul, Nat.cast_mul, h_exp]

/-- Symmetry of the root pairing `MulChar.thetaChar`: for `n ≠ 0` and `n`-th roots of unity
`x, z ∈ K`, `T.thetaChar n x z = T.thetaChar n z x`. -/
theorem thetaChar_comm (hn : n ≠ 0) (hx : x ^ n = 1) (hz : z ^ n = 1) :
    T.thetaChar n x z = T.thetaChar n z x := by
  have hTz := T.apply_eq_exp_pow_thetaExponent hn hz
  simpa [thetaChar_def] using
    T.thetaChar_apply_pow hx hn (mul_one _).symm hTz

/-- Multiplicativity of `MulChar.thetaChar` in the indexing root: for `n ≠ 0` and `n`-th
roots of unity `x, y, z ∈ K`,
`T.thetaChar n (x * y) z = T.thetaChar n x z * T.thetaChar n y z`. -/
@[simp]
theorem thetaChar_mul (hn : n ≠ 0) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hz : z ^ n = 1) :
    T.thetaChar n (x * y) z = T.thetaChar n x z * T.thetaChar n y z := by
  rw [T.thetaChar_comm hn hx hz, T.thetaChar_comm hn hy hz,
    T.thetaChar_comm hn (by rw [mul_pow, hx, hy, one_mul]) hz, map_mul]

/-- Base-change formula for `MulChar.thetaChar`: if `2 ≤ Q`, `r ≠ 0`, `x ^ (Q - 1) = 1`, and
`z ^ (Q ^ r - 1) = 1`, then
`T.thetaChar (Q ^ r - 1) (x ^ a) z =
  T.thetaChar (Q - 1) x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a`. -/
theorem thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) {r : ℕ} (hr : r ≠ 0) (a : ℕ)
    (hx : x ^ (Q - 1) = 1) (hz : z ^ (Q ^ r - 1) = 1) :
    T.thetaChar (Q ^ r - 1) (x ^ a) z =
      T.thetaChar (Q - 1) x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by
  have hQr : 2 ≤ Q ^ r := by
    calc 2 ≤ Q := hQ
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ r := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.mpr hr)
  have hQr_sub : Q ^ r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hQr
  have hTz := T.apply_eq_exp_pow_thetaExponent hQr_sub hz
  have h_geom : Q ^ r - 1 = (Q - 1) * ∑ i ∈ Finset.range r, Q ^ i := by
    rw [mul_comm, geom_sum_mul_of_one_le (by omega)]
  have hxa : (x ^ a) ^ (Q ^ r - 1) = 1 := by
    simp [pow_right_comm x a, h_geom, pow_mul, hx]
  rw [T.thetaChar_comm hQr_sub hxa hz, thetaChar_def,
    T.thetaChar_apply_pow hx hQr_sub h_geom hTz, map_pow]

/-- Powering the indexing root of `MulChar.thetaChar` is powering its argument: for `n ≠ 0` and
`n`-th roots of unity `x, z ∈ K`, `T.thetaChar n (x ^ a) z = T.thetaChar n x (z ^ a)`. -/
theorem thetaChar_pow_apply_eq_apply_pow (hn : n ≠ 0) (hx : x ^ n = 1) (hz : z ^ n = 1) (a : ℕ) :
    T.thetaChar n (x ^ a) z = T.thetaChar n x (z ^ a) := by
  have hxa : (x ^ a) ^ n = 1 := by rw [pow_right_comm, hx, one_pow]
  rw [T.thetaChar_comm hn hxa hz, map_pow, T.thetaChar_comm hn hz hx, map_pow]

section Cyclic

open ComplexConjugate
open scoped BigOperators

variable {G : Type*} [Group G] (φ : G →* K)

/-- Let `φ` embed a finite group `G` of order `n` into `K` (for instance the units of a finite field
with `n + 1` elements), and let `T` be injective on the `n`-th roots of unity of `K`. If the
characters `θ_x` and `θ_y` of two `n`-th roots of unity agree on the image of `φ`, then `x = y`.
The group `G` is cyclic, being a finite group of roots of unity of `ℂ` through `T ∘ φ`. -/
theorem eq_of_forall_thetaChar_apply_eq [Finite G] (hφ : Function.Injective φ)
    (hT : Set.InjOn T {x | x ^ Nat.card G = 1}) (hx : x ^ Nat.card G = 1)
    (hy : y ^ Nat.card G = 1)
    (h : ∀ g : G, T.thetaChar (Nat.card G) x (φ g) = T.thetaChar (Nat.card G) y (φ g)) :
    x = y := by
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  -- `T ∘ φ` is injective, as `φ` takes values in the `n`-th roots of unity. So `G` is cyclic, and
  -- `T (φ g)` has order `n` for an element `g` of order `n`.
  have h_root (a : G) : φ a ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have h_inj : Function.Injective (T.toMonoidHom.comp φ) :=
    fun a b hab ↦ hφ (hT (h_root a) (h_root b) hab)
  have := isCyclic_of_injective_ringHom _ h_inj
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have h_order : orderOf (T (φ g)) = Nat.card G := (orderOf_injective _ h_inj g).trans hg
  -- `θ_x (φ g) = T (φ g) ^ e(x)` with `e(x) < n`, so the exponents of `x` and `y` agree.
  have hu : IsUnit (φ g) := (Group.isUnit g).map φ
  have h_pow := h g
  rw [← hu.unit_spec, thetaChar_def, thetaChar_def, pow_apply_coe, pow_apply_coe] at h_pow
  have h_exp : T.thetaExponent (Nat.card G) x = T.thetaExponent (Nat.card G) y :=
    pow_injOn_Iio_orderOf (by simpa [h_order] using T.thetaExponent_lt hn hx)
      (by simpa [h_order] using T.thetaExponent_lt hn hy) h_pow
  refine hT hx hy ?_
  rw [T.apply_eq_exp_pow_thetaExponent hn hx, T.apply_eq_exp_pow_thetaExponent hn hy, h_exp]

/-- **Orthogonality of the characters `θ_x`.** Let `φ` embed a finite group `G` of order `n` into
`K`, and let `T` be injective on the `n`-th roots of unity of `K`. For `n`-th roots of
unity `x` and `y`, the mean over `g ∈ G` of `conj (θ_x (φ g)) · θ_y (φ g)` is `1` if `x = y` and
`0` otherwise. -/
theorem expect_conj_thetaChar_mul_thetaChar [Fintype G] [DecidableEq K]
    (hφ : Function.Injective φ) (hT : Set.InjOn T {x | x ^ Nat.card G = 1})
    (hx : x ^ Nat.card G = 1) (hy : y ^ Nat.card G = 1) :
    𝔼 g : G, conj (T.thetaChar (Nat.card G) x (φ g)) * T.thetaChar (Nat.card G) y (φ g) =
      if x = y then 1 else 0 := by
  classical
  -- The values of `θ_x` on the image of `φ` have finite order, so conjugation inverts them.
  have h_norm (z : K) (g : G) : ‖T.thetaChar (Nat.card G) z (φ g)‖ = 1 :=
    (((T.thetaChar (Nat.card G) z).toMonoidHom.comp φ).isOfFinOrder
      (isOfFinOrder_of_finite g)).norm_eq_one
  -- The summand is the character `θ_x⁻¹ θ_y ∘ φ` of `G`, which is trivial exactly when `x = y`.
  let f : G →* ℂ :=
    ((T.thetaChar (Nat.card G) x)⁻¹ * T.thetaChar (Nat.card G) y).toMonoidHom.comp φ
  have hf (g : G) :
      f g = (T.thetaChar (Nat.card G) x (φ g))⁻¹ * T.thetaChar (Nat.card G) y (φ g) := by
    simp [f, mul_apply, inv_apply_eq_inv']
  have hf_one : f = 1 ↔ x = y := by
    refine ⟨fun h_one ↦ eq_of_forall_thetaChar_apply_eq T φ hφ hT hx hy fun g ↦ ?_,
      fun h_eq ↦ MonoidHom.ext fun g ↦ ?_⟩
    · have h_one_g := DFunLike.congr_fun h_one g
      rw [hf, _root_.one_apply] at h_one_g
      exact (inv_mul_eq_one₀ (norm_ne_zero_iff.1 (by rw [h_norm]; exact one_ne_zero))).1 h_one_g
    · subst h_eq
      simpa [f] using MulChar.one_apply ((Group.isUnit g).map φ)
  simp_rw [← Complex.inv_eq_conj (h_norm x _), ← hf]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, sum_hom_units f]
  by_cases h : x = y
  · simp [hf_one.2 h, h, Fintype.card_ne_zero]
  · simp [mt hf_one.1 h, h]

/-- **Orthogonality of the characters `θ_x` on a finite field.** Let `φ` embed a group with zero
`L` with finitely many units, for instance a finite field, into `K`, and let `T` be injective on the
`n`-th roots of unity of `K`, `n = |L| - 1`. For `n`-th roots of unity `x` and `y`, the mean over
`z ∈ Lˣ` of `conj (θ_x (φ z)) · θ_y (φ z)` is `1` if `x = y` and `0` otherwise. -/
theorem expect_units_conj_thetaChar_mul_thetaChar {L : Type*} [GroupWithZero L] [Fintype Lˣ]
    [DecidableEq K] (φ : L →* K) (hφ : Function.Injective φ)
    (hT : Set.InjOn T {x | x ^ (Nat.card L - 1) = 1}) (hx : x ^ (Nat.card L - 1) = 1)
    (hy : y ^ (Nat.card L - 1) = 1) :
    𝔼 z : Lˣ, conj (T.thetaChar (Nat.card L - 1) x (φ z)) *
        T.thetaChar (Nat.card L - 1) y (φ z) =
      if x = y then 1 else 0 := by
  rw [← Nat.card_units] at hT hx hy ⊢
  exact T.expect_conj_thetaChar_mul_thetaChar (φ.comp (Units.coeHom L))
    (fun a b hab ↦ Units.ext (hφ hab)) hT hx hy

end Cyclic

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] (T : MulChar R ℂ) {n : ℕ} {x z : R}

/-- Moving a monoid endomorphism `f` across the root pairing: for `n ≠ 0` and `n`-th roots of unity
`x, z`, `T.thetaChar n (f x) z = T.thetaChar n x (f z)`. On the cyclic group of `n`-th roots of
unity `f` is a power map, so this is `MulChar.thetaChar_pow_apply_eq_apply_pow`. -/
theorem thetaChar_map_apply_eq_apply_map {F : Type*} [FunLike F R R] [MonoidHomClass F R R]
    (f : F) (hn : n ≠ 0) (hx : x ^ n = 1) (hz : z ^ n = 1) :
    T.thetaChar n (f x) z = T.thetaChar n x (f z) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (restrictRootsOfUnity f n)
  -- `f` raises every `n`-th root of unity to the same power `a = m mod n`.
  have hpow {u : R} (hu : u ^ n = 1) : f u = u ^ (m % n).toNat := by
    let v : rootsOfUnity n R := ⟨(IsUnit.of_pow_eq_one hu hn).unit, by
      simp [Units.ext_iff, hu]⟩
    have hv : v ^ (n : ℤ) = 1 := by
      ext
      simp [v, hu]
    have h := congrArg (fun w : rootsOfUnity n R ↦ ((w : Rˣ) : R)) (hm v)
    rw [zpow_eq_zpow_emod m hv, ← Int.toNat_of_nonneg (Int.emod_nonneg m (by exact_mod_cast hn)),
      zpow_natCast] at h
    simpa [v] using h
  rw [hpow hz, hpow hx, T.thetaChar_pow_apply_eq_apply_pow hn hx hz]

end Domain

end MulChar
