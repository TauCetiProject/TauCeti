/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Regularity and Frobenius orbits of root-indexed multiplicative characters

Let `k` be a finite field with `q = Nat.card k` elements, `L` a finite field extension of `k`, `K`
a nontrivial commutative `L`-algebra, and `T : MulChar K ℂ` a multiplicative character with trivial
kernel on `Lˣ`. Through the group isomorphism `MulChar.thetaCharHom T : Lˣ →* MulChar L ℂ` from
`TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv`, every unit root `x : Lˣ` of an irreducible
polynomial `P ∈ k[X]` of degree `d` defines a multiplicative character `θ_P := T.thetaCharHom x`
of `L`.

Because `T.thetaCharHom` is an injective group homomorphism, Frobenius powering `x ↦ x ^ q` on
`Lˣ` corresponds to character powering `χ ↦ χ ^ q` on `MulChar L ℂ`. This file proves the
regularity and orbit-classification properties of `θ_P`:

* `MulChar.frobeniusOrbit`: the finite set `{χ ^ (q ^ i) | 0 ≤ i < d}` of Frobenius conjugates of
  a character `χ : MulChar L ℂ`.
* `MulChar.pow_card_pow_injOn_of_irreducible` and
  `MulChar.exists_eq_pow_card_pow_of_aeval_eq_zero`: for an irreducible polynomial `P ∈ k[X]`,
  the `P.natDegree` Frobenius conjugates `x ^ (q ^ i)` of a root `x : L` are pairwise distinct and
  exhaust all roots of `P` in `L`.
* `MulChar.thetaCharHom_pow_card_pow_injOn`: **regularity** — for an irreducible polynomial
  `P ∈ k[X]` and a unit root `x : Lˣ` of `P`, the `P.natDegree` Frobenius conjugates
  `(T.thetaCharHom x) ^ (q ^ i)` (`i < P.natDegree`) are pairwise distinct.
* `MulChar.card_frobeniusOrbit_thetaCharHom`: the Frobenius orbit of `T.thetaCharHom x` has
  cardinality `P.natDegree`.
* `MulChar.frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero`: the Frobenius orbit of
  `T.thetaCharHom x` depends only on `P`, not on the choice of unit root `x : Lˣ`.
* `MulChar.eq_of_mem_frobeniusOrbit_thetaCharHom` and
  `MulChar.eq_of_frobeniusOrbit_thetaCharHom_eq`: distinct monic irreducible polynomials over `k`
  produce disjoint (hence distinct) Frobenius orbits of regular characters on `L`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.

## Provenance

Builds on `MulChar.thetaCharHom` (`TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv`), adapted from
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/LocalGL/Green/TauFunctions.lean`.
-/

public section

open Polynomial Finset

namespace MulChar

section Orbit

variable {L : Type*} [CommMonoidWithZero L]

/-- The Frobenius orbit `{χ ^ (q ^ i) | 0 ≤ i < d}` of a multiplicative character `χ : MulChar L ℂ`
under the `q`-th power map. -/
noncomputable def frobeniusOrbit (q d : ℕ) (χ : MulChar L ℂ) : Finset (MulChar L ℂ) :=
  open scoped Classical in
  (Finset.range d).image fun i : ℕ ↦ χ ^ (q ^ i)

/-- The Frobenius orbit of length `0` is empty. -/
@[simp]
theorem frobeniusOrbit_zero (q : ℕ) (χ : MulChar L ℂ) : frobeniusOrbit q 0 χ = ∅ := by
  classical
  simp [frobeniusOrbit]

/-- Membership in `MulChar.frobeniusOrbit q d χ`. -/
@[simp]
theorem mem_frobeniusOrbit {q d : ℕ} {χ ψ : MulChar L ℂ} :
    ψ ∈ frobeniusOrbit q d χ ↔ ∃ i < d, χ ^ (q ^ i) = ψ := by
  classical
  simp [frobeniusOrbit]

/-- Every element `χ` belongs to its Frobenius orbit of positive length `d`. -/
theorem mem_frobeniusOrbit_self {q d : ℕ} (hd : 0 < d) (χ : MulChar L ℂ) :
    χ ∈ frobeniusOrbit q d χ :=
  mem_frobeniusOrbit.mpr ⟨0, hd, by simp⟩

end Orbit

section FiniteFieldRoots

variable {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L]

/-- In a field extension `L / k` of a finite field `k` with `q = Nat.card k`, the `q ^ i`-th power
map on `L` is injective. -/
theorem pow_card_pow_injective (i : ℕ) :
    Function.Injective (fun y : L ↦ y ^ (Nat.card k ^ i)) := by
  have : Fintype k := Fintype.ofFinite k
  have hcard : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  let p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨n, _, hcard_eq⟩ := FiniteField.card k p
  have hiter : ∀ m (y : L), (frobenius L p)^[m] y = y ^ (p ^ m) := fun m ↦ by
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]
  have hf : (fun y : L ↦ y ^ (Nat.card k ^ i)) = (frobenius L p)^[(n : ℕ) * i] := by
    funext y
    rw [hiter, pow_mul, ← hcard_eq, hcard]
  rw [hf]
  exact (frobenius_inj L p).iterate ((n : ℕ) * i)

/-- In a field extension `L / k` of a finite field `k`, the `q ^ i`-th power map (`q = Nat.card k`)
preserves the roots of any polynomial `P ∈ k[X]`. -/
theorem aeval_pow_card_pow_eq_zero {P : k[X]} {x : L} (hx : aeval x P = 0) (i : ℕ) :
    aeval (x ^ (Nat.card k ^ i)) P = 0 := by
  have hq : ∀ y : L, aeval y P = 0 → aeval (y ^ Nat.card k) P = 0 := fun y hy ↦ by
    have : Fintype k := Fintype.ofFinite k
    have hcard : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
    let p := ringChar k
    have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
    obtain ⟨n, _, hcard_eq⟩ := FiniteField.card k p
    have hpow_alg : ∀ c : k, (algebraMap k L c) ^ Nat.card k = algebraMap k L c := fun c ↦ by
      rw [← map_pow, hcard, FiniteField.pow_card c]
    have hadd : ∀ a b : L, (a + b) ^ Nat.card k = a ^ Nat.card k + b ^ Nat.card k := fun a b ↦ by
      rw [hcard, hcard_eq, add_pow_char_pow (R := L) a b p (n : ℕ)]
    have hring : ∀ Q : k[X], aeval (y ^ Nat.card k) Q = (aeval y Q) ^ Nat.card k := fun Q ↦ by
      induction Q using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, hf, hg, hadd]
      | monomial m c =>
        simp only [aeval_monomial, mul_pow, ← pow_mul, hpow_alg]
        rw [mul_comm m (Nat.card k)]
    rw [hring P, hy, zero_pow (Nat.card_pos.ne')]
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ, pow_mul]
    exact hq _ ih

/-- For an irreducible polynomial `P ∈ k[X]` and a root `x : L` of `P`, the `P.natDegree`
Frobenius conjugates `x ^ (q ^ i)` (`i < P.natDegree`, `q = Nat.card k`) are pairwise distinct. -/
theorem pow_card_pow_injOn_of_irreducible {P : k[X]} (hP : Irreducible P) {x : L}
    (hx : aeval x P = 0) :
    Set.InjOn (fun i : ℕ ↦ x ^ (Nat.card k ^ i)) (Finset.range P.natDegree : Set ℕ) := by
  have hlt : ∀ {i j : ℕ}, i < j → j < P.natDegree →
      x ^ (Nat.card k ^ i) ≠ x ^ (Nat.card k ^ j) := by
    intro i j hij hj hval
    have hr_eq : x ^ (Nat.card k ^ (j - i)) = x := by
      apply pow_card_pow_injective (k := k) i
      dsimp only
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le]
      exact hval.symm
    have hdvd_min : minpoly k x ∣ X ^ Nat.card k ^ (j - i) - X :=
      minpoly.dvd k x (by simp [hr_eq])
    have hP_monic : (C P.leadingCoeff⁻¹ * P).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero)]
    have hx_int : IsIntegral k x :=
      ⟨C P.leadingCoeff⁻¹ * P, hP_monic, by
        rw [← Polynomial.aeval_def, map_mul, hx, mul_zero]⟩
    have hdvd_P : minpoly k x ∣ P := minpoly.dvd k x hx
    obtain ⟨u, hu⟩ := hdvd_P
    have hu_unit : IsUnit u :=
      (hP.isUnit_or_isUnit hu).resolve_left (minpoly.irreducible hx_int).not_isUnit
    have hP_dvd_min : P ∣ minpoly k x := hu_unit.dvd_mul_right.mp ⟨1, by rw [mul_one, hu]⟩
    have hndvd : P.natDegree ∣ j - i :=
      hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (hP_dvd_min.trans hdvd_min)
    exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hndvd) (by omega)
  intro i hi j hj heq
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd heq (hlt h (Finset.mem_range.mp hj))
  · rfl
  · exact absurd heq.symm (hlt h (Finset.mem_range.mp hi))

/-- Every root `y : L` of an irreducible polynomial `P ∈ k[X]` is a Frobenius conjugate
`x ^ (q ^ r)` (`r < P.natDegree`, `q = Nat.card k`) of any given root `x : L` of `P`. -/
theorem exists_eq_pow_card_pow_of_aeval_eq_zero {P : k[X]} (hP : Irreducible P) {x y : L}
    (hx : aeval x P = 0) (hy : aeval y P = 0) :
    ∃ r < P.natDegree, x ^ (Nat.card k ^ r) = y := by
  classical
  let S : Finset L := (Finset.range P.natDegree).image fun i : ℕ ↦ x ^ (Nat.card k ^ i)
  have hS_sub : S ⊆ (P.map (algebraMap k L)).roots.toFinset := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP.ne_zero),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact aeval_pow_card_pow_eq_zero hx i
  have hS_eq : S = (P.map (algebraMap k L)).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hS_sub ?_
    rw [Finset.card_image_of_injOn (pow_card_pow_injOn_of_irreducible hP hx), Finset.card_range]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (by simp [Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective]))
  have hy_mem : y ∈ S := by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP.ne_zero),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hy
  obtain ⟨r, hr, hxy⟩ := Finset.mem_image.mp hy_mem
  exact ⟨r, Finset.mem_range.mp hr, hxy⟩

end FiniteFieldRoots

section ThetaChar

variable {k L K : Type*} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L]
  [CommRing K] [Nontrivial K] [Algebra L K]

/-- **Regularity of `θ_P`.** For an irreducible polynomial `P ∈ k[X]` and a unit root `x : Lˣ` of
`P`, the `P.natDegree` Frobenius conjugates `(T.thetaCharHom x) ^ (q ^ i)` (`i < P.natDegree`) are
pairwise distinct. -/
theorem thetaCharHom_pow_card_pow_injOn (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P : k[X]} (hP : Irreducible P) {x : Lˣ}
    (hx : aeval (x : L) P = 0) :
    Set.InjOn (fun i : ℕ ↦ (T.thetaCharHom x) ^ (Nat.card k ^ i))
      (Finset.range P.natDegree : Set ℕ) := by
  intro i hi j hj heq
  dsimp only at heq
  rw [← map_pow, ← map_pow] at heq
  have hval : (x : L) ^ (Nat.card k ^ i) = (x : L) ^ (Nat.card k ^ j) := by
    simpa using congrArg Units.val (thetaCharHom_injective T hT heq)
  exact pow_card_pow_injOn_of_irreducible hP hx hi hj hval

/-- The Frobenius orbit of `T.thetaCharHom x` for a unit root `x : Lˣ` of an irreducible polynomial
`P ∈ k[X]` has cardinality `P.natDegree`. -/
theorem card_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P : k[X]} (hP : Irreducible P) {x : Lˣ}
    (hx : aeval (x : L) P = 0) :
    (frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x)).card = P.natDegree := by
  classical
  rw [frobeniusOrbit, Finset.card_image_of_injOn (thetaCharHom_pow_card_pow_injOn T hT hP hx),
    Finset.card_range]

/-- The Frobenius orbit of `T.thetaCharHom x` depends only on the irreducible polynomial `P ∈ k[X]`,
not on the choice of unit root `x : Lˣ`. -/
theorem frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero (T : MulChar K ℂ)
    {P : k[X]} (hP : Irreducible P) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) P = 0) :
    frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x) =
      frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom y) := by
  let d := P.natDegree
  have hd_pos : 0 < d := hP.natDegree_pos
  obtain ⟨r, -, hr⟩ := exists_eq_pow_card_pow_of_aeval_eq_zero hP hx hy
  have hyx : y = x ^ (Nat.card k ^ r) := Units.ext (by simpa using hr.symm)
  have hper : x ^ (Nat.card k ^ d) = x := by
    obtain ⟨Q, hQ⟩ := hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    have h0 : aeval (x : L) ((X : k[X]) ^ Nat.card k ^ d - X) = 0 := by
      rw [hQ, map_mul, hx, zero_mul]
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero] at h0
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h0)
  have hmod : ∀ m : ℕ, x ^ (Nat.card k ^ m) = x ^ (Nat.card k ^ (m % d)) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, pow_mul]
    have hiter : ∀ t : ℕ, x ^ ((Nat.card k ^ d) ^ t) = x := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_mul, ih, hper]
    rw [hiter (m / d)]
  ext ψ
  simp only [mem_frobeniusOrbit]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + d - r % d) % d, Nat.mod_lt _ hd_pos, ?_⟩
    rw [hyx, ← map_pow, ← map_pow, ← pow_mul, ← pow_add, hmod (r + (i + d - r % d) % d)]
    have hcong : (r + (i + d - r % d) % d) % d = i := by
      have hdiv := Nat.div_add_mod r d
      have hrlt := Nat.mod_lt r hd_pos
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : r + (i + d - r % d) = i + d * (r / d + 1) := by rw [mul_add, mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    rw [hcong]
  · rintro ⟨i, -, rfl⟩
    refine ⟨(r + i) % d, Nat.mod_lt _ hd_pos, ?_⟩
    rw [hyx, ← map_pow, ← map_pow, ← pow_mul, ← pow_add, hmod (r + i)]

/-- If a unit root `y` of a monic irreducible `Q ∈ k[X]` gives a character `T.thetaCharHom y` lying
in the Frobenius orbit of `T.thetaCharHom x` for a monic irreducible `P ∈ k[X]`, then `P = Q`. -/
theorem eq_of_mem_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (hmem : T.thetaCharHom y ∈ frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x)) :
    P = Q := by
  obtain ⟨i, -, hi⟩ := mem_frobeniusOrbit.mp hmem
  rw [← map_pow] at hi
  have hyx : y = x ^ (Nat.card k ^ i) := (thetaCharHom_injective T hT hi).symm
  have hyP : aeval (y : L) P = 0 := by
    rw [hyx]
    simpa using aeval_pow_card_pow_eq_zero hx i
  exact (minpoly.eq_of_irreducible_of_monic hP hyP hPm).trans
    (minpoly.eq_of_irreducible_of_monic hQ hy hQm).symm

/-- Distinct monic irreducible polynomials over `k` yield distinct Frobenius orbits of regular
characters on `L`. -/
theorem eq_of_frobeniusOrbit_thetaCharHom_eq (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (heq : frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x) =
      frobeniusOrbit (Nat.card k) Q.natDegree (T.thetaCharHom y)) : P = Q :=
  eq_of_mem_frobeniusOrbit_thetaCharHom T hT hPm hP hQm hQ hx hy
    (heq ▸ mem_frobeniusOrbit_self hQ.natDegree_pos (T.thetaCharHom y))

end ThetaChar

end MulChar
