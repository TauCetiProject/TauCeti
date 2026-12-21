/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Polynomial

import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# The interpolation step of Stepanov's method

Let `F` be a finite field with `q` elements, let `f ∈ F[X]` have degree `m`, and let `c ∈ ℕ`.
Stepanov's method bounds the size of `S = {x ∈ F : f(x)^c = 1}` with an auxiliary polynomial
`R = ∑_{i<e} f^(i c) · A_i(X, X^q)`, for `A_0, …, A_{e-1} ∈ F[X][Y]` that are not all zero, such
that `R` vanishes to order `M` at every point of `S`. This file constructs such `A_i` by linear
algebra.

## Main results

* `Polynomial.exists_ne_zero_and_forall_sum_apply_mul_X_pow_eq_zero` gives the shared
  interpolation step over a ring with the strong rank condition. It constructs polynomial
  coefficients annihilating a finite family of linear constraints with bounded output degree.
* `Polynomial.exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero`: if `M ≤ q` and
  `∑_{ℓ<M} (ℓ m + D + J) < e J (D + 1)`, then there are `A_0, …, A_{e-1} ∈ F[X][Y]`, not all
  zero, whose coefficients have degree at most `D` and whose `Y`-degrees are less than `J`, such
  that the Hasse derivatives `D^ℓ R` with `ℓ < M` vanish on `S`.

## Implementation notes

Let `B_{ij} ∈ F[X]` be the coefficient of `Y^j` in `A_i`. For `ℓ < q` the Hasse derivative `D^ℓ`
commutes with multiplication by a `q`-th power, so `D^ℓ R = ∑_{i,j} D^ℓ(f^(i c) B_{ij}) X^(q j)`.
Since `f^(N - ℓ)` divides `D^ℓ(f^N B)`, the polynomial `G_{N,ℓ}(B) = f^ℓ D^ℓ(f^N B) / f^N`
(`Polynomial.hasseDerivCofactor`) has degree at most `ℓ m + deg B`, and it is linear in `B`.
At `x ∈ S` we have `x^q = x` and `f(x)^(i c) = 1`, so `f(x)^ℓ (D^ℓ R)(x) = T_ℓ(x)` for
`T_ℓ = ∑_{i,j} G_{i c, ℓ}(B_{ij}) X^j`.
For arbitrary linear operators `T ℓ i` taking inputs of degree at most `D` to outputs of degree
at most `K ℓ`, the coefficient count gives at most `∑_{ℓ<M} (K ℓ + J)` equations in
`e J (D + 1)` unknowns. Strict inequality gives a nonzero solution. This count serves both the
multiplicative construction here, where `K ℓ = ℓ m + D`, and the trace construction in
`TauCeti.FieldTheory.Finite.Stepanov.Trace.Interpolation`. In the multiplicative argument,
`c > 0` gives `f(x) ≠ 0` on `S`. When `c = 0`, `R` is independent of `f`, and the case `f = 1`,
`c = 1` gives the statement. The main result is stated over a domain: a finite domain is a field,
and over an infinite domain `Nat.card` is `0`, so `M = 0` and only the degree conditions remain.

The companion statement, that `R ≠ 0` when the `A_i` are not all zero, needs further hypotheses
on `f`, `e` and the degrees. It is `Polynomial.sum_pow_mul_eval_X_pow_eq_zero_iff` in
`TauCeti.FieldTheory.Finite.Stepanov.AuxiliaryPolynomial`.

## References

* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* S. Kopparty, *The Weil bounds*, lecture notes, Rutgers University (2013), §2.2, part 2.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter I.
-/

public section

open Polynomial

namespace Polynomial

/-- Choose polynomial coefficients `Bᵢⱼ` of degree at most `D`, not all zero, so that
`∑ᵢⱼ T ℓ i (Bᵢⱼ) Xʲ = 0` for each `ℓ < M`. The degree bound on `T ℓ i` gives at most
`K ℓ + J` linear conditions for each identity. -/
theorem exists_ne_zero_and_forall_sum_apply_mul_X_pow_eq_zero {R ι : Type*} [Ring R]
    [StrongRankCondition R] [Fintype ι] {D J M : ℕ} (K : ℕ → ℕ)
    (T : ℕ → ι → R[X] →ₗ[R] R[X])
    (hdeg : ∀ ℓ < M, ∀ i f, f.natDegree ≤ D → (T ℓ i f).natDegree ≤ K ℓ)
    (hcount : ∑ ℓ ∈ Finset.range M, (K ℓ + J) < Fintype.card ι * J * (D + 1)) :
    ∃ B : ι × Fin J → R[X], (∃ u, B u ≠ 0) ∧ (∀ u, (B u).natDegree ≤ D) ∧
      ∀ ℓ < M, ∑ u : ι × Fin J, T ℓ u.1 (B u) * X ^ (u.2 : ℕ) = 0 := by
  classical
  let V := (ι × Fin J) × Fin (D + 1) → R
  let B (u : ι × Fin J) : V →ₗ[R] R[X] :=
    ofFn (D + 1) ∘ₗ LinearMap.funLeft R R fun r ↦ (u, r)
  have hBa (u a) : B u a = ofFn (D + 1) fun r ↦ a (u, r) := by
    simp only [B, LinearMap.comp_apply]
    exact congrArg _ (_root_.funext fun r ↦ LinearMap.funLeft_apply _ _ _ _ _)
  let L (ℓ : ℕ) : V →ₗ[R] R[X] := ∑ u : ι × Fin J,
    LinearMap.mulRight R (X ^ (u.2 : ℕ)) ∘ₗ T ℓ u.1 ∘ₗ B u
  have hLa (ℓ a) : L ℓ a = ∑ u, T ℓ u.1 (B u a) * X ^ (u.2 : ℕ) := by simp [L]
  have hdim : Nat.card (Σ ℓ : Fin M, Fin (K ℓ + J)) < Module.finrank R V := by
    simpa [V, Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun ℓ ↦ K ℓ + J),
      Module.finrank_fintype_fun_eq_card, Nat.mul_assoc] using hcount
  obtain ⟨a, ha, hz⟩ := TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
    (fun k : Σ ℓ : Fin M, Fin (K ℓ + J) ↦ lcoeff R (k.2 : ℕ) ∘ₗ L k.1) hdim
  have hB (u) : (B u a).natDegree ≤ D := by
    rw [hBa]
    exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
  refine ⟨fun u ↦ B u a, ?_, hB, ?_⟩
  · by_contra! hall
    apply ha
    funext ⟨u, r⟩
    have hu : (fun r ↦ a (u, r)) = 0 :=
      injective_ofFn (D + 1) (by rw [← hBa, hall u, map_zero])
    exact congrFun hu r
  · intro ℓ hℓ
    rw [← hLa]
    have hL : (L ℓ a).natDegree < K ℓ + J := by
      have hJ : 0 < J := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcount
      apply lt_of_le_of_lt (b := K ℓ + (J - 1)) _ (by omega)
      rw [hLa]
      apply natDegree_sum_le_of_forall_le
      intro u _
      exact natDegree_mul_le.trans (Nat.add_le_add (hdeg ℓ hℓ _ _ (hB u))
        ((natDegree_X_pow_le _).trans (by have := u.2.isLt; omega)))
    have hz' : toFn (K ℓ + J) (L ℓ a) = 0 := by
      funext r
      simpa using hz ⟨⟨ℓ, hℓ⟩, r⟩
    rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hL, hz', map_zero]

variable {F : Type*} [Field F]

/-- At a point `x` with `f(x)^c = 1`, the value `f(x)^ℓ (D^ℓ R)(x)` is the value at `x` of the
polynomial `∑_{i,j} G_{i c, ℓ}(B_{ij}) X^j`. -/
private theorem pow_mul_eval_hasseDeriv_eq [DecidableEq F] {e J ℓ c : ℕ} (hℓ : ℓ < Nat.card F)
    (f : F[X])
    {x : F} (hx : f.eval x ^ c = 1) (B : Fin e → Fin J → F[X]) :
    f.eval x ^ ℓ * (hasseDeriv ℓ (∑ i : Fin e, f ^ ((i : ℕ) * c) *
      (ofFn J (B i)).eval (X ^ Nat.card F))).eval x =
      (∑ i : Fin e, ∑ j : Fin J,
        hasseDerivCofactor f ((i : ℕ) * c) ℓ (B i j) * X ^ (j : ℕ)).eval x := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  have hq (y : F) : y ^ Nat.card F = y := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card y
  simp only [← eval₂_id, eval₂_ofFn, RingHom.id_apply, Finset.mul_sum, map_sum]
  simp only [eval₂_id, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  -- `(X ^ q) ^ j = (X ^ j) ^ q`, and `D^ℓ` passes through the `q`-th power.
  have hXj : ((X : F[X]) ^ Nat.card F) ^ (j : ℕ) = (X ^ (j : ℕ)) ^ Nat.card F := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [hXj, ← mul_assoc, hasseDeriv_mul_pow_natCard hℓ]
  have h := congrArg (eval x) (pow_mul_hasseDerivCofactor f ((i : ℕ) * c) ℓ (B i j))
  have hxi : f.eval x ^ ((i : ℕ) * c) = 1 := by rw [pow_mul', hx, one_pow]
  simp only [eval_mul, eval_pow, hxi, one_mul] at h
  simp only [eval_mul, eval_pow, eval_X, hq, h, mul_assoc]

/-- The interpolation step for `c > 0`, where `f(x) ≠ 0` at every `x` with `f(x)^c = 1`. -/
private theorem exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero_of_pos {c e D J M : ℕ}
    (hc : 0 < c) (hM : M ≤ Nat.card F) (f : F[X])
    (hcount : ∑ ℓ ∈ Finset.range M, (ℓ * f.natDegree + D + J) < e * J * (D + 1)) :
    ∃ A : Fin e → F[X][X], (∃ i, A i ≠ 0) ∧ (∀ i j, ((A i).coeff j).natDegree ≤ D) ∧
      (∀ i, (A i).natDegree < J) ∧ ∀ x, f.eval x ^ c = 1 → ∀ ℓ < M,
        (hasseDeriv ℓ (∑ i : Fin e, f ^ ((i : ℕ) * c) * (A i).eval (X ^ Nat.card F))).eval x =
          0 := by
  classical
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hcount
  obtain ⟨B, ⟨⟨i, j⟩, hij⟩, hB, hz⟩ := exists_ne_zero_and_forall_sum_apply_mul_X_pow_eq_zero
    (D := D) (J := J) (M := M) (fun ℓ ↦ ℓ * f.natDegree + D)
    (fun ℓ (i : Fin e) ↦ hasseDerivCofactor f ((i : ℕ) * c) ℓ)
    (fun ℓ _ i g hg ↦ (natDegree_hasseDerivCofactor_le f ((i : ℕ) * c) ℓ g).trans
      (Nat.add_le_add_left hg _)) (by simpa using hcount)
  refine ⟨fun i => ofFn J fun j => B (i, j), ⟨i, ?_⟩, fun i n => ?_,
    fun i => ofFn_natDegree_lt hJ _, fun x hx ℓ hℓ => ?_⟩
  · intro h
    have h₁ : (fun j => B (i, j)) = 0 := injective_ofFn J (h.trans (map_zero _).symm)
    exact hij (congrFun h₁ j)
  · rcases lt_or_ge n J with hn | hn
    · rw [ofFn_coeff_eq_val_of_lt _ hn]; exact hB _
    · simp [ofFn_coeff_eq_zero_of_ge _ hn]
  have hfx : f.eval x ≠ 0 := fun h => by simp [h, hc.ne'] at hx
  have h := pow_mul_eval_hasseDeriv_eq (hℓ.trans_le hM) f hx fun i j => B (i, j)
  have hzero := hz ℓ hℓ
  rw [Fintype.sum_prod_type] at hzero
  rw [hzero, eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hfx)

/-- The interpolation step over a field. -/
private theorem exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero_of_field {c e D J M : ℕ}
    (hM : M ≤ Nat.card F) (f : F[X])
    (hcount : ∑ ℓ ∈ Finset.range M, (ℓ * f.natDegree + D + J) < e * J * (D + 1)) :
    ∃ A : Fin e → F[X][X], (∃ i, A i ≠ 0) ∧ (∀ i j, ((A i).coeff j).natDegree ≤ D) ∧
      (∀ i, (A i).natDegree < J) ∧ ∀ x, f.eval x ^ c = 1 → ∀ ℓ < M,
        (hasseDeriv ℓ (∑ i : Fin e, f ^ ((i : ℕ) * c) * (A i).eval (X ^ Nat.card F))).eval x =
          0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h1 : ∑ ℓ ∈ Finset.range M, (ℓ * (1 : F[X]).natDegree + D + J) < e * J * (D + 1) :=
      (Finset.sum_le_sum fun ℓ _ => by simp).trans_lt hcount
    obtain ⟨A, hA0, hAc, hAY, hAx⟩ :=
      exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero_of_pos one_pos hM 1 h1
    exact ⟨A, hA0, hAc, hAY, fun x _ ℓ hℓ => by simpa using hAx x (by simp) ℓ hℓ⟩
  · exact exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero_of_pos hc hM f hcount

/-- **Stepanov's interpolation step.** Let `R` be a domain, let `q = Nat.card R` and let `M ≤ q`.
If the `e J (D + 1)` coefficients of `A_0, …, A_{e-1} ∈ R[X][Y]`, with coefficients of degree at
most `D` and `Y`-degree less than `J`, outnumber the `∑_{ℓ<M} (ℓ deg f + D + J)` linear
conditions, then some choice of the `A_i`, not all zero, makes `∑_i f^(i c) · A_i(X, X^q)` vanish
to order `M` at every `x` with `f(x)^c = 1`: its Hasse derivatives of order `ℓ < M` vanish there.
If `R` is finite, then `q` is the number of elements of `R` and `R` is a finite field. If `R` is
infinite, then `q = 0`, so `M = 0` and only the degree conditions on the `A_i` remain. -/
theorem exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero {R : Type*} [CommRing R]
    [IsDomain R] {c e D J M : ℕ} (hM : M ≤ Nat.card R) (f : R[X])
    (hcount : ∑ ℓ ∈ Finset.range M, (ℓ * f.natDegree + D + J) < e * J * (D + 1)) :
    ∃ A : Fin e → R[X][X], (∃ i, A i ≠ 0) ∧ (∀ i j, ((A i).coeff j).natDegree ≤ D) ∧
      (∀ i, (A i).natDegree < J) ∧ ∀ x, f.eval x ^ c = 1 → ∀ ℓ < M,
        (hasseDeriv ℓ (∑ i : Fin e, f ^ ((i : ℕ) * c) * (A i).eval (X ^ Nat.card R))).eval x =
          0 := by
  classical
  rcases finite_or_infinite R with hR | hR
  · have := Fintype.ofFinite R
    -- `Fintype.fieldOfDomain` extends the given `CommRing R` structure, so the ring operations
    -- of `hRF` are those of `R`, and the field case is the original goal.
    let hRF : Field R := Fintype.fieldOfDomain R
    exact exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero_of_field hM f hcount
  · obtain rfl : M = 0 := by simpa using hM
    have he : 0 < e ∧ 0 < J := by
      simp only [Finset.range_zero, Finset.sum_empty] at hcount
      exact ⟨Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hcount),
        Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hcount)⟩
    refine ⟨fun _ => 1, ⟨⟨0, he.1⟩, one_ne_zero⟩, fun i j => ?_, fun i => by simpa using he.2,
      fun x _ ℓ hℓ => absurd hℓ (Nat.not_lt_zero ℓ)⟩
    rw [coeff_one]
    split_ifs <;> simp

end Polynomial
