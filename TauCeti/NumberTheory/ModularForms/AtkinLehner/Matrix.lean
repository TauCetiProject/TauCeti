/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Data.ZMod.ExactDivisor

-- `mem_Gamma0_iff_dvd`, used only inside proofs.
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

-- Cayley–Hamilton and the pencil determinant for `2 × 2` matrices, used only inside proofs.
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Atkin–Lehner matrices

For an exact divisor `Q` of the level `N` — `Q ∣ N` with `Q` coprime to `N / Q`, the notion of
`TauCeti/Data/Nat/ExactDivisor.lean` — an **Atkin–Lehner matrix** is an integral

```text
W = !![Q * a, b; N * c, Q * d]      with      det W = Q.
```

Writing `N = Q * m`, the determinant condition `Q ^ 2 * a * d - Q * m * b * c = Q` is `Q` times
the **reduced determinant equation** `Q * a * d - m * b * c = 1`, which is the identity every
computation below runs on.

Such a `W` exists exactly because `Q` and `m` are coprime: Bézout supplies `Q * x + m * y = 1`,
and `!![Q * x, -y; N, Q]` is an Atkin–Lehner matrix (`isAtkinLehnerMatrix_of_bezout`). Taking
`Nat.gcdA` and `Nat.gcdB` for `x` and `y` gives `atkinLehnerMatrix N Q`, a choice
and not a canonical object — but the choice does not matter, because any two Atkin–Lehner
matrices for the same `Q` differ by an element of `Γ₀(N)` on either side
(`IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left` and its right-handed twin), and a form on
which `Γ₀(N)` acts trivially cannot tell them apart. The two-sided version of that statement is that
`W` **normalizes** `Γ₀(N)`, which is what makes the weight-`k` slash by `W` an operator on
`M_k(Γ₀(N))` at all.

Two degenerate members of the family are worth naming. At `Q = 1` an Atkin–Lehner matrix is
exactly an element of `Γ₀(N)`, so the operator is the identity; at `Q = N` the Fricke matrix
`!![0, -1; N, 0]` of `TauCeti/NumberTheory/ModularForms/Fricke/Matrix.lean` is one, so the whole
Fricke theory is the `Q = N` member of this family.

The family is multiplicative in the divisor: whenever `Q * R` divides the level, a product of an
Atkin–Lehner matrix for `Q` and one for `R` is an Atkin–Lehner matrix for `Q * R`
(`IsAtkinLehnerMatrix.mul`). For coprime exact divisors `Q` and `R` the product `Q * R` is again
an exact divisor (`TauCeti.Nat.IsExactDivisor.mul`), so the exact-divisor members of the family are
closed under coprime products. Squaring stays inside `Γ₀(N)` up to the scalar `Q`
(`exists_mem_Gamma0_mul_self`) — the matrix-level source of the involution `𝒲_Q ^ 2 = 1` in even
weight. The diamond label of `W ^ 2 / Q` is `-1` modulo `Q`, and `Q` times it is `W₁₁ ^ 2` modulo
`N`; this is what the square of `W_Q` on a nebentypus space is computed from.

Moving `γ ∈ Γ₀(N)` across `W`, as `γ W = W δ`, does not preserve the lower-right entry `s` of `γ`
modulo `N`, which is the diamond label of `γ`: the lower-right entry of `δ` is `s⁻¹` modulo `Q` and
`s` modulo `N / Q`. In terms of the idempotent `e_Q` of `ZMod N` it is `e_Q s⁻¹ + (1 - e_Q) s`,
because the reduced determinant equation of `W` reads `-m b c ≡ e_Q` and `Q a d ≡ 1 - e_Q`. So `W`
normalizes `Γ₁(N)` too, and acts on the diamond labels through `Nat.IsExactDivisor.unitsInvPart`.

## Main definitions

* `TauCeti.IsAtkinLehnerMatrix`: the predicate above.
* `TauCeti.atkinLehnerMatrix`: the Bézout witness `!![Q * x, -y; N, Q]`.
* `TauCeti.atkinLiMatrix`: the witness `!![Q, 1; N * z, Q * w]` normalized as by Atkin and Li,
  with lower-right entry `1` modulo `N / Q`.

## Main results

* `TauCeti.isAtkinLehnerMatrix_of_bezout`: every Bézout relation `Q * x + (N / Q) * y = 1` gives
  the Atkin–Lehner matrix `!![Q * x, -y; N, Q]`.
* `TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix`, `TauCeti.isAtkinLehnerMatrix_atkinLiMatrix`:
  the witnesses work, for every exact divisor.
* `TauCeti.isAtkinLehnerMatrix_one_iff_mem_Gamma0`, `TauCeti.isAtkinLehnerMatrix_fricke`: the two
  degenerate members, `Q = 1` and `Q = N`.
* `TauCeti.IsAtkinLehnerMatrix.mul_left`, `TauCeti.IsAtkinLehnerMatrix.mul_right`: the family is
  stable under multiplication by `Γ₀(N)` on either side.
* `TauCeti.IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left`,
  `TauCeti.IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_right`: any two members for the same `Q`
  differ by an element of `Γ₀(N)`, on the left and on the right respectively.
* `TauCeti.IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_eq_mul_left`,
  `TauCeti.IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_eq_mul_right`: the intertwining identities
  `W γ = δ W` and `γ W = W δ` with `δ ∈ Γ₀(N)` (for `Q ≠ 0`, `W` normalizes `Γ₀(N)`), with the new
  element of `Γ₀(N)` produced on the left and on the right respectively.
* `TauCeti.IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_self`: `W ^ 2 = Q • γ` with `γ ∈ Γ₀(N)`.
* `TauCeti.IsAtkinLehnerMatrix.toHomUnits_gamma0Map_of_mul_self_eq`: the diamond label of that `γ`
  is the unit that is `-1` modulo `Q` and satisfies `Q * u = W₁₁ ^ 2` modulo `N`; if `W₁₁ ≡ u`
  modulo `N / Q` it is `u ^ 2 Q⁻¹` modulo `N / Q`
  (`TauCeti.IsAtkinLehnerMatrix.unitsMap_div_toHomUnits_gamma0Map_eq_sq_mul_inv`), so a split
  character takes the value `χ_Q(-1) χ_{N/Q}(u) ^ 2 χ_{N/Q}(Q)⁻¹` on it
  (`TauCeti.IsAtkinLehnerMatrix.mul_comp_unitsMap_toHomUnits_gamma0Map_of_mul_self_eq`). Under the
  Atkin–Li normalization `u = 1` the label is `Q⁻¹` modulo `N / Q`
  (`TauCeti.IsAtkinLehnerMatrix.unitsMap_div_toHomUnits_gamma0Map_of_mul_self_eq`).
* `TauCeti.IsAtkinLehnerMatrix.unitsMap_div_toHomUnits_gamma0Map_eq_one`: if `γ W` and `W` have the
  same lower-right entry modulo `N / Q`, the diamond label of `γ ∈ Γ₀(N)` is `1` modulo `N / Q`.
* `TauCeti.IsAtkinLehnerMatrix.mul`: the multiplicativity of the family in the divisor.
* `TauCeti.IsAtkinLehnerMatrix.isExactDivisor`: a divisor of the level that carries an
  Atkin–Lehner matrix is an exact divisor.
* `TauCeti.IsAtkinLehnerMatrix.toHomUnits_gamma0Map_of_mul_eq_mul`: moving `γ ∈ Γ₀(N)` across `W`
  inverts the residue modulo `Q` of its lower-right entry and keeps its residue modulo `N / Q`.

## Relation to the Atkin–Lehner anti-involution

`TauCeti/NumberTheory/HeckeRing/GL2/Gamma0/AtkinLehner.lean` also carries the name: it conjugates
by `natDiagGL 2 ![1, N]` to repair the transpose's failure to preserve `Γ₀(N)`, proving the
`Γ₀(N)` Hecke ring commutative. That is a different construction from the matrices here, and the
two do not interact.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §5.
* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 4, for the normalization `W₁₁ ≡ Q`.
-/

public section

open Matrix CongruenceSubgroup

open scoped MatrixGroups TauCeti.ExactDivisor

namespace TauCeti

variable {N Q R : ℕ} {M M' : Matrix (Fin 2) (Fin 2) ℤ}

/-- An **Atkin–Lehner matrix** for the divisor `Q` of the level `N`: an integral matrix
`!![Q * a, b; N * c, Q * d]` of determinant `Q`. -/
structure IsAtkinLehnerMatrix (N Q : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop where
  /-- The upper-left entry is divisible by `Q`. -/
  dvd_apply_zero_zero : (Q : ℤ) ∣ M 0 0
  /-- The lower-left entry is divisible by the level `N`. -/
  dvd_apply_one_zero : (N : ℤ) ∣ M 1 0
  /-- The lower-right entry is divisible by `Q`. -/
  dvd_apply_one_one : (Q : ℤ) ∣ M 1 1
  /-- The determinant is `Q`. -/
  det_eq : M.det = Q

/-- **The entries of an Atkin–Lehner matrix, with the reduced determinant equation.** Writing the
level as `N = Q * m`, the determinant condition `det W = Q` divides through by `Q` to
`Q * (a * d) - m * (b * c) = 1`; that equation, and not the determinant itself, is what the
identities below are polynomial consequences of. -/
theorem IsAtkinLehnerMatrix.exists_entries (hQ : Q ≠ 0) {m : ℕ} (hm : N = Q * m)
    (h : IsAtkinLehnerMatrix N Q M) :
    ∃ a b c d : ℤ, M = !![(Q : ℤ) * a, b; (Q : ℤ) * m * c, (Q : ℤ) * d] ∧
      (Q : ℤ) * (a * d) - (m : ℤ) * (b * c) = 1 := by
  obtain ⟨a, ha⟩ := h.dvd_apply_zero_zero
  obtain ⟨c, hc⟩ := h.dvd_apply_one_zero
  obtain ⟨d, hd⟩ := h.dvd_apply_one_one
  have hQ' : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hN : (N : ℤ) = (Q : ℤ) * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm
  refine ⟨a, M 0 1, c, d, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, hN, mul_assoc]
  · have hdet := h.det_eq
    rw [Matrix.det_fin_two, ha, hc, hd] at hdet
    refine mul_left_cancel₀ hQ' ?_
    rw [mul_one]
    linear_combination hdet + (M 0 1 * c) * hN

/-- **Building an Atkin–Lehner matrix from the reduced determinant equation**, the converse of
`IsAtkinLehnerMatrix.exists_entries`. -/
theorem isAtkinLehnerMatrix_of_entries {m : ℕ} (hm : N = Q * m) (a b c d : ℤ)
    (h : (Q : ℤ) * (a * d) - (m : ℤ) * (b * c) = 1) :
    IsAtkinLehnerMatrix N Q !![(Q : ℤ) * a, b; (Q : ℤ) * m * c, (Q : ℤ) * d] where
  dvd_apply_zero_zero := by simp
  dvd_apply_one_zero := by
    have hN : (N : ℤ) = (Q : ℤ) * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm
    rw [hN]
    exact ⟨c, by simp⟩
  dvd_apply_one_one := by simp
  det_eq := by
    rw [Matrix.det_fin_two_of]
    linear_combination (Q : ℤ) * h

/-- **A Bézout relation gives an Atkin–Lehner matrix.** If `Q ∣ N` and
`Q * x + (N / Q) * y = 1`, then `!![Q * x, -y; N, Q]` is an Atkin–Lehner matrix for `Q`. Such a
relation exists exactly when `Q` is an exact divisor of `N`, and `atkinLehnerMatrix N Q` is the
matrix of the pair `(Nat.gcdA Q (N / Q), Nat.gcdB Q (N / Q))`. -/
theorem isAtkinLehnerMatrix_of_bezout (hQN : Q ∣ N) {x y : ℤ}
    (h : (Q : ℤ) * x + ((N / Q : ℕ) : ℤ) * y = 1) :
    IsAtkinLehnerMatrix N Q !![(Q : ℤ) * x, -y; (N : ℤ), (Q : ℤ)] where
  dvd_apply_zero_zero := by simp
  dvd_apply_one_zero := by simp
  dvd_apply_one_one := by simp
  det_eq := by
    have hN : (N : ℤ) = Q * (N / Q : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hQN).symm
    rw [Matrix.det_fin_two_of]
    linear_combination (Q : ℤ) * h + y * hN

/-- The Bézout witness `!![Q * x, -y; N, Q]`, where `Q * x + (N / Q) * y = 1`. It is an
Atkin–Lehner matrix for every exact divisor `Q` of `N` (`isAtkinLehnerMatrix_atkinLehnerMatrix`),
and every other one differs from it by an element of `Γ₀(N)`. -/
def atkinLehnerMatrix (N Q : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(Q : ℤ) * Nat.gcdA Q (N / Q), -Nat.gcdB Q (N / Q); (N : ℤ), (Q : ℤ)]

/-- The defining entries of the Bézout witness `atkinLehnerMatrix N Q`. -/
theorem atkinLehnerMatrix_def (N Q : ℕ) :
    atkinLehnerMatrix N Q =
      !![(Q : ℤ) * Nat.gcdA Q (N / Q), -Nat.gcdB Q (N / Q); (N : ℤ), (Q : ℤ)] :=
  (rfl)

/-- The lower-left entry of the Bézout witness `atkinLehnerMatrix N Q` is `N`. -/
@[simp]
theorem atkinLehnerMatrix_one_zero : atkinLehnerMatrix N Q 1 0 = N := by
  simp [atkinLehnerMatrix_def]

/-- The lower-right entry of the Bézout witness `atkinLehnerMatrix N Q` is `Q`. -/
@[simp]
theorem atkinLehnerMatrix_one_one : atkinLehnerMatrix N Q 1 1 = Q := by
  simp [atkinLehnerMatrix_def]

/-- **Every exact divisor carries an Atkin–Lehner matrix.** Coprimality of `Q` and `N / Q` is
exactly what Bézout needs: it supplies the relation of `isAtkinLehnerMatrix_of_bezout`. -/
theorem isAtkinLehnerMatrix_atkinLehnerMatrix (h : Q ∥ N) :
    IsAtkinLehnerMatrix N Q (atkinLehnerMatrix N Q) := by
  have hbez := Nat.gcd_eq_gcd_ab Q (N / Q)
  rw [h.coprime, Nat.cast_one] at hbez
  exact isAtkinLehnerMatrix_of_bezout h.dvd hbez.symm

/-- **The Atkin–Li normalized Atkin–Lehner matrix** `!![Q, 1; N * z, Q * w]`, where
`Q * w - (N / Q) * z = 1`: in the notation `!![Q * x, y; N * z, Q * w]` of Atkin and Li it has
`x = 1` and `y = 1`, so `x ≡ 1` modulo `N / Q` and `y ≡ 1` modulo `Q`. Its lower-right entry
`Q * w` is `1` modulo `N / Q` (`intCast_atkinLiMatrix_one_one`), which is the normalization under
which the square of `W_Q` on a nebentypus space is the constant `Q ^ (k - 2) χ_Q(-1) χ_{N/Q}(Q)⁻¹`.
It is an Atkin–Lehner matrix for every exact divisor `Q` of `N`
(`isAtkinLehnerMatrix_atkinLiMatrix`). -/
def atkinLiMatrix (N Q : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(Q : ℤ), 1; -(N : ℤ) * Nat.gcdB Q (N / Q), (Q : ℤ) * Nat.gcdA Q (N / Q)]

/-- Defining equation for `atkinLiMatrix`, for reading off its entries. -/
theorem atkinLiMatrix_def (N Q : ℕ) :
    atkinLiMatrix N Q =
      !![(Q : ℤ), 1; -(N : ℤ) * Nat.gcdB Q (N / Q), (Q : ℤ) * Nat.gcdA Q (N / Q)] := (rfl)

/-- **The Atkin–Li matrix is an Atkin–Lehner matrix**, for every exact divisor `Q` of `N`. -/
theorem isAtkinLehnerMatrix_atkinLiMatrix (h : Q ∥ N) :
    IsAtkinLehnerMatrix N Q (atkinLiMatrix N Q) := by
  have hbez : (1 : ℤ) = Q * Nat.gcdA Q (N / Q) + (N / Q : ℕ) * Nat.gcdB Q (N / Q) := by
    have := Nat.gcd_eq_gcd_ab Q (N / Q)
    rwa [h.coprime, Nat.cast_one] at this
  have hm : N = Q * (N / Q) := (Nat.mul_div_cancel' h.dvd).symm
  have key := isAtkinLehnerMatrix_of_entries hm 1 1 (-Nat.gcdB Q (N / Q)) (Nat.gcdA Q (N / Q))
    (by linear_combination -hbez)
  have : atkinLiMatrix N Q =
      !![(Q : ℤ) * 1, 1; (Q : ℤ) * ((N / Q : ℕ) : ℤ) * -Nat.gcdB Q (N / Q),
        (Q : ℤ) * Nat.gcdA Q (N / Q)] := by
    have hN : (N : ℤ) = (Q : ℤ) * ((N / Q : ℕ) : ℤ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm
    rw [atkinLiMatrix, hN]
    norm_num
  rwa [this]

/-- **The lower-right entry of the Atkin–Li matrix is `1` modulo `N / Q`.** -/
theorem intCast_atkinLiMatrix_one_one (h : Q ∥ N) :
    ((atkinLiMatrix N Q 1 1 : ℤ) : ZMod (N / Q)) = 1 := by
  have hbez : (1 : ℤ) = Q * Nat.gcdA Q (N / Q) + (N / Q : ℕ) * Nat.gcdB Q (N / Q) := by
    have := Nat.gcd_eq_gcd_ab Q (N / Q)
    rwa [h.coprime, Nat.cast_one] at this
  have h11 : atkinLiMatrix N Q 1 1 = Q * Nat.gcdA Q (N / Q) := rfl
  rw [h11, eq_sub_of_add_eq hbez.symm, Int.cast_sub, Int.cast_one, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]

/-- **At `Q = 1` the Atkin–Lehner matrices are exactly `Γ₀(N)`.** The corresponding operator is
the identity, which is why the family is indexed by exact divisors up to this normalization. -/
theorem isAtkinLehnerMatrix_one_iff_mem_Gamma0 (γ : SL(2, ℤ)) :
    IsAtkinLehnerMatrix N 1 (γ : Matrix (Fin 2) (Fin 2) ℤ) ↔ γ ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd]
  refine ⟨fun h ↦ h.dvd_apply_one_zero, fun h ↦ ⟨by simp, h, by simp, ?_⟩⟩
  simp [γ.property]

/-- **The Fricke matrix is the Atkin–Lehner matrix at `Q = N`.** The Fricke theory of
`TauCeti/NumberTheory/ModularForms/Fricke/` is therefore the top member of this family. -/
theorem isAtkinLehnerMatrix_fricke : IsAtkinLehnerMatrix N N !![0, -1; (N : ℤ), 0] where
  dvd_apply_zero_zero := by simp
  dvd_apply_one_zero := by simp
  dvd_apply_one_one := by simp
  det_eq := by rw [Matrix.det_fin_two_of]; ring

/-- **Multiplying an Atkin–Lehner matrix by `Γ₀(N)` on the left** gives an Atkin–Lehner matrix
for the same `Q`. -/
theorem IsAtkinLehnerMatrix.mul_left (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    IsAtkinLehnerMatrix N Q ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
  rw [mem_Gamma0_iff_dvd] at hγ
  have hQN' : (Q : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hQN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_left h.dvd_apply_zero_zero _)
      (Dvd.dvd.mul_left (hQN'.trans h.dvd_apply_one_zero) _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_right hγ _) (Dvd.dvd.mul_left h.dvd_apply_one_zero _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_right (hQN'.trans hγ) _)
      (Dvd.dvd.mul_left h.dvd_apply_one_one _)
  · rw [Matrix.det_mul, γ.property, one_mul, h.det_eq]

/-- **Multiplying an Atkin–Lehner matrix by `Γ₀(N)` on the right** gives an Atkin–Lehner matrix
for the same `Q`. -/
theorem IsAtkinLehnerMatrix.mul_right (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    IsAtkinLehnerMatrix N Q (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [mem_Gamma0_iff_dvd] at hγ
  have hQN' : (Q : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hQN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_right h.dvd_apply_zero_zero _)
      (Dvd.dvd.mul_left (hQN'.trans hγ) _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_right h.dvd_apply_one_zero _) (Dvd.dvd.mul_left hγ _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_right (hQN'.trans h.dvd_apply_one_zero) _)
      (Dvd.dvd.mul_right h.dvd_apply_one_one _)
  · rw [Matrix.det_mul, γ.property, mul_one, h.det_eq]

/-- **Two Atkin–Lehner matrices for the same `Q` differ by `Γ₀(N)` on the left.** The witness is
`W' W⁻¹`, integral because the reduced determinant equation clears the `1 / Q` in `W⁻¹`. -/
theorem IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N Q M') :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ M' = (γ : Matrix (Fin 2) (Fin 2) ℤ) * M := by
  obtain ⟨m, hm⟩ := hQN
  obtain ⟨a, b, c, d, rfl, hred⟩ := h.exists_entries hQ hm
  obtain ⟨a', b', c', d', rfl, -⟩ := h'.exists_entries hQ hm
  have hQ' : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hN : (N : ℤ) = (Q : ℤ) * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm
  set G : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(Q : ℤ) * (a' * d) - m * (b' * c), a * b' - a' * b;
       (Q : ℤ) * m * (c' * d - c * d'), (Q : ℤ) * (a * d') - m * (b * c')] with hG
  have hmul : G * !![(Q : ℤ) * a, b; (Q : ℤ) * m * c, (Q : ℤ) * d] =
      !![(Q : ℤ) * a', b'; (Q : ℤ) * m * c', (Q : ℤ) * d'] := by
    rw [hG]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination ((Q : ℤ) * a') * hred
    · linear_combination b' * hred
    · linear_combination ((Q : ℤ) * m * c') * hred
    · linear_combination ((Q : ℤ) * d') * hred
  have hdetG : G.det = 1 := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h.det_eq, h'.det_eq] at hd
    exact mul_right_cancel₀ hQ' (by rw [one_mul]; exact hd)
  have hdvd : (N : ℤ) ∣ G 1 0 := ⟨c' * d - c * d', by rw [hG, hN]; simp⟩
  refine ⟨.mk G hdetG, mem_Gamma0_iff_dvd.mpr ?_, ?_⟩ <;> rw [Matrix.SpecialLinearGroup.coe_mk]
  exacts [hdvd, hmul.symm]

/-- **Two Atkin–Lehner matrices for the same `Q` differ by `Γ₀(N)` on the right**, the mirror of
`IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left` with witness `W⁻¹ W'`. -/
theorem IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_right (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N Q M') :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ M' = M * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨m, hm⟩ := hQN
  obtain ⟨a, b, c, d, rfl, hred⟩ := h.exists_entries hQ hm
  obtain ⟨a', b', c', d', rfl, -⟩ := h'.exists_entries hQ hm
  have hQ' : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hN : (N : ℤ) = (Q : ℤ) * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm
  set G : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(Q : ℤ) * (a' * d) - m * (b * c'), b' * d - b * d';
       (Q : ℤ) * m * (a * c' - a' * c), (Q : ℤ) * (a * d') - m * (b' * c)] with hG
  have hmul : !![(Q : ℤ) * a, b; (Q : ℤ) * m * c, (Q : ℤ) * d] * G =
      !![(Q : ℤ) * a', b'; (Q : ℤ) * m * c', (Q : ℤ) * d'] := by
    rw [hG]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination ((Q : ℤ) * a') * hred
    · linear_combination b' * hred
    · linear_combination ((Q : ℤ) * m * c') * hred
    · linear_combination ((Q : ℤ) * d') * hred
  have hdetG : G.det = 1 := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h.det_eq, h'.det_eq] at hd
    exact mul_left_cancel₀ hQ' (by rw [mul_one]; exact hd)
  have hdvd : (N : ℤ) ∣ G 1 0 := ⟨a * c' - a' * c, by rw [hG, hN]; simp⟩
  refine ⟨.mk G hdetG, mem_Gamma0_iff_dvd.mpr ?_, ?_⟩ <;> rw [Matrix.SpecialLinearGroup.coe_mk]
  exacts [hdvd, hmul.symm]

/-- At level `N = 0`, an Atkin–Lehner matrix for `Q = 0` has only its upper-right entry nonzero. -/
private lemma IsAtkinLehnerMatrix.eq_of_eq_zero (hQ : Q = 0) (hN : N = 0)
    (h : IsAtkinLehnerMatrix N Q M) : M = !![0, M 0 1; 0, 0] := by
  subst hQ hN
  have h00 := h.dvd_apply_zero_zero
  have h10 := h.dvd_apply_one_zero
  have h11 := h.dvd_apply_one_one
  simp only [Nat.cast_zero, zero_dvd_iff] at h00 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

/-- At level `N = 0` and `Q = 0`, an Atkin–Lehner matrix `W` and an element `γ` of `Γ₀(0)` satisfy
both `W γ = δ W` and `γ W = W δ` for `δ = γ⁻¹ ∈ Γ₀(0)`. -/
private lemma IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_eq_mul_of_eq_zero (hN : N = 0)
    (h : IsAtkinLehnerMatrix N 0 M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ δ : SL(2, ℤ), δ ∈ Gamma0 N ∧
      M * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * M ∧
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = M * (δ : Matrix (Fin 2) (Fin 2) ℤ) := by
  subst hN
  have h10 : γ 1 0 = 0 := by simpa using mem_Gamma0_iff_dvd.mp hγ
  refine ⟨γ⁻¹, inv_mem hγ, ?_, ?_⟩ <;>
  · rw [h.eq_of_eq_zero rfl rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h10, mul_comm]

/-- **An Atkin–Lehner matrix intertwines `Γ₀(N)` with itself**: `W γ = δ W` with `δ ∈ Γ₀(N)`.
For `Q ≠ 0` (an invertible `W`) this says that `W` normalizes `Γ₀(N)`, which turns the weight-`k`
slash by `W` into an operator on `M_k(Γ₀(N))`; for `Q = 0` the matrix `W` is singular and only the
identity holds. -/
theorem IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_eq_mul_left (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ δ : SL(2, ℤ), δ ∈ Gamma0 N ∧
      M * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * M := by
  obtain rfl | hQ := eq_or_ne Q 0
  · obtain ⟨δ, hδ, hδ', -⟩ := h.exists_mem_Gamma0_mul_eq_mul_of_eq_zero (zero_dvd_iff.mp hQN) hγ
    exact ⟨δ, hδ, hδ'⟩
  · exact h.exists_mem_Gamma0_eq_mul_left hQ hQN (h.mul_right hQN hγ)

/-- **An Atkin–Lehner matrix intertwines `Γ₀(N)` with itself, read the other way**:
`γ W = W δ` with `δ ∈ Γ₀(N)`; for `Q ≠ 0` this is again normalization of `Γ₀(N)`. -/
theorem IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_eq_mul_right (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ δ : SL(2, ℤ), δ ∈ Gamma0 N ∧
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = M * (δ : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain rfl | hQ := eq_or_ne Q 0
  · obtain ⟨δ, hδ, -, hδ'⟩ := h.exists_mem_Gamma0_mul_eq_mul_of_eq_zero (zero_dvd_iff.mp hQN) hγ
    exact ⟨δ, hδ, hδ'⟩
  · exact h.exists_mem_Gamma0_eq_mul_right hQ hQN (h.mul_left hQN hγ)

/-- **The square of an Atkin–Lehner matrix is `Q` times an element of `Γ₀(N)`.** Since a scalar
matrix slashes as a constant, this is the matrix-level reason the normalized operator `𝒲_Q` is an
involution in even weight. By the Cayley–Hamilton identity `W ^ 2 = tr W • W - det W`, the
element is `(a + d) • W - 1` for `W 0 0 = Q * a` and `W 1 1 = Q * d`. -/
theorem IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_self (h : IsAtkinLehnerMatrix N Q M) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨a, ha⟩ := h.dvd_apply_zero_zero
  obtain ⟨d, hd⟩ := h.dvd_apply_one_one
  obtain ⟨c, hc⟩ := h.dvd_apply_one_zero
  set G : Matrix (Fin 2) (Fin 2) ℤ := (a + d) • M - 1 with hG
  have htr : M.trace = Q * (a + d) := by rw [Matrix.trace_fin_two, ha, hd]; ring
  have hdetG : G.det = 1 := by
    have := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M (a + d) 1
    rw [one_smul] at this
    rw [hG, this, h.det_eq, htr]
    ring
  have hdvd : (N : ℤ) ∣ G 1 0 := ⟨(a + d) * c, by
    rw [hG, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide), hc]
    simp only [smul_eq_mul, sub_zero]
    ring⟩
  refine ⟨.mk G hdetG, mem_Gamma0_iff_dvd.mpr hdvd, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mk, ← sq, Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two,
    htr, h.det_eq, hG, smul_sub, smul_smul]

/-- **Multiplicativity of the family.** As soon as `Q * R` divides the level, an Atkin–Lehner
matrix for `Q` times one for `R` is an Atkin–Lehner matrix for `Q * R`. Coprime exact divisors
`Q` and `R` satisfy the hypothesis and have `Q * R` again an exact divisor
(`TauCeti.Nat.IsExactDivisor.mul`), which is the case the family is indexed by. -/
theorem IsAtkinLehnerMatrix.mul (hQRN : Q * R ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N R M') :
    IsAtkinLehnerMatrix N (Q * R) (M * M') := by
  have hQRN : ((Q * R : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hQRN
  have hmul : ((Q * R : ℕ) : ℤ) = (Q : ℤ) * (R : ℤ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine dvd_add ?_ (Dvd.dvd.mul_left (hQRN.trans h'.dvd_apply_one_zero) _)
    rw [hmul]
    exact mul_dvd_mul h.dvd_apply_zero_zero h'.dvd_apply_zero_zero
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (Dvd.dvd.mul_right h.dvd_apply_one_zero _)
      (Dvd.dvd.mul_left h'.dvd_apply_one_zero _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine dvd_add (Dvd.dvd.mul_right (hQRN.trans h.dvd_apply_one_zero) _) ?_
    rw [hmul]
    exact mul_dvd_mul h.dvd_apply_one_one h'.dvd_apply_one_one
  · rw [Matrix.det_mul, h.det_eq, h'.det_eq, hmul]

/-- **A divisor carrying an Atkin–Lehner matrix is an exact divisor**: for `Q ∣ N`, the reduced
determinant equation `Q * (a * d) - (N / Q) * (b * c) = 1` is a Bézout relation between `Q` and
`N / Q`. The hypothesis `Q ∣ N` is needed, since `IsAtkinLehnerMatrix` does not force it:
`!![3, 3; 2, 3]` satisfies `IsAtkinLehnerMatrix 2 3`. -/
theorem IsAtkinLehnerMatrix.isExactDivisor (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) : Q ∥ N := by
  obtain ⟨m, hm⟩ := hQN
  obtain ⟨a, b, c, d, -, hred⟩ := h.exists_entries hQ hm
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hQ), ← Nat.isCoprime_iff_coprime]
  exact ⟨a * d, -(b * c), by linear_combination hred⟩

/-- **Moving `γ ∈ Γ₀(N)` across an Atkin–Lehner matrix**, read on lower-right entries modulo
`N`: if `γ W = W δ`, the lower-right entry of `δ` is `e_Q a + (1 - e_Q) s`, where `a` and `s` are
the diagonal entries of `γ` and `e_Q` is the idempotent of the exact divisor `Q`. Since `a` and
`s` are mutually inverse modulo `N`, this is the lower-right entry `s` of `γ` with its residue
modulo `Q` inverted. -/
theorem IsAtkinLehnerMatrix.intCast_apply_one_one_of_mul_eq_mul (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hmul : (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = M * (δ : Matrix (Fin 2) (Fin 2) ℤ)) :
    ((δ 1 1 : ℤ) : ZMod N) = exactDivisorIdempotent N Q * ((γ 0 0 : ℤ) : ZMod N) +
      (1 - exactDivisorIdempotent N Q) * ((γ 1 1 : ℤ) : ZMod N) := by
  have hex := h.isExactDivisor hQ hQN
  obtain ⟨m, hm⟩ := hQN
  have hmQ : N / Q = m := by rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hQ)]
  obtain ⟨a, b, c, d, rfl, hred⟩ := h.exists_entries hQ hm
  have hQ' : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hN : (N : ℤ) = (Q : ℤ) * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm
  obtain ⟨r, hr⟩ := mem_Gamma0_iff_dvd.mp hγ
  -- the entry `δ₁₁`, eliminating `δ₀₁` between the second-column entries of `γ W = W δ`
  have hδ : δ 1 1 = -(m * (b * c)) * γ 0 0 + a * b * γ 1 0 - N * (c * d) * γ 0 1 +
      Q * (a * d) * γ 1 1 := by
    have h11 := congrFun (congrFun hmul 1) 1
    have h01 := congrFun (congrFun hmul 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      at h11 h01
    refine mul_left_cancel₀ hQ' ?_
    linear_combination ((Q : ℤ) * m * c) * h01 - ((Q : ℤ) * a) * h11 - (Q * δ 1 1) * hred +
      (Q * (c * d) * γ 0 1) * hN
  -- the reduced determinant equation splits `1` as `e_Q + (1 - e_Q)`
  have hdet : -((m : ℤ) * (b * c)) = 1 - Q * (a * d) := by linear_combination hred
  have he : ((-(m * (b * c)) : ℤ) : ZMod N) = exactDivisorIdempotent N Q := by
    refine hex.eq_exactDivisorIdempotent_iff.mpr ⟨?_, ?_⟩
    · rw [map_intCast, hdet]
      simp
    · rw [map_intCast, hmQ]
      simp
  have hQad : (((Q : ℤ) * (a * d) : ℤ) : ZMod N) = ((1 + m * (b * c) : ℤ) : ZMod N) :=
    congrArg _ (by linear_combination hred)
  rw [hδ, hr, ← he]
  push_cast at hQad ⊢
  rw [hQad, ZMod.natCast_self]
  ring

/-- **Moving `γ ∈ Γ₀(N)` across an Atkin–Lehner matrix inverts the residue modulo `Q` of its
diamond label**: if `γ W = W δ` with `δ ∈ Γ₀(N)`, the label of `δ` is the label of `γ` with its
residue modulo `Q` inverted and its residue modulo `N / Q` kept. -/
theorem IsAtkinLehnerMatrix.toHomUnits_gamma0Map_of_mul_eq_mul (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (hδ : δ ∈ Gamma0 N)
    (hmul : (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = M * (δ : Matrix (Fin 2) (Fin 2) ℤ)) :
    (Gamma0Map N).toHomUnits ⟨δ, hδ⟩ =
      (h.isExactDivisor hQ hQN).unitsInvPart ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) := by
  refine Units.ext ?_
  have hinv : (↑((Gamma0Map N).toHomUnits ⟨γ, hγ⟩)⁻¹ : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) :=
    Units.inv_eq_of_mul_eq_one_left (intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hγ)
  rw [Nat.IsExactDivisor.val_unitsInvPart, hinv, MonoidHom.coe_toHomUnits,
    MonoidHom.coe_toHomUnits, Gamma0Map_apply, Gamma0Map_apply]
  exact h.intCast_apply_one_one_of_mul_eq_mul hQ hQN hγ hmul

/-- **The diamond label of `W ^ 2 / Q`, multiplied by `Q`, is the square of the lower-right entry
of `W`**: if `W * W = Q • γ`, then `Q * γ₁₁ ≡ W₁₁ ^ 2` modulo `N`, because the lower-left entry
of `W` vanishes modulo `N`. Since `Q` is a unit modulo `N / Q`, this pins down the residue of `γ₁₁`
modulo `N / Q`. -/
theorem IsAtkinLehnerMatrix.natCast_mul_intCast_apply_one_one_of_mul_self_eq
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)}
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    (Q : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = ((M 1 1 : ℤ) : ZMod N) ^ 2 := by
  obtain ⟨c, hc⟩ := h.dvd_apply_one_zero
  have h11 := congrFun (congrFun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h11
  have key : (Q : ℤ) * γ 1 1 = M 1 1 ^ 2 + N * (c * M 0 1) := by
    rw [← h11, hc]
    ring
  have := congrArg (Int.cast : ℤ → ZMod N) key
  push_cast at this
  rw [this, ZMod.natCast_self, zero_mul, add_zero]

/-- **The diamond label of `W ^ 2 / Q` is `-1` modulo `Q`**: if `W * W = Q • γ`, the lower-right
entry of `γ` is `-1` modulo `Q`. Writing `W = !![Q * a, b; N * c, Q * d]`, that entry is
`(N * b * c + Q ^ 2 * d ^ 2) / Q`, and the determinant equation `N * b * c = Q * (Q * a * d - 1)`
makes it `Q * (a * d + d ^ 2) - 1`. -/
theorem IsAtkinLehnerMatrix.intCast_apply_one_one_of_mul_self_eq (hQ : Q ≠ 0)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)}
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    ((γ 1 1 : ℤ) : ZMod Q) = -1 := by
  obtain ⟨a, ha⟩ := h.dvd_apply_zero_zero
  obtain ⟨c, hc⟩ := h.dvd_apply_one_zero
  obtain ⟨d, hd⟩ := h.dvd_apply_one_one
  have hQ' : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hdet := h.det_eq
  rw [Matrix.det_fin_two, ha, hc, hd] at hdet
  have h11 := congrFun (congrFun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, hc, hd] at h11
  have hγ : γ 1 1 = Q * (a * d + d * d) - 1 :=
    mul_left_cancel₀ hQ' (by linear_combination -h11 - hdet)
  rw [hγ]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_sub]

/-- **The diamond label of `W ^ 2 / Q`**: if `W * W = Q • γ` with `γ ∈ Γ₀(N)`, the diamond label of
`γ` is the unit `u` of `ZMod N` that is `-1` modulo `Q` and satisfies `Q * u = W₁₁ ^ 2`, which
determines it modulo `N / Q`. -/
theorem IsAtkinLehnerMatrix.toHomUnits_gamma0Map_of_mul_self_eq (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) {u : (ZMod N)ˣ}
    (hu : ZMod.unitsMap hQN u = -1) (hu' : (Q : ZMod N) * u = ((M 1 1 : ℤ) : ZMod N) ^ 2) :
    (Gamma0Map N).toHomUnits ⟨γ, hγ⟩ = u := by
  have hex := h.isExactDivisor hQ hQN
  refine Units.ext ?_
  rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
  refine hex.eq_of_castHom_eq ?_ ?_
  · rw [map_intCast, h.intCast_apply_one_one_of_mul_self_eq hQ hsq, ZMod.castHom_apply,
      ← ZMod.unitsMap_val hQN, hu, Units.val_neg, Units.val_one]
  · have hunit : IsUnit ((Q : ℕ) : ZMod (N / Q)) :=
      (ZMod.unitOfCoprime Q hex.coprime).isUnit
    refine hunit.mul_left_cancel ?_
    rw [← map_natCast (ZMod.castHom (Nat.div_dvd_of_dvd hex.dvd) (ZMod (N / Q))) Q, ← map_mul,
      ← map_mul, h.natCast_mul_intCast_apply_one_one_of_mul_self_eq hsq, hu']

/-- **The residue modulo `Q` of the diamond label of `W ^ 2 / Q` is `-1`**: the units form of
`IsAtkinLehnerMatrix.intCast_apply_one_one_of_mul_self_eq`. -/
theorem IsAtkinLehnerMatrix.unitsMap_toHomUnits_gamma0Map_of_mul_self_eq (hQ : Q ≠ 0)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    ZMod.unitsMap hQN ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) = -1 :=
  Units.ext <| by
    rw [ZMod.unitsMap_val, MonoidHom.coe_toHomUnits, Gamma0Map_apply, ZMod.cast_intCast hQN,
      Units.val_neg, Units.val_one]
    exact h.intCast_apply_one_one_of_mul_self_eq hQ hsq

/-- **The residue modulo `N / Q` of the diamond label of `W ^ 2 / Q`**: if the lower-right entry
of `W` is a unit `u` modulo `N / Q` and `W * W = Q • γ` with `γ ∈ Γ₀(N)`, the diamond label of `γ`
is `u ^ 2 Q⁻¹` modulo `N / Q`. -/
theorem IsAtkinLehnerMatrix.unitsMap_div_toHomUnits_gamma0Map_eq_sq_mul_inv (hQ : Q ≠ 0)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) {u : (ZMod (N / Q))ˣ}
    (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = u) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    ZMod.unitsMap (Nat.div_dvd_of_dvd hQN) ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) =
      u ^ 2 * (ZMod.unitOfCoprime Q (h.isExactDivisor hQ hQN).coprime)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_comm]
  refine Units.ext ?_
  have key := congrArg (ZMod.castHom (Nat.div_dvd_of_dvd hQN) (ZMod (N / Q)))
    (h.natCast_mul_intCast_apply_one_one_of_mul_self_eq hsq)
  rw [map_mul, map_pow, map_natCast, map_intCast, map_intCast, hM] at key
  rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.unitsMap_val, MonoidHom.coe_toHomUnits,
    Gamma0Map_apply, ZMod.cast_intCast (Nat.div_dvd_of_dvd hQN), Units.val_pow_eq_pow_val]
  exact key

/-- **The residue modulo `N / Q` of the diamond label of `W ^ 2 / Q`, under the Atkin–Li
normalization**: if the lower-right entry of `W` is `1` modulo `N / Q`, as for `atkinLiMatrix`,
and `W * W = Q • γ` with `γ ∈ Γ₀(N)`, the diamond label of `γ` is `Q⁻¹` modulo `N / Q`. -/
theorem IsAtkinLehnerMatrix.unitsMap_div_toHomUnits_gamma0Map_of_mul_self_eq (hQ : Q ≠ 0)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = 1)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    ZMod.unitsMap (Nat.div_dvd_of_dvd hQN) ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) =
      (ZMod.unitOfCoprime Q (h.isExactDivisor hQ hQN).coprime)⁻¹ := by
  rw [h.unitsMap_div_toHomUnits_gamma0Map_eq_sq_mul_inv hQ hQN (u := 1)
    (by rw [hM, Units.val_one]) hγ hsq, one_pow, one_mul]

/-- **Left multiplication fixing the lower-right entry modulo `N / Q`**: if `γ ∈ Γ₀(N)` and `γ W`
has the same lower-right entry as `W` modulo `N / Q`, then the diamond label of `γ` is `1` modulo
`N / Q`. Every Atkin–Lehner matrix for `Q` is `γ W` for some `γ ∈ Γ₀(N)`
(`IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left`); this lemma applies when the two lower-right
entries agree modulo `N / Q`. -/
theorem IsAtkinLehnerMatrix.unitsMap_div_toHomUnits_gamma0Map_eq_one (hQ : Q ≠ 0) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hM : ((((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) 1 1 : ℤ) : ZMod (N / Q)) =
      ((M 1 1 : ℤ) : ZMod (N / Q))) :
    ZMod.unitsMap (Nat.div_dvd_of_dvd hQN) ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) = 1 := by
  have hdvd : N / Q ∣ N := Nat.div_dvd_of_dvd hQN
  obtain ⟨m, hm⟩ := hQN
  have hmQ : N / Q = m := by rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hQ)]
  obtain ⟨a, b, c, d, rfl, hred⟩ := h.exists_entries hQ hm
  obtain ⟨r, hr⟩ := mem_Gamma0_iff_dvd.mp hγ
  have hm0 : ((m : ℤ) : ZMod (N / Q)) = 0 := by
    rw [← hmQ]
    exact_mod_cast ZMod.natCast_self (N / Q)
  have hN0 : ((N : ℤ) : ZMod (N / Q)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr hdvd)
  -- the lower-right entry `Q * d` of `W` is a unit modulo `m`, with inverse `a`
  have hunit : ((a : ℤ) : ZMod (N / Q)) * ((Q * d : ℤ) : ZMod (N / Q)) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (N / Q)) hred
    push_cast at this hm0 ⊢
    rw [hm0, zero_mul, sub_zero] at this
    linear_combination this
  -- reading `γ W` at its lower-right entry: `γ₁₁ * (Q * d) ≡ Q * d`
  have h11 : ((γ 1 1 : ℤ) : ZMod (N / Q)) * ((Q * d : ℤ) : ZMod (N / Q)) =
      ((Q * d : ℤ) : ZMod (N / Q)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hr] at hM
    push_cast at hM hN0 ⊢
    rw [hN0, zero_mul, zero_mul, zero_add] at hM
    exact hM
  have key : ((γ 1 1 : ℤ) : ZMod (N / Q)) = 1 := by
    rw [← mul_one ((γ 1 1 : ℤ) : ZMod (N / Q)), ← hunit, mul_left_comm, h11, hunit]
  refine Units.ext ?_
  rw [ZMod.unitsMap_val, MonoidHom.coe_toHomUnits, Gamma0Map_apply, ZMod.cast_intCast hdvd,
    Units.val_one]
  exact key

/-- **The diamond label of `W ^ 2 / Q`, multiplied by `Q`, is `W₁₁ ^ 2` modulo `N`**: the units form
of `IsAtkinLehnerMatrix.natCast_mul_intCast_apply_one_one_of_mul_self_eq`. -/
theorem IsAtkinLehnerMatrix.natCast_mul_toHomUnits_gamma0Map_of_mul_self_eq
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    (Q : ZMod N) * ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩ : (ZMod N)ˣ) =
      ((M 1 1 : ℤ) : ZMod N) ^ 2 := by
  rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
  exact h.natCast_mul_intCast_apply_one_one_of_mul_self_eq hsq

/-- **A split character on the diamond label of `W ^ 2 / Q`**: if the lower-right entry of `W` is
a unit `u` modulo `N / Q` and `W * W = Q • γ` with `γ ∈ Γ₀(N)`, then `χ = χ_Q · χ_{N/Q}` split
along `N = Q · (N / Q)` takes the value `χ_Q(-1) χ_{N/Q}(u) ^ 2 χ_{N/Q}(Q)⁻¹` on the diamond label
of `γ`. Under the Atkin–Li normalization `u = 1` this is `χ_Q(-1) χ_{N/Q}(Q)⁻¹`. -/
theorem IsAtkinLehnerMatrix.mul_comp_unitsMap_toHomUnits_gamma0Map_of_mul_self_eq {G : Type*}
    [DivisionCommMonoid G] (hQ : Q ≠ 0) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M)
    {u : (ZMod (N / Q))ˣ} (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = u) (ψ : (ZMod Q)ˣ →* G)
    (φ : (ZMod (N / Q))ˣ →* G) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hsq : M * M = (Q : ℤ) • (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    (ψ.comp (ZMod.unitsMap hQN) * φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hQN)))
        ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) =
      ψ (-1) * (φ u ^ 2 * (φ (ZMod.unitOfCoprime Q (h.isExactDivisor hQ hQN).coprime))⁻¹) := by
  rw [mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    h.unitsMap_toHomUnits_gamma0Map_of_mul_self_eq hQ hQN hγ hsq,
    h.unitsMap_div_toHomUnits_gamma0Map_eq_sq_mul_inv hQ hQN hM hγ hsq, map_mul, map_pow, map_inv]

end TauCeti
