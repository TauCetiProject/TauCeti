/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Data.ZMod.Units

/-!
# Prime-power decomposition and reduction of `SL(n, ℤ/Nℤ)`

This file develops the prime-power decomposition
`SL(n, ℤ/Nℤ) ≃* ∀ p : N.primeFactors, SL(n, ℤ/p^{v_p(N)}ℤ)` for `N ≠ 0`, surjectivity of
the reduction map `SL(n, ℤ/Nℤ) →* SL(n, ℤ/Mℤ)` whenever `M ∣ N` (exact cardinalities live in
`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card`), and the characterization of rows
modulo `N` of matrices in `SL(2, ℤ)` (`exists_SL2_row_intCast_eq_iff_isCoprime`,
`exists_SL2_row_intCast_eq_iff`).

The `p`-group/solvability structure of congruence kernels is in
`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.CongruenceKernel`, signed-quotient orders
are in `TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.SignedQuotient`, and prime-field
`PSL₂(𝔽_p)` orders are in `TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton University
  Press, 1971, §1.6.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2 and Exercise 1.2.3.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-! ### Prime-power decomposition and reduction modulo divisors -/

/-- For `N ≠ 0`, `SL(n, ℤ/Nℤ)` decomposes as the product of `SL(n, ℤ/p^{v_p(N)}ℤ)` over the prime
factors of `N`. -/
noncomputable def zmodEquivPi (n : Type*) [Fintype n] [DecidableEq n] {N : ℕ} (hN : N ≠ 0) :
    SpecialLinearGroup n (ZMod N) ≃*
      ∀ p : N.primeFactors, SpecialLinearGroup n (ZMod (p ^ N.factorization p)) :=
  (mapEquiv n (ZMod.equivPi N hN)).trans
    (piEquiv n fun p : N.primeFactors ↦ ZMod (p ^ N.factorization p))

/-- The `p`-th component of `zmodEquivPi n hN A` is reduction modulo `p ^ N.factorization p`. -/
@[simp]
theorem zmodEquivPi_apply {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ} (hN : N ≠ 0)
    (A : SpecialLinearGroup n (ZMod N)) (p : N.primeFactors) :
    zmodEquivPi n hN A p =
      map (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p))) A := by
  ext i j
  simp only [zmodEquivPi, MulEquiv.trans_apply, piEquiv_apply_coe, coe_mapEquiv_apply,
    Matrix.map_apply, RingEquiv.mapMatrix_apply, map_apply_coe, ← RingEquiv.coe_toRingHom,
    ← RingHom.comp_apply]
  exact congrArg (· (A i j)) <| Subsingleton.elim
    ((Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod (q ^ N.factorization q)) p).comp
      (ZMod.equivPi N hN).toRingHom)
    (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p)))

/-- **Surjectivity of reduction modulo a divisor**: whenever `M ∣ N`, the natural reduction
`SL(n, ℤ/Nℤ) →* SL(n, ℤ/Mℤ)` is surjective (at `N = 0`, `ZMod 0 = ℤ`, so this is reduction from
integral matrices `SL(n, ℤ)`). -/
theorem map_zmod_castHom_surjective {n : Type*} [Fintype n] [DecidableEq n] {M N : ℕ}
    (h : M ∣ N) :
    Function.Surjective (map (n := n) (ZMod.castHom h (ZMod M))) := fun A ↦ by
  obtain ⟨γ, rfl⟩ := map_intCast_zmod_surjective (n := n) (d := M) A
  refine ⟨map (Int.castRingHom (ZMod N)) γ, ?_⟩
  rw [← MonoidHom.comp_apply, map_comp_map,
    RingHom.ext_int ((ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)))
      (Int.castRingHom (ZMod M))]

/-- A pair of residues modulo `N` is the `i`-th row modulo `N` of a matrix in `SL(2, ℤ)` exactly
when the two residues are coprime in `ZMod N`. -/
theorem exists_SL2_row_intCast_eq_iff_isCoprime {N : ℕ} (i : Fin 2) {a b : ZMod N} :
    (∃ γ : SL(2, ℤ), ((γ i 0 : ℤ) : ZMod N) = a ∧ ((γ i 1 : ℤ) : ZMod N) = b) ↔
      IsCoprime a b := by
  constructor
  · rintro ⟨γ, rfl, rfl⟩
    exact (γ.isCoprime_row i).map (Int.castRingHom (ZMod N))
  · intro hab
    obtain ⟨A, h0, h1⟩ := hab.exists_SL2_row i
    obtain ⟨γ, rfl⟩ := map_intCast_zmod_surjective (n := Fin 2) (d := N) A
    exact ⟨γ, by simpa using h0, by simpa using h1⟩

/-- An integer pair is congruent modulo `N` to the `i`-th row of a matrix in `SL(2, ℤ)` exactly
when the gcd of its entries is prime to `N`. -/
theorem exists_SL2_row_intCast_eq_iff {N : ℕ} (i : Fin 2) {m n : ℤ} :
    (∃ γ : SL(2, ℤ), ((γ i 0 : ℤ) : ZMod N) = m ∧ ((γ i 1 : ℤ) : ZMod N) = n) ↔
      Nat.Coprime (m.gcd n) N :=
  (exists_SL2_row_intCast_eq_iff_isCoprime i).trans ZMod.isCoprime_intCast_iff_coprime_gcd

end Matrix.SpecialLinearGroup
