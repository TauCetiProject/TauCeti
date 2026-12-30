/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Combinatorics.Enumerative.Descent.Class

/-!
# The ab-index of the symmetric group

The **ab-index** of the symmetric group `S_n` is the noncommutative polynomial
`Ψ_n(a, b) = ∑_{σ ∈ S_n} u_{D(σ)}`. Here `D(σ) ⊆ {1, …, n - 1}` is the descent set of `σ`, with
positions counted from `1` (`TauCeti.descentSubset`), and `u_S = e₁ ⋯ e_{n-1}` is the word with
`e_i = b` for `i ∈ S` and `e_i = a` otherwise (`TauCeti.abWord`). For example,
`Ψ_3 = aa + 2ab + 2ba + bb`.

Collecting the permutations with the same descent set gives `Ψ_n = ∑_S β_n(S) u_S`, where `S` ranges
over the subsets of `{1, …, n - 1}` and `β_n(S)` is the number of permutations with descent set `S`
(`TauCeti.betaDescent`). So `Ψ_n` is the noncommutative generating function of the numbers `β_n(S)`,
and the substitution `a ↦ a + b` turns it into the one of the numbers `α_n(S)` of permutations with
descent set inside `S` (`TauCeti.alphaDescent`).

## Main definitions

* `TauCeti.permAbIndex R n`: the ab-index of `S_n`, with coefficients in `R`.

## Main results

* `TauCeti.permAbIndex_eq_sum_betaDescent_smul`: `Ψ_n = ∑_S β_n(S) u_S`.
* `TauCeti.flagPolynomial_betaDescent`: `Ψ_n` is the image of `β_n` under `TauCeti.flagPolynomial`.
* `TauCeti.basisFreeMonoid_repr_permAbIndex`: the coefficient of `u_S` in `Ψ_n` is `β_n(S)`.
* `TauCeti.permAbIndex_mem_wordSpan`: `Ψ_n` is homogeneous of degree `n - 1`.
* `TauCeti.lift_permAbIndex_add_self_left`: `Ψ_n(a + b, b) = ∑_S α_n(S) u_S(a, b)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, equation (1.63).
* AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Colin Defant, Apache-2.0): the definition follows `abIndex` in
  `EnumerativeCombinatorics/Definitions.lean`, and the expansion in the numbers `β_n(S)` follows
  `abIndex_eq_sum_betaDes` in `EnumerativeCombinatorics/Permutation/CDIndex/MEquivalence.lean`.
-/

public section

namespace TauCeti

open Finset FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan)

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- The **ab-index** of the symmetric group `S_n`, with coefficients in `R`: the noncommutative
polynomial `∑_{σ ∈ S_n} u_{D(σ)}` in the letters `a = ι 0` and `b = ι 1`, where `D(σ)` is the
descent set of `σ`, with positions counted from `1`. -/
noncomputable def permAbIndex : FreeAlgebra R (Fin 2) :=
  ∑ σ : Equiv.Perm (Fin n), abWord (ι R 0) (ι R 1) n (descentSubset σ)

theorem permAbIndex_def :
    permAbIndex R n = ∑ σ : Equiv.Perm (Fin n), abWord (ι R 0) (ι R 1) n (descentSubset σ) := by
  rw [permAbIndex]

/-- The ab-index of `S_0` is `1`: the only permutation contributes the empty word. -/
@[simp]
theorem permAbIndex_zero : permAbIndex R 0 = 1 := by
  simp [permAbIndex_def, abWord_def, List.Ico.eq_nil_of_le]

/-- The ab-index of `S_1` is `1`: the only permutation contributes the empty word. -/
@[simp]
theorem permAbIndex_one : permAbIndex R 1 = 1 := by
  simp [permAbIndex_def, abWord_def]

/-- **The ab-index collects the descent classes**: `Ψ_n = ∑_S β_n(S) u_S`, with `S` ranging over the
subsets of `(0, n)`. -/
theorem permAbIndex_eq_sum_betaDescent_smul :
    permAbIndex R n =
      ∑ S ∈ (Ioo 0 n).powerset, betaDescent n S • abWord (ι R 0) (ι R 1) n S := by
  rw [permAbIndex_def, ← Icc_add_one_sub_one_eq_Ioo, zero_add, sum_comp_descentSubset]

/-- Encoding the numbers `β_n(S)` of permutations with descent set `S` gives the ab-index of the
symmetric group. -/
@[simp]
theorem flagPolynomial_betaDescent :
    flagPolynomial R n (fun S => (betaDescent n S : R)) = permAbIndex R n := by
  simp only [flagPolynomial_apply, permAbIndex_eq_sum_betaDescent_smul, Nat.cast_smul_eq_nsmul]

/-- The coefficient of the word of `S` in the ab-index of the symmetric group is the number
`β_n(S)` of permutations with descent set `S`. -/
@[simp]
theorem basisFreeMonoid_repr_permAbIndex {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    (basisFreeMonoid R (Fin 2)).repr (permAbIndex R n)
      (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) = betaDescent n S := by
  rw [← flagPolynomial_betaDescent, basisFreeMonoid_repr_flagPolynomial R n _ hS]

/-- The ab-index of the symmetric group `S_n` is homogeneous of degree `n - 1`. -/
theorem permAbIndex_mem_wordSpan :
    permAbIndex R n ∈ wordSpan R (ι R) (fun _ => 1) (n - 1) := by
  rw [← flagPolynomial_betaDescent]
  exact flagPolynomial_mem_wordSpan R n _

variable {R} {A : Type*} [Semiring A] [Algebra R A]

/-- Substituting elements of an algebra for the letters `a` and `b` in the ab-index of the symmetric
group gives the sum of the words of the descent sets in these elements. -/
@[simp]
theorem lift_permAbIndex (g : Fin 2 → A) :
    lift R g (permAbIndex R n) =
      ∑ σ : Equiv.Perm (Fin n), abWord (g 0) (g 1) n (descentSubset σ) := by
  simp [permAbIndex_def]

/-- The substitution `a ↦ a + b` turns the generating function of the numbers `β_n(S)` of
permutations with descent set `S` into that of the numbers `α_n(S)` of permutations with descent set
inside `S`: `Ψ_n(a + b, b) = ∑_S α_n(S) u_S(a, b)`, with `S` ranging over the subsets of
`(0, n)`. -/
theorem lift_permAbIndex_add_self_left (a b : A) :
    lift R ![a + b, b] (permAbIndex R n) =
      ∑ S ∈ (Ioo 0 n).powerset, alphaDescent n S • abWord a b n S := by
  simp only [permAbIndex_eq_sum_betaDescent_smul, map_sum, map_nsmul, map_abWord, lift_ι_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sum_smul_abWord_add_self_left,
    alphaDescent_eq_sum_betaDescent]

end TauCeti
