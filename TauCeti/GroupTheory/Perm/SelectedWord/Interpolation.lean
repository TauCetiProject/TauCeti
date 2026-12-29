/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.GroupTheory.Perm.SelectedWord.Decoder
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.BigOperators.Finset.ProductWeight

/-!
# Decoders by interpolation along lines

Let `K` be a field, and let the addresses be subsets `β a` of `{0, …, m - 1}`, read as the vertices
of the unit cube in `K ^ m`. The product weight `χ_b x = ∏_{j ∈ β b} x_j ∏_{j ∉ β b} (1 - x_j)` is
`1` at the vertex `β b` and `0` at the other vertices, and it has degree at most `m` along every
line. So its value at a point `x` is a combination, with fixed weights `w_i`, of its values at the
points `x + t_i y`, for `m + 1` distinct nonzero nodes `t_i` and any `y`. With a scratch state
`y ∈ K ^ m`, the address `a` moves `y` by `t_i⁻¹` times the vertex `β a`, which is a word of `m`
selected translations, and `w_i χ_b (t_i y)` is then read off. This is an `(m, m + 1)`-decoder.

A linear form that takes the value `1` at `1` carries the coefficients from `K` to a subfield. For
the field with `p ^ (m + 1)` elements this gives a decoder with coefficients in `ZMod p` for at most
`2 ^ m` addresses on every scratch set whose size is divisible by `p ^ (m (m + 1))`. Hence a table
of at most `2 ^ m` permutations, with entries in a product of `L` commutative subgroups of exponent
dividing `p`, is a word of length `L (m + 1) (2 m + 1)`.

## Main definitions

* `TauCeti.Decoder.interpolation`: the decoder on `K ^ m` with coefficients in `K`.

## Main results

* `TauCeti.Decoder.nonempty_of_natCard_pow_dvd`: the decoder of a finite field `K` with at least
  `m + 2` elements, with coefficients in a subfield, on every finite set whose size is divisible by
  `|K| ^ m`.
* `TauCeti.Decoder.nonempty_of_pow_dvd_natCard`: the decoder over `ZMod p` on every finite set whose
  size is divisible by `p ^ (m (m + 1))`.
* `TauCeti.prodCongrRight_mem_gateFamilies_pow_of_forall_mem_prod`: the resulting words for tables
  of permutations.
-/

public section

open Equiv Set Polynomial
open scoped Pointwise

namespace TauCeti

variable {K A S X : Type*} {m : ℕ}

/-- The product weight of the vertex `1_s` of the unit cube at the point `x`. -/
private def vertexWeight [CommRing K] (s : Finset (Fin m)) (x : Fin m → K) : K :=
  (∏ j ∈ s, x j) * ∏ j ∈ sᶜ, (1 - x j)

/-- Lagrange interpolation at `m + 1` nodes along the line `x + t y` recovers a product weight at
`x`. -/
private theorem sum_basis_mul_vertexWeight [Field K] {t : Fin (m + 1) → K}
    (ht : Function.Injective t) (s : Finset (Fin m)) (x y : Fin m → K) :
    ∑ i, (Lagrange.basis Finset.univ t i).eval 0 * vertexWeight s (x + t i • y) =
      vertexWeight s x := by
  let P : K[X] := (∏ j ∈ s, (C (x j) + C (y j) * X)) * ∏ j ∈ sᶜ, (1 - (C (x j) + C (y j) * X))
  have hP (u : K) : P.eval u = vertexWeight s (x + u • y) := by
    simp [P, vertexWeight, eval_prod, mul_comm u]
  have hdeg : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    have h1 (j : Fin m) : (C (x j) + C (y j) * X).natDegree ≤ 1 := by compute_degree
    have h2 (j : Fin m) : (1 - (C (x j) + C (y j) * X)).natDegree ≤ 1 := by compute_degree
    have hle : P.natDegree ≤ m := by
      refine natDegree_mul_le.trans ((add_le_add
        ((natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun j _ => h1 j))
        ((natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun j _ => h2 j))).trans ?_)
      simp [Finset.card_add_card_compl]
    rw [Finset.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hle)
  have h := congr(($(Lagrange.eq_interpolate ht.injOn hdeg)).eval 0)
  simpa [Lagrange.interpolate_apply, eval_finsetSum, hP, mul_comm] using h.symm

namespace Decoder

variable [DecidableEq A]

/-- The **interpolation decoder** on the scratch set `K ^ m`. The addresses are the subsets `β a` of
`Fin m`, and `t` lists `m + 1` distinct nonzero nodes. In the round `i` the address translates the
state by `(t i)⁻¹` times the indicator vector of `β a`; the entry at `b` of the vector read off the
state `y` is the product weight of the vertex `β b` at `t i • y`, times the value at `0` of the
Lagrange basis polynomial of the node `t i`. -/
noncomputable def interpolation [Field K] {β : A → Finset (Fin m)} (hβ : Function.Injective β)
    {t : Fin (m + 1) → K} (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) :
    Decoder K A (Fin m → K) m (m + 1) where
  mask i y b := (Lagrange.basis Finset.univ t i).eval 0 * vertexWeight (β b) (t i • y)
  move i a := Equiv.addLeft (∑ j ∈ β a, Pi.single j (t i)⁻¹)
  move_mem i := addLeft_sum_mem_selectedFamilies_pow β fun j => Pi.single j (t i)⁻¹
  sum_mask_move a y := by
    ext b
    have hvertex : ∑ j ∈ β a, Pi.single j (1 : K) = (β a : Set (Fin m)).indicator 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, indicator_apply]
    have hline (i : Fin (m + 1)) : t i • (∑ j ∈ β a, Pi.single j (t i)⁻¹ + y) =
        (β a : Set (Fin m)).indicator 1 + t i • y := by
      rw [smul_add, Finset.smul_sum, ← hvertex]
      simp [← Pi.single_smul, ht0 i]
    simp only [Finset.sum_apply, Equiv.coe_addLeft, hline, sum_basis_mul_vertexWeight ht]
    rw [vertexWeight, Finset.prod_indicator_mul_prod_compl_eq_ite]
    simp [Pi.single_apply, hβ.eq_iff, eq_comm]

@[simp]
theorem interpolation_mask_apply [Field K] {β : A → Finset (Fin m)} (hβ : Function.Injective β)
    {t : Fin (m + 1) → K} (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) (i : Fin (m + 1))
    (y : Fin m → K) (b : A) :
    (interpolation hβ ht ht0).mask i y b = (Lagrange.basis Finset.univ t i).eval 0 *
      ((∏ j ∈ β b, t i * y j) * ∏ j ∈ (β b)ᶜ, (1 - t i * y j)) := (rfl)

@[simp]
theorem interpolation_move [Field K] {β : A → Finset (Fin m)} (hβ : Function.Injective β)
    {t : Fin (m + 1) → K} (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) (i : Fin (m + 1))
    (a : A) :
    (interpolation hβ ht ht0).move i a = Equiv.addLeft (∑ j ∈ β a, Pi.single j (t i)⁻¹) := (rfl)

/-- **Decoders from a finite field.** Let `K` be a finite field with at least `m + 2` elements that
contains a field `F`, and let `A` have at most `2 ^ m` elements. On every finite scratch set whose
size is divisible by `|K| ^ m` there is an `(m, m + 1)`-decoder for `A` with coefficients in `F`. -/
theorem nonempty_of_natCard_pow_dvd (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite A]
    [Finite S] (hK : m + 2 ≤ Nat.card K) (hA : Nat.card A ≤ 2 ^ m)
    (hS : Nat.card K ^ m ∣ Nat.card S) : Nonempty (Decoder F A S m (m + 1)) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨β⟩ : Nonempty (A ↪ Finset (Fin m)) := by
    cases nonempty_fintype A
    exact Function.Embedding.nonempty_of_card_le (by simpa using hA)
  obtain ⟨t⟩ : Nonempty (Fin (m + 1) ↪ Kˣ) := by
    cases nonempty_fintype Kˣ
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units]
    omega
  obtain ⟨k, hk⟩ := hS
  obtain ⟨e⟩ : Nonempty (S ≃ (Fin m → K) × Fin k) :=
    Finite.card_eq.1 (by simp [hk, Nat.card_prod, Nat.card_fun])
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := K))
  exact ⟨((interpolation β.injective (Units.val_injective.comp t.injective)
    fun i => (t i).ne_zero).mapCoeffs f.toAddMonoidHom hf).ofEquivProd e⟩

/-- **The decoder of the field with `p ^ (m + 1)` elements.** For a prime `p` and at most `2 ^ m`
addresses, there is an `(m, m + 1)`-decoder with coefficients in `ZMod p` on every finite scratch
set whose size is divisible by `p ^ (m (m + 1))`. -/
theorem nonempty_of_pow_dvd_natCard (p : ℕ) [Fact p.Prime] [Finite A] [Finite S]
    (hA : Nat.card A ≤ 2 ^ m) (hS : p ^ (m * (m + 1)) ∣ Nat.card S) :
    Nonempty (Decoder (ZMod p) A S m (m + 1)) := by
  have hcard : Nat.card (GaloisField p (m + 1)) = p ^ (m + 1) := GaloisField.card p _ m.succ_ne_zero
  refine nonempty_of_natCard_pow_dvd (ZMod p) (GaloisField p (m + 1)) ?_ hA ?_
  · rw [hcard]
    exact Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  · rwa [hcard, ← pow_mul, mul_comm]

end Decoder

/-- **Tables of permutations through a scratch register.** Let `p` be a prime, `A` a set of at most
`2 ^ m` addresses, `S` a finite scratch set whose size is divisible by `p ^ (m (m + 1))`, and
`G₀, G₁, …` a list of `L` commutative subgroups of the permutations of `X` in which `g ^ p = 1`. For
every table `π` with entries in the product `G₀ G₁ ⋯`, the table that applies `π a` to `X` and
restores the scratch, whatever its state, is a word of length `L (m + 1) (2 m + 1)`. Each of its
controlled permutations takes its values in one of the subgroups. -/
theorem prodCongrRight_mem_gateFamilies_pow_of_forall_mem_prod {p L : ℕ} [Fact p.Prime]
    [Finite A] [Finite S] (hA : Nat.card A ≤ 2 ^ m) (hS : p ^ (m * (m + 1)) ∣ Nat.card S)
    (G : Fin L → Subgroup (Perm X)) [∀ j, IsMulCommutative (G j)]
    (hG : ∀ j, ∀ g ∈ G j, g ^ p = 1) {π : A → Perm X}
    (hπ : ∀ a, π a ∈ (List.ofFn fun j => (G j : Set (Perm X))).prod) :
    (fun a => prodCongrRight fun _ : S => π a) ∈
      gateFamilies A {q | ∃ j, ∀ s, q s ∈ G j} ^ (L * (m + 1) * (2 * m + 1)) := by
  classical
  obtain ⟨D⟩ := Decoder.nonempty_of_pow_dvd_natCard p hA hS
  rw [mul_assoc]
  exact D.prodCongrRight_mem_gateFamilies_pow_of_forall_mem_prod G hG hπ

end TauCeti
