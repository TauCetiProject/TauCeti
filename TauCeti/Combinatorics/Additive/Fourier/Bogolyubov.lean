/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Combinatorics.Additive.Fourier.CharSum
import Mathlib.Algebra.Module.ZMod
import TauCeti.NumberTheory.AddCharacter.Classification

/-!
# Bogolyubov's lemma

For a nonempty finite subset `A` of a finite abelian group `G`, the fourfold sumset
`A + A - A - A` contains a Bohr set of few characters: there is a set `R` of characters with
`|R| · |A|² < |G|²` such that every `x` at which all characters of `R` have nonnegative real part
lies in `A + A - A - A`. In a finite vector space `V` over `ℤ/p` the characters are trivial on the
kernels of linear functionals, so `A + A - A - A` contains a subspace of codimension `c` with
`c · |A|² < |V|²`, that is, of codimension less than `α⁻²` for the density `α = |A| / |V|`.

The proof writes the number of representations `x = a₁ + a₂ - a₃ - a₄` with `aᵢ ∈ A` as a sum
over characters of `‖charSum A ψ‖ ^ 4 ψ(-x)`, and bounds the contribution of the characters
outside `R` by Parseval's identity.

## Main results

* `Finset.card_mul_card_filter_eq_sum_norm_charSum_pow_four_mul`: `|G|` times the number of
  quadruples `(a₁, a₂, a₃, a₄) ∈ A⁴` with `a₁ + a₂ - a₃ - a₄ = x` is
  `∑ ψ, ‖charSum A ψ‖ ^ 4 * ψ (-x)`.
* `Finset.exists_bohr_subset_add_sub`: Bogolyubov's lemma in a finite abelian group.
* `Finset.exists_submodule_subset_add_sub`: Bogolyubov's lemma in a finite vector space over
  `ZMod p`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorems 7.8.3 and 7.8.5.
-/

public section

open scoped Pointwise ComplexConjugate

namespace Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **The representation count of `A + A - A - A` as a character sum**: `|G|` times the number
of quadruples `(a₁, a₂, a₃, a₄) ∈ A⁴` with `a₁ + a₂ - a₃ - a₄ = x` equals
`∑ ψ, ‖charSum A ψ‖ ^ 4 * ψ (-x)`. -/
theorem card_mul_card_filter_eq_sum_norm_charSum_pow_four_mul (A : Finset G) (x : G) :
    (Fintype.card G : ℂ) *
        #{t ∈ A ×ˢ A ×ˢ A ×ˢ A | t.1 + t.2.1 - t.2.2.1 - t.2.2.2 = x} =
      ∑ ψ : AddChar G ℂ, (‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x) := by
  have hterm (ψ : AddChar G ℂ) :
      (‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x) =
        ∑ t ∈ A ×ˢ A ×ˢ A ×ˢ A, ψ (t.1 + t.2.1 - t.2.2.1 - t.2.2.2 - x) := by
    have hconj : conj (charSum A ψ) = ∑ a ∈ A, ψ (-a) := by
      rw [← charSum_neg, charSum_def]
      simp only [AddChar.neg_apply, AddChar.map_neg_eq_inv]
    have hnorm : (‖charSum A ψ‖ : ℂ) ^ 4 =
        charSum A ψ * (charSum A ψ * (conj (charSum A ψ) * conj (charSum A ψ))) := by
      rw [(by norm_num : (4 : ℕ) = 2 * 2), pow_mul, ← Complex.mul_conj']
      ring
    have hψ (t : G × G × G × G) : ψ (t.1 + t.2.1 - t.2.2.1 - t.2.2.2 - x) =
        ψ t.1 * (ψ t.2.1 * (ψ (-t.2.2.1) * (ψ (-t.2.2.2) * ψ (-x)))) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      abel
    rw [hnorm, hconj, charSum_def]
    simp only [hψ, sum_product, ← mul_sum, ← sum_mul, mul_assoc]
  simp_rw [hterm]
  rw [AddChar.sum_sum_apply_eq_card_mul_card_filter]
  simp only [sub_eq_zero]

omit [DecidableEq G] in
/-- The nontrivial characters `ψ` with `|A|³ < |G| ‖charSum A ψ‖²` number fewer than
`|G|² / |A|²`, by Parseval's identity. -/
private theorem card_filter_mul_lt (A : Finset G) (hA : A.Nonempty) :
    #{ψ ∈ univ.erase (0 : AddChar G ℂ) |
        (#A : ℝ) ^ 3 < Fintype.card G * ‖charSum A ψ‖ ^ 2} * #A ^ 2 < Fintype.card G ^ 2 := by
  set N : ℝ := (Fintype.card G : ℝ)
  set a : ℝ := (#A : ℝ)
  set R := {ψ ∈ univ.erase (0 : AddChar G ℂ) | a ^ 3 < N * ‖charSum A ψ‖ ^ 2}
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hR : (#R : ℝ) * a ^ 3 ≤ N * (N * a - a ^ 2) := by
    calc (#R : ℝ) * a ^ 3 = ∑ _ ∈ R, a ^ 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ R, N * ‖charSum A ψ‖ ^ 2 := sum_le_sum fun _ hψ ↦ (mem_filter.mp hψ).2.le
      _ ≤ ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), N * ‖charSum A ψ‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = N * (N * a - a ^ 2) := by rw [← mul_sum, sum_erase_zero_norm_charSum_sq]
  have hlt : (#R : ℝ) * a ^ 2 * a < N ^ 2 * a := by nlinarith [mul_pos hN (pow_pos ha 2)]
  have hcast : ((#R * #A ^ 2 : ℕ) : ℝ) < ((Fintype.card G ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_mul_lt_mul_right hlt ha.le
  exact_mod_cast hcast

omit [Fintype G] [DecidableEq G] in
/-- The term of a character `ψ` in `∑ ψ, ‖charSum A ψ‖ ^ 4 * ψ (-x)`, scaled by `N ≥ 0`,
has real part at least `-a³ ‖charSum A ψ‖²` when either `N ‖charSum A ψ‖² ≤ a³` or
`0 ≤ Re ψ(x)`. -/
private theorem neg_le_mul_re_norm_charSum_pow_four_mul [Finite G] (A : Finset G)
    (ψ : AddChar G ℂ) (x : G) {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N * ‖charSum A ψ‖ ^ 2 ≤ a ^ 3 ∨ 0 ≤ (ψ x).re) :
    -(a ^ 3 * ‖charSum A ψ‖ ^ 2) ≤ N * ((‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x)).re := by
  rw [AddChar.map_neg_eq_conj, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.conj_re]
  have hS : 0 ≤ a ^ 3 * ‖charSum A ψ‖ ^ 2 := by positivity
  rcases h with hsmall | hre
  · have hle : -1 ≤ (ψ x).re := by
      have := Complex.abs_re_le_norm (ψ x)
      rw [AddChar.norm_apply] at this
      exact (abs_le.mp this).1
    have h₁ : -(N * ‖charSum A ψ‖ ^ 4) ≤ N * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by
      have : 0 ≤ N * ‖charSum A ψ‖ ^ 4 * ((ψ x).re + 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h₂ : N * ‖charSum A ψ‖ ^ 4 ≤ a ^ 3 * ‖charSum A ψ‖ ^ 2 := by
      calc N * ‖charSum A ψ‖ ^ 4 = N * ‖charSum A ψ‖ ^ 2 * ‖charSum A ψ‖ ^ 2 := by ring
        _ ≤ a ^ 3 * ‖charSum A ψ‖ ^ 2 := by gcongr
    linarith
  · have : 0 ≤ N * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by positivity
    linarith

/-- If every nontrivial character `ψ` with `|A|³ < |G| ‖charSum A ψ‖²` has `0 ≤ Re ψ(x)`, then
`x ∈ A + A - A - A`: in `∑ ψ, ‖charSum A ψ‖ ^ 4 * ψ (-x)` the trivial character contributes
`|A|⁴`, which by Parseval's identity outweighs the other characters. -/
private theorem mem_add_sub_of_forall_re_nonneg (A : Finset G) (hA : A.Nonempty) {x : G}
    (hx : ∀ ψ ∈ {ψ ∈ univ.erase (0 : AddChar G ℂ) |
        (#A : ℝ) ^ 3 < Fintype.card G * ‖charSum A ψ‖ ^ 2}, 0 ≤ (ψ x).re) :
    x ∈ A + A - A - A := by
  set N : ℝ := (Fintype.card G : ℝ)
  set a : ℝ := (#A : ℝ)
  set R := {ψ ∈ univ.erase (0 : AddChar G ℂ) | a ^ 3 < N * ‖charSum A ψ‖ ^ 2}
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  by_contra hxA
  -- No quadruple of `A⁴` represents `x`, so the character sum of the representation count is zero.
  have hzero : ∑ ψ : AddChar G ℂ, (‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x) = 0 := by
    rw [← card_mul_card_filter_eq_sum_norm_charSum_pow_four_mul, filter_eq_empty_iff.mpr,
      card_empty, Nat.cast_zero, mul_zero]
    simp only [mem_product, and_imp]
    rintro t h₁ h₂ h₃ h₄ rfl
    exact hxA (sub_mem_sub (sub_mem_sub (add_mem_add h₁ h₂) h₃) h₄)
  have hre := congrArg Complex.re hzero
  rw [Complex.re_sum, ← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ))] at hre
  have h0 : ((‖charSum A (0 : AddChar G ℂ)‖ : ℂ) ^ 4 * (0 : AddChar G ℂ) (-x)).re = a ^ 4 := by
    simp only [charSum_zero, Complex.norm_natCast, AddChar.zero_apply, mul_one]
    norm_cast
    exact Nat.cast_pow _ _
  have hterm (ψ : AddChar G ℂ) (hψ : ψ ∈ univ.erase 0) :
      -(a ^ 3 * ‖charSum A ψ‖ ^ 2) ≤ N * ((‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x)).re := by
    by_cases hR : ψ ∈ R
    · exact neg_le_mul_re_norm_charSum_pow_four_mul A ψ x (by positivity) ha.le (.inr (hx ψ hR))
    · exact neg_le_mul_re_norm_charSum_pow_four_mul A ψ x (by positivity) ha.le
        (.inl (not_lt.mp fun h ↦ hR (mem_filter.mpr ⟨hψ, h⟩)))
  have hsum : -(a ^ 3 * (N * a - a ^ 2)) ≤
      N * ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ((‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x)).re := by
    rw [← sum_erase_zero_norm_charSum_sq, mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_le_sum hterm
  rw [h0, Complex.zero_re] at hre
  have hs : ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ((‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x)).re =
      -a ^ 4 := by linarith
  rw [hs] at hsum
  linarith [pow_pos ha 5]

/-- **Bogolyubov's lemma** in a finite abelian group: for a nonempty finite subset `A` of `G`,
there is a set `R` of characters with `|R| · |A|² < |G|²` such that every `x` at which all
characters of `R` have nonnegative real part lies in `A + A - A - A`. -/
theorem exists_bohr_subset_add_sub (A : Finset G) (hA : A.Nonempty) :
    ∃ R : Finset (AddChar G ℂ), #R * #A ^ 2 < Fintype.card G ^ 2 ∧
      ∀ x : G, (∀ ψ ∈ R, 0 ≤ (ψ x).re) → x ∈ A + A - A - A :=
  ⟨_, card_filter_mul_lt A hA, fun _ hx ↦ mem_add_sub_of_forall_re_nonneg A hA hx⟩

/-- **Bogolyubov's lemma** in a finite vector space over `ZMod p`: for a nonempty finite subset `A`
of `V`, the set `A + A - A - A` contains a subspace `W` whose codimension `c` satisfies
`c · |A|² < |V|²`. -/
theorem exists_submodule_subset_add_sub {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V] (A : Finset V) (hA : A.Nonempty) :
    ∃ W : Submodule (ZMod p) V, (W : Set V) ⊆ ↑(A + A - A - A) ∧
      (Module.finrank (ZMod p) V - Module.finrank (ZMod p) W) * #A ^ 2 <
        Fintype.card V ^ 2 := by
  obtain ⟨R, hcard, hsub⟩ := A.exists_bohr_subset_add_sub hA
  -- Each character is `ZMod.stdAddChar ∘ l` for an additive map `l : V →+ ZMod p`.
  have hstd : IsUnit ((ZMod.stdAddChar (N := p)) 1 - 1) :=
    (sub_ne_zero.mpr fun h ↦ one_ne_zero (ZMod.injective_stdAddChar
      (h.trans (AddChar.map_zero_eq_one _).symm))).isUnit
  choose l hl using fun ψ : AddChar V ℂ ↦
    ((ZMod.stdAddChar (N := p)).existsUnique_compAddMonoidHom hstd ψ
      (ZModModule.char_nsmul_eq_zero p)).exists
  -- `W` is the common kernel of the functionals attached to the characters in `R`.
  let L : V →ₗ[ZMod p] (R → ZMod p) := LinearMap.pi fun ψ ↦ (l ψ).toZModLinearMap p
  refine ⟨LinearMap.ker L, fun x hx ↦ hsub x fun ψ hψ ↦ ?_, ?_⟩
  · have hlx : l ψ x = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨ψ, hψ⟩
    rw [← hl ψ, AddChar.compAddMonoidHom_apply, hlx, AddChar.map_zero_eq_one, Complex.one_re]
    exact zero_le_one
  · have hrank : Module.finrank (ZMod p) V - Module.finrank (ZMod p) (LinearMap.ker L) ≤ #R := by
      have h₁ := L.finrank_range_add_finrank_ker
      have h₂ : Module.finrank (ZMod p) (LinearMap.range L) ≤ #R := by
        simpa using (LinearMap.range L).finrank_le
      omega
    exact (Nat.mul_le_mul_right _ hrank).trans_lt hcard

end Finset
