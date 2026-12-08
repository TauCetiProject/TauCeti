/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
public import TauCeti.NumberTheory.GaussSum.Canonical
import TauCeti.Combinatorics.SimpleGraph.Cayley.AddChar
import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Additive characters are eigenvectors of the Paley graph

Let `F` be a finite field in which `-1` is a square, for instance one with `q ≡ 1 (mod 4)`
elements, and `η` its quadratic character. The Paley graph of `F` is the Cayley graph of the
additive group of `F` with respect to the set `Q` of nonzero squares, which is symmetric because
`-1` is a square. So every additive character `ψ` of
`F` is an eigenvector of its adjacency matrix, with eigenvalue `∑_{s ∈ Q} ψ(s)`. For nontrivial `ψ`
this quadratic Gauss period is `(g(η, ψ) - 1)/2`, where `g(η, ψ) = ∑_x η(x) ψ(x)` is the quadratic
Gauss sum.

For the canonical additive character `ψ_F(x) = exp(2πi Tr(x)/p)` and `a ≠ 0`, the character
`x ↦ ψ_F(a x)` has Gauss sum `η(a) g`, with `g` the canonical quadratic Gauss sum of `F`. When
`q = p ^ f` with `p` prime, the evaluation of `g` (`TauCeti.gauss_quadraticChar`) gives
`g = σ √q` with an explicit sign `σ = TauCeti.paleySign p f`: `(-1) ^ (f - 1)` when
`p ≡ 1 (mod 4)`, and `(-1) ^ (f/2 + 1)` when `p ≡ 3 (mod 4)`, where `q ≡ 1 (mod 4)` forces `f` to
be even. Hence `x ↦ ψ_F(a x)` has eigenvalue `(η(a) σ √q - 1)/2`.

## Main definitions

* `TauCeti.paleySign`: the sign `σ` of the quadratic Gauss sum of a field with `p ^ f` elements.

## Main results

* `TauCeti.adjMatrix_mulVec_addChar_eq_sum`: when `-1` is a square, every additive character `ψ`
  satisfies the eigenvector equation for the Paley graph with eigenvalue `∑_{s ∈ Q} ψ(s)`.
* `TauCeti.adjMatrix_mulVec_addChar`: when `-1` is a square, a nontrivial additive character `ψ`
  with values in a field of characteristic other than `2` is an eigenvector of the adjacency
  matrix of the Paley graph, with eigenvalue `(g(η, ψ) - 1)/2`.
* `TauCeti.gauss_quadraticChar_eq_paleySign_mul_sqrt`: for `q = p ^ f ≡ 1 (mod 4)`, the canonical
  quadratic Gauss sum is `σ √q`.
* `TauCeti.adjMatrix_mulVec_stdAddChar`: for `q = p ^ f ≡ 1 (mod 4)` and `a ≠ 0`, the function
  `x ↦ ψ_F(a x)` is an eigenvector of the complex adjacency matrix of the Paley graph, with
  eigenvalue `(η(a) σ √q - 1)/2`.

## References

* C. Godsil, *Association Schemes*, lecture notes, 2010, §10.2, pp. 100–101.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  Theorem 3.3.8, p. 108, Theorem 3.3.12, p. 110, and Remark 3.3.15, p. 111.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §1.4.9,
  p. 11, and §9.1, p. 114.
-/

public section

open Finset Matrix SimpleGraph TauCeti.FiniteField
open scoped Pointwise

namespace TauCeti

/-- The sign `σ` of the quadratic Gauss sum `g = σ √q` of a finite field with `q = p ^ f` elements,
`p` prime and `q ≡ 1 (mod 4)`: `(-1) ^ (f - 1)` when `p ≡ 1 (mod 4)`, and `(-1) ^ (f/2 + 1)`
otherwise (then `f` is even). See `TauCeti.gauss_quadraticChar_eq_paleySign_mul_sqrt`. -/
def paleySign (p f : ℕ) : ℤ :=
  if p % 4 = 1 then (-1) ^ (f - 1) else (-1) ^ (f / 2 + 1)

theorem paleySign_def (p f : ℕ) :
    paleySign p f = if p % 4 = 1 then (-1) ^ (f - 1) else (-1) ^ (f / 2 + 1) :=
  (rfl)

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

/-- In a finite field in which `-1` is a square, every additive character `ψ` with values in a
commutative semiring satisfies the eigenvector equation for the adjacency matrix of the Paley
graph, with eigenvalue the sum of `ψ` over the elements `s` with `η(s) = 1`, the nonzero squares:
the Paley graph is the Cayley graph of the nonzero squares. -/
theorem adjMatrix_mulVec_addChar_eq_sum {R : Type*} [CommSemiring R]
    (hsq : IsSquare (-1 : F)) (ψ : AddChar F R) :
    (paleyGraph F).adjMatrix R *ᵥ ⇑ψ = (∑ s with quadraticChar F s = 1, ψ s) • ⇑ψ := by
  set S : Finset F := {s | quadraticChar F s = 1}
  have hS : -S = S := by
    ext s
    have hneg := quadraticChar_sub_comm hsq 0 s
    rw [zero_sub, sub_zero] at hneg
    simp only [S, Finset.mem_neg', Finset.mem_filter, Finset.mem_univ, true_and, hneg]
  have h0 : (0 : F) ∉ S := by simp [S]
  have hS' : -(S : Set F) = S := by rw [← Finset.coe_neg, hS]
  convert adjMatrix_addCayley_mulVec_addChar_eq hS h0 ψ using 2
  ext x y
  rw [adjMatrix_apply, adjMatrix_apply]
  refine if_congr ?_ rfl rfl
  rw [addCayley_adj_iff_of_neg_eq hS' h0, paleyGraph_adj_iff_quadraticChar_eq_one hsq,
    quadraticChar_sub_comm hsq]
  simp [S, neg_add_eq_sub]

/-- **Additive characters are eigenvectors of the Paley graph.** For a finite field in which `-1`
is a square, for instance one with `q ≡ 1 (mod 4)` elements, a nontrivial additive character `ψ`
with values in a field `K` of characteristic other than `2` is an eigenvector of the adjacency
matrix of the Paley graph over `K`, with eigenvalue `(g(η, ψ) - 1)/2`, where `g(η, ψ)` is the Gauss
sum of the quadratic character `η` read in `K`. -/
theorem adjMatrix_mulVec_addChar (hsq : IsSquare (-1 : F)) {K : Type*} [Field K] [NeZero (2 : K)]
    {ψ : AddChar F K} (hψ : ψ ≠ 1) :
    (paleyGraph F).adjMatrix K *ᵥ ⇑ψ =
      ((gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ - 1) / 2) • ⇑ψ := by
  rw [adjMatrix_mulVec_addChar_eq_sum hsq, ← two_mul_sum_filter_quadraticChar_eq_one_addChar hψ,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- **The sign of the quadratic Gauss sum.** For a finite field with `q = p ^ f` elements, `p`
prime and `q ≡ 1 (mod 4)`, the canonical Gauss sum of the quadratic character is `σ √q` with
`σ = paleySign p f`. -/
theorem gauss_quadraticChar_eq_paleySign_mul_sqrt (hF : Nat.card F % 4 = 1) {p f : ℕ}
    [Fact p.Prime] (hq : Nat.card F = p ^ f) :
    ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss =
      paleySign p f * Real.sqrt (Nat.card F) := by
  have hF2 : ringChar F ≠ 2 :=
    ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF))
  have hf : f ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := F)
    rw [hq, pow_zero] at this
    exact this.false
  rw [hq] at hF
  have hsqrt : √((p : ℝ) ^ f) = √p ^ f := by
    rw [show (p : ℝ) ^ f = (√p ^ f) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)],
      Real.sqrt_sq (by positivity)]
  rw [gauss_quadraticChar hF2 hq, paleySign_def, hq, Nat.cast_pow, hsqrt, Complex.ofReal_pow]
  split_ifs with hp
  · push_cast
    ring
  -- Here `p ≡ 3 (mod 4)`, so `p ^ f ≡ 1 (mod 4)` forces `f = 2k`, and `(i √p) ^ 2 = -p`.
  have hp3 : p % 4 = 3 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
    · obtain ⟨c, hc⟩ := dvd_pow_self 2 hf
      omega
    · have := Nat.odd_iff.mp hodd
      omega
  obtain ⟨k, rfl⟩ : Even f := by
    by_contra hodd
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
    have h3 : p ^ (2 * k + 1) % 4 = 3 := by
      rw [Nat.pow_mod, hp3, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  rw [← two_mul, Nat.mul_div_cancel_left _ two_pos, Odd.neg_one_pow ⟨k - 1, by omega⟩,
    mul_pow, pow_mul, pow_mul, Complex.I_sq]
  push_cast
  ring

/-- **The characters of `F` are eigenvectors of the Paley graph.** For a finite field with
`q = p ^ f` elements, `p` prime and `q ≡ 1 (mod 4)`, and `a ≠ 0`, the function `x ↦ ψ_F(a x)`,
for the canonical additive character `ψ_F`, is an eigenvector of the complex adjacency matrix of
the Paley graph, with eigenvalue `(η(a) σ √q - 1)/2`, where `η` is the quadratic character and
`σ = paleySign p f`. -/
theorem adjMatrix_mulVec_stdAddChar (hF : Nat.card F % 4 = 1) {p f : ℕ} [Fact p.Prime]
    (hq : Nat.card F = p ^ f) {a : F} (ha : a ≠ 0) :
    ((paleyGraph F).adjMatrix ℂ).mulVec (fun x => stdAddChar F (a * x)) =
      ((((quadraticChar F a : ℤ) : ℂ) * (paleySign p f : ℂ) * Real.sqrt (Nat.card F) - 1) /
        2) • (fun x => stdAddChar F (a * x)) := by
  set χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  -- The Gauss sum of `x ↦ ψ_F(a x)` is `χ⁻¹(a) g = χ(a) g`.
  have hg : gaussSum χ ((stdAddChar F).mulShift a) = quadraticChar F a * χ.gauss := by
    simp only [MulChar.gaussSum_mulShift_stdAddChar, ha, false_and, ↓reduceIte]
    rw [((quadraticChar_isQuadratic F).comp _).inv, MulChar.ringHomComp_apply, eq_intCast]
  have hfun : (fun x ↦ stdAddChar F (a * x)) = ⇑((stdAddChar F).mulShift a) :=
    funext fun x ↦ AddChar.mulShift_apply.symm
  have hsq := (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega)
  rw [hfun, adjMatrix_mulVec_addChar hsq (isPrimitive_stdAddChar F ha), hg,
    gauss_quadraticChar_eq_paleySign_mul_sqrt hF hq, mul_assoc]

end TauCeti
