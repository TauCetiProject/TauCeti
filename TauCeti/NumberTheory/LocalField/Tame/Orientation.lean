/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.LocalField.Tame.GoodPresentation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Int.Digits

/-!
# Exponents and orientation of a tame type

Let `(s, μ)` be a tame presentation of rank `n` over an unramified extension of `ℚ_p` of degree
`f`: a tuple `s = (s_j)` of permutations of `{0, …, n - 1}` and a tuple `μ = (μ_j)` of integer
vectors of length `n`, both indexed by `j ∈ ℤ / f`. Let `r` be the order of
`s_τ = s₀ s_{f-1} ⋯ s₁` and `f′ = f r`, the *niveau*. The tame inertial type `τ(s, μ)` is the
direct sum of the Teichmüller lifts of the `n` powers `ω_{f′} ^ (a′⁽⁰⁾_x)` of the fundamental
character of niveau `f′`, with exponents given in base `p` by the following integer vectors,
indexed by `ℤ / f′`. In the notation `(w · y)_x = y_{w⁻¹ x}` for the action of permutations on
vectors:

* the digits `α′_k = s₁⁻¹ ⋯ s_k⁻¹ μ_k`, that is `α′_k(x) = μ_k(s_k ⋯ s₁ x)`, which satisfy
  `α′_{k + i f} = s_τ⁻ⁱ α′_k`;
* the exponents `a′⁽ʲ⁾ = ∑_{i < f′} p ^ i α′_{i - j}`.

The exponents are permuted by Frobenius: `p a′⁽ʲ⁾ ≡ a′⁽ʲ⁺¹⁾` modulo `p ^ f′ - 1`, and
`a′⁽ʲ⁺ᵏᶠ⁾ = s_τ ^ k a′⁽ʲ⁾`, so multiplication by `q = p ^ f` permutes the `n` exponents `a′⁽ʲ⁾_x`
modulo `p ^ f′ - 1` through `s_τ`. This is why the direct sum of the characters extends from
inertia to the Weil group.

The *orientation* of `(s, μ)` at `j ∈ ℤ / f′` is the permutation
`s′_{or,j} = s₁⁻¹ s₂⁻¹ ⋯ s_{f′-1-j}⁻¹`, with `j` represented in `[0, f′)`; it satisfies
`s′_{or,j+kf} = s_τ ^ k s′_{or,j}`. When `μ - η` lies in the lowest alcove, with
`η = (n - 1, …, 1, 0)`, that is `0 < μ_k a - μ_k b < p` for all `k` and all `a < b` (for a
presentation `(s, λ)` of a type `τ(s, λ + η)`, this says `λ` is `0`-deep), the orientation is the
unique permutation that sorts the exponent vector: `s′_{or,j}⁻¹ a′⁽ʲ⁾` is strictly decreasing,
and no other permutation makes it decreasing. Moreover `s′_{or,-j}⁻¹ α′_j = s_j⁻¹ μ_j`. The
orientation conjugates the Frobenius matrices of Kisin modules with descent data of type
`τ(s, μ)` into their normalized form, and its exponents enter the monodromy equations.

## Main definitions

* `TauCeti.TamePresentation.niveau s`: the niveau `f′ = f r`.
* `TauCeti.TamePresentation.exponentDigit s μ k`: the digit vector `α′_k`.
* `TauCeti.TamePresentation.typeExponent p s μ j`: the exponent vector `a′⁽ʲ⁾`.
* `TauCeti.TamePresentation.orientation s j`: the orientation `s′_{or,j}`.

## Main results

* `TauCeti.TamePresentation.pow_mul_typeExponent_modEq`: `p ^ m a′⁽ʲ⁾ ≡ a′⁽ʲ⁺ᵐ⁾` modulo
  `p ^ f′ - 1`.
* `TauCeti.TamePresentation.typeExponent_add_mul_f`: `a′⁽ʲ⁺ᵏᶠ⁾ = s_τ ^ k a′⁽ʲ⁾`.
* `TauCeti.TamePresentation.typeExponent_zero_const`: for a central weight `μ_j = (b_j, …, b_j)`,
  every entry of `a′⁽⁰⁾` is `(∑_j b_j p ^ j) ∑_{k < r} p ^ (f k)`, `r` the order of `s_τ`; when
  `2 ≤ p ^ f` the geometric sum is `(p ^ f′ - 1) / (p ^ f - 1)`.
* `TauCeti.TamePresentation.orientation_add_mul_f`: `s′_{or,j+kf} = s_τ ^ k s′_{or,j}`.
* `TauCeti.TamePresentation.strictAnti_typeExponent_comp_orientation`: when `μ - η` is in the
  lowest alcove, `s′_{or,j}⁻¹ a′⁽ʲ⁾` is strictly decreasing.
* `TauCeti.TamePresentation.antitone_typeExponent_comp_iff`: when `μ - η` is in the lowest
  alcove, the orientation is the only permutation sorting `a′⁽ʲ⁾` decreasingly.
* `TauCeti.TamePresentation.exponentDigit_orientation_neg`: `s′_{or,-j}⁻¹ α′_j = s_j⁻¹ μ_j`.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL₂*, Invent. Math. 234 (2023), Definition 2.3.1, equations (11)–(13) and
  Remark 2.3.6.
* [LLHL19] D. Le, B. V. Le Hung, B. Levin, *Weight elimination in Serre-type conjectures*,
  Duke Math. J. 168 (2019), Definition 2.2.1.
-/

public section

open Equiv Finset Function

namespace TauCeti.TamePresentation

variable {n f : ℕ}

/-! ### The niveau -/

/-- The *niveau* `f′ = f r` of a tuple `s` of permutations indexed by `ℤ / f`, where `r` is the
order of the permutation `s_τ = s₀ s_{f-1} ⋯ s₁`. -/
noncomputable def niveau (s : ZMod f → Perm (Fin n)) : ℕ := f * orderOf (typePerm s)

theorem niveau_def (s : ZMod f → Perm (Fin n)) : niveau s = f * orderOf (typePerm s) := (rfl)

theorem dvd_niveau (s : ZMod f → Perm (Fin n)) : f ∣ niveau s := dvd_mul_right _ _

instance [NeZero f] (s : ZMod f → Perm (Fin n)) : NeZero (niveau s) :=
  ⟨Nat.mul_ne_zero (NeZero.ne f) (orderOf_pos _).ne'⟩

/-- The partial products `s_k ⋯ s₁` are periodic with period the niveau. -/
theorem partialPerm_add_niveau (s : ZMod f → Perm (Fin n)) (k : ℕ) :
    partialPerm s (k + niveau s) = partialPerm s k := by
  rw [niveau_def, partialPerm_add_mul, pow_orderOf_eq_one, mul_one]

@[simp]
theorem partialPerm_mod_niveau (s : ZMod f → Perm (Fin n)) (k : ℕ) :
    partialPerm s (k % niveau s) = partialPerm s k :=
  Periodic.map_mod_nat (partialPerm_add_niveau s) k

/-- Reading an index modulo `f′` and then modulo `f` is reading it modulo `f`. -/
@[simp]
theorem natCast_mod_niveau (s : ZMod f → Perm (Fin n)) (k : ℕ) :
    ((k % niveau s : ℕ) : ZMod f) = k :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd k (dvd_niveau s))

/-! ### Exponent digits and exponents -/

/-- The digit vector `α′_k = s₁⁻¹ ⋯ s_k⁻¹ μ_k` of a tame presentation `(s, μ)` at an index
`k ∈ ℤ / f′`, `f′` the niveau: its entry at `x` is `μ_k(s_k ⋯ s₁ x)`, with `k` represented in
`[0, f′)` and read modulo `f` in `μ`. -/
noncomputable def exponentDigit (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (k : ZMod (niveau s)) (x : Fin n) : ℤ :=
  μ (k.val : ZMod f) (partialPerm s k.val x)

theorem exponentDigit_def (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (k : ZMod (niveau s)) (x : Fin n) :
    exponentDigit s μ k x = μ (k.val : ZMod f) (partialPerm s k.val x) := (rfl)

@[simp]
theorem exponentDigit_natCast (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (k : ℕ)
    (x : Fin n) : exponentDigit s μ k x = μ k (partialPerm s k x) := by
  rw [exponentDigit_def, ZMod.val_natCast, natCast_mod_niveau, partialPerm_mod_niveau]

/-- Shifting the index of the digits by `i f` moves the argument by `s_τ ^ i`:
`α′_{k + i f} = s_τ⁻ⁱ α′_k`. -/
theorem exponentDigit_add_mul_f (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (k : ZMod (niveau s)) (i : ℕ) (x : Fin n) :
    exponentDigit s μ (k + i * f) x = exponentDigit s μ k ((typePerm s ^ i) x) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [typePerm_def]
  have : NeZero f := ⟨hf⟩
  rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ← Nat.cast_add, exponentDigit_natCast,
    exponentDigit_natCast, mul_comm, partialPerm_add_mul]
  simp

/-- Shifting the index of the digits by `f` moves the argument by `s_τ`:
`α′_{k + f} = s_τ⁻¹ α′_k`. -/
theorem exponentDigit_add_f (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (k : ZMod (niveau s)) (x : Fin n) :
    exponentDigit s μ (k + f) x = exponentDigit s μ k (typePerm s x) := by
  simpa using exponentDigit_add_mul_f s μ k 1 x

/-- If distinct entries of every `μ_j` differ by less than `p`, so do distinct entries of every
digit vector `α′_k`. -/
theorem abs_exponentDigit_sub_lt {p : ℕ} (s : ZMod f → Perm (Fin n)) {μ : ZMod f → Fin n → ℤ}
    (hlt : ∀ j a b, a ≠ b → |μ j a - μ j b| < p) (k : ZMod (niveau s)) {x y : Fin n}
    (hxy : x ≠ y) : |exponentDigit s μ k x - exponentDigit s μ k y| < p :=
  hlt _ _ _ ((partialPerm s k.val).injective.ne hxy)

/-- The exponent vector `a′⁽ʲ⁾ = ∑_{i < f′} p ^ i α′_{i - j}` of a tame presentation `(s, μ)` at
`j ∈ ℤ / f′`, `f′` the niveau. The tame type `τ(s, μ)` is the sum of the Teichmüller lifts of
the characters `ω_{f′} ^ (a′⁽⁰⁾_x)`. -/
noncomputable def typeExponent (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (x : Fin n) : ℤ :=
  ∑ i ∈ range (niveau s), (p : ℤ) ^ i * exponentDigit s μ (i - j) x

theorem typeExponent_def (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (x : Fin n) :
    typeExponent p s μ j x = ∑ i ∈ range (niveau s), (p : ℤ) ^ i * exponentDigit s μ (i - j) x :=
  (rfl)

/-- Multiplication by `p ^ m` shifts the exponents by `m` modulo `p ^ f′ - 1`:
`p ^ m a′⁽ʲ⁾ ≡ a′⁽ʲ⁺ᵐ⁾`. -/
theorem pow_mul_typeExponent_modEq (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (m : ℕ) (x : Fin n) :
    (p : ℤ) ^ m * typeExponent p s μ j x ≡ typeExponent p s μ (j + m) x
      [ZMOD (p : ℤ) ^ niveau s - 1] := by
  let g : ℕ → ℤ := fun k => exponentDigit s μ (k - (j + m)) x
  have hg : ∀ k, g (k + niveau s) = g k := fun k => by simp [g]
  have h := Int.pow_mul_sum_range_add_mul_pow_modEq hg (p : ℤ) m
  simp only [g, Nat.cast_add, add_sub_add_right_eq_sub] at h
  have e : ∀ j' : ZMod (niveau s), typeExponent p s μ j' x =
      ∑ k ∈ range (niveau s), exponentDigit s μ (k - j') x * (p : ℤ) ^ k :=
    fun _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, e]
  exact h

/-- Shifting the index of the exponents by `k f` moves the argument by `s_τ⁻ᵏ`:
`a′⁽ʲ⁺ᵏᶠ⁾ = s_τ ^ k a′⁽ʲ⁾`. -/
theorem typeExponent_add_mul_f (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (k : ℕ) (x : Fin n) :
    typeExponent p s μ (j + k * f) x = typeExponent p s μ j ((typePerm s ^ k)⁻¹ x) := by
  simp only [typeExponent_def]
  refine sum_congr rfl fun i _ => ?_
  have h := exponentDigit_add_mul_f s μ (i - (j + k * f)) k ((typePerm s ^ k)⁻¹ x)
  simp only [sub_add_eq_sub_sub, sub_add_cancel, Perm.coe_inv, Equiv.apply_symm_apply] at h
  rw [Perm.coe_inv, h, sub_sub]

/-- Shifting the index of the exponents by `f` moves the argument by `s_τ⁻¹`:
`a′⁽ʲ⁺ᶠ⁾ = s_τ a′⁽ʲ⁾`. Together with `pow_mul_typeExponent_modEq`, multiplication by `p ^ f`
permutes the entries of `a′⁽ʲ⁾` modulo `p ^ f′ - 1` through `s_τ`. -/
theorem typeExponent_add_f (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (x : Fin n) :
    typeExponent p s μ (j + f) x = typeExponent p s μ j ((typePerm s)⁻¹ x) := by
  simpa using typeExponent_add_mul_f p s μ j 1 x

/-- The exponent vectors are additive in the weight. -/
theorem typeExponent_add (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ ν : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (x : Fin n) :
    typeExponent p s (μ + ν) j x = typeExponent p s μ j x + typeExponent p s ν j x := by
  simp only [typeExponent_def, exponentDigit_def, Pi.add_apply, mul_add, sum_add_distrib]

/-- The exponent vector `a′⁽⁰⁾` of a central weight `μ_j = (b_j, …, b_j)` is the constant
`c ∑_{k < r} p ^ (f k)`, with `c = ∑_{j < f} b_j p ^ j` and `r` the order of `s_τ`. When
`2 ≤ p ^ f`, the geometric sum is `(p ^ f′ - 1) / (p ^ f - 1)`. -/
theorem typeExponent_zero_const (p : ℕ) (s : ZMod f → Perm (Fin n)) (b : ZMod f → ℤ)
    (x : Fin n) :
    typeExponent p s (fun j _ => b j) 0 x =
      (∑ i ∈ range f, b i * (p : ℤ) ^ i) *
        ∑ k ∈ range (orderOf (typePerm s)), (p : ℤ) ^ (f * k) := by
  simp only [typeExponent_def, sub_zero, exponentDigit_natCast, niveau_def]
  rw [sum_range_mul_eq_sum_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hb : (((f * k + i : ℕ) : ZMod f)) = i := by simp
  rw [hb, pow_add, pow_mul]
  ring

/-! ### The orientation -/

/-- The *orientation* `s′_{or,j} = s₁⁻¹ s₂⁻¹ ⋯ s_{f′-1-j}⁻¹` of a tuple `s` of permutations at
`j ∈ ℤ / f′`, `f′` the niveau, with `j` represented in `[0, f′)`; the empty product, at
`j = f′ - 1`, is `1`. -/
noncomputable def orientation (s : ZMod f → Perm (Fin n)) (j : ZMod (niveau s)) : Perm (Fin n) :=
  (partialPerm s (-1 - j).val)⁻¹

theorem orientation_def (s : ZMod f → Perm (Fin n)) (j : ZMod (niveau s)) :
    orientation s j = (partialPerm s (-1 - j).val)⁻¹ := (rfl)

@[simp]
theorem orientation_neg_one (s : ZMod f → Perm (Fin n)) : orientation s (-1) = 1 := by
  simp [orientation_def]

/-- The orientation at `f′ - 1 - m` is `s′_{or,-1-m} = s₁⁻¹ ⋯ s_m⁻¹ = (s_m ⋯ s₁)⁻¹`. -/
@[simp]
theorem orientation_neg_one_sub_natCast (s : ZMod f → Perm (Fin n)) (m : ℕ) :
    orientation s (-1 - m) = (partialPerm s m)⁻¹ := by
  simp [orientation_def]

/-- One step of the orientation: `s′_{or,j} = s′_{or,j+1} s_{f′-1-j}⁻¹`, with `f′ - 1 - j`
represented in `[0, f′)` and read modulo `f`. -/
theorem orientation_eq_orientation_add_one_mul [NeZero f] (s : ZMod f → Perm (Fin n))
    (j : ZMod (niveau s)) :
    orientation s j = orientation s (j + 1) * (s ((-1 - j).val : ZMod f))⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -1 - ((m + 1 : ℕ) : ZMod (niveau s)) :=
    ⟨(-1 - j - 1).val, by push_cast [ZMod.natCast_zmod_val]; ring⟩
  have h : -1 - ((m + 1 : ℕ) : ZMod (niveau s)) + 1 = -1 - (m : ZMod (niveau s)) := by
    push_cast
    ring
  rw [h, orientation_neg_one_sub_natCast, orientation_neg_one_sub_natCast, sub_sub_cancel,
    ZMod.val_natCast, natCast_mod_niveau, partialPerm_succ, mul_inv_rev]

/-- `s′_{or,j+kf} = s_τ ^ k s′_{or,j}`. -/
theorem orientation_add_mul_f (s : ZMod f → Perm (Fin n)) (j : ZMod (niveau s)) (k : ℕ) :
    orientation s (j + k * f) = typePerm s ^ k * orientation s j := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [typePerm_def]
  have : NeZero f := ⟨hf⟩
  have h : (-1 - j : ZMod (niveau s)) =
      (((-1 - (j + k * f)).val + f * k : ℕ) : ZMod (niveau s)) := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  rw [orientation_def, orientation_def, h, ZMod.val_natCast]
  simp [partialPerm_add_mul]

/-- `s′_{or,j+f} = s_τ s′_{or,j}`. -/
theorem orientation_add_f (s : ZMod f → Perm (Fin n)) (j : ZMod (niveau s)) :
    orientation s (j + f) = typePerm s * orientation s j := by
  simpa using orientation_add_mul_f s j 1

/-- At the orientation, the top digit of `a′⁽ʲ⁾` is `μ` at the index `f′ - 1 - j`:
`α′_{-1-j}(s′_{or,j} x) = μ_{-1-j}(x)`. -/
private theorem exponentDigit_orientation (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (x : Fin n) :
    exponentDigit s μ (-1 - j) (orientation s j x) = μ ((-1 - j).val : ZMod f) x := by
  rw [exponentDigit_def, orientation_def, Perm.coe_inv, Equiv.apply_symm_apply]

/-- **The orientation sorts the exponents** (BHHMS23, Remark 2.3.6). If
`0 < μ_k a - μ_k b < p` for every `k` and all `a < b`, then `s′_{or,j}⁻¹ a′⁽ʲ⁾`, the vector
`x ↦ a′⁽ʲ⁾(s′_{or,j} x)`, is strictly decreasing. -/
theorem strictAnti_typeExponent_comp_orientation [NeZero f] {p : ℕ} (s : ZMod f → Perm (Fin n))
    {μ : ZMod f → Fin n → ℤ} (hμ : ∀ j a b, a < b → 0 < μ j a - μ j b ∧ μ j a - μ j b < p)
    (j : ZMod (niveau s)) : StrictAnti (typeExponent p s μ j ∘ orientation s j) := by
  -- The top base-`p` digit of `s′_{or,j}⁻¹ a′⁽ʲ⁾` is `μ_{f′-1-j}`, which is strictly decreasing,
  -- and the lower digits of two entries differ by less than `p`.
  intro x y hxy
  obtain ⟨N, hN⟩ : ∃ N, niveau s = N + 1 := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne _)
  -- Split off the top digit, of index `N = f′ - 1`.
  have htop : ((N : ℕ) : ZMod (niveau s)) - j = -1 - j := by
    have : ((N + 1 : ℕ) : ZMod (niveau s)) = 0 := by rw [← hN, ZMod.natCast_self]
    push_cast at this
    linear_combination this
  let c : ℕ → ℤ := fun i => exponentDigit s μ (i - j) (orientation s j y) -
    exponentDigit s μ (i - j) (orientation s j x)
  have hdiff : typeExponent p s μ j (orientation s j y) -
      typeExponent p s μ j (orientation s j x) =
      ∑ k : Fin N, c k * (p : ℤ) ^ (k : ℕ) + (p : ℤ) ^ N * c N := by
    have hr : range (niveau s) = range (N + 1) := by rw [hN]
    rw [typeExponent_def, typeExponent_def, ← sum_sub_distrib, hr, sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun i => c i * (p : ℤ) ^ i)]
    congr 1
    · exact sum_congr rfl fun i _ => by simp only [c]; ring
    · simp only [c]; ring
  -- The top digit difference lies in `(0, p)`, the lower ones in `(-p, p)`.
  have hcN : 0 < -c N := by
    simp only [c, htop, exponentDigit_orientation, neg_sub]
    exact (hμ _ _ _ hxy).1
  have hc : ∀ k : Fin N, |c k| < p := fun k =>
    abs_exponentDigit_sub_lt s (fun _ _ _ => abs_sub_lt_of_lowestAlcove hμ _) _
      ((orientation s j).injective.ne hxy.ne')
  have hrest := Int.abs_sum_mul_pow_le hc
  have hpN : (0 : ℤ) ≤ (p : ℤ) ^ N := by positivity
  have := le_abs_self (∑ k : Fin N, c k * (p : ℤ) ^ (k : ℕ))
  have : (p : ℤ) ^ N ≤ (p : ℤ) ^ N * -c N := le_mul_of_one_le_right hpN (by omega)
  simp only [comp_apply]
  linarith

/-- **Uniqueness of the orientation** (BHHMS23, Remark 2.3.6). If `0 < μ_k a - μ_k b < p` for
every `k` and all `a < b`, then a permutation `σ` sorts `a′⁽ʲ⁾` decreasingly, that is,
`σ⁻¹ a′⁽ʲ⁾ = (x ↦ a′⁽ʲ⁾(σ x))` is antitone, exactly when `σ` is the orientation `s′_{or,j}`. -/
theorem antitone_typeExponent_comp_iff [NeZero f] {p : ℕ} (s : ZMod f → Perm (Fin n))
    {μ : ZMod f → Fin n → ℤ} (hμ : ∀ j a b, a < b → 0 < μ j a - μ j b ∧ μ j a - μ j b < p)
    (j : ZMod (niveau s)) (σ : Perm (Fin n)) :
    Antitone (typeExponent p s μ j ∘ σ) ↔ σ = orientation s j := by
  have h := strictAnti_typeExponent_comp_orientation s hμ j
  refine ⟨fun hσ => ?_, fun hσ => hσ ▸ h.antitone⟩
  have heq := Tuple.unique_antitone hσ h.antitone
  have hinj : Injective (typeExponent p s μ j) :=
    h.injective.of_comp_right (orientation s j).surjective
  exact Equiv.ext fun x => hinj (congrFun heq x)

/-- `s′_{or,-j}⁻¹ α′_j = s_j⁻¹ μ_j` (BHHMS23, equation (13)): the entry of `α′_j` at
`s′_{or,-j} x` is `μ_j(s_j x)`, with `j` represented in `[0, f′)` and read modulo `f`. -/
theorem exponentDigit_orientation_neg [NeZero f] (s : ZMod f → Perm (Fin n))
    (μ : ZMod f → Fin n → ℤ) (j : ZMod (niveau s)) (x : Fin n) :
    exponentDigit s μ j (orientation s (-j) x) =
      μ (j.val : ZMod f) (s (j.val : ZMod f) x) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = ((m + 1 : ℕ) : ZMod (niveau s)) :=
    ⟨(j - 1).val, by simp⟩
  have h : (-1 - -((m + 1 : ℕ) : ZMod (niveau s))) = (m : ZMod (niveau s)) := by
    push_cast
    ring
  rw [orientation_def, h]
  -- Keep the index `m + 1` a single cast, so that `exponentDigit_natCast` applies to it.
  simp [partialPerm_succ, -Nat.cast_add, -ZMod.natCast_val]

end TauCeti.TamePresentation
