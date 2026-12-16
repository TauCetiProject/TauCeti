/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
-- `Invertible (2 : K)`, which the dot action asks of the coefficient field.
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.RingTheory.Polynomial.Pochhammer
-- Non-public: the remaining imports are used only in proofs.
import TauCeti.Algebra.Lie.Presentation.Serre.Killing
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Pow
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Algebra.Lie.Weights.Sl2System
import TauCeti.Algebra.WordFiltration.Domain

/-!
# Verma's theorem along a root of height two

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, `H` a splitting Cartan subalgebra, `b` a base of its root system and `ρ` the
Weyl vector. **Verma's theorem** says that if `α` is a positive root and `⟨λ + ρ, α^∨⟩ = n` is a
positive integer, then the Verma module `M(λ)` contains a highest weight vector of weight
`s_α · λ = λ - n α`, so that `M(s_α · λ)` embeds in `M(λ)`. For a simple root `αᵢ` the vector is
`fᵢ^n · v_λ` (`TauCeti.isHighestWeightVector_pow_toEnd_vermaGenerator`). This file proves the
theorem for the roots `α = αᵢ + αⱼ` with `⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1`: the roots of height two
of a simply laced root system, which together with the simple roots are all the positive roots in
type `A₂`.

## The Shapovalov vector

For `x` and `y` in the root spaces of `-αᵢ` and `-αⱼ`, a scalar `c` and `n : ℕ`, the
**Shapovalov vector** of a vector `v` is

`θ(v) = ∑_{a + k = n} C(n, k) (c + 1) c ⋯ (c - k + 2) • y^a [x, y]^k x^a · v`

(`TauCeti.shapovalovVector`), where the product of `k` factors is the falling factorial
`descPochhammer`. Let `v` be a highest weight vector of weight `λ` and `c = ⟨λ, αⱼ^∨⟩`.

* The root space of `αⱼ` kills `θ(v)` for every `n`: moving a raising operator of `αⱼ` to the
  right produces two terms from each summand, and the coefficients are chosen so that they cancel
  against those of the neighbouring summands.
* The root space of `αᵢ` kills `θ(v)` when `n = ⟨λ, αᵢ^∨⟩ + ⟨λ, αⱼ^∨⟩ + 2`, which is
  `⟨λ + ρ, α^∨⟩`.
* The other simple root spaces commute with `x` and `y` and kill `v`, and the simple root spaces
  generate the action of all positive root spaces
  (`TauCeti.lie_eq_zero_of_mem_rootSpace_of_forall_mem_support`).

So `θ(v)`, when nonzero, is a highest weight vector of weight `λ - n α`
(`TauCeti.isHighestWeightVector_shapovalovVector`). In the Verma module, `θ(v_λ)` is nonzero:
under `U(n⁻) ≃ M(λ)` it is the image of an element of `U(n⁻)` whose term `y^n x^n` has PBW degree
`2n` while the other terms have smaller degree. That element plays the role of the Shapovalov
element of `α` (Humphreys, §4.12): an element of `U(n⁻)`, depending polynomially on `λ`, that
takes `v_λ` to a highest weight vector on the hyperplane `⟨λ + ρ, α^∨⟩ = n`.

## Main definitions

* `TauCeti.shapovalovVector`: the Shapovalov vector `θ(v)`.

## Main results

* `TauCeti.isHighestWeightVector_of_forall_mem_support`: a nonzero `H`-eigenvector killed by the
  root spaces of the simple roots is a highest weight vector.
* `TauCeti.isHighestWeightVector_shapovalovVector`: in any module, `θ(v)` is a highest weight
  vector of weight `λ - n (αᵢ + αⱼ)` when it is nonzero.
* `TauCeti.shapovalovVector_vermaGenerator_ne_zero`: `θ(v_λ)` is nonzero in `M(λ)` for nonzero
  `x` and `y`.
* `TauCeti.isHighestWeightVector_shapovalovVector_vermaGenerator`: so `θ(v_λ)` is a highest weight
  vector of `M(λ)` of weight `λ - n (αᵢ + αⱼ)`.
* `TauCeti.exists_isHighestWeightVector_dotAction_reflectionPerm`: **Verma's theorem** for
  `α = αᵢ + αⱼ`: if `⟨λ + ρ, α^∨⟩` is a natural number, then `M(λ)` contains a highest weight
  vector of weight `s_α · λ`.

## References

* D.-N. Verma, *Structure of certain induced representations of complex semisimple Lie algebras*,
  Bull. Amer. Math. Soc. 74 (1968), 160--166.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §4.6 and §4.12.
-/

public section

open LieAlgebra LieModule Module Finset

namespace TauCeti

universe u v w

/-! ### The vector -/

section Generic

variable {R : Type*} {L : Type*} {M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **The Shapovalov vector of a pair of lowering operators.** For `f₁ f₂ : L`, a scalar `c`, a
natural number `n` and a vector `v`, this is
`∑_{a + k = n} C(n, k) (c + 1) c ⋯ (c - k + 2) • f₂^a [f₁, f₂]^k f₁^a v`,
where `(c + 1) c ⋯ (c - k + 2)` is the falling factorial `descPochhammer`. -/
noncomputable def shapovalovVector (f₁ f₂ : L) (c : R) (n : ℕ) (v : M) : M :=
  ∑ p ∈ antidiagonal n, ((n.choose p.2 : R) * (descPochhammer R p.2).eval (c + 1)) •
    ((toEnd R L M f₂) ^ p.1) (((toEnd R L M ⁅f₁, f₂⁆) ^ p.2) (((toEnd R L M f₁) ^ p.1) v))

/-- The defining formula of the Shapovalov vector. The definition is sealed, so this is the
equation through which it is unfolded downstream. -/
theorem shapovalovVector_def (f₁ f₂ : L) (c : R) (n : ℕ) (v : M) :
    shapovalovVector f₁ f₂ c n v =
      ∑ p ∈ antidiagonal n, ((n.choose p.2 : R) * (descPochhammer R p.2).eval (c + 1)) •
        ((toEnd R L M f₂) ^ p.1)
          (((toEnd R L M ⁅f₁, f₂⁆) ^ p.2) (((toEnd R L M f₁) ^ p.1) v)) :=
  (rfl)

/-- The Shapovalov vector of length zero is the vector itself. -/
@[simp]
theorem shapovalovVector_zero (f₁ f₂ : L) (c : R) (v : M) : shapovalovVector f₁ f₂ c 0 v = v := by
  simp [shapovalovVector]

/-- The recursion of the coefficients: for `a + k = m`,
`C(m + 1, k + 1) (c + 1)_{k + 1} (k + 1) = C(m + 1, k) (c + 1)_k (a + 1) (c - k + 1)`. -/
private theorem choose_mul_descPochhammer_succ (c : R) {a k m : ℕ} (h : a + k = m) :
    ((m + 1).choose (k + 1) : R) * (descPochhammer R (k + 1)).eval (c + 1) * ((k : R) + 1) =
      ((m + 1).choose k : R) * (descPochhammer R k).eval (c + 1) *
        (((a : R) + 1) * (c - k + 1)) := by
  have h₁ := Nat.choose_succ_right_eq (m + 1) k
  rw [show m + 1 - k = a + 1 by omega] at h₁
  have h₂ := congrArg (Nat.cast : ℕ → R) h₁
  push_cast at h₂
  rw [descPochhammer_succ_eval]
  linear_combination (descPochhammer R k).eval (c + 1) * (c + 1 - k) * h₂

/-- The eigenvalue of the Shapovalov vector under an element acting diagonally on `f₁`, `f₂`
and `v`. -/
private theorem lie_shapovalovVector_eq_smul {h f₁ f₂ : L} {v : M} {μ s₁ s₂ : R} (c : R)
    (n : ℕ) (hv : ⁅h, v⁆ = μ • v) (h₁ : ⁅h, f₁⁆ = s₁ • f₁) (h₂ : ⁅h, f₂⁆ = s₂ • f₂) :
    ⁅h, shapovalovVector f₁ f₂ c n v⁆ = (μ + n * (s₁ + s₂)) • shapovalovVector f₁ f₂ c n v := by
  have hz : ⁅h, ⁅f₁, f₂⁆⁆ = (s₁ + s₂) • ⁅f₁, f₂⁆ := by
    rw [leibniz_lie, h₁, h₂, smul_lie, lie_smul, add_smul]
  simp only [shapovalovVector, lie_sum, lie_smul, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  rw [lie_pow_toEnd_eq_smul (lie_pow_toEnd_eq_smul (lie_pow_toEnd_eq_smul hv h₁ p.1) hz p.2) h₂ p.1,
    smul_comm]
  congr 1
  rw [← hp]
  push_cast
  ring

/-- An element commuting with `f₁` and `f₂` and killing `v` kills the Shapovalov vector. -/
private theorem lie_shapovalovVector_eq_zero_of_lie_eq_zero {e f₁ f₂ : L} {v : M} (c : R)
    (n : ℕ) (h₁ : ⁅e, f₁⁆ = 0) (h₂ : ⁅e, f₂⁆ = 0) (hv : ⁅e, v⁆ = 0) :
    ⁅e, shapovalovVector f₁ f₂ c n v⁆ = 0 := by
  have hz : ⁅e, ⁅f₁, f₂⁆⁆ = 0 := by rw [leibniz_lie, h₁, h₂, zero_lie, lie_zero, add_zero]
  simp only [shapovalovVector, lie_sum, lie_smul, lie_pow_toEnd_of_lie_eq_zero h₁,
    lie_pow_toEnd_of_lie_eq_zero h₂, lie_pow_toEnd_of_lie_eq_zero hz, hv, map_zero, smul_zero,
    sum_const_zero]

/-- The Shapovalov vector of positive length vanishes when one of the two operators is zero. -/
private theorem shapovalovVector_succ_eq_zero {f₁ f₂ : L} (h : f₁ = 0 ∨ f₂ = 0) (c : R) (n : ℕ)
    (v : M) : shapovalovVector f₁ f₂ c (n + 1) v = 0 := by
  have hz : ⁅f₁, f₂⁆ = 0 := by rcases h with rfl | rfl <;> simp
  refine sum_eq_zero fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  rcases p with ⟨_ | a, _ | k⟩
  · simp at hp
  · simp [hz]
  · rcases h with rfl | rfl <;> simp
  · simp [hz]

/-- The raising operator of the first root on one term of the Shapovalov vector. -/
private theorem lie_fst_pow_toEnd {e₁ f₁ f₂ h₁ : L} {v : M} {c₁ : R}
    (hef : ⁅e₁, f₁⁆ = h₁) (hhf : ⁅h₁, f₁⁆ = (-2 : R) • f₁) (he₁f₂ : ⁅e₁, f₂⁆ = 0)
    (hez : ⁅e₁, ⁅f₁, f₂⁆⁆ = f₂) (hf₂z : ⁅f₂, ⁅f₁, f₂⁆⁆ = 0) (hv : ⁅h₁, v⁆ = c₁ • v)
    (he₁v : ⁅e₁, v⁆ = 0) (a k : ℕ) :
    ⁅e₁, ((toEnd R L M f₂) ^ a) (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ a) v))⁆ =
      ((a : R) * (c₁ - a + 1)) •
          ((toEnd R L M f₂) ^ a)
            (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ (a - 1)) v)) +
        (k : R) • ((toEnd R L M f₂) ^ (a + 1))
          (((toEnd R L M ⁅f₁, f₂⁆) ^ (k - 1)) (((toEnd R L M f₁) ^ a) v)) := by
  rw [pow_succ (toEnd R L M f₂) a, mul_apply_eq_comp, toEnd_apply_apply,
    lie_pow_toEnd_of_lie_eq_zero he₁f₂, lie_pow_toEnd_of_lie_eq hez hf₂z,
    lie_pow_toEnd_of_lie_eq_smul hef hhf hv, he₁v, map_zero, zero_add]
  simp only [map_add, map_smul]

/-- The raising operator of the second root on one term of the Shapovalov vector. -/
private theorem lie_snd_pow_toEnd {e₂ f₁ f₂ h₂ : L} {v : M} {c₂ : R}
    (hef : ⁅e₂, f₂⁆ = h₂) (hhf : ⁅h₂, f₂⁆ = (-2 : R) • f₂) (hhf₁ : ⁅h₂, f₁⁆ = f₁)
    (he₂f₁ : ⁅e₂, f₁⁆ = 0) (hez : ⁅e₂, ⁅f₁, f₂⁆⁆ = -f₁) (hf₁z : ⁅f₁, ⁅f₁, f₂⁆⁆ = 0)
    (hv : ⁅h₂, v⁆ = c₂ • v) (he₂v : ⁅e₂, v⁆ = 0) (a k : ℕ) :
    ⁅e₂, ((toEnd R L M f₂) ^ a) (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ a) v))⁆ =
      ((a : R) * (c₂ - k + 1)) •
          ((toEnd R L M f₂) ^ (a - 1))
            (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ a) v)) -
        (k : R) • ((toEnd R L M f₂) ^ a)
          (((toEnd R L M ⁅f₁, f₂⁆) ^ (k - 1)) (((toEnd R L M f₁) ^ (a + 1)) v)) := by
  have hhz : ⁅h₂, ⁅f₁, f₂⁆⁆ = (-1 : R) • ⁅f₁, f₂⁆ := by
    rw [leibniz_lie, hhf₁, hhf, lie_smul]
    module
  have hw := lie_pow_toEnd_eq_smul (lie_pow_toEnd_eq_smul hv
    (show ⁅h₂, f₁⁆ = (1 : R) • f₁ by rw [one_smul, hhf₁]) a) hhz k
  have hxz : ⁅-f₁, ⁅f₁, f₂⁆⁆ = 0 := by rw [neg_lie, hf₁z, neg_zero]
  rw [pow_succ' (toEnd R L M f₁) a, mul_apply_eq_comp, toEnd_apply_apply,
    lie_pow_toEnd_of_lie_eq_smul hef hhf hw, lie_pow_toEnd_of_lie_eq hez hxz,
    lie_pow_toEnd_of_lie_eq_zero he₂f₁, he₂v, neg_lie, lie_pow_toEnd_of_lie_eq_zero hf₁z]
  simp only [map_zero, zero_add, map_smul, map_neg, smul_neg]
  module

/-- The raising operator of the first root kills the Shapovalov vector when `n = c₁ + c₂ + 2`. -/
private theorem lie_shapovalovVector_eq_zero_fst {e₁ f₁ f₂ h₁ : L} {v : M} {c₁ c₂ : R} {n : ℕ}
    (hef : ⁅e₁, f₁⁆ = h₁) (hhf : ⁅h₁, f₁⁆ = (-2 : R) • f₁) (he₁f₂ : ⁅e₁, f₂⁆ = 0)
    (hez : ⁅e₁, ⁅f₁, f₂⁆⁆ = f₂) (hf₂z : ⁅f₂, ⁅f₁, f₂⁆⁆ = 0) (hv : ⁅h₁, v⁆ = c₁ • v)
    (he₁v : ⁅e₁, v⁆ = 0) (hn : (n : R) = c₁ + c₂ + 2) :
    ⁅e₁, shapovalovVector f₁ f₂ c₂ n v⁆ = 0 := by
  rcases n with _ | m
  · simp [he₁v]
  simp only [shapovalovVector, lie_sum, lie_smul, lie_fst_pow_toEnd hef hhf he₁f₂ hez hf₂z hv he₁v,
    smul_add, sum_add_distrib]
  rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, zero_smul, smul_zero, zero_add, Nat.add_sub_cancel,
    ← sum_add_distrib]
  refine sum_eq_zero fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  rw [smul_smul, smul_smul, ← add_smul]
  convert zero_smul R _
  have h₃ := choose_mul_descPochhammer_succ c₂ hp
  have hp' := congrArg (Nat.cast : ℕ → R) hp
  push_cast at hn hp' ⊢
  linear_combination h₃ - ((m + 1).choose p.2 : R) * (descPochhammer R p.2).eval (c₂ + 1) *
    ((p.1 : R) + 1) * (hn + hp')

/-- The raising operator of the second root kills the Shapovalov vector. -/
private theorem lie_shapovalovVector_eq_zero_snd {e₂ f₁ f₂ h₂ : L} {v : M} {c₂ : R} {n : ℕ}
    (hef : ⁅e₂, f₂⁆ = h₂) (hhf : ⁅h₂, f₂⁆ = (-2 : R) • f₂) (hhf₁ : ⁅h₂, f₁⁆ = f₁)
    (he₂f₁ : ⁅e₂, f₁⁆ = 0) (hez : ⁅e₂, ⁅f₁, f₂⁆⁆ = -f₁) (hf₁z : ⁅f₁, ⁅f₁, f₂⁆⁆ = 0)
    (hv : ⁅h₂, v⁆ = c₂ • v) (he₂v : ⁅e₂, v⁆ = 0) :
    ⁅e₂, shapovalovVector f₁ f₂ c₂ n v⁆ = 0 := by
  rcases n with _ | m
  · simp [he₂v]
  simp only [shapovalovVector, lie_sum, lie_smul,
    lie_snd_pow_toEnd hef hhf hhf₁ he₂f₁ hez hf₁z hv he₂v, smul_sub, sum_sub_distrib]
  rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, zero_smul, smul_zero, zero_add, Nat.add_sub_cancel,
    ← sum_sub_distrib]
  refine sum_eq_zero fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  rw [smul_smul, smul_smul, ← sub_smul]
  convert zero_smul R _
  have h₃ := choose_mul_descPochhammer_succ c₂ hp
  push_cast
  linear_combination -h₃

end Generic

/-! ### Leading terms in the enveloping algebra -/

section PBW

variable {K : Type u} [Field K] {A : Type v} [LieRing A] [LieAlgebra K A]

/-- A sum `∑_{a + k = m + 1} g k • y^a z^k x^a` in `U(A)` with `g 0 = 1` and `x`, `y` nonzero is
nonzero: its term `y^(m+1) x^(m+1)` has PBW degree `2m + 2` and the others have smaller degree. -/
private theorem sum_antidiagonal_ne_zero {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (z : A)
    {g : ℕ → K} (hg : g 0 = 1) (m : ℕ) :
    ∑ p ∈ antidiagonal (m + 1), g p.2 • (_root_.UniversalEnvelopingAlgebra.ι K y ^ p.1 *
      (_root_.UniversalEnvelopingAlgebra.ι K z ^ p.2 *
        (_root_.UniversalEnvelopingAlgebra.ι K x ^ p.1 * 1))) ≠ 0 := by
  rw [Nat.sum_antidiagonal_succ']
  simp only [hg, one_smul, pow_zero, one_mul, mul_one]
  intro h0
  have h₁ := UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration K A y (m + 1)
  have h₂ := UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration K A x (m + 1)
  have h₃ := UniversalEnvelopingAlgebra.ι_pow_notMem_pbwFiltrationPrevious (R := K) hy (m + 1)
  have h₄ := UniversalEnvelopingAlgebra.ι_pow_notMem_pbwFiltrationPrevious (R := K) hx (m + 1)
  rw [UniversalEnvelopingAlgebra.pbwFiltration_def] at h₁ h₂
  rw [UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def] at h₃ h₄
  refine Algebra.wordFiltration.mul_notMem_wordFiltrationPrevious _
    (fun _ _ _ _ hx hy ↦ Algebra.wordFiltration.gradedMul_ne_zero_of_noZeroDivisors _ hx hy)
    h₁ h₃ h₂ h₄ ?_
  rw [← UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def, eq_neg_of_add_eq_zero_left h0,
    show m + 1 + (m + 1) = 2 * m + 1 + 1 by ring,
    UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
  refine neg_mem (sum_mem fun p hp ↦ Submodule.smul_mem _ _ ?_)
  rw [mem_antidiagonal] at hp
  refine UniversalEnvelopingAlgebra.pbwFiltration_mono K A
    (show p.1 + (p.2 + 1 + p.1) ≤ 2 * m + 1 by omega) ?_
  exact UniversalEnvelopingAlgebra.mul_mem_pbwFiltration K A
    (UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration K A y p.1)
    (UniversalEnvelopingAlgebra.mul_mem_pbwFiltration K A
      (UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration K A z (p.2 + 1))
      (UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration K A x p.1))

end PBW

/-! ### Root systems -/

section Killing

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {b : (IsKilling.rootSystem H).Base}

/-- **Simple root spaces generate the action of the positive ones.** A vector annihilated by the
root space of every simple root is annihilated by the root space of every positive root. -/
theorem lie_eq_zero_of_mem_rootSpace_of_forall_mem_support {v : M}
    (hv : ∀ i ∈ b.support, ∀ x ∈ rootSpace H ((i : Weight K H L) : H → K), ⁅x, v⁆ = 0)
    {k : H.root} (hk : k ∈ posRoots (IsKilling.rootSystem H) b) :
    ∀ x ∈ rootSpace H ((k : Weight K H L) : H → K), ⁅x, v⁆ = 0 := by
  refine RootPairing.Base.IsPos.induction_on_add (p := fun k : H.root ↦
    ∀ x ∈ rootSpace H ((k : Weight K H L) : H → K), ⁅x, v⁆ = 0)
    ((mem_posRoots _ b k).mp hk) hv fun i j k hijk hi hj x hx ↦ ?_
  have hfun : ⇑(k : Weight K H L) = ⇑(i : Weight K H L) + ⇑(j : Weight K H L) := by
    ext h
    simpa using LinearMap.congr_fun hijk h
  have hne : rootSpace H (⇑(i : Weight K H L) + ⇑(j : Weight K H L)) ≠ ⊥ := by
    rw [← hfun]
    exact (k : Weight K H L).genWeightSpace_ne_bot
  obtain ⟨a, ha, c, hc, hac⟩ := IsKilling.exists_mem_rootSpace_lie_ne_zero
    (H.isNonZero_coe_root i) hne
  have hmem : ⁅a, c⁆ ∈ rootSpace H ((k : Weight K H L) : H → K) := by
    rw [hfun]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace ha hc
  have hspan := IsKilling.toSubmodule_rootSpace_eq_span (k : Weight K H L)
    (H.isNonZero_coe_root k) _ hac hmem
  have hx' : x ∈ (rootSpace H ((k : Weight K H L) : H → K)).toSubmodule := hx
  rw [hspan] at hx'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx'
  rw [smul_lie, lie_lie, hi a ha, hv j hj c hc, lie_zero, lie_zero, sub_zero, smul_zero]

/-- **Simple root spaces suffice.** A nonzero `H`-eigenvector annihilated by the root space of
every simple root is a highest weight vector. -/
theorem isHighestWeightVector_of_forall_mem_support {lam : Dual K H} {v : M} (hv0 : v ≠ 0)
    (hcartan : ∀ x : H, ⁅(x : L), v⁆ = lam x • v)
    (hsimple : ∀ i ∈ b.support, ∀ x ∈ rootSpace H ((i : Weight K H L) : H → K), ⁅x, v⁆ = 0) :
    IsHighestWeightVector b lam v :=
  isHighestWeightVector_of_forall_rootSpace hv0 hcartan fun _ hk ↦
    lie_eq_zero_of_mem_rootSpace_of_forall_mem_support hsimple hk

/-- Every nonzero vector of the root space of `-αᵢ` has a partner in the root space of `αᵢ` whose
bracket with it is the coroot of `αᵢ`. -/
private theorem exists_mem_rootSpace_lie_eq_coroot {i : H.root} {f : L}
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hf0 : f ≠ 0) :
    ∃ e ∈ rootSpace H ((i : Weight K H L) : H → K),
      ⁅e, f⁆ = ((IsKilling.rootSystem H).coroot i : L) := by
  obtain ⟨e, he, hfe⟩ := exists_mem_rootSpace_neg_lie_eq_coroot (H.isNonZero_coe_root i).neg hf hf0
  refine ⟨e, by simpa using he, ?_⟩
  rw [← lie_skew, hfe, IsKilling.coroot_neg, IsKilling.rootSystem_coroot_apply]
  simp

/-- A coroot acts on a vector of the root space of `-αᵢ` through the Cartan integer. -/
private theorem lie_coroot_eq_smul_of_mem_rootSpace_neg {i : H.root} (j : H.root) {x : L}
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) :
    ⁅((IsKilling.rootSystem H).coroot j : L), x⁆ = (-(IsKilling.rootSystem H).pairing i j) • x := by
  rw [← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hx,
    IsKilling.rootSystem_pairing_apply]
  simp

/-- The Serre relation `⁅x, ⁅x, y⁆⁆ = 0` for vectors of the root spaces of `-αᵢ` and `-αⱼ`, when
`⟨αⱼ, αᵢ^∨⟩ = -1`. -/
private theorem lie_lie_eq_zero_of_pairing_eq_neg_one {i j : H.root} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) (hji : (IsKilling.rootSystem H).pairing j i = -1)
    {x y : L} (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) :
    ⁅x, ⁅x, y⁆⁆ = 0 := by
  have hsub : rootSpace H (⇑(-(j : Weight K H L)) - ⇑(-(i : Weight K H L))) = ⊥ := by
    rw [Weight.coe_neg, Weight.coe_neg, neg_sub_neg]
    exact rootSpace_sub_eq_bot_of_base b (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      fun h ↦ hij (congrArg Subtype.val h)
  have h := ad_pow_lie_eq_zero_of_rootSpace_sub_eq_bot hsub (n := -1) ?_ hx hy
  · simpa using h
  · rw [IsKilling.rootSystem_pairing_apply] at hji
    simp [hji]

variable {lam : Dual K H} {v : M} {i j : H.root} {x y : L}

/-- The root space of `αᵢ` annihilates the Shapovalov vector when `n = ⟨lam, αᵢ^∨ + αⱼ^∨⟩ + 2`. -/
private theorem lie_shapovalovVector_eq_zero_of_mem_rootSpace_fst
    (hv : IsHighestWeightVector b lam v) (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1)
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hx0 : x ≠ 0)
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) + lam ((IsKilling.rootSystem H).coroot j) + 2 = n)
    {e : L} (he : e ∈ rootSpace H ((i : Weight K H L) : H → K)) :
    ⁅e, shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n v⁆ = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    norm_num [RootPairing.pairing_same] at hij
  obtain ⟨e₁, he₁, hex⟩ := exists_mem_rootSpace_lie_eq_coroot hx hx0
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    rw [zero_lie, eq_comm, ZeroMemClass.coe_eq_zero] at hex
    exact (IsKilling.rootSystem H).ne_zero' i hex
  obtain ⟨t, rfl⟩ : ∃ t : K, t • e₁ = e := by
    have h₀ := IsKilling.toSubmodule_rootSpace_eq_span (i : Weight K H L)
      (H.isNonZero_coe_root i) e₁ he₁0 he₁
    exact Submodule.mem_span_singleton.mp (h₀ ▸ he)
  have he₁y : ⁅e₁, y⁆ = 0 := lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨i, hi⟩)
    (j := ⟨j, hj⟩) (fun h ↦ hne (congrArg Subtype.val h)) he₁ (by simpa using hy)
  have hyz : ⁅y, ⁅x, y⁆⁆ = 0 := by
    rw [← lie_skew x y, lie_neg, lie_lie_eq_zero_of_pairing_eq_neg_one hj hi hne.symm hij hy hx,
      neg_zero]
  rw [smul_lie, lie_shapovalovVector_eq_zero_fst hex
    (by simpa [RootPairing.pairing_same] using lie_coroot_eq_smul_of_mem_rootSpace_neg i hx) he₁y
    (by rw [leibniz_lie, hex, he₁y, lie_zero, add_zero,
      lie_coroot_eq_smul_of_mem_rootSpace_neg i hy, hji, neg_neg, one_smul]) hyz (hv.lie_eq_smul _)
    (hv.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots _ b hi) he₁)
    (c₂ := lam ((IsKilling.rootSystem H).coroot j)) hn.symm, smul_zero]

/-- The root space of `αⱼ` annihilates the Shapovalov vector. -/
private theorem lie_shapovalovVector_eq_zero_of_mem_rootSpace_snd
    (hv : IsHighestWeightVector b lam v) (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1)
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) (hy0 : y ≠ 0) (n : ℕ)
    {e : L} (he : e ∈ rootSpace H ((j : Weight K H L) : H → K)) :
    ⁅e, shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n v⁆ = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    norm_num [RootPairing.pairing_same] at hij
  obtain ⟨e₂, he₂, hey⟩ := exists_mem_rootSpace_lie_eq_coroot hy hy0
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    rw [zero_lie, eq_comm, ZeroMemClass.coe_eq_zero] at hey
    exact (IsKilling.rootSystem H).ne_zero' j hey
  obtain ⟨t, rfl⟩ : ∃ t : K, t • e₂ = e := by
    have h₀ := IsKilling.toSubmodule_rootSpace_eq_span (j : Weight K H L)
      (H.isNonZero_coe_root j) e₂ he₂0 he₂
    exact Submodule.mem_span_singleton.mp (h₀ ▸ he)
  have he₂x : ⁅e₂, x⁆ = 0 := lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨j, hj⟩)
    (j := ⟨i, hi⟩) (fun h ↦ hne (congrArg Subtype.val h).symm) he₂ (by simpa using hx)
  have hhx : ⁅((IsKilling.rootSystem H).coroot j : L), x⁆ = x := by
    rw [lie_coroot_eq_smul_of_mem_rootSpace_neg j hx, hij, neg_neg, one_smul]
  rw [smul_lie, lie_shapovalovVector_eq_zero_snd hey
    (by simpa [RootPairing.pairing_same] using lie_coroot_eq_smul_of_mem_rootSpace_neg j hy) hhx
    he₂x (by rw [leibniz_lie, he₂x, zero_lie, zero_add, hey, ← lie_skew, hhx])
    (lie_lie_eq_zero_of_pairing_eq_neg_one hi hj hne hji hx hy) (hv.lie_eq_smul _)
    (hv.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots _ b hj) he₂), smul_zero]

/-- **Verma's theorem along `αᵢ + αⱼ`, in any module.** Let `αᵢ` and `αⱼ` be simple roots with
`⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1`, let `x` and `y` be vectors of the root spaces of `-αᵢ` and
`-αⱼ`, and let `v` be a highest weight vector of weight `lam` with
`⟨lam, αᵢ^∨⟩ + ⟨lam, αⱼ^∨⟩ + 2 = n`. Then the Shapovalov vector, when nonzero, is a highest weight
vector of weight `lam - n (αᵢ + αⱼ)`. -/
theorem isHighestWeightVector_shapovalovVector (hv : IsHighestWeightVector b lam v)
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1)
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) + lam ((IsKilling.rootSystem H).coroot j) + 2 = n)
    (hne : shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n v ≠ 0) :
    IsHighestWeightVector b
      (lam - n • ((IsKilling.rootSystem H).root i + (IsKilling.rootSystem H).root j))
      (shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n v) := by
  rcases n with _ | m
  · simpa using hv
  have hx0 : x ≠ 0 := fun h ↦ hne (shapovalovVector_succ_eq_zero (.inl h) _ _ _)
  have hy0 : y ≠ 0 := fun h ↦ hne (shapovalovVector_succ_eq_zero (.inr h) _ _ _)
  refine isHighestWeightVector_of_forall_mem_support hne (fun h ↦ ?_) fun l hl e he ↦ ?_
  · rw [lie_shapovalovVector_eq_smul _ _ (hv.lie_eq_smul h)
      (by rw [← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hx])
      (by rw [← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hy])]
    congr 1
    simp
    ring
  by_cases hli : l = i
  · subst hli
    exact lie_shapovalovVector_eq_zero_of_mem_rootSpace_fst hv hi hj hij hji hx hx0 hy hn he
  by_cases hlj : l = j
  · subst hlj
    exact lie_shapovalovVector_eq_zero_of_mem_rootSpace_snd hv hi hj hij hji hx hy hy0 _ he
  exact lie_shapovalovVector_eq_zero_of_lie_eq_zero _ _
    (lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨l, hl⟩) (j := ⟨i, hi⟩)
      (fun h ↦ hli (congrArg Subtype.val h)) he (by simpa using hx))
    (lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨l, hl⟩) (j := ⟨j, hj⟩)
      (fun h ↦ hlj (congrArg Subtype.val h)) he (by simpa using hy))
    (hv.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots _ b hl) he)

/-! ### Verma modules -/

section Verma

variable (b lam)

/-- `ι(a)^k u ↦ a^k · (u · v_lam)` under the freeness equivalence `U(n⁻) ≃ M(lam)`. -/
private theorem universalEnvelopingEquivVermaModule_ι_pow_mul (a : negativeNilradical H b)
    (k : ℕ) (u : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) :
    universalEnvelopingEquivVermaModule b lam (_root_.UniversalEnvelopingAlgebra.ι K a ^ k * u) =
      ((toEnd K L (VermaModule b lam) a) ^ k) (universalEnvelopingEquivVermaModule b lam u) := by
  rw [universalEnvelopingEquivVermaModule_mul, map_pow, TauCeti.UniversalEnvelopingAlgebra.map_ι,
    LieSubalgebra.coe_incl, ← UniversalEnvelopingAlgebra.representation_cyclicModule_apply,
    map_pow, UniversalEnvelopingAlgebra.representation_ι]

/-- **The Shapovalov vector of the canonical generator of a Verma module is nonzero**, for nonzero
`x` and `y` in the negative nilradical: through the freeness `U(n⁻) ≃ M(lam)` it is the image of
an element of `U(n⁻)` whose term `y^n x^n` has PBW degree `2n` while all other terms have smaller
degree. -/
theorem shapovalovVector_vermaGenerator_ne_zero (hx : x ∈ negativeNilradical H b)
    (hy : y ∈ negativeNilradical H b) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (c : K) (n : ℕ) :
    shapovalovVector x y c n (vermaGenerator b lam) ≠ 0 := by
  rcases n with _ | m
  · simp [vermaGenerator_ne_zero b lam]
  have key : shapovalovVector x y c (m + 1) (vermaGenerator b lam) =
      universalEnvelopingEquivVermaModule b lam (∑ p ∈ antidiagonal (m + 1),
        (((m + 1).choose p.2 : K) * (descPochhammer K p.2).eval (c + 1)) •
          (_root_.UniversalEnvelopingAlgebra.ι K (⟨y, hy⟩ : negativeNilradical H b) ^ p.1 *
            (_root_.UniversalEnvelopingAlgebra.ι K
                ⁅(⟨x, hx⟩ : negativeNilradical H b), ⟨y, hy⟩⁆ ^ p.2 *
              (_root_.UniversalEnvelopingAlgebra.ι K (⟨x, hx⟩ : negativeNilradical H b) ^ p.1 *
                1)))) := by
    rw [shapovalovVector, map_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [LinearMapClass.map_smul_of_tower, universalEnvelopingEquivVermaModule_ι_pow_mul,
      universalEnvelopingEquivVermaModule_ι_pow_mul, universalEnvelopingEquivVermaModule_ι_pow_mul,
      universalEnvelopingEquivVermaModule_one, LieSubalgebra.coe_bracket]
  rw [key, LinearEquiv.map_ne_zero_iff]
  have hx' : (⟨x, hx⟩ : negativeNilradical H b) ≠ 0 := ne_of_apply_ne Subtype.val hx0
  have hy' : (⟨y, hy⟩ : negativeNilradical H b) ≠ 0 := ne_of_apply_ne Subtype.val hy0
  exact sum_antidiagonal_ne_zero hx' hy' _
    (g := fun k ↦ ((m + 1).choose k : K) * (descPochhammer K k).eval (c + 1)) (by simp) m

variable {b lam}

/-- **Verma's theorem along `αᵢ + αⱼ`.** Let `αᵢ` and `αⱼ` be simple roots with
`⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1` and let `n = ⟨lam, αᵢ^∨⟩ + ⟨lam, αⱼ^∨⟩ + 2` be a natural number.
For nonzero `x` and `y` in the root spaces of `-αᵢ` and `-αⱼ`, the Shapovalov vector of the
canonical generator is a highest weight vector of `M(lam)` of weight `lam - n (αᵢ + αⱼ)`. -/
theorem isHighestWeightVector_shapovalovVector_vermaGenerator (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1)
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hx0 : x ≠ 0)
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) (hy0 : y ≠ 0) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) +
      lam ((IsKilling.rootSystem H).coroot j) + 2 = n) :
    IsHighestWeightVector b
      (lam - n • ((IsKilling.rootSystem H).root i + (IsKilling.rootSystem H).root j))
      (shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n (vermaGenerator b lam)) :=
  isHighestWeightVector_shapovalovVector (isHighestWeightVector_vermaGenerator b lam) hi hj hij hji
    hx hy hn <| shapovalovVector_vermaGenerator_ne_zero b lam
      (mem_negativeNilradical_of_mem_rootSpace H b (neg_mem_negRoots_of_mem_posRoots b
        (support_subset_posRoots (IsKilling.rootSystem H) b hi)) hx)
      (mem_negativeNilradical_of_mem_rootSpace H b (neg_mem_negRoots_of_mem_posRoots b
        (support_subset_posRoots (IsKilling.rootSystem H) b hj)) hy) hx0 hy0 _ _

/-- **Verma's theorem for the reflection in `αᵢ + αⱼ`.** Let `αᵢ` and `αⱼ` be simple roots with
`⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1`, so that `α = sᵢ αⱼ = αᵢ + αⱼ` is a root. If
`⟨lam + ρ, α^∨⟩` is a natural number, then `M(lam)` contains a highest weight vector of weight
`s_α · lam`. -/
theorem exists_isHighestWeightVector_dotAction_reflectionPerm (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1) {n : ℕ}
    (hn : (IsKilling.rootSystem H).coroot' ((IsKilling.rootSystem H).reflectionPerm i j)
      (lam + weylVector (IsKilling.rootSystem H) b) = n) :
    ∃ w : VermaModule b lam, IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H)
        ((IsKilling.rootSystem H).reflectionPerm i j)) lam) w := by
  have hcoroot : (IsKilling.rootSystem H).coroot ((IsKilling.rootSystem H).reflectionPerm i j) =
      (IsKilling.rootSystem H).coroot i + (IsKilling.rootSystem H).coroot j := by
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot, hij, neg_one_smul,
      sub_neg_eq_add, add_comm]
  have hroot : (IsKilling.rootSystem H).root ((IsKilling.rootSystem H).reflectionPerm i j) =
      (IsKilling.rootSystem H).root i + (IsKilling.rootSystem H).root j := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, hji, neg_one_smul,
      sub_neg_eq_add, add_comm]
  have hρ : ∀ l ∈ b.support,
      weylVector (IsKilling.rootSystem H) b ((IsKilling.rootSystem H).coroot l) = 1 := fun l hl ↦ by
    rw [← rootSystem_coroot'_apply, coroot'_weylVector _ b hl]
  have hn' : lam ((IsKilling.rootSystem H).coroot i) + lam ((IsKilling.rootSystem H).coroot j) + 2 =
      n := by
    rw [← hn, rootSystem_coroot'_apply, hcoroot, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hρ i hi, hρ j hj]
    ring
  obtain ⟨_, _, x, hxt, _, hx⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i)
  obtain ⟨_, _, y, hyt, _, hy⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root j)
  refine ⟨shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n
    (vermaGenerator b lam), ?_⟩
  convert isHighestWeightVector_shapovalovVector_vermaGenerator hi hj hij hji hx hxt.f_ne_zero hy
    hyt.f_ne_zero hn' using 1
  rw [dotAction_def, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, hn, hroot, ← Nat.cast_smul_eq_nsmul K]
  abel

end Verma

end Killing

end TauCeti
