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
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Pow
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Algebra.Lie.Weights.Killing
import TauCeti.Algebra.Lie.Weights.Sl2System
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Verma's theorem along a root of height two

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, `H` a splitting Cartan subalgebra, `b` a base of its root system and `ρ` the
Weyl vector. **Verma's theorem** says that if `α` is a positive root and `⟨λ + ρ, α^∨⟩ = n` is a
natural number, then the Verma module `M(λ)` contains a highest weight vector of weight
`s_α · λ = λ - n α`. Since a nonzero map between Verma modules is injective, `M(s_α · λ)` then
embeds in `M(λ)`; that consequence is not formalised here. For a simple root `αᵢ` the vector is
`fᵢ^n · v_λ` (`TauCeti.isHighestWeightVector_pow_toEnd_vermaGenerator`). This file proves the
existence of the highest weight vector for the roots `α = αᵢ + αⱼ` with
`⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1`: the roots of height two of a simply laced root system, which
together with the simple roots are all the positive roots in type `A₂`.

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

So for `n = ⟨λ + ρ, α^∨⟩` the vector `θ(v)`, when nonzero, is a highest weight vector of weight
`λ - n α` (`TauCeti.isHighestWeightVector_shapovalovVector`). In the Verma module, `θ(v_λ)` is
nonzero for nonzero `x` and `y`: under `U(n⁻) ≃ M(λ)` it is the image of an element of `U(n⁻)`
whose term `y^n x^n` has PBW degree `2n` while the other terms have smaller degree. That element
plays the role of the Shapovalov element of `α` (Humphreys, §4.12): an element of `U(n⁻)`,
depending polynomially on `λ`, that takes `v_λ` to a highest weight vector on the hyperplane
`⟨λ + ρ, α^∨⟩ = n`.

## Main definitions

* `TauCeti.shapovalovVector`: the Shapovalov vector `θ(v)`.

## Main results

* `TauCeti.lie_shapovalovVector_eq_zero_of_mem_rootSpace_fst` and
  `TauCeti.lie_shapovalovVector_eq_zero_of_mem_rootSpace_snd`: the root space of `αᵢ` kills `θ(v)`
  when `n = ⟨λ + ρ, α^∨⟩`, and the root space of `αⱼ` kills it for every `n`.
* `TauCeti.isHighestWeightVector_shapovalovVector`: in any module, if `n = ⟨λ + ρ, α^∨⟩`, then
  `θ(v)` is a highest weight vector of weight `λ - n (αᵢ + αⱼ)` when it is nonzero.
* `RootPairing.Base.shapovalovVector_vermaGenerator_ne_zero`: `θ(v_λ)` is nonzero in `M(λ)` for
  nonzero `x` and `y`.
* `TauCeti.isHighestWeightVector_shapovalovVector_vermaGenerator`: so, for nonzero `x` and `y` and
  `n = ⟨λ + ρ, α^∨⟩`, `θ(v_λ)` is a highest weight vector of `M(λ)` of weight `λ - n (αᵢ + αⱼ)`.
* `TauCeti.exists_isHighestWeightVector_dotAction_reflectionPerm`: **Verma's theorem** for
  `α = αᵢ + αⱼ`, in the form of the existence of the highest weight vector: if `⟨λ + ρ, α^∨⟩` is a
  natural number, then `M(λ)` contains a highest weight vector of weight `s_α · λ`.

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

/-- The Shapovalov vector of the zero vector is zero. -/
@[simp]
theorem shapovalovVector_zero_vector (f₁ f₂ : L) (c : R) (n : ℕ) :
    shapovalovVector f₁ f₂ c n (0 : M) = 0 := by
  simp [shapovalovVector]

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

/-- The Shapovalov vector of positive length vanishes when the first operator is zero. -/
@[simp]
theorem shapovalovVector_zero_left (f₂ : L) (c : R) (n : ℕ) (v : M) :
    shapovalovVector 0 f₂ c (n + 1) v = 0 :=
  shapovalovVector_succ_eq_zero (.inl rfl) c n v

/-- The Shapovalov vector of positive length vanishes when the second operator is zero. -/
@[simp]
theorem shapovalovVector_zero_right (f₁ : L) (c : R) (n : ℕ) (v : M) :
    shapovalovVector f₁ 0 c (n + 1) v = 0 :=
  shapovalovVector_succ_eq_zero (.inr rfl) c n v

/-- **Morphisms of Lie modules commute with Shapovalov vectors**: `φ (θ(v)) = θ(φ v)`. -/
@[simp]
theorem _root_.LieModuleHom.map_shapovalovVector {N : Type*} [AddCommGroup N] [Module R N]
    [LieRingModule L N] [LieModule R L N] (φ : M →ₗ⁅R,L⁆ N) (f₁ f₂ : L) (c : R) (n : ℕ)
    (v : M) : φ (shapovalovVector f₁ f₂ c n v) = shapovalovVector f₁ f₂ c n (φ v) := by
  simp only [shapovalovVector, map_sum, map_smul, ← toEnd_pow_apply_map]

/-- The recursion of the coefficients: for `a + k = m`,
`C(m + 1, k + 1) (c + 1)_{k + 1} (k + 1) = C(m + 1, k) (c + 1)_k (a + 1) (c - k + 1)`. -/
private theorem choose_mul_descPochhammer_succ (c : R) {a k m : ℕ} (h : a + k = m) :
    ((m + 1).choose (k + 1) : R) * (descPochhammer R (k + 1)).eval (c + 1) * ((k : R) + 1) =
      ((m + 1).choose k : R) * (descPochhammer R k).eval (c + 1) *
        (((a : R) + 1) * (c - k + 1)) := by
  -- `Nat.choose_succ_right_eq` is stated with `m + 1 - k`, which is `a + 1` here
  have hsub : m + 1 - k = a + 1 := by omega
  have h₁ := Nat.choose_succ_right_eq (m + 1) k
  rw [hsub] at h₁
  have h₂ := congrArg (Nat.cast : ℕ → R) h₁
  push_cast at h₂
  rw [descPochhammer_succ_eval]
  linear_combination (descPochhammer R k).eval (c + 1) * (c + 1 - k) * h₂

/-- **The weight of the Shapovalov vector.** If an element `h` acts on `f₁`, `f₂` and `v` by the
scalars `s₁`, `s₂` and `μ`, then it acts on the Shapovalov vector by `μ + n (s₁ + s₂)`. -/
theorem lie_shapovalovVector_eq_smul {h f₁ f₂ : L} {v : M} {μ s₁ s₂ : R} (c : R)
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

/-- **An element commuting with both operators and killing `v` kills the Shapovalov vector.** -/
theorem lie_shapovalovVector_eq_zero_of_lie_eq_zero {e f₁ f₂ : L} {v : M} (c : R)
    (n : ℕ) (h₁ : ⁅e, f₁⁆ = 0) (h₂ : ⁅e, f₂⁆ = 0) (hv : ⁅e, v⁆ = 0) :
    ⁅e, shapovalovVector f₁ f₂ c n v⁆ = 0 := by
  have hz : ⁅e, ⁅f₁, f₂⁆⁆ = 0 := by rw [leibniz_lie, h₁, h₂, zero_lie, lie_zero, add_zero]
  simp only [shapovalovVector, lie_sum, lie_smul, lie_pow_toEnd_of_lie_eq_zero h₁,
    lie_pow_toEnd_of_lie_eq_zero h₂, lie_pow_toEnd_of_lie_eq_zero hz, hv, map_zero, smul_zero,
    sum_const_zero]

/-- The raising operator of the first root on one term of the Shapovalov vector. -/
private theorem lie_fst_pow_toEnd {e₁ f₁ f₂ h₁ : L} {v : M} {c₁ : R}
    (hef : ⁅e₁, f₁⁆ = h₁) (hhf : ⁅h₁, f₁⁆ = (-2 : R) • f₁) (he₁f₂ : ⁅e₁, f₂⁆ = 0)
    (hhf₂ : ⁅h₁, f₂⁆ = f₂) (hf₂z : ⁅f₂, ⁅f₁, f₂⁆⁆ = 0) (hv : ⁅h₁, v⁆ = c₁ • v)
    (he₁v : ⁅e₁, v⁆ = 0) (a k : ℕ) :
    ⁅e₁, ((toEnd R L M f₂) ^ a) (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ a) v))⁆ =
      ((a : R) * (c₁ - a + 1)) •
          ((toEnd R L M f₂) ^ a)
            (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ (a - 1)) v)) +
        (k : R) • ((toEnd R L M f₂) ^ (a + 1))
          (((toEnd R L M ⁅f₁, f₂⁆) ^ (k - 1)) (((toEnd R L M f₁) ^ a) v)) := by
  -- by the Leibniz rule, `e₁` brackets `⁅f₁, f₂⁆` to `⁅h₁, f₂⁆ = f₂`
  have hez : ⁅e₁, ⁅f₁, f₂⁆⁆ = f₂ := by rw [leibniz_lie, hef, he₁f₂, lie_zero, add_zero, hhf₂]
  rw [pow_succ (toEnd R L M f₂) a, mul_apply_eq_comp, toEnd_apply_apply,
    lie_pow_toEnd_of_lie_eq_zero he₁f₂, lie_pow_toEnd_of_lie_eq hez hf₂z,
    lie_pow_toEnd_of_lie_eq_smul hef hhf hv, he₁v, map_zero, zero_add]
  simp only [map_add, map_smul]

/-- The raising operator of the second root on one term of the Shapovalov vector. -/
private theorem lie_snd_pow_toEnd {e₂ f₁ f₂ h₂ : L} {v : M} {c₂ : R}
    (hef : ⁅e₂, f₂⁆ = h₂) (hhf : ⁅h₂, f₂⁆ = (-2 : R) • f₂) (hhf₁ : ⁅h₂, f₁⁆ = f₁)
    (he₂f₁ : ⁅e₂, f₁⁆ = 0) (hf₁z : ⁅f₁, ⁅f₁, f₂⁆⁆ = 0) (hv : ⁅h₂, v⁆ = c₂ • v)
    (he₂v : ⁅e₂, v⁆ = 0) (a k : ℕ) :
    ⁅e₂, ((toEnd R L M f₂) ^ a) (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ a) v))⁆ =
      ((a : R) * (c₂ - k + 1)) •
          ((toEnd R L M f₂) ^ (a - 1))
            (((toEnd R L M ⁅f₁, f₂⁆) ^ k) (((toEnd R L M f₁) ^ a) v)) -
        (k : R) • ((toEnd R L M f₂) ^ a)
          (((toEnd R L M ⁅f₁, f₂⁆) ^ (k - 1)) (((toEnd R L M f₁) ^ (a + 1)) v)) := by
  -- by the Leibniz rule, `e₂` brackets `⁅f₁, f₂⁆` to `⁅f₁, h₂⁆ = -f₁`
  have hez : ⁅e₂, ⁅f₁, f₂⁆⁆ = -f₁ := by
    rw [leibniz_lie, he₂f₁, zero_lie, zero_add, hef, ← lie_skew, hhf₁]
  -- `f₁` and `⁅f₁, f₂⁆` are eigenvectors of `h₂`, of eigenvalues `1` and `-1`
  have hhf₁' : ⁅h₂, f₁⁆ = (1 : R) • f₁ := by rw [one_smul, hhf₁]
  have hhz : ⁅h₂, ⁅f₁, f₂⁆⁆ = (-1 : R) • ⁅f₁, f₂⁆ := by
    rw [leibniz_lie, hhf₁, hhf, lie_smul]
    module
  have hw := lie_pow_toEnd_eq_smul (lie_pow_toEnd_eq_smul hv hhf₁' a) hhz k
  have hxz : ⁅-f₁, ⁅f₁, f₂⁆⁆ = 0 := by rw [neg_lie, hf₁z, neg_zero]
  rw [pow_succ' (toEnd R L M f₁) a, mul_apply_eq_comp, toEnd_apply_apply,
    lie_pow_toEnd_of_lie_eq_smul hef hhf hw, lie_pow_toEnd_of_lie_eq hez hxz,
    lie_pow_toEnd_of_lie_eq_zero he₂f₁, he₂v, neg_lie, lie_pow_toEnd_of_lie_eq_zero hf₁z]
  simp only [map_zero, zero_add, map_smul, map_neg, smul_neg]
  module

/-- The raising operator of the first root kills the Shapovalov vector when `n = c₁ + c₂ + 2`. -/
private theorem lie_shapovalovVector_eq_zero_fst {e₁ f₁ f₂ h₁ : L} {v : M} {c₁ c₂ : R} {n : ℕ}
    (hef : ⁅e₁, f₁⁆ = h₁) (hhf : ⁅h₁, f₁⁆ = (-2 : R) • f₁) (he₁f₂ : ⁅e₁, f₂⁆ = 0)
    (hhf₂ : ⁅h₁, f₂⁆ = f₂) (hf₂z : ⁅f₂, ⁅f₁, f₂⁆⁆ = 0) (hv : ⁅h₁, v⁆ = c₁ • v)
    (he₁v : ⁅e₁, v⁆ = 0) (hn : (n : R) = c₁ + c₂ + 2) :
    ⁅e₁, shapovalovVector f₁ f₂ c₂ n v⁆ = 0 := by
  rcases n with _ | m
  · simp [he₁v]
  simp only [shapovalovVector, lie_sum, lie_smul,
    lie_fst_pow_toEnd hef hhf he₁f₂ hhf₂ hf₂z hv he₁v, smul_add, sum_add_distrib]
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
    (he₂f₁ : ⁅e₂, f₁⁆ = 0) (hf₁z : ⁅f₁, ⁅f₁, f₂⁆⁆ = 0) (hv : ⁅h₂, v⁆ = c₂ • v)
    (he₂v : ⁅e₂, v⁆ = 0) :
    ⁅e₂, shapovalovVector f₁ f₂ c₂ n v⁆ = 0 := by
  rcases n with _ | m
  · simp [he₂v]
  simp only [shapovalovVector, lie_sum, lie_smul,
    lie_snd_pow_toEnd hef hhf hhf₁ he₂f₁ hf₁z hv he₂v, smul_sub, sum_sub_distrib]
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
  -- the top degree `2m + 2`, written as a successor to peel off the step below it
  have hdeg : m + 1 + (m + 1) = 2 * m + 1 + 1 := by ring
  rw [← UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def, eq_neg_of_add_eq_zero_left h0, hdeg,
    UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
  refine neg_mem (sum_mem fun p hp ↦ Submodule.smul_mem _ _ ?_)
  rw [mem_antidiagonal] at hp
  -- the term `y^a z^(k+1) x^a` with `a + k = m` has degree `2a + k + 1 ≤ 2m + 1`
  have hle : p.1 + (p.2 + 1 + p.1) ≤ 2 * m + 1 := by omega
  refine UniversalEnvelopingAlgebra.pbwFiltration_mono K A hle ?_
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

/-- For distinct simple roots `αᵢ` and `αⱼ` and a nonzero `x` in the root space of `-αᵢ`, each
vector `e` of the root space of `αᵢ` is a multiple of a vector `e₀` there with `⁅e₀, x⁆ = αᵢ^∨`,
and `e₀` commutes with the root space of `-αⱼ`. -/
private theorem exists_lie_eq_coroot_lie_eq_zero {i j : H.root} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) {x y e : L}
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hx0 : x ≠ 0)
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K))
    (he : e ∈ rootSpace H ((i : Weight K H L) : H → K)) :
    ∃ e₀ ∈ rootSpace H ((i : Weight K H L) : H → K),
      ⁅e₀, x⁆ = ((IsKilling.rootSystem H).coroot i : L) ∧ ⁅e₀, y⁆ = 0 ∧ ∃ t : K, t • e₀ = e := by
  obtain ⟨e₀, he₀, hex, ht⟩ :=
    exists_mem_rootSpace_lie_eq_coroot_and_smul_eq hx hx0 he
  refine ⟨e₀, he₀, by rw [hex, IsKilling.rootSystem_coroot_apply], ?_, ht⟩
  exact lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (fun h ↦ hij (congrArg Subtype.val h)) he₀ (by simpa using hy)

variable {lam : Dual K H} {v : M} {i j : H.root} {x y : L}

/-- **The root space of `αᵢ` kills the Shapovalov vector on the hyperplane.** Let `αᵢ` and `αⱼ` be
simple roots with `⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1`, let `x` and `y` be vectors of the root spaces
of `-αᵢ` and `-αⱼ`, and let `v` be a highest weight vector of weight `lam`. If
`n = ⟨lam, αᵢ^∨⟩ + ⟨lam, αⱼ^∨⟩ + 2`, the root space of `αᵢ` kills the Shapovalov vector. -/
theorem lie_shapovalovVector_eq_zero_of_mem_rootSpace_fst
    (hv : IsHighestWeightVector b lam v) (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1)
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) + lam ((IsKilling.rootSystem H).coroot j) + 2 = n)
    {e : L} (he : e ∈ rootSpace H ((i : Weight K H L) : H → K)) :
    ⁅e, shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n v⁆ = 0 := by
  have hpos := support_subset_posRoots (IsKilling.rootSystem H) b hi
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases n with _ | m
    · rw [shapovalovVector_zero]
      exact hv.lie_eq_zero_of_mem_rootSpace hpos he
    · rw [shapovalovVector_zero_left, lie_zero]
  obtain ⟨e₁, he₁, hex, he₁y, t, rfl⟩ := exists_lie_eq_coroot_lie_eq_zero hi hj
    (RootPairing.ne_of_pairing_eq_neg_one hij) hx hx0 hy he
  rw [smul_lie, lie_shapovalovVector_eq_zero_fst hex
    (by simpa [RootPairing.pairing_same] using lie_coroot_eq_smul_of_mem_rootSpace_neg i hx) he₁y
    (by rw [lie_coroot_eq_smul_of_mem_rootSpace_neg i hy, hji, neg_neg, one_smul])
    (by rw [← lie_skew x y, lie_neg, lie_lie_eq_zero_of_pairing_eq_neg_one hj hi hij hy hx,
      neg_zero])
    (hv.lie_eq_smul _) (hv.lie_eq_zero_of_mem_rootSpace hpos he₁)
    (c₂ := lam ((IsKilling.rootSystem H).coroot j)) hn.symm, smul_zero]

/-- **The root space of `αⱼ` kills the Shapovalov vector.** Let `αᵢ` and `αⱼ` be simple roots
with `⟨αᵢ, αⱼ^∨⟩ = ⟨αⱼ, αᵢ^∨⟩ = -1`, let `x` and `y` be vectors of the root spaces of `-αᵢ` and
`-αⱼ`, and let `v` be a highest weight vector of weight `lam`. Then the root space of `αⱼ` kills
the Shapovalov vector of every length. -/
theorem lie_shapovalovVector_eq_zero_of_mem_rootSpace_snd
    (hv : IsHighestWeightVector b lam v) (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hij : (IsKilling.rootSystem H).pairing i j = -1)
    (hji : (IsKilling.rootSystem H).pairing j i = -1)
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) (n : ℕ)
    {e : L} (he : e ∈ rootSpace H ((j : Weight K H L) : H → K)) :
    ⁅e, shapovalovVector x y (lam ((IsKilling.rootSystem H).coroot j)) n v⁆ = 0 := by
  have hpos := support_subset_posRoots (IsKilling.rootSystem H) b hj
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases n with _ | m
    · rw [shapovalovVector_zero]
      exact hv.lie_eq_zero_of_mem_rootSpace hpos he
    · rw [shapovalovVector_zero_right, lie_zero]
  obtain ⟨e₂, he₂, hey, he₂x, t, rfl⟩ := exists_lie_eq_coroot_lie_eq_zero hj hi
    (RootPairing.ne_of_pairing_eq_neg_one hji) hy hy0 hx he
  rw [smul_lie, lie_shapovalovVector_eq_zero_snd hey
    (by simpa [RootPairing.pairing_same] using lie_coroot_eq_smul_of_mem_rootSpace_neg j hy)
    (by rw [lie_coroot_eq_smul_of_mem_rootSpace_neg j hx, hij, neg_neg, one_smul]) he₂x
    (lie_lie_eq_zero_of_pairing_eq_neg_one hi hj hji hx hy) (hv.lie_eq_smul _)
    (hv.lie_eq_zero_of_mem_rootSpace hpos he₂), smul_zero]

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
  refine isHighestWeightVector_of_forall_mem_support hne (fun h ↦ ?_) fun l hl e he ↦ ?_
  · rw [lie_shapovalovVector_eq_smul _ _ (hv.lie_eq_smul h)
      (by rw [← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hx])
      (by rw [← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hy])]
    congr 1
    simp only [Weight.coe_neg, Pi.neg_apply, IsKilling.rootSystem_root_apply, smul_add,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Weight.toLinear_apply,
      nsmul_eq_mul]
    ring
  by_cases hli : l = i
  · subst hli
    exact lie_shapovalovVector_eq_zero_of_mem_rootSpace_fst hv hi hj hij hji hx hy hn he
  by_cases hlj : l = j
  · subst hlj
    exact lie_shapovalovVector_eq_zero_of_mem_rootSpace_snd hv hi hj hij hji hx hy _ he
  exact lie_shapovalovVector_eq_zero_of_lie_eq_zero _ _
    (lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨l, hl⟩) (j := ⟨i, hi⟩)
      (fun h ↦ hli (congrArg Subtype.val h)) he (by simpa using hx))
    (lie_eq_zero_of_mem_rootSpace_of_base b (i := ⟨l, hl⟩) (j := ⟨j, hj⟩)
      (fun h ↦ hlj (congrArg Subtype.val h)) he (by simpa using hy))
    (hv.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots _ b hl) he)

/-! ### Verma modules -/

section Verma

variable (b lam)

/-- **The Shapovalov vector of the canonical generator of a Verma module is nonzero**, for nonzero
`x` and `y` in the negative nilradical: through the freeness `U(n⁻) ≃ M(lam)` it is the image of
an element of `U(n⁻)` whose term `y^n x^n` has PBW degree `2n` while all other terms have smaller
degree. -/
theorem _root_.RootPairing.Base.shapovalovVector_vermaGenerator_ne_zero
    (hx : x ∈ negativeNilradical H b) (hy : y ∈ negativeNilradical H b) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (c : K) (n : ℕ) :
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
    hx hy hn <| b.shapovalovVector_vermaGenerator_ne_zero lam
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
  have hn' : lam ((IsKilling.rootSystem H).coroot i) + lam ((IsKilling.rootSystem H).coroot j) + 2 =
      n := by
    rw [← hn, RootPairing.coroot'_reflectionPerm_of_pairing_eq_neg_one hij, LinearMap.add_apply,
      coroot'_add_weylVector _ b hj, coroot'_add_weylVector _ b hi, rootSystem_coroot'_apply,
      rootSystem_coroot'_apply]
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
    RootPairing.reflection_apply, hn, RootPairing.root_reflectionPerm_of_pairing_eq_neg_one hji,
    ← Nat.cast_smul_eq_nsmul K]
  module

end Verma

end Killing

end TauCeti
