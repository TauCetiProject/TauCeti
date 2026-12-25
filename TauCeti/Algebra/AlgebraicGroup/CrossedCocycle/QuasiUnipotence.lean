/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.ConjugatePow
import TauCeti.Algebra.Group.Semiconj
import TauCeti.GroupTheory.NormalSubgroup.FinitePower

/-!
# Quasi-unipotence of a crossed cocycle at a tame generator

Let a group `Q` act on an affine group of finite type over a field `k`, and let `η : W →* Q`.
Suppose that `σ * τ * σ⁻¹` and `τ ^ N` agree modulo a finite normal subgroup of `W`, with `1 < N`,
and that `η σ` has finite order. Let `c` be a crossed cocycle of `W` with values in a domain. Then
there is a positive power `t` of `τ`, depending on `c`, that acts trivially and has `c t`
unipotent.

## Main results

* `TauCeti.crossedCocycleFunctor.exists_pos_isUnipotentPoint_apply_pow`: this statement.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open WithConv

universe u v w

namespace TauCeti.crossedCocycleFunctor

open _root_.TauCeti.HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  {Q : Type v} [Group Q]
  {W : Type w} [Group W] (η : W →* Q)

/-- Let `σ * τ * σ⁻¹` and `τ ^ N` agree modulo a finite normal subgroup `B`, with `1 < N` and with
`η σ` of finite order, and let `c` be a crossed cocycle with values in a domain. Then there is a
positive power `t` of `τ`, depending on `c`, that acts trivially, satisfies
`σ * t * σ⁻¹ = t ^ N`, and has `c t` unipotent. -/
theorem exists_pos_isUnipotentPoint_apply_pow {K : Type u} [CommRing K] [IsDomain K]
    [Algebra k K] (φ : Q →* MulAut (WithConv (H →ₐ[k] K)))
    (c : CrossedCocycle (φ.comp η)) (B : Subgroup W) [B.Normal] [Finite B] {σ τ : W}
    {N : ℕ} (hN : 1 < N) (hrel : σ * τ * σ⁻¹ / τ ^ N ∈ B) (hσ : IsOfFinOrder (η σ)) :
    ∃ m : ℕ, 0 < m ∧ η (τ ^ m) = 1 ∧ σ * τ ^ m * σ⁻¹ = (τ ^ m) ^ N ∧
      IsUnipotentPoint (k := k) (H := H) (K := K) (c (τ ^ m)) := by
  obtain ⟨d, hd, hσd⟩ := isOfFinOrder_iff_pow_eq_one.1 hσ
  let m₁ := B.quotientPowExponent
  have hm₁ : 0 < m₁ := B.quotientPowExponent_pos
  have h₁ : σ * τ ^ m₁ * σ⁻¹ = (τ ^ m₁) ^ N := B.conj_pow_quotientPowExponent hrel
  have hconj (j : ℕ) : σ * τ ^ (m₁ * j) * σ⁻¹ = (τ ^ (m₁ * j)) ^ N := by
    rw [pow_mul, ← conj_pow, h₁, pow_right_comm]
  have hNd : 1 < N ^ d := Nat.one_lt_pow hd.ne' hN
  let t := τ ^ (m₁ * (N ^ d - 1))
  -- The relation shows that `η (τ ^ m₁)` is equal to its power with exponent `N ^ d`.
  have hηt : η t = 1 := by
    have h2 := congrArg η (pow_mul_mul_inv_pow_of_mul_mul_inv_eq_pow h₁ d)
    simp only [map_mul, map_inv, map_pow, hσd, inv_one, one_mul, mul_one] at h2
    simp only [t, map_pow, pow_mul]
    refine mul_right_cancel (b := η τ ^ m₁) ?_
    rw [pow_sub_one_mul (Nat.ne_of_gt (Nat.zero_lt_of_lt hNd)), one_mul]
    exact h2.symm
  have hαt : (φ.comp η) t = 1 := by rw [MonoidHom.comp_apply, hηt, map_one]
  have hασ : (φ.comp η) (σ ^ d) = 1 := by rw [MonoidHom.comp_apply, map_pow, hσd, map_one]
  have hrel' : c (σ ^ d) * c t * (c (σ ^ d))⁻¹ = c t ^ N ^ d := by
    rw [← c.apply_pow_of_eq_one hαt,
      ← pow_mul_mul_inv_pow_of_mul_mul_inv_eq_pow (hconj _) d,
      ← c.apply_smul_apply_of_eq_one hασ, CrossedCocycle.smul_apply, hαt, MulAut.one_apply]
  obtain ⟨m₂, hm₂, -, hu⟩ := exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow
    (k := k) (H := H) (K := K) (g := c t) (s := c (σ ^ d)) hNd hrel'
  have ht : τ ^ (m₁ * ((N ^ d - 1) * m₂)) = t ^ m₂ := by simp only [t, ← pow_mul, mul_assoc]
  refine ⟨m₁ * ((N ^ d - 1) * m₂), Nat.mul_pos hm₁ (Nat.mul_pos (Nat.sub_pos_of_lt hNd) hm₂),
    by rw [ht, map_pow, hηt, one_pow], hconj _, ?_⟩
  rw [ht, c.apply_pow_of_eq_one hαt]
  exact hu

end TauCeti.crossedCocycleFunctor
