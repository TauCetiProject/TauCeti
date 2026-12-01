/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Twisted roots in a coset of a semidirect product

Let a group `Q` act on a group `N` through `φ : Q →* MulAut N`, and let `σ : Q`. The elements of
`N ⋊[φ] Q` over `σ` are the products `inl a * inr σ`, and the power of `inl a * inr σ` with
exponent the order `d` of `σ` is `inl` of the twisted norm `a * φ σ a * ⋯ * (φ σ)^(d - 1) a`
(`SemidirectProduct.inl_mul_inr_pow`).

A *twisted root function* for `σ` (`SemidirectProduct.IsTwistedRoot`) is a map `ρ : N → N` that
commutes with conjugation by `N` and whose twisted norm is the identity on the points of `N` fixed
by `φ σ`. Then `r γ = inl (ρ γ) * inr σ` is, for every fixed point `γ`, an element over `σ` whose
`d`-th power is `inl γ`, and these roots are compatible with conjugation by fixed points. This file
shows that they parametrize the coset of `σ` up to conjugation by `N`, and that they compute sums of
class functions over that coset.

In Shintani descent `N = GL_n(k')` and `Q = Gal(k'/k)` for finite fields `k ⊆ k'`; the points
fixed by `σ` form `GL_n(k₀)`, `k₀` the fixed field of `σ`. A twisted root function exists there
(`Matrix.GeneralLinearGroup.exists_isTwistedRoot_mapMulAut`), and the results below are the
properties of the roots `r γ` and the isometry between class functions on the coset of `σ` in
`GL_n(k') ⋊ Gal(k'/k)` and class functions on `GL_n(k₀)`.

## Main results

* `SemidirectProduct.IsTwistedRoot.inl_mul_inr_pow_orderOf`: `r γ ^ orderOf σ = inl γ` for every
  fixed point `γ`.
* `SemidirectProduct.IsTwistedRoot.inl_mul_mul_inv`: conjugation by a fixed point `v` carries
  `r γ` to `r (v * γ * v⁻¹)`.
* `SemidirectProduct.IsTwistedRoot.map_eq_self_and_mul_mul_inv_eq`: if `inl x` conjugates `r δ`
  to `r γ`, then `x` is fixed by `φ σ` and conjugates `δ` to `γ`.
* `SemidirectProduct.IsTwistedRoot.exists_inl_mul_mul_inv_eq`: for finite `N`, every element over
  `σ` is conjugate by an element of `N` to some `r γ`.
* `SemidirectProduct.IsTwistedRoot.card_smul_sum_eq`: for finite `N` and a function `f` invariant
  under conjugation by `N`, `#N^σ • ∑ a, f (inl a * inr σ) = #N • ∑ γ ∈ N^σ, f (r γ)`.
* `SemidirectProduct.IsTwistedRoot.inv_card_mul_sum_star_mul_eq`: the isometry: for class
  functions `Ψ, Ψ'` descending to `X, X'` over the coset of `σ`, the mean of `star Ψ * Ψ'` over the
  coset is the mean of `star X * X'` over the fixed points.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The statements follow `New.IsRootChoice`, `New.IsRootChoice.exists_conj_eq_of_map_eq` and
  `New.IsRootChoice.index_mul_finMean_eq_classInner` in
  `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Finset

namespace SemidirectProduct

variable {N Q : Type*} [Group N] [Group Q]

/-- A **twisted root function** for `σ : Q` acting on `N` through `φ` is a map `ρ : N → N` that
commutes with conjugation by `N`, and such that for every point `γ` fixed by `φ σ` the twisted
norm `ρ γ * φ σ (ρ γ) * ⋯ * (φ σ)^(d - 1) (ρ γ)`, `d = orderOf σ`, is `γ`. -/
structure IsTwistedRoot (φ : Q →* MulAut N) (σ : Q) (ρ : N → N) : Prop where
  /-- `ρ` commutes with conjugation by `N`. -/
  conj_eq (x g : N) : ρ (x * g * x⁻¹) = x * ρ g * x⁻¹
  /-- For a fixed point `γ`, the twisted norm of `ρ γ` over the order of `σ` is `γ`. -/
  twistedNorm_eq {γ : N} (hγ : φ σ γ = γ) :
    (φ σ).toMonoidHom.twistedNorm (orderOf σ) (ρ γ) = γ

namespace IsTwistedRoot

variable {φ : Q →* MulAut N} {σ : Q} {ρ : N → N}

/-- For a fixed point `γ`, the root `inl (ρ γ) * inr σ` is an `orderOf σ`-th root of `inl γ`. -/
theorem inl_mul_inr_pow_orderOf (h : IsTwistedRoot φ σ ρ) {γ : N} (hγ : φ σ γ = γ) :
    (inl (ρ γ) * inr σ : N ⋊[φ] Q) ^ orderOf σ = inl γ := by
  rw [inl_mul_inr_pow, h.twistedNorm_eq hγ, pow_orderOf_eq_one, map_one, mul_one]

/-- Conjugation by a point `v` fixed by `φ σ` carries the root of `γ` to the root of
`v * γ * v⁻¹`. -/
theorem inl_mul_mul_inv (h : IsTwistedRoot φ σ ρ) {v : N} (hv : φ σ v = v) (γ : N) :
    inl v * (inl (ρ γ) * inr σ) * (inl v)⁻¹ = (inl (ρ (v * γ * v⁻¹)) * inr σ : N ⋊[φ] Q) := by
  rw [inl_mul_inl_mul_inr_mul_inv, hv, h.conj_eq]

/-- If conjugation by `inl x` carries the root of `δ` to the root of `γ`, for points `γ, δ` fixed
by `φ σ`, then `x` is fixed by `φ σ` and `x * δ * x⁻¹ = γ`. -/
theorem map_eq_self_and_mul_mul_inv_eq (h : IsTwistedRoot φ σ ρ) {x γ δ : N}
    (hδ : φ σ δ = δ) (hγ : φ σ γ = γ)
    (hx : inl x * (inl (ρ δ) * inr σ) * (inl x)⁻¹ = (inl (ρ γ) * inr σ : N ⋊[φ] Q)) :
    φ σ x = x ∧ x * δ * x⁻¹ = γ := by
  have hconj : x * δ * x⁻¹ = γ := by
    refine inl_injective (φ := φ) ?_
    calc inl (x * δ * x⁻¹) = inl x * inl δ * (inl x)⁻¹ := by simp only [map_mul, map_inv]
      _ = (inl x * (inl (ρ δ) * inr σ) * (inl x)⁻¹) ^ orderOf σ := by
        rw [conj_pow, h.inl_mul_inr_pow_orderOf hδ]
      _ = inl γ := by rw [hx, h.inl_mul_inr_pow_orderOf hγ]
  refine ⟨?_, hconj⟩
  rw [inl_mul_inl_mul_inr_mul_inv, ← hconj, h.conj_eq] at hx
  exact inv_injective (mul_left_cancel (inl_injective (mul_right_cancel hx)))

/-- If `x * ρ γ * (φ σ x)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹` for fixed points `γ, γ₀`, then `x⁻¹ * x₀` is
fixed by `φ σ` and conjugates `γ₀` to `γ`. -/
private theorem inv_mul_of_twist_eq (h : IsTwistedRoot φ σ ρ) {x γ x₀ γ₀ : N}
    (hγ : φ σ γ = γ) (hγ₀ : φ σ γ₀ = γ₀)
    (hP : x * ρ γ * (φ σ x)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹) :
    φ σ (x⁻¹ * x₀) = x⁻¹ * x₀ ∧ x⁻¹ * x₀ * γ₀ * (x⁻¹ * x₀)⁻¹ = γ := by
  refine h.map_eq_self_and_mul_mul_inv_eq hγ₀ hγ ?_
  rw [inl_mul_inl_mul_inr_mul_inv]
  congr 2
  rw [map_mul, map_inv]
  calc x⁻¹ * x₀ * ρ γ₀ * ((φ σ x)⁻¹ * φ σ x₀)⁻¹
      = x⁻¹ * (x₀ * ρ γ₀ * (φ σ x₀)⁻¹) * φ σ x := by group
    _ = ρ γ := by rw [← hP]; group

section Finite

variable [Fintype N] [DecidableEq N]

/-- The fibres of `(x, γ) ↦ x * ρ γ * (φ σ x)⁻¹` on pairs with `γ` fixed have as many elements as
the fixed points: the fibre through `(x₀, γ₀)` consists of the `(x₀ * v⁻¹, v * γ₀ * v⁻¹)` with `v`
fixed. -/
private theorem card_filter_twist_eq (h : IsTwistedRoot φ σ ρ) {x₀ γ₀ : N}
    (hγ₀ : φ σ γ₀ = γ₀) :
    #{t ∈ (univ : Finset N) ×ˢ univ.filter (fun γ ↦ φ σ γ = γ) |
      t.1 * ρ t.2 * (φ σ t.1)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹} = #{γ | φ σ γ = γ} := by
  symm
  refine card_bij' (fun v _ ↦ (x₀ * v⁻¹, v * γ₀ * v⁻¹)) (fun t _ ↦ t.1⁻¹ * x₀) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_filter_univ] at hv
    simp only [mem_filter, mem_product, mem_univ, true_and, map_mul, map_inv, hv, hγ₀,
      h.conj_eq]
    group
  · rintro ⟨x, γ⟩ ht
    simp only [mem_filter, mem_product, mem_univ, true_and] at ht
    exact (mem_filter_univ _).mpr (h.inv_mul_of_twist_eq ht.1 hγ₀ ht.2).1
  · intro v _
    group
  · rintro ⟨x, γ⟩ ht
    simp only [mem_filter, mem_product, mem_univ, true_and] at ht
    exact Prod.ext (by group) (h.inv_mul_of_twist_eq ht.1 hγ₀ ht.2).2

/-- Every element of `N` is `x * ρ γ * (φ σ x)⁻¹` for some `x` and some fixed point `γ`. -/
private theorem image_twist_eq_univ (h : IsTwistedRoot φ σ ρ) :
    ((univ : Finset N) ×ˢ univ.filter (fun γ ↦ φ σ γ = γ)).image
      (fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹) = univ := by
  set s := (univ : Finset N) ×ˢ univ.filter (fun γ ↦ φ σ γ = γ)
  set P : N × N → N := fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹
  have hfib : ∀ b ∈ s.image P, #{t ∈ s | P t = b} = #{γ | φ σ γ = γ} := by
    intro b hb
    obtain ⟨⟨x₀, γ₀⟩, ht₀, rfl⟩ := mem_image.mp hb
    simp only [s, mem_product, mem_filter_univ] at ht₀
    exact h.card_filter_twist_eq ht₀.2
  have hpos : 0 < #{γ | φ σ γ = γ} := card_pos.mpr ⟨1, (mem_filter_univ _).mpr (map_one _)⟩
  have hcard := card_eq_sum_card_image P s
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_product, card_univ] at hcard
  exact eq_univ_of_card _ (Nat.eq_of_mul_eq_mul_right hpos hcard).symm

/-- **Sums over the coset of `σ`.** For finite `N` and a function `f` on `N ⋊[φ] Q` invariant
under conjugation by `N`, `#N^σ • ∑ a, f (inl a * inr σ) = #N • ∑ γ ∈ N^σ, f (inl (ρ γ) * inr σ)`,
where `N^σ` is the set of points fixed by `φ σ`. -/
theorem card_smul_sum_eq (h : IsTwistedRoot φ σ ρ) {M : Type*} [AddCommMonoid M]
    (f : N ⋊[φ] Q → M) (hf : ∀ (x : N) (g : N ⋊[φ] Q), f (inl x * g * (inl x)⁻¹) = f g) :
    #{γ | φ σ γ = γ} • ∑ a, f (inl a * inr σ) =
      Fintype.card N • ∑ γ with φ σ γ = γ, f (inl (ρ γ) * inr σ) := by
  set s := (univ : Finset N) ×ˢ univ.filter (fun γ ↦ φ σ γ = γ)
  set P : N × N → N := fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹
  have hpairs : ∑ t ∈ s, f (inl (P t) * inr σ) =
      Fintype.card N • ∑ γ with φ σ γ = γ, f (inl (ρ γ) * inr σ) := by
    rw [sum_product, ← card_univ, ← sum_const]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun γ _ ↦ ?_
    rw [← hf x (inl (ρ γ) * inr σ), inl_mul_inl_mul_inr_mul_inv]
  have hfibres : ∑ t ∈ s, f (inl (P t) * inr σ) = #{γ | φ σ γ = γ} • ∑ a, f (inl a * inr σ) := by
    rw [sum_comp (fun a ↦ f (inl a * inr σ)) P, h.image_twist_eq_univ, ← sum_nsmul]
    refine sum_congr rfl fun b _ ↦ ?_
    obtain ⟨⟨x₀, γ₀⟩, ht₀, rfl⟩ := mem_image.mp (h.image_twist_eq_univ ▸ mem_univ b)
    simp only [mem_product, mem_filter_univ] at ht₀
    rw [h.card_filter_twist_eq ht₀.2]
  rw [← hfibres, hpairs]

/-- **Shintani's isometry.** Let `N` be finite and let `Ψ, Ψ'` be functions on `N ⋊[φ] Q`, invariant
under conjugation by `N`, that descend over the coset of `σ` to functions `X, X'` on `N`: whenever
`(inl a * inr σ) ^ orderOf σ = inl γ` with `γ` fixed by `φ σ`, `Ψ (inl a * inr σ) = X γ` and
`Ψ' (inl a * inr σ) = X' γ`. Then the mean of `star Ψ * Ψ'` over the coset of `σ` equals the mean
of `star X * X'` over the fixed points of `φ σ`. -/
theorem inv_card_mul_sum_star_mul_eq (h : IsTwistedRoot φ σ ρ) {K : Type*} [DivisionSemiring K]
    [CharZero K] [StarRing K] (Ψ Ψ' : N ⋊[φ] Q → K) (X X' : N → K)
    (hΨ : ∀ (x : N) (g : N ⋊[φ] Q), Ψ (inl x * g * (inl x)⁻¹) = Ψ g)
    (hΨ' : ∀ (x : N) (g : N ⋊[φ] Q), Ψ' (inl x * g * (inl x)⁻¹) = Ψ' g)
    (hX : ∀ a γ : N, φ σ γ = γ → (inl a * inr σ : N ⋊[φ] Q) ^ orderOf σ = inl γ →
      Ψ (inl a * inr σ) = X γ)
    (hX' : ∀ a γ : N, φ σ γ = γ → (inl a * inr σ : N ⋊[φ] Q) ^ orderOf σ = inl γ →
      Ψ' (inl a * inr σ) = X' γ) :
    (Fintype.card N : K)⁻¹ * ∑ a, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) =
      (#{γ | φ σ γ = γ} : K)⁻¹ * ∑ γ with φ σ γ = γ, star (X γ) * X' γ := by
  have hsum := h.card_smul_sum_eq (fun g ↦ star (Ψ g) * Ψ' g) fun x g ↦ by rw [hΨ, hΨ']
  have hroot : ∑ γ with φ σ γ = γ, star (Ψ (inl (ρ γ) * inr σ)) * Ψ' (inl (ρ γ) * inr σ) =
      ∑ γ with φ σ γ = γ, star (X γ) * X' γ := by
    refine sum_congr rfl fun γ hγ ↦ ?_
    rw [mem_filter_univ] at hγ
    rw [hX _ _ hγ (h.inl_mul_inr_pow_orderOf hγ), hX' _ _ hγ (h.inl_mul_inr_pow_orderOf hγ)]
  rw [hroot, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hN : (Fintype.card N : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfix : (#{γ | φ σ γ = γ} : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨1, (mem_filter_univ _).mpr (map_one _)⟩)
  calc (Fintype.card N : K)⁻¹ * ∑ a, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ)
      = (Fintype.card N : K)⁻¹ * ((#{γ | φ σ γ = γ} : K)⁻¹ *
          (#{γ | φ σ γ = γ} * ∑ a, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ))) := by
        rw [inv_mul_cancel_left₀ hfix]
    _ = (#{γ | φ σ γ = γ} : K)⁻¹ * ((Fintype.card N : K)⁻¹ *
          (Fintype.card N * ∑ γ with φ σ γ = γ, star (X γ) * X' γ)) := by
        rw [hsum]
        exact ((Nat.cast_commute _ _).inv_left₀.inv_right₀).left_comm _
    _ = (#{γ | φ σ γ = γ} : K)⁻¹ * ∑ γ with φ σ γ = γ, star (X γ) * X' γ := by
        rw [inv_mul_cancel_left₀ hN]

end Finite

/-- For finite `N`, **every element over `σ` is conjugate by an element of `N` to a root**: if
`g.right = σ`, then `inl x * (inl (ρ γ) * inr σ) * (inl x)⁻¹ = g` for some `x` and some `γ` fixed
by `φ σ`. -/
theorem exists_inl_mul_mul_inv_eq [Finite N] (h : IsTwistedRoot φ σ ρ) (g : N ⋊[φ] Q)
    (hg : g.right = σ) :
    ∃ x γ : N, φ σ γ = γ ∧ inl x * (inl (ρ γ) * inr σ) * (inl x)⁻¹ = g := by
  classical
  have := Fintype.ofFinite N
  obtain ⟨⟨x, γ⟩, ht, hxγ⟩ := mem_image.mp (h.image_twist_eq_univ ▸ mem_univ g.left)
  simp only [mem_product, mem_univ, mem_filter, true_and] at ht
  refine ⟨x, γ, ht, ?_⟩
  rw [inl_mul_inl_mul_inr_mul_inv, hxγ, ← hg, inl_left_mul_inr_right]

end IsTwistedRoot

end SemidirectProduct
