/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Twisted roots in a coset of a semidirect product

Let a group `Q` act on a group `N` through `φ : Q →* MulAut N`, and let `σ : Q`. The elements of
`N ⋊[φ] Q` over `σ` are the products `inl a * inr σ`, and the power of `inl a * inr σ` with
exponent the order `d` of `σ` is `inl` of the twisted norm `a * φ σ a * ⋯ * (φ σ)^(d - 1) a`
(`TauCeti.inl_mul_inr_pow`). Conjugation by `inl x`, `x : N`, carries `inl a * inr σ` to
`inl (x * a * (φ σ x)⁻¹) * inr σ` (`TauCeti.inl_mul_inl_mul_inr_mul_inv`), so functions on the
coset of `σ` invariant under conjugation by `N` are the functions of `a : N` invariant under the
twisted conjugation `a ↦ x * a * (φ σ x)⁻¹`.

Write `N^σ` for the subgroup of points of `N` fixed by `φ σ`. A *twisted root function* for `σ`
(`MonoidHom.IsTwistedRoot`) is a map `ρ : N^σ → N`, equivariant under conjugation by elements of
`N` carrying one fixed point to another, whose twisted norm is the identity. Then
`r γ = inl (ρ γ) * inr σ` is, for every `γ : N^σ`, an element over `σ` whose `d`-th power is
`inl γ`, and these roots are compatible with conjugation. This file shows that, for finite `N`,
they parametrize the coset of `σ` up to conjugation by `N`, and that they compute sums over the
coset of functions invariant under conjugation by `N`.

In Shintani descent `N = GL_n(k')` and `Q = Gal(k'/k)` for finite fields `k ⊆ k'`; the points
fixed by `σ` form `GL_n(k₀)`, `k₀` the fixed field of `σ`. A twisted root function exists there
(`TauCeti.exists_isTwistedRoot_glMapMulAut`), and the results below are the properties of the
roots `r γ` and the isometry between functions on the coset of `σ` in `GL_n(k') ⋊ Gal(k'/k)`
invariant under conjugation by `GL_n(k')` and class functions on `GL_n(k₀)`.

## Main results

* `MonoidHom.IsTwistedRoot.inl_mul_inr_pow_orderOf`: `r γ ^ orderOf σ = inl γ` for every
  `γ : N^σ`.
* `MonoidHom.IsTwistedRoot.inl_mul_mul_inv`: if a fixed point `v` conjugates `γ` to `δ`, then
  conjugation by `inl v` carries `r γ` to `r δ`.
* `MonoidHom.IsTwistedRoot.map_eq_self_and_mul_mul_inv_eq`: if `inl x` conjugates `r δ` to
  `r γ`, then `x` is fixed by `φ σ` and conjugates `δ` to `γ`.
* `MonoidHom.IsTwistedRoot.exists_inl_mul_mul_inv_eq`: for finite `N`, every element over `σ` is
  conjugate by an element of `N` to some `r γ`.
* `MonoidHom.restrictMulAut` and `MonoidHom.coe_restrictMulAut`: restrict a group action
  `φ : Q →* MulAut N` to a `φ`-stable subgroup `H ≤ N`.
* `MonoidHom.IsTwistedRoot.restrict`: a twisted root function restricts to a subgroup `H ≤ N`
  carrying an action compatible with `φ σ` whenever `ρ` preserves `H`.
* `MonoidHom.IsTwistedRoot.exists_inl_mul_mul_inv_eq_of_pow_orderOf`: for finite `N`, every element
  over `σ` whose `orderOf σ`-th power is `inl γ` is conjugate by an element of `N` to `r γ`.
* `MonoidHom.IsTwistedRoot.eq_of_pow_orderOf`: for finite `N`, any `N`-conjugation-invariant
  function on `N ⋊[φ] Q` descends on the coset of `σ` to `γ ↦ f (r γ)`.
* `MonoidHom.IsTwistedRoot.card_smul_sum_eq`: for finite `N` and a function `f` on `N` invariant
  under `a ↦ x * a * (φ σ x)⁻¹`, `#N^σ • ∑ a, f a = #N • ∑ γ : N^σ, f (ρ γ)`.
* `MonoidHom.IsTwistedRoot.inv_card_mul_sum_star_mul_eq`: the isometry: for finite `N` and
  functions `Ψ, Ψ'` on the coset of `σ`, invariant under conjugation by `N`, that descend to
  functions `X, X'` on `N^σ`, the normalized pairing `#N⁻¹ * ∑ a, star (Ψ a) * Ψ' a` over the
  coset equals the normalized pairing `#N^σ⁻¹ * ∑ γ, star (X γ) * X' γ` over `N^σ`.

## Provenance

Adapted from `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` of
https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `New.IsRootChoice`,
`New.IsRootChoice.exists_conj_eq_of_map_eq`, `New.IsRootChoice.index_mul_finMean_eq_classInner`,
`New.IsRootChoice.restrict_subgroup`, and `New.IsRootChoice.descendsOnCoset_comp`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
-/

public section

open Finset SemidirectProduct

namespace MonoidHom

variable {N Q : Type*} [Group N] [Group Q]

/-- A **twisted root function** for `σ : Q` acting on `N` through `φ` is a map `ρ` from the
subgroup `N^σ` of points fixed by `φ σ` to `N` such that

* if `x : N` conjugates `γ : N^σ` to `δ : N^σ`, then it conjugates `ρ γ` to `ρ δ`;
* for every `γ : N^σ` the twisted norm `ρ γ * φ σ (ρ γ) * ⋯ * (φ σ)^(d - 1) (ρ γ)`,
  `d = orderOf σ`, is `γ`. -/
structure IsTwistedRoot (φ : Q →* MulAut N) (σ : Q)
    (ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N) : Prop where
  /-- If `x` conjugates the fixed point `γ` to the fixed point `δ`, it conjugates `ρ γ` to
  `ρ δ`. -/
  conj_eq {x : N} {γ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (h : x * γ * x⁻¹ = δ) : ρ δ = x * ρ γ * x⁻¹
  /-- For a fixed point `γ`, the twisted norm of `ρ γ` over the order of `σ` is `γ`. -/
  twistedNorm_eq (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    (φ σ).toMonoidHom.twistedNorm (orderOf σ) (ρ γ) = γ

/-- Restrict a group action `φ : Q →* MulAut N` to a `φ`-stable subgroup `H ≤ N`. -/
def restrictMulAut (φ : Q →* MulAut N) (H : Subgroup N)
    (hH : ∀ (q : Q) {x : N}, x ∈ H → φ q x ∈ H) : Q →* MulAut H where
  toFun q :=
    { toFun x := ⟨φ q x, hH q x.property⟩
      invFun x := ⟨(φ q)⁻¹ x, by
        have hinv : (φ q)⁻¹ x = φ q⁻¹ x := by simp
        rw [hinv]
        exact hH q⁻¹ x.property⟩
      left_inv x := Subtype.ext ((φ q).symm_apply_apply x)
      right_inv x := Subtype.ext ((φ q).apply_symm_apply x)
      map_mul' x y := Subtype.ext ((φ q).map_mul x y) }
  map_one' := by ext x; exact congrArg (· x.val) (map_one φ)
  map_mul' q₁ q₂ := by ext x; simp

/-- Evaluating `MonoidHom.restrictMulAut` agrees with `φ` on the underlying group `N`. -/
@[simp]
theorem coe_restrictMulAut (φ : Q →* MulAut N) (H : Subgroup N)
    (hH : ∀ (q : Q) {x : N}, x ∈ H → φ q x ∈ H) (q : Q) (x : H) :
    (φ.restrictMulAut H hH q x : N) = φ q x :=
  (rfl)

namespace IsTwistedRoot

variable {φ : Q →* MulAut N} {σ : Q} {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N}

/-- For a fixed point `γ`, the root `inl (ρ γ) * inr σ` is an `orderOf σ`-th root of `inl γ`. -/
theorem inl_mul_inr_pow_orderOf (h : φ.IsTwistedRoot σ ρ)
    (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ : N ⋊[φ] Q) ^ orderOf σ =
      SemidirectProduct.inl (γ : N) := by
  rw [TauCeti.inl_mul_inr_pow, h.twistedNorm_eq, pow_orderOf_eq_one, map_one, mul_one]

/-- If a point `v` fixed by `φ σ` conjugates the fixed point `γ` to `δ`, then conjugation by
`inl v` carries the root of `γ` to the root of `δ`. -/
theorem inl_mul_mul_inv (h : φ.IsTwistedRoot σ ρ) {v : N}
    {γ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom} (hv : φ σ v = v) (hγδ : v * γ * v⁻¹ = δ) :
    SemidirectProduct.inl v * (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
      (SemidirectProduct.inl v)⁻¹ =
      (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ : N ⋊[φ] Q) := by
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv, hv, h.conj_eq hγδ]

/-- If conjugation by `inl x` carries the root of `δ` to the root of `γ`, for fixed points `γ, δ`,
then `x` is fixed by `φ σ` and `x * δ * x⁻¹ = γ`. -/
theorem map_eq_self_and_mul_mul_inv_eq (h : φ.IsTwistedRoot σ ρ) {x : N}
    {γ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hx : SemidirectProduct.inl x * (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ) *
      (SemidirectProduct.inl x)⁻¹ =
        (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ : N ⋊[φ] Q)) :
    φ σ x = x ∧ x * δ * x⁻¹ = γ := by
  have hconj : x * δ * x⁻¹ = γ := by
    refine SemidirectProduct.inl_injective (φ := φ) ?_
    calc SemidirectProduct.inl (x * δ * x⁻¹)
        = SemidirectProduct.inl x * SemidirectProduct.inl (δ : N) *
          (SemidirectProduct.inl x)⁻¹ := by
          simp only [map_mul, map_inv]
      _ = (SemidirectProduct.inl x * (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ) *
          (SemidirectProduct.inl x)⁻¹) ^ orderOf σ := by
        rw [conj_pow, h.inl_mul_inr_pow_orderOf]
      _ = SemidirectProduct.inl (γ : N) := by rw [hx, h.inl_mul_inr_pow_orderOf]
  refine ⟨?_, hconj⟩
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv, h.conj_eq hconj] at hx
  exact inv_injective (mul_left_cancel (SemidirectProduct.inl_injective (mul_right_cancel hx)))

/-- If `x` and `x₀` twist the roots of the fixed points `γ` and `γ₀` to the same element,
`x * ρ γ * (φ σ x)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹`, then `x⁻¹ * x₀` is fixed by `φ σ` and conjugates
`γ₀` to `γ`. -/
private theorem inv_mul_of_twist_eq (h : φ.IsTwistedRoot σ ρ) {x x₀ : N}
    {γ γ₀ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hP : x * ρ γ * (φ σ x)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹) :
    φ σ (x⁻¹ * x₀) = x⁻¹ * x₀ ∧ x⁻¹ * x₀ * γ₀ * (x⁻¹ * x₀)⁻¹ = γ := by
  refine h.map_eq_self_and_mul_mul_inv_eq ?_
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv]
  congr 2
  rw [map_mul, map_inv]
  calc x⁻¹ * x₀ * ρ γ₀ * ((φ σ x)⁻¹ * φ σ x₀)⁻¹
      = x⁻¹ * (x₀ * ρ γ₀ * (φ σ x₀)⁻¹) * φ σ x := by group
    _ = ρ γ := by rw [← hP]; group

section Finite

variable [Fintype N] [Fintype (TauCeti.fixedSubgroup (φ σ).toMonoidHom)]

/-- The fibres of `(x, γ) ↦ x * ρ γ * (φ σ x)⁻¹` on `N × N^σ` over its image have `#N^σ` elements:
the fibre through `(x₀, γ₀)` consists of the `(x₀ * v⁻¹, v * γ₀ * v⁻¹)` with `v : N^σ`. -/
private theorem card_filter_twist_eq [DecidableEq N] (h : φ.IsTwistedRoot σ ρ) {b : N}
    (hb : b ∈ univ.image fun t : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom ↦
      t.1 * ρ t.2 * (φ σ t.1)⁻¹) :
    #{t : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom | t.1 * ρ t.2 * (φ σ t.1)⁻¹ = b} =
      Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) := by
  obtain ⟨⟨x₀, γ₀⟩, -, rfl⟩ := mem_image.mp hb
  rw [← card_univ]
  symm
  refine card_bij' (fun v _ ↦ (x₀ * (v : N)⁻¹, v * γ₀ * v⁻¹))
    (fun t ht ↦ ⟨t.1⁻¹ * x₀, (h.inv_mul_of_twist_eq (mem_filter.mp ht).2).1⟩) ?_ ?_ ?_ ?_
  · intro v _
    have hv : φ σ v = v := v.property
    have hρ := h.conj_eq (x := v) (γ := γ₀) (δ := v * γ₀ * v⁻¹)
      (by simp only [Subgroup.coe_mul, Subgroup.coe_inv])
    simp only [mem_filter, mem_univ, true_and, map_mul, map_inv, hv, hρ]
    group
  · intro t _
    exact mem_univ _
  · intro v _
    ext
    simp
  · rintro ⟨x, γ⟩ ht
    refine Prod.ext (by simp) (Subtype.ext ?_)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (h.inv_mul_of_twist_eq (mem_filter.mp ht).2).2

/-- Every element of `N` is `x * ρ γ * (φ σ x)⁻¹` for some `x : N` and `γ : N^σ`. -/
private theorem image_twist_eq_univ [DecidableEq N] (h : φ.IsTwistedRoot σ ρ) :
    (univ.image fun t : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom ↦
      t.1 * ρ t.2 * (φ σ t.1)⁻¹) = univ := by
  have hcard := card_eq_sum_card_image (fun t : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom ↦
    t.1 * ρ t.2 * (φ σ t.1)⁻¹) univ
  rw [sum_congr rfl fun b hb ↦ h.card_filter_twist_eq hb, sum_const, smul_eq_mul, card_univ,
    Fintype.card_prod] at hcard
  exact eq_univ_of_card _ (Nat.eq_of_mul_eq_mul_right Fintype.card_pos hcard).symm

/-- **Sums over the coset of `σ`.** For finite `N` and a function `f` on `N`, invariant under the
twisted conjugation `a ↦ x * a * (φ σ x)⁻¹` (equivalently, `inl a * inr σ ↦ f a` is a function
on the coset of `σ` invariant under conjugation by `inl x`, `x : N`),
`#N^σ • ∑ a, f a = #N • ∑ γ : N^σ, f (ρ γ)`. -/
theorem card_smul_sum_eq (h : φ.IsTwistedRoot σ ρ) {M : Type*} [AddCommMonoid M] (f : N → M)
    (hf : ∀ x a : N, f (x * a * (φ σ x)⁻¹) = f a) :
    Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) • ∑ a, f a =
      Fintype.card N • ∑ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, f (ρ γ) := by
  classical
  set P : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom → N := fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹
  calc Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) • ∑ a, f a
      = ∑ b ∈ univ.image P, #{t | P t = b} • f b := by
        rw [h.image_twist_eq_univ, ← sum_nsmul]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [h.card_filter_twist_eq (h.image_twist_eq_univ ▸ mem_univ b)]
    _ = ∑ t, f (P t) := (sum_comp f P).symm
    _ = Fintype.card N • ∑ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, f (ρ γ) := by
        rw [Fintype.sum_prod_type, ← card_univ, ← sum_const]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun γ _ ↦ hf x (ρ γ)

/-- **Shintani's isometry.** Let `N` be finite with `#N ≠ 0` in `K`, and let `Ψ, Ψ'` be functions
on the coset of `σ`, given as functions of `a ↦ inl a * inr σ` and invariant under conjugation by
`N`, that descend to functions `X, X'` on `N^σ`: whenever `(inl a * inr σ) ^ orderOf σ = inl γ`,
`Ψ a = X γ` and `Ψ' a = X' γ`. Then the normalized pairing of `Ψ` and `Ψ'` over the coset equals
the normalized pairing of `X` and `X'` over `N^σ`. -/
theorem inv_card_mul_sum_star_mul_eq (h : φ.IsTwistedRoot σ ρ) {K : Type*} [DivisionSemiring K]
    [Star K] (hN : (Fintype.card N : K) ≠ 0) (Ψ Ψ' : N → K)
    (X X' : TauCeti.fixedSubgroup (φ σ).toMonoidHom → K)
    (hΨ : ∀ x a : N, Ψ (x * a * (φ σ x)⁻¹) = Ψ a) (hΨ' : ∀ x a : N, Ψ' (x * a * (φ σ x)⁻¹) = Ψ' a)
    (hX : ∀ (a : N) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      (SemidirectProduct.inl a * SemidirectProduct.inr σ : N ⋊[φ] Q) ^ orderOf σ =
        SemidirectProduct.inl (γ : N) → Ψ a = X γ)
    (hX' : ∀ (a : N) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      (SemidirectProduct.inl a * SemidirectProduct.inr σ : N ⋊[φ] Q) ^ orderOf σ =
        SemidirectProduct.inl (γ : N) → Ψ' a = X' γ) :
    (Fintype.card N : K)⁻¹ * ∑ a, star (Ψ a) * Ψ' a =
      (Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K)⁻¹ *
        ∑ γ, star (X γ) * X' γ := by
  have hsum := h.card_smul_sum_eq (fun a ↦ star (Ψ a) * Ψ' a) fun x a ↦ by rw [hΨ, hΨ']
  have hroot (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
      star (Ψ (ρ γ)) * Ψ' (ρ γ) = star (X γ) * X' γ := by
    rw [hX _ _ (h.inl_mul_inr_pow_orderOf γ), hX' _ _ (h.inl_mul_inr_pow_orderOf γ)]
  rw [sum_congr rfl fun γ _ ↦ hroot γ, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hH : (Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K) ≠ 0 := by
    obtain ⟨m, hm⟩ := (TauCeti.fixedSubgroup (φ σ).toMonoidHom).card_subgroup_dvd_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
    exact fun h0 ↦ hN (by rw [hm, Nat.cast_mul, h0, zero_mul])
  have hcomm := (Nat.cast_commute (Fintype.card N) ((Fintype.card
    (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K))).inv_left₀.inv_right₀
  set a : K := (Fintype.card N : K)
  set b : K := (Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K)
  calc a⁻¹ * ∑ x, star (Ψ x) * Ψ' x = a⁻¹ * (b⁻¹ * (b * ∑ x, star (Ψ x) * Ψ' x)) := by
        rw [inv_mul_cancel_left₀ hH]
    _ = b⁻¹ * (a⁻¹ * (a * ∑ γ, star (X γ) * X' γ)) := by
        rw [hsum]
        exact hcomm.left_comm _
    _ = b⁻¹ * ∑ γ, star (X γ) * X' γ := by
        rw [inv_mul_cancel_left₀ hN]

end Finite

/-- For finite `N`, **every element over `σ` is conjugate by an element of `N` to a root**: if
`g.right = σ`, then `inl x * (inl (ρ γ) * inr σ) * (inl x)⁻¹ = g` for some `x : N` and some
`γ : N^σ`. -/
theorem exists_inl_mul_mul_inv_eq [Finite N] (h : φ.IsTwistedRoot σ ρ) (g : N ⋊[φ] Q)
    (hg : g.right = σ) :
    ∃ (x : N) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      SemidirectProduct.inl x * (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
        (SemidirectProduct.inl x)⁻¹ = g := by
  classical
  have := Fintype.ofFinite N
  have := Fintype.ofFinite (TauCeti.fixedSubgroup (φ σ).toMonoidHom)
  obtain ⟨⟨x, γ⟩, -, hxγ⟩ := mem_image.mp (h.image_twist_eq_univ ▸ mem_univ g.left)
  refine ⟨x, γ, ?_⟩
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv, hxγ, ← hg, inl_left_mul_inr_right]

/-- A twisted root function restricts to a subgroup `H ≤ N` with an action `ψ : Q' →* MulAut H`
compatible with `φ σ` at an element `σ' : Q'` of the same order, whenever `ρ` maps `H ∩ N^σ` into
`H`. -/
theorem restrict (h : φ.IsTwistedRoot σ ρ) {Q' : Type*} [Group Q'] {H : Subgroup N}
    {ψ : Q' →* MulAut H} {σ' : Q'} (hord : orderOf σ' = orderOf σ)
    (hact : ∀ x : H, (ψ σ' x : N) = φ σ x)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H) :
    ψ.IsTwistedRoot σ' fun γ : TauCeti.fixedSubgroup (ψ σ').toMonoidHom ↦
      ⟨ρ ⟨(γ : H), TauCeti.mem_fixedSubgroup.2
        ((hact (γ : H)).symm.trans (congrArg Subtype.val γ.property))⟩,
        hρ _ (γ : H).property⟩ where
  conj_eq {x γ δ} hconj := by
    apply Subtype.ext
    exact h.conj_eq (by simpa [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg Subtype.val hconj)
  twistedNorm_eq γ := by
    apply Subtype.ext
    rw [hord]
    exact (H.subtype.map_twistedNorm (τ := (ψ σ').toMonoidHom) (τ' := (φ σ).toMonoidHom)
      (fun x ↦ hact x) _ _).trans (h.twistedNorm_eq _)

/-- For finite `N`, every element `g` over `σ` whose `orderOf σ`-th power is `inl γ` is conjugate
by an element of `N` to the chosen root `inl (ρ γ) * inr σ`. -/
theorem exists_inl_mul_mul_inv_eq_of_pow_orderOf [Finite N] (h : φ.IsTwistedRoot σ ρ)
    (g : N ⋊[φ] Q) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) (hg : g.right = σ)
    (hpow : g ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    ∃ x : N,
      SemidirectProduct.inl x * (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
        (SemidirectProduct.inl x)⁻¹ = g := by
  let C : Subgroup N := Subgroup.centralizer {(γ : N)}
  have hγ_fix : φ σ γ = γ := γ.property
  have hγ_zpow (k : ℤ) : φ (σ ^ k) γ = γ := by
    rw [map_zpow]
    induction k using Int.induction_on with
    | zero => simp
    | succ _ ih => rw [zpow_add_one, MulAut.mul_apply, hγ_fix, ih]
    | pred _ ih =>
      have hinv : (φ σ)⁻¹ γ = γ := (φ σ).symm_apply_eq.2 hγ_fix.symm
      rw [zpow_sub_one, MulAut.mul_apply, hinv, ih]
  have hC_stab : ∀ (q : Subgroup.zpowers σ) {x : N}, x ∈ C → φ q x ∈ C := fun q _ hx ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp q.property
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    simpa only [← hk, hγ_zpow k] using hx.map (φ (σ ^ k))
  let ψ := (φ.comp (Subgroup.zpowers σ).subtype).restrictMulAut C hC_stab
  let σ' : Subgroup.zpowers σ := ⟨σ, Subgroup.mem_zpowers σ⟩
  have hρC : ∀ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (δ : N) ∈ C → ρ δ ∈ C := fun δ hδ ↦ by
    rw [Subgroup.mem_centralizer_singleton_iff] at hδ ⊢
    exact eq_mul_inv_iff_mul_eq.mp (h.conj_eq (x := (γ : N)) (γ := δ) (δ := δ)
      (by rw [hδ.symm.eq, mul_inv_cancel_right]))
  have hgC : g.left ∈ C := by
    have hcomm : g * SemidirectProduct.inl (γ : N) * g⁻¹ = SemidirectProduct.inl (γ : N) := by
      rw [← hpow, ← pow_succ', pow_succ, mul_inv_cancel_right]
    rw [SemidirectProduct.mul_inl_mul_inv, hg, hγ_fix] at hcomm
    exact Subgroup.mem_centralizer_singleton_iff.2
      (mul_inv_eq_iff_eq_mul.mp (SemidirectProduct.inl_injective hcomm))
  obtain ⟨x, δ, hxδ⟩ := (h.restrict (ψ := ψ) (σ' := σ') (Subgroup.orderOf_coe σ').symm
    (fun _ ↦ rfl) hρC).exists_inl_mul_mul_inv_eq
    (SemidirectProduct.inl ⟨g.left, hgC⟩ * SemidirectProduct.inr σ') (by simp)
  let δ' : TauCeti.fixedSubgroup (φ σ).toMonoidHom := ⟨(δ : C), congrArg Subtype.val δ.property⟩
  have hx_eq : SemidirectProduct.inl (x : N) * (SemidirectProduct.inl (ρ δ') *
      SemidirectProduct.inr σ) * (SemidirectProduct.inl (x : N))⁻¹ = g := by
    have hL := congrArg (fun z ↦ (z.left : N)) hxδ
    rw [TauCeti.inl_mul_inl_mul_inr_mul_inv] at hL ⊢
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inl, map_one, mul_one, Subgroup.coe_mul, Subgroup.coe_inv] at hL
    rw [← inl_left_mul_inr_right g, hg]
    exact congrArg (fun a ↦ SemidirectProduct.inl a * SemidirectProduct.inr σ) hL
  have hδ_eq : δ' = γ := Subtype.ext <| by
    have hconj : (x : N) * δ' * (x : N)⁻¹ = γ := SemidirectProduct.inl_injective (φ := φ) <| by
      rw [map_mul, map_mul, map_inv, ← h.inl_mul_inr_pow_orderOf, ← conj_pow, hx_eq, hpow]
    have hxγ := (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm.eq
    exact mul_left_cancel (hxγ ▸ mul_inv_eq_iff_eq_mul.mp hconj)
  rw [hδ_eq] at hx_eq
  exact ⟨x, hx_eq⟩

/-- For finite `N`, any `N`-conjugation-invariant function on `N ⋊[φ] Q` descends on the coset of
`σ` to `γ ↦ f (inl (ρ γ) * inr σ)`. -/
theorem eq_of_pow_orderOf [Finite N] (h : φ.IsTwistedRoot σ ρ) {α : Type*}
    {f : N ⋊[φ] Q → α} (hf : ∀ (x : N) (g : N ⋊[φ] Q),
      f (SemidirectProduct.inl x * g * (SemidirectProduct.inl x)⁻¹) = f g)
    {g : N ⋊[φ] Q} {γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom} (hg : g.right = σ)
    (hpow : g ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    f g = f (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) := by
  obtain ⟨x, rfl⟩ := h.exists_inl_mul_mul_inv_eq_of_pow_orderOf g γ hg hpow
  exact hf x _

end IsTwistedRoot

end MonoidHom
