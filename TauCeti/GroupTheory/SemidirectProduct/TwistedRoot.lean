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
* `MonoidHom.IsTwistedRoot.card_smul_sum_eq`: for finite `N` and a function `f` on `N` invariant
  under `a ↦ x * a * (φ σ x)⁻¹`, `#N^σ • ∑ a, f a = #N • ∑ γ : N^σ, f (ρ γ)`.
* `MonoidHom.IsTwistedRoot.inv_card_mul_sum_star_mul_eq`: the isometry: for finite `N` and
  functions `Ψ, Ψ'` on the coset of `σ`, invariant under conjugation by `N`, that descend to
  functions `X, X'` on `N^σ`, the normalized pairing `#N⁻¹ * ∑ a, star (Ψ a) * Ψ' a` over the
  coset equals the normalized pairing `#N^σ⁻¹ * ∑ γ, star (X γ) * X' γ` over `N^σ`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The statements follow `New.IsRootChoice`, `New.IsRootChoice.exists_conj_eq_of_map_eq` and
  `New.IsRootChoice.index_mul_finMean_eq_classInner` in
  `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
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

end IsTwistedRoot

end MonoidHom
