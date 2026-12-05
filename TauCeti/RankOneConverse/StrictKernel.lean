/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Strict and one-sided kernels of a conjugation-symmetric semilocal map

Let `loc₁ : H →ₗ[K] P₁` and `loc₂ : H →ₗ[K] P₂` be two localization maps, with finite
subspaces `F₁ ≤ P₁` and `F₂ ≤ P₂`. The *strict kernel* is `LinearMap.ker (loc₁.prod loc₂)`,
the intersection of the *one-sided kernels* `LinearMap.ker loc₁` and `LinearMap.ker loc₂`
(`LinearMap.ker_prod`), and the *finite Selmer subspace* is the preimage
`(F₁.prod F₂).comap (loc₁.prod loc₂)`.

Suppose a conjugation `c : H →ₗ[K] H` and a linear equivalence `τ : P₁ ≃ₗ[K] P₂` carrying
`F₁` onto `F₂` exchange the two localizations. Skinner's argument shows: if the semilocal
image `LinearMap.range (loc₁.prod loc₂)` has dimension two and the image of the finite Selmer
subspace has dimension one, then the strict kernel and both one-sided kernels coincide. If
moreover the finite Selmer subspace itself has dimension one, all three kernels vanish, so both
localization maps are injective.

In the arithmetic instance `K` is a `p`-adic coefficient field, `H` is the
restricted-ramification cohomology `H¹(G_{E,S}, V)` of a two-dimensional Tate representation
over an imaginary quadratic field `E` in which `p` splits into two complex-conjugate primes,
`loc₁` and `loc₂` are the restrictions to these primes, `F₁` and `F₂` are the Bloch–Kato finite
lines, and `c` is complex conjugation.

## Main results

* `Submodule.finrank_inf_prod_eq_zero_or_eq_two`: a plane spanned by two coordinate-axis
  vectors meets a product subspace in dimension `0` or `2`.
* `LinearMap.ker_eq_ker_of_finrank_map_comap_prod_eq_one`: the two one-sided kernels coincide.
* `LinearMap.ker_prod_eq_ker_left_of_finrank_map_comap_prod_eq_one`: the strict kernel equals
  the one-sided kernel.
* `LinearMap.injective_and_injective_of_finrank_comap_prod_eq_one`: if moreover the finite
  Selmer subspace has dimension one, both localization maps are injective.

That an involutive conjugation `c` with `loc₂ ∘ c = τ ∘ loc₁` carries the one-sided kernel of
`loc₁` onto that of `loc₂` is the case `e₁ = c` of `LinearMap.map_ker_eq_ker_of_comp_eq`.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191
  (2020), Lemma 2.3.2.
-/

public section

open Module

section DivisionRing

variable {K H P₁ P₂ : Type*} [DivisionRing K] [AddCommGroup H] [Module K H]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]

namespace Submodule

/-- If a plane `X ≤ P₁ × P₂` contains the coordinate-axis vectors `(a, 0)` and `(0, b)` with
`a ≠ 0`, `b ≠ 0`, and `a ∈ F₁ ↔ b ∈ F₂`, then `X ⊓ F₁.prod F₂` has dimension `0` or `2`. -/
theorem finrank_inf_prod_eq_zero_or_eq_two {X : Submodule K (P₁ × P₂)} (hX : finrank K X = 2)
    {F₁ : Submodule K P₁} {F₂ : Submodule K P₂} {a : P₁} {b : P₂} (ha : a ≠ 0) (hb : b ≠ 0)
    (haX : (a, 0) ∈ X) (hbX : (0, b) ∈ X) (hab : a ∈ F₁ ↔ b ∈ F₂) :
    finrank K ↥(X ⊓ F₁.prod F₂) = 0 ∨ finrank K ↥(X ⊓ F₁.prod F₂) = 2 := by
  have : FiniteDimensional K X := finite_of_finrank_eq_succ hX
  have hli : LinearIndependent K ![((a, 0) : P₁ × P₂), (0, b)] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_zero,
      smul_eq_zero] at hst
    exact ⟨hst.1.resolve_right ha, hst.2.resolve_right hb⟩
  have hspan : span K {((a, 0) : P₁ × P₂), (0, b)} = X := by
    refine eq_of_le_of_finrank_eq (span_le.mpr (Set.insert_subset haX
      (Set.singleton_subset_iff.mpr hbX))) ?_
    rw [hX, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli, Fintype.card_fin]
  by_cases haF : a ∈ F₁
  · refine .inr ?_
    rw [inf_eq_left.mpr ?_, hX]
    rw [← hspan, span_le]
    exact Set.insert_subset ⟨haF, F₂.zero_mem⟩
      (Set.singleton_subset_iff.mpr ⟨F₁.zero_mem, hab.mp haF⟩)
  · refine .inl ((Submodule.finrank_eq_zero (S := X ⊓ F₁.prod F₂)).mpr ?_)
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨hxX, hxF⟩ := mem_inf.mp hx
    rw [← hspan, mem_span_pair] at hxX
    obtain ⟨s, t, rfl⟩ := hxX
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, mem_prod] at hxF
    have hs : s = 0 := by_contra fun hs ↦ haF (by simpa [hs] using F₁.smul_mem s⁻¹ hxF.1)
    have ht : t = 0 := by_contra fun ht ↦ haF (hab.mpr (by simpa [ht] using F₂.smul_mem t⁻¹ hxF.2))
    simp [hs, ht]

end Submodule

namespace LinearMap

variable {loc₁ : H →ₗ[K] P₁} {loc₂ : H →ₗ[K] P₂} {F₁ : Submodule K P₁} {F₂ : Submodule K P₂}
  {c : H →ₗ[K] H} {τ : P₁ ≃ₗ[K] P₂}

/-- The contradiction behind `ker_eq_ker_of_finrank_map_comap_prod_eq_one`: a nonzero vector
`(a, 0)` of the semilocal image, together with its conjugate `(0, τ a)`, forces the localized
finite Selmer image to have dimension `0` or `2`. -/
private theorem finrank_map_comap_prod_ne_one (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hX : finrank K (range (loc₁.prod loc₂)) = 2) {a : P₁} (ha : a ≠ 0)
    (haX : (a, 0) ∈ range (loc₁.prod loc₂)) (hbX : (0, τ a) ∈ range (loc₁.prod loc₂)) :
    finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) ≠ 1 := by
  have hab : a ∈ F₁ ↔ τ a ∈ F₂ := by simp [← hF, Submodule.mem_map_equiv]
  rw [Submodule.map_comap_eq]
  rcases Submodule.finrank_inf_prod_eq_zero_or_eq_two hX ha
    ((EmbeddingLike.map_ne_zero_iff).mpr ha) haX hbX hab with h | h <;> omega

/-- **Skinner, Lemma 2.3.2, first part.** Let `c` and `τ` exchange the localizations `loc₁`
and `loc₂` and the finite subspaces `F₁` and `F₂`. If the semilocal image has dimension two and
the image of the finite Selmer subspace has dimension one, the two one-sided kernels
coincide. -/
theorem ker_eq_ker_of_finrank_map_comap_prod_eq_one (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hc₁ : ∀ x, loc₁ (c x) = τ.symm (loc₂ x)) (hc₂ : ∀ x, loc₂ (c x) = τ (loc₁ x))
    (hX : finrank K (range (loc₁.prod loc₂)) = 2)
    (hS : finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) = 1) :
    ker loc₁ = ker loc₂ := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · -- `(0, loc₂ x)` and its conjugate `(τ⁻¹ (loc₂ x), 0)` lie in the semilocal image.
    rw [mem_ker] at hx ⊢
    by_contra hb
    refine finrank_map_comap_prod_ne_one hF hX (a := τ.symm (loc₂ x))
      ((EmbeddingLike.map_ne_zero_iff).mpr hb) ⟨c x, ?_⟩ ⟨x, ?_⟩ hS
    · simp [hc₁, hc₂, hx]
    · simp [hx]
  · -- `(loc₁ x, 0)` and its conjugate `(0, τ (loc₁ x))` lie in the semilocal image.
    rw [mem_ker] at hx ⊢
    by_contra ha
    refine finrank_map_comap_prod_ne_one hF hX ha ⟨x, ?_⟩ ⟨c x, ?_⟩ hS
    · simp [hx]
    · simp [hc₁, hc₂, hx]

/-- Under the hypotheses of `ker_eq_ker_of_finrank_map_comap_prod_eq_one`, the strict kernel
coincides with the one-sided kernel of `loc₁`, hence also with that of `loc₂`. -/
theorem ker_prod_eq_ker_left_of_finrank_map_comap_prod_eq_one
    (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hc₁ : ∀ x, loc₁ (c x) = τ.symm (loc₂ x)) (hc₂ : ∀ x, loc₂ (c x) = τ (loc₁ x))
    (hX : finrank K (range (loc₁.prod loc₂)) = 2)
    (hS : finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) = 1) :
    ker (loc₁.prod loc₂) = ker loc₁ := by
  rw [ker_prod, ← ker_eq_ker_of_finrank_map_comap_prod_eq_one hF hc₁ hc₂ hX hS, inf_idem]

/-- **Skinner, Lemma 2.3.2.** Under the hypotheses of
`ker_eq_ker_of_finrank_map_comap_prod_eq_one`, if moreover the finite Selmer subspace has
dimension one, then both localization maps are injective on the whole source. -/
theorem injective_and_injective_of_finrank_comap_prod_eq_one (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hc₁ : ∀ x, loc₁ (c x) = τ.symm (loc₂ x)) (hc₂ : ∀ x, loc₂ (c x) = τ (loc₁ x))
    (hX : finrank K (range (loc₁.prod loc₂)) = 2)
    (hSel : finrank K ((F₁.prod F₂).comap (loc₁.prod loc₂)) = 1)
    (hS : finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) = 1) :
    Function.Injective loc₁ ∧ Function.Injective loc₂ := by
  set Sel := (F₁.prod F₂).comap (loc₁.prod loc₂)
  have : FiniteDimensional K Sel := finite_of_finrank_eq_succ hSel
  -- The strict kernel lies in `Sel`, and rank–nullity on `Sel` makes it zero.
  have hle : ker (loc₁.prod loc₂) ≤ Sel := fun x hx ↦ by simp [Sel, mem_ker.mp hx]
  have : FiniteDimensional K (ker (loc₁.prod loc₂)) := Submodule.finiteDimensional_of_le hle
  have hrn := ((loc₁.prod loc₂).domRestrict Sel).finrank_range_add_finrank_ker
  rw [range_domRestrict, hS, hSel, add_eq_left, ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, Submodule.finrank_eq_zero] at hrn
  have h₁ := ker_prod_eq_ker_left_of_finrank_map_comap_prod_eq_one hF hc₁ hc₂ hX hS
  have h₂ := ker_eq_ker_of_finrank_map_comap_prod_eq_one hF hc₁ hc₂ hX hS
  exact ⟨ker_eq_bot.mp (h₁ ▸ hrn), ker_eq_bot.mp (h₂ ▸ h₁ ▸ hrn)⟩

end LinearMap

end DivisionRing
