/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Splitting maps of a split exact sequence

Let `M --f--> N --g--> P` be an exact pair of linear maps. If `f` is injective and `l` is a right
inverse of `g`, then `(x, y) ↦ f x + l y` is a bijection `M × P → N`
(`Function.Exact.bijective_coprod_of_comp_eq_id`). Dually, if `g` is surjective and `l` is a left
inverse of `f`, then `y ↦ (l y, g y)` is a bijection `N → M × P`
(`Function.Exact.bijective_prod_of_comp_eq_id`).

For a submodule `F ⊂ M` and a section `s` of the quotient map `M → M ⧸ F`, the first bijection is
the splitting `F × M ⧸ F ≃ M`, `(x, y) ↦ x + s y` (`Submodule.prodEquivOfSection`).

Both are read off from Mathlib's `Function.Exact.splitSurjectiveEquiv` and
`Function.Exact.splitInjectiveEquiv`, whose underlying linear equivalences are
`LinearEquiv.ofBijective` of these maps (up to `symm`); the lemmas record this once so that callers
do not depend on how those equivalences are built.
-/

public section

namespace Function.Exact

variable {R M N P : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- If `M --f--> N --g--> P` is exact, `f` is injective and `l` is a right inverse of `g`, then
`(x, y) ↦ f x + l y` is a bijection `M × P → N`. -/
theorem bijective_coprod_of_comp_eq_id (h : Exact f g) (hf : Injective f) {l : P →ₗ[R] N}
    (hl : g ∘ₗ l = LinearMap.id) : Bijective (f.coprod l) :=
  -- `f.coprod l` is by definition `f ∘ₗ fst + l ∘ₗ snd`, the map Mathlib inverts.
  (h.splitSurjectiveEquiv hf ⟨l, hl⟩).val.symm.bijective

/-- If `M --f--> N --g--> P` is exact, `g` is surjective and `l` is a left inverse of `f`, then
`y ↦ (l y, g y)` is a bijection `N → M × P`. -/
theorem bijective_prod_of_comp_eq_id (h : Exact f g) (hg : Surjective g) {l : N →ₗ[R] M}
    (hl : l ∘ₗ f = LinearMap.id) : Bijective (l.prod g) :=
  (h.splitInjectiveEquiv hg ⟨l, hl⟩).val.bijective

end Function.Exact

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (F : Submodule R M)
  (s : M ⧸ F →ₗ[R] M) (hs : F.mkQ ∘ₗ s = LinearMap.id)

/-- The splitting `F × M ⧸ F ≃ M`, `(x, y) ↦ x + s y`, given by a section `s` of the quotient map
`M → M ⧸ F`. -/
noncomputable def prodEquivOfSection : (F × (M ⧸ F)) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (F.subtype.coprod s)
    ((LinearMap.exact_subtype_mkQ F).bijective_coprod_of_comp_eq_id F.injective_subtype hs)

@[simp]
theorem prodEquivOfSection_apply (a : F × (M ⧸ F)) :
    F.prodEquivOfSection s hs a = a.1 + s a.2 :=
  (rfl)

@[simp]
theorem prodEquivOfSection_symm_apply_snd (m : M) :
    ((F.prodEquivOfSection s hs).symm m).2 = F.mkQ m := by
  -- Apply `mkQ` to `m = x + s y`: the `F` part `x` vanishes and `mkQ (s y) = y`.
  have hs' (y : M ⧸ F) : Quotient.mk (s y) = y := LinearMap.congr_fun hs y
  simpa [hs', (Quotient.mk_eq_zero F).2 (Subtype.prop _), -LinearEquiv.apply_symm_apply] using
    congrArg F.mkQ ((F.prodEquivOfSection s hs).apply_symm_apply m)

@[simp]
theorem prodEquivOfSection_symm_apply_fst (m : M) :
    (((F.prodEquivOfSection s hs).symm m).1 : M) = m - s (F.mkQ m) := by
  rw [eq_sub_iff_add_eq, ← prodEquivOfSection_symm_apply_snd F s hs,
    ← prodEquivOfSection_apply F s hs,
    LinearEquiv.apply_symm_apply]

end Submodule
