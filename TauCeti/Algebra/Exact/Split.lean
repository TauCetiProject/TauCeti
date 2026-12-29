/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Splitting maps of a split exact sequence

Let `M --f--> N --g--> P` be an exact pair of linear maps. If `f` is injective and `l` is a right
inverse of `g`, then `(x, y) ↦ f x + l y` is a bijection `M × P → N`
(`Function.Exact.bijective_coprod_of_comp_eq_id`), which restricts to `l` on `P`
(`Function.Exact.splitSurjectiveEquiv_symm_inr`). Dually, if `g` is surjective and `l` is a left
inverse of `f`, then `y ↦ (l y, g y)` is a bijection `N → M × P`
(`Function.Exact.bijective_prod_of_comp_eq_id`).

For a submodule `F ⊂ M` and a section `s` of the quotient map `M → M ⧸ F`, the first bijection is
the splitting `F × M ⧸ F ≃ M`, `(x, y) ↦ x + s y` (`Submodule.prodEquivOfSection`).

Conversely, an injective `f` and a right inverse `l` of `g` give the retraction
`Function.Exact.retractionOfSection` of `f`, with `f (r w) = w - l (g w)`; and given a left
inverse `p` of `f`, a right inverse `s` of `g` with `p ∘ s = 0` decomposes `N` as
`w = f (p w) + s (g w)` (`Function.Exact.apply_add_apply_eq_self`), so it is unique
(`Function.Exact.section_eq_of_comp_eq_zero`).

Up to a scalar `r`, retractions of `f` and sections of `g` still correspond: a map `p` with
`p ∘ f = r • id` exists iff a map `s` with `g ∘ s = r • id` exists
(`Function.Exact.exists_comp_eq_smul_id_iff`).

The two bijections are read off from Mathlib's `Function.Exact.splitSurjectiveEquiv` and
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

/-- If `M --f--> N --g--> P` is exact, `f` is injective and `l` is a right inverse of `g`, then the
inverse of the splitting `N ≃ M × P` given by `l` restricts to `l` on the second factor. -/
@[simp]
theorem splitSurjectiveEquiv_symm_inr (h : Exact f g) (hf : Injective f)
    (l : { l : P →ₗ[R] N // g ∘ₗ l = LinearMap.id }) (y : P) :
    (h.splitSurjectiveEquiv hf l).val.symm (0, y) = l.val y :=
  -- By definition, the inverse of `Function.Exact.splitSurjectiveEquiv` sends a splitting `e` to
  -- the section `e.symm ∘ₗ inr`.
  LinearMap.congr_fun (congrArg Subtype.val ((h.splitSurjectiveEquiv hf).symm_apply_apply l)) y

/-- The retraction of `f` given by a right inverse `l` of `g`, for an exact pair
`M --f--> N --g--> P` with `f` injective: the first component of the splitting `N ≃ M × P` given by
`l`. It is characterized by `f (r w) = w - l (g w)` (`Function.Exact.apply_retractionOfSection`). -/
noncomputable def retractionOfSection (h : Exact f g) (hf : Injective f) {l : P →ₗ[R] N}
    (hl : g ∘ₗ l = LinearMap.id) : N →ₗ[R] M :=
  LinearMap.fst R M P ∘ₗ (h.splitSurjectiveEquiv hf ⟨l, hl⟩).val.toLinearMap

/-- The retraction of `f` given by a right inverse `l` of `g` satisfies `f (r w) = w - l (g w)`. -/
@[simp]
theorem apply_retractionOfSection (h : Exact f g) (hf : Injective f) {l : P →ₗ[R] N}
    (hl : g ∘ₗ l = LinearMap.id) (w : N) :
    f (h.retractionOfSection hf hl w) = w - l (g w) := by
  obtain ⟨hfe, hge⟩ := (h.splitSurjectiveEquiv hf ⟨l, hl⟩).property
  set e := (h.splitSurjectiveEquiv hf ⟨l, hl⟩).val
  -- In the splitting `e : N ≃ M × P`, `f x = e.symm (x, 0)`, `l y = e.symm (0, y)`, `g = snd ∘ e`,
  -- and `r w` is the first component of `e w`.
  have hfx (x : M) : f x = e.symm (x, 0) := LinearMap.congr_fun hfe x
  have hgw : g w = (e w).2 := LinearMap.congr_fun hge w
  rw [hfx, hgw, ← h.splitSurjectiveEquiv_symm_inr hf ⟨l, hl⟩, eq_sub_iff_add_eq, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add]
  exact e.symm_apply_apply w

/-- The retraction of `f` given by a right inverse of `g` is a left inverse of `f`. -/
@[simp]
theorem retractionOfSection_apply_left (h : Exact f g) (hf : Injective f) {l : P →ₗ[R] N}
    (hl : g ∘ₗ l = LinearMap.id) (x : M) : h.retractionOfSection hf hl (f x) = x :=
  hf (by rw [apply_retractionOfSection, h.apply_apply_eq_zero, map_zero, sub_zero])

/-- The retraction of `f` given by a right inverse `l` of `g` vanishes on the image of `l`. -/
@[simp]
theorem retractionOfSection_apply_right (h : Exact f g) (hf : Injective f) {l : P →ₗ[R] N}
    (hl : g ∘ₗ l = LinearMap.id) (y : P) : h.retractionOfSection hf hl (l y) = 0 :=
  hf (by rw [apply_retractionOfSection, ← LinearMap.comp_apply g l, hl, LinearMap.id_apply,
    sub_self, map_zero])

/-- If `M --f--> N --g--> P` is exact, `p` is a left inverse of `f` and `s` is a right inverse of
`g` with `p ∘ s = 0`, then every `w : N` decomposes as `f (p w) + s (g w)`. -/
theorem apply_add_apply_eq_self (h : Exact f g) {p : N →ₗ[R] M} (hp : p ∘ₗ f = LinearMap.id)
    {s : P →ₗ[R] N} (hs : g ∘ₗ s = LinearMap.id) (hps : p ∘ₗ s = 0) (w : N) :
    f (p w) + s (g w) = w := by
  -- `w - s (g w)` lies in the kernel of `g`, so it is `f x`; applying `p` gives `x = p w`.
  obtain ⟨x, hx⟩ := (h (w - s (g w))).1
    (by rw [map_sub, ← LinearMap.comp_apply g s, hs, LinearMap.id_apply, sub_self])
  have hpx := congrArg p hx
  rw [← LinearMap.comp_apply p f, hp, LinearMap.id_apply, map_sub, ← LinearMap.comp_apply p s,
    hps, LinearMap.zero_apply, sub_zero] at hpx
  rw [← hpx, hx, sub_add_cancel]

/-- If `M --f--> N --g--> P` is exact and `p` is a left inverse of `f`, there is at most one right
inverse `s` of `g` with `p ∘ s = 0`. -/
theorem section_eq_of_comp_eq_zero (h : Exact f g) {p : N →ₗ[R] M}
    (hp : p ∘ₗ f = LinearMap.id) {s s' : P →ₗ[R] N} (hs : g ∘ₗ s = LinearMap.id)
    (hps : p ∘ₗ s = 0) (hs' : g ∘ₗ s' = LinearMap.id) (hps' : p ∘ₗ s' = 0) : s = s' :=
  LinearMap.ext fun y ↦ by
    have hy := h.apply_add_apply_eq_self hp hs hps (s' y)
    rwa [← LinearMap.comp_apply p s', hps', LinearMap.zero_apply, map_zero, zero_add,
      ← LinearMap.comp_apply g s', hs', LinearMap.id_apply] at hy

/-- If `M --f--> N --g--> P` is exact, `g` is surjective and `l` is a left inverse of `f`, then
`y ↦ (l y, g y)` is a bijection `N → M × P`. -/
theorem bijective_prod_of_comp_eq_id (h : Exact f g) (hg : Surjective g) {l : N →ₗ[R] M}
    (hl : l ∘ₗ f = LinearMap.id) : Bijective (l.prod g) :=
  (h.splitInjectiveEquiv hg ⟨l, hl⟩).val.bijective

section Scalar

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- In a short exact sequence `0 → M → N → P → 0`, multiplication by `r` on `M` extends to `N` iff
multiplication by `r` on `P` lifts to `N`. For `r = 1` this is the equivalence of retractions and
sections. -/
theorem exists_comp_eq_smul_id_iff (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (r : R) :
    (∃ p : N →ₗ[R] M, p ∘ₗ f = r • LinearMap.id) ↔
      ∃ s : P →ₗ[R] N, g ∘ₗ s = r • LinearMap.id := by
  constructor
  · rintro ⟨p, hp⟩
    -- `r • id - f ∘ p` kills `M`, so it descends to `P`.
    have h : LinearMap.ker g ≤ LinearMap.ker (r • LinearMap.id - f ∘ₗ p) := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hfg x).mp hx
      simp [← LinearMap.comp_apply p f, hp]
    refine ⟨g.liftOfSurjective hg ⟨_, h⟩, LinearMap.cancel_right hg |>.mp
      (LinearMap.ext fun x ↦ ?_)⟩
    simp [hfg.apply_apply_eq_zero]
  · rintro ⟨s, hs⟩
    -- `r • id - s ∘ g` takes values in `M`.
    have h (x : N) : (r • LinearMap.id - s ∘ₗ g : N →ₗ[R] N) x ∈ LinearMap.range f :=
      (hfg _).mp (by simp [← LinearMap.comp_apply g s, hs])
    refine ⟨LinearMap.codRestrictOfInjective _ f hf h, LinearMap.ext fun x ↦ hf ?_⟩
    simp [hfg.apply_apply_eq_zero]

end Scalar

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
