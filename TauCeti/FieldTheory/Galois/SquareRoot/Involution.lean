/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.FieldTheory.Galois.SquareRoot.Character

/-!
# Involutions and products of square-root sign characters

Let `L / K` be a field extension with `2 ≠ 0` in `L`, and let `b ∈ L` be a nonzero square root of
an element of `K`, with sign character `η : Gal(L/K) →* ℤˣ` satisfying `g b = η(g) • b`
(`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`). When a ring endomorphism
`c : L →+* L` with `c (c b) = b` is intertwined by `φ` via `φ g b = c (g (c b))` (as with complex
conjugation on a CM field), `g` acts on `c b` by the same sign as `φ g` on `b`
(`TauCeti.apply_map_eq_zsmul_of_intertwine`), so the symmetrized sign `η(g) * η(φ g)` is `1` iff
`g` fixes `a * b * c b` for any nonzero `a ∈ K`
(`TauCeti.mul_comp_eq_one_iff_apply_mul_map_eq_self`).

Combining this with the subgroup surjectivity lemma `MonoidHom.map_prod_comp_eq_top_of_apply_ne`
(which shows that every `g ∈ G` has `h ∈ H` such that `g * h` is killed by both `s` and `s ∘ φ`)
yields that every `g ∈ Gal(L/K)` has a translate `g * h` (`h ∈ H`) fixing both `b` and `c b`
(`TauCeti.exists_mul_apply_eq_self_of_apply_mul_map_ne`).

## Main results

* `TauCeti.apply_map_eq_zsmul_of_intertwine`, `TauCeti.mul_comp_eq_one_iff_apply_mul_map_eq_self`:
  `g` acts on `c b` by the sign of `g'` on `b`, and `η(g) * η(φ g) = 1` iff `g` fixes `a * b * c b`.
* `TauCeti.exists_mul_apply_eq_self_of_apply_mul_map_ne`: every `g ∈ Gal(L/K)` has `h ∈ H` with
  `(g * h) b = b` and `(g * h) (c b) = c b`.

## Provenance

Adapted and generalized from the `KummerSign` section (`sqrtSign_conjGal`,
`symmetrise_sqrtChar_apply_eq_zero_iff`, `exists_mul_mem_ker_symmetrise_inf_ker`) in
`src/Lib/GaloisRep/Main/QuadraticStep.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which worked
over an algebraic closure `Ω` of `ℚ` with complex conjugation and `ℚ/ℤ`-valued characters. Here
the Galois sign identities hold over any field extension `L / K` (with `2 ≠ 0` in `L` where needed)
and any `c : L →+* L` with `c (c b) = b`.
-/

public section

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Conjugation of square-root signs.** If `c : L →+* L` satisfies `c (c b) = b`,
`g' b = c (g (c b))`, and `g' b = s • b`, then `g (c b) = s • c b`. -/
theorem apply_map_eq_zsmul_of_intertwine {b : L} (c : L →+* L) (hc : c (c b) = b)
    {g g' : L ≃ₐ[K] L} (hgg' : g' b = c (g (c b))) {s : ℤˣ} (hs : g' b = (s : ℤ) • b) :
    g (c b) = (s : ℤ) • c b := by
  apply c.injective
  simpa only [map_zsmul, hc] using hgg'.symm.trans hs

/-- **Symmetrized sign character and fixed product.** For `b ≠ 0`, `2 ≠ 0` in `L`, `c (c b) = b`,
`φ g b = c (g (c b))`, and `g b = η(g) • b`, we have `η(g) * η(φ g) = 1` iff `g` fixes
`a * b * c b` (for any nonzero `a ∈ K`). -/
theorem mul_comp_eq_one_iff_apply_mul_map_eq_self (h2 : (2 : L) ≠ 0) {b : L} (hb : b ≠ 0)
    (c : L →+* L) (hc : c (c b) = b)
    (φ : (L ≃ₐ[K] L) → (L ≃ₐ[K] L)) (hφ : ∀ g : L ≃ₐ[K] L, φ g b = c (g (c b)))
    {η : (L ≃ₐ[K] L) → ℤˣ} (hη : ∀ g : L ≃ₐ[K] L, g b = (η g : ℤ) • b)
    {a : K} (ha : a ≠ 0) (g : L ≃ₐ[K] L) :
    η g * η (φ g) = 1 ↔ g (algebraMap K L a * b * c b) = algebraMap K L a * b * c b := by
  have hcb_ne : c b ≠ 0 := fun h0 ↦ hb (by rw [← hc, h0, map_zero])
  have hg_cb : g (c b) = (η (φ g) : ℤ) • c b :=
    apply_map_eq_zsmul_of_intertwine c hc (hφ g) (hη (φ g))
  exact mul_eq_one_iff_apply_mul_eq_self h2 ha hb hcb_ne (hη g) hg_cb

/-- **Simultaneous fixing of a square root and its conjugate by subgroup translates.**
If `b ≠ 0`, `2 ≠ 0` in `L`, `b ^ 2 ∈ K`, `c (c b) = b`, `φ g b = c (g (c b))`,
and `H` contains `σ` and `φ σ` with `φ (φ σ) = σ` and `σ (b * c b) ≠ b * c b`, then every
`g : L ≃ₐ[K] L` has a translate `g * h` (`h ∈ H`) fixing both `b` and `c b`. -/
theorem exists_mul_apply_eq_self_of_apply_mul_map_ne (h2 : (2 : L) ≠ 0) {b : L} (hb : b ≠ 0)
    {x : K} (hb_sq : b ^ 2 = algebraMap K L x) (c : L →+* L) (hc : c (c b) = b)
    (φ : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L))
    (hφ : ∀ g : L ≃ₐ[K] L, φ g b = c (g (c b))) {H : Subgroup (L ≃ₐ[K] L)} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ H) (hφσ : φ σ ∈ H) (hφ_inv : φ (φ σ) = σ) (hσ_ne : σ (b * c b) ≠ b * c b)
    (g : L ≃ₐ[K] L) :
    ∃ h ∈ H, (g * h) b = b ∧ (g * h) (c b) = c b := by
  obtain ⟨η, hη⟩ := exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq hb_sq
  have hne : η σ ≠ η (φ σ) := by
    intro heq
    apply hσ_ne
    have hfix := (mul_comp_eq_one_iff_apply_mul_map_eq_self h2 hb c hc φ hφ hη
      one_ne_zero σ).mp (by rw [heq, Int.units_mul_self])
    simpa only [map_one, one_mul] using hfix
  obtain ⟨h, hh, h1, h2'⟩ :=
    φ.exists_mul_mem_ker_and_comp_of_apply_ne η.toMonoidHom hσ hφσ hφ_inv hne g
  refine ⟨h, hh, ?_, ?_⟩
  · rw [hη (g * h)]
    simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ) • b) h1
  · rw [apply_map_eq_zsmul_of_intertwine c hc (hφ (g * h)) (hη (φ (g * h)))]
    simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ) • c b) h2'

end TauCeti
