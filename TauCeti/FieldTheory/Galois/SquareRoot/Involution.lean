/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Character

/-!
# Involutions and products of square-root sign characters

Let `L / K` be a field extension with `2 ≠ 0` in `L`, and let `b ∈ L` be a nonzero square root of
an element of `K`, with sign character `η : Gal(L/K) →* ℤˣ` satisfying `g b = η(g) • b`
(`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`). When a ring endomorphism
`c : L →+* L` with `c (c b) = b` sends `b` to another square root `c b` over `K` and `φ`
intertwines `c` via `φ g b = c (g (c b))` (as with complex conjugation on a CM field), `g` acts on
`c b` by the same sign as `φ g` on `b` (`TauCeti.apply_map_eq_zsmul_of_intertwine`), so the
symmetrized sign `η(g) * η(φ g)` is `1` iff `g` fixes `a * b * c b` for any nonzero `a ∈ K`
(`TauCeti.mul_comp_eq_one_iff_apply_mul_map_eq_self`).

At the group-theoretic level, if a subgroup `H ≤ G` contains `σ` and `φ σ` with `φ (φ σ) = σ` and
`s σ ≠ s (φ σ)` for `s : G →* ℤˣ`, then `(s, s ∘ φ)` maps `H` onto `ℤˣ × ℤˣ`
(`TauCeti.map_prod_comp_eq_top_of_apply_ne`). Combining these shows that every `g ∈ Gal(L/K)` has a
translate `g * h` (`h ∈ H`) fixing both `b` and `c b`
(`TauCeti.exists_mul_apply_eq_self_of_apply_mul_map_ne`).

## Main results

* `TauCeti.map_prod_comp_eq_top_of_apply_ne`, `TauCeti.exists_mul_mem_ker_and_comp_of_apply_ne`:
  `(s, s ∘ φ)` maps `H` onto `ℤˣ × ℤˣ`, so every `g ∈ G` has `h ∈ H` killed by both `s` and `s ∘ φ`.
* `TauCeti.apply_mul_eq_zsmul_of_apply_eq_zsmul`, `TauCeti.mul_eq_one_iff_apply_mul_eq_self`:
  action of `g` on `a * b₁ * b₂` and characterization of `s₁ * s₂ = 1`.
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
the `ℤˣ × ℤˣ` surjectivity holds for any group `G` and subgroup `H`, and the Galois sign identities
hold over any field extension `L / K` with `2 ≠ 0` in `L` and any `c : L →+* L` with `c (c b) = b`.
-/

public section

namespace TauCeti

/-- If a subgroup `H` of `G` contains `σ` and `φ σ` with `φ (φ σ) = σ`, and a sign character
`s : G →* ℤˣ` satisfies `s σ ≠ s (φ σ)`, then the pair homomorphism `(s, s ∘ φ) : G →* ℤˣ × ℤˣ`
maps `H` onto `ℤˣ × ℤˣ`. -/
theorem map_prod_comp_eq_top_of_apply_ne {G : Type*} [Group G] (φ : G →* G) (s : G →* ℤˣ)
    {H : Subgroup G} {σ : G} (hσ : σ ∈ H) (hφσ : φ σ ∈ H) (hφ_inv : φ (φ σ) = σ)
    (hne : s σ ≠ s (φ σ)) :
    H.map (s.prod (s.comp φ)) = ⊤ := by
  have hgen : ((-1, 1) : ℤˣ × ℤˣ) ∈ H.map (s.prod (s.comp φ)) ∧
      ((1, -1) : ℤˣ × ℤˣ) ∈ H.map (s.prod (s.comp φ)) := by
    rcases Int.units_eq_one_or (s σ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s (φ σ)) with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact ⟨⟨φ σ, hφσ, Prod.ext h2 (by simp [hφ_inv, h1])⟩, ⟨σ, hσ, Prod.ext h1 h2⟩⟩
    · exact ⟨⟨σ, hσ, Prod.ext h1 h2⟩, ⟨φ σ, hφσ, Prod.ext h2 (by simp [hφ_inv, h1])⟩⟩
    · exact (hne (h1.trans h2.symm)).elim
  refine eq_top_iff.mpr fun ⟨u, v⟩ _ ↦ ?_
  have hu : (u, (1 : ℤˣ)) ∈ H.map (s.prod (s.comp φ)) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_mem _
    · exact hgen.left
  have hv : ((1 : ℤˣ), v) ∈ H.map (s.prod (s.comp φ)) := by
    rcases Int.units_eq_one_or v with rfl | rfl
    · exact one_mem _
    · exact hgen.right
  simpa using mul_mem hu hv

/-- Under the hypotheses of `TauCeti.map_prod_comp_eq_top_of_apply_ne`, every `g ∈ G` can be
multiplied on the right by some `h ∈ H` so that both `s (g * h) = 1` and `s (φ (g * h)) = 1`. -/
theorem exists_mul_mem_ker_and_comp_of_apply_ne {G : Type*} [Group G] (φ : G →* G) (s : G →* ℤˣ)
    {H : Subgroup G} {σ : G} (hσ : σ ∈ H) (hφσ : φ σ ∈ H) (hφ_inv : φ (φ σ) = σ)
    (hne : s σ ≠ s (φ σ)) (g : G) :
    ∃ h ∈ H, s (g * h) = 1 ∧ s (φ (g * h)) = 1 := by
  let Ψ : G →* ℤˣ × ℤˣ := s.prod (s.comp φ)
  have hsurj : H.map Ψ = ⊤ := map_prod_comp_eq_top_of_apply_ne φ s hσ hφσ hφ_inv hne
  obtain ⟨h, hh, hΨ⟩ := Subgroup.mem_map.mp (hsurj.symm ▸ Subgroup.mem_top (Ψ g)⁻¹)
  have hmul : Ψ (g * h) = 1 := by rw [map_mul, hΨ, mul_inv_cancel]
  exact ⟨h, hh, congrArg Prod.fst hmul, congrArg Prod.snd hmul⟩

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If `g : L ≃ₐ[K] L` scales `b₁` by `s₁` and `b₂` by `s₂`, then it scales `a * b₁ * b₂` by
`s₁ * s₂` for every `a ∈ K`. -/
theorem apply_mul_eq_zsmul_of_apply_eq_zsmul {g : L ≃ₐ[K] L} {b₁ b₂ : L} {s₁ s₂ : ℤˣ}
    (h₁ : g b₁ = (s₁ : ℤ) • b₁) (h₂ : g b₂ = (s₂ : ℤ) • b₂) (a : K) :
    g (algebraMap K L a * b₁ * b₂) = ((s₁ * s₂ : ℤˣ) : ℤ) • (algebraMap K L a * b₁ * b₂) := by
  rw [map_mul, map_mul, AlgEquiv.commutes, h₁, h₂, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul,
    zsmul_eq_mul, Int.cast_mul]
  ring

/-- For nonzero `a ∈ K`, `b₁, b₂ ∈ L` with `2 ≠ 0` in `L`, if `g` scales `b₁` by `s₁` and `b₂` by
`s₂`, then `s₁ * s₂ = 1` iff `g` fixes `a * b₁ * b₂`. -/
theorem mul_eq_one_iff_apply_mul_eq_self (h2 : (2 : L) ≠ 0) {a : K} (ha : a ≠ 0) {b₁ b₂ : L}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) {g : L ≃ₐ[K] L} {s₁ s₂ : ℤˣ}
    (h₁ : g b₁ = (s₁ : ℤ) • b₁) (h₂ : g b₂ = (s₂ : ℤ) • b₂) :
    s₁ * s₂ = 1 ↔ g (algebraMap K L a * b₁ * b₂) = algebraMap K L a * b₁ * b₂ := by
  have hact := apply_mul_eq_zsmul_of_apply_eq_zsmul h₁ h₂ a
  have hne : algebraMap K L a * b₁ * b₂ ≠ 0 := by simp [ha, hb₁, hb₂]
  exact ⟨fun h ↦ by rw [hact, h, Units.val_one, one_smul],
    eq_one_of_apply_eq_zsmul_of_apply_eq_self hne h2 hact⟩

/-- **Conjugation of square-root signs.** If `c (c b) = b`, `(c b) ^ 2 = algebraMap K L x'`,
`b ≠ 0`, `2 ≠ 0` in `L`, `g' b = c (g (c b))`, and `g' b = s • b`, then `g (c b) = s • c b`. -/
theorem apply_map_eq_zsmul_of_intertwine (h2 : (2 : L) ≠ 0) {b : L} (hb : b ≠ 0)
    (c : L →+* L) (hc : c (c b) = b) {x' : K} (hcb : (c b) ^ 2 = algebraMap K L x')
    {g g' : L ≃ₐ[K] L} (hgg' : g' b = c (g (c b))) {s : ℤˣ} (hs : g' b = (s : ℤ) • b) :
    g (c b) = (s : ℤ) • c b := by
  have hne : -b ≠ b := fun hn ↦ hb <|
    (mul_eq_zero.mp (by linear_combination -hn : (2 : L) * b = 0)).resolve_left h2
  rcases g.apply_eq_or_eq_neg_of_sq_eq hcb with hpos | hneg
  · have hfix : g' b = b := by rw [hgg', hpos, hc]
    rw [eq_one_of_apply_eq_zsmul_of_apply_eq_self hb h2 hs hfix, Units.val_one, one_smul, hpos]
  · have hsign : g' b = -b := by rw [hgg', hneg, map_neg, hc]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (hne (hsign.symm.trans (by simpa using hs))).elim
    · simp [hneg]

/-- **Symmetrized sign character and fixed product.** For `b ≠ 0`, `2 ≠ 0` in `L`, `c (c b) = b`,
`(c b) ^ 2 ∈ K`, `φ g b = c (g (c b))`, and `g b = η(g) • b`, we have `η(g) * η(φ g) = 1` iff `g`
fixes `a * b * c b` (for any nonzero `a ∈ K`). -/
theorem mul_comp_eq_one_iff_apply_mul_map_eq_self (h2 : (2 : L) ≠ 0) {b : L} (hb : b ≠ 0)
    (c : L →+* L) (hc : c (c b) = b) {x' : K} (hcb : (c b) ^ 2 = algebraMap K L x')
    (φ : (L ≃ₐ[K] L) → (L ≃ₐ[K] L)) (hφ : ∀ g : L ≃ₐ[K] L, φ g b = c (g (c b)))
    {η : (L ≃ₐ[K] L) → ℤˣ} (hη : ∀ g : L ≃ₐ[K] L, g b = (η g : ℤ) • b)
    {a : K} (ha : a ≠ 0) (g : L ≃ₐ[K] L) :
    η g * η (φ g) = 1 ↔ g (algebraMap K L a * b * c b) = algebraMap K L a * b * c b := by
  have hcb_ne : c b ≠ 0 := fun h0 ↦ hb (by rw [← hc, h0, map_zero])
  have hg_cb : g (c b) = (η (φ g) : ℤ) • c b :=
    apply_map_eq_zsmul_of_intertwine h2 hb c hc hcb (hφ g) (hη (φ g))
  exact mul_eq_one_iff_apply_mul_eq_self h2 ha hb hcb_ne (hη g) hg_cb

/-- **Simultaneous fixing of a square root and its conjugate by subgroup translates.**
If `b ≠ 0`, `2 ≠ 0` in `L`, `b ^ 2 ∈ K`, `c (c b) = b`, `(c b) ^ 2 ∈ K`, `φ g b = c (g (c b))`,
and `H` contains `σ` and `φ σ` with `φ (φ σ) = σ` and `σ (b * c b) ≠ b * c b`, then every
`g : L ≃ₐ[K] L` has a translate `g * h` (`h ∈ H`) fixing both `b` and `c b`. -/
theorem exists_mul_apply_eq_self_of_apply_mul_map_ne (h2 : (2 : L) ≠ 0) {b : L} (hb : b ≠ 0)
    {x x' : K} (hb_sq : b ^ 2 = algebraMap K L x) (c : L →+* L) (hc : c (c b) = b)
    (hcb : (c b) ^ 2 = algebraMap K L x') (φ : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L))
    (hφ : ∀ g : L ≃ₐ[K] L, φ g b = c (g (c b))) {H : Subgroup (L ≃ₐ[K] L)} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ H) (hφσ : φ σ ∈ H) (hφ_inv : φ (φ σ) = σ) (hσ_ne : σ (b * c b) ≠ b * c b)
    (g : L ≃ₐ[K] L) :
    ∃ h ∈ H, (g * h) b = b ∧ (g * h) (c b) = c b := by
  obtain ⟨η, hη⟩ := exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq hb_sq
  have hne : η σ ≠ η (φ σ) := by
    intro heq
    apply hσ_ne
    have hfix := (mul_comp_eq_one_iff_apply_mul_map_eq_self h2 hb c hc hcb φ hφ hη
      one_ne_zero σ).mp (by rw [heq, Int.units_mul_self])
    simpa only [map_one, one_mul] using hfix
  obtain ⟨h, hh, h1, h2'⟩ :=
    exists_mul_mem_ker_and_comp_of_apply_ne φ η.toMonoidHom hσ hφσ hφ_inv hne g
  refine ⟨h, hh, ?_, ?_⟩
  · rw [hη (g * h)]
    simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ) • b) h1
  · rw [apply_map_eq_zsmul_of_intertwine h2 hb c hc hcb (hφ (g * h)) (hη (φ (g * h)))]
    simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ) • c b) h2'

end Galois

end TauCeti
