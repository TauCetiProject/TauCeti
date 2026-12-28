/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Component

/-!
# Restriction and comaximal components: examples

Over `ℤ`, restriction from `{1, 2, 6}` to `{1}` is injective, as `6` is joined to `1` through `2`,
while restriction from `{1, 6}` to `{1}` is not: the order `2` that would join them is missing.
Over `ℚ`, restriction from `{1, 2}` to `{1}` has a nonzero kernel.

Over `ℤ × ℚ` the set `{1, 2}` is a single comaximal class, which `{1}` meets, but restriction from
`{1, 2}` to `{1}` is not injective. The factor `ℚ[q]^{1, 2}` splits into its two orders, and the
element that is `0` over `ℤ`, and over `ℚ` is `0` at the order `1` and `1` at the order `2`,
restricts to `0`. So for injectivity it does not suffice to meet every comaximal class if the ring
is not separated at the primes that are not units.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion Relation

/-- Restriction from `{1, 2, 6}` to `{1}` is injective over `ℤ`, but restriction from `{1, 6}` to
`{1}` is not. -/
example :
    Function.Injective (restrict ℤ (Set.singleton_subset_iff.2 (by simp : 1 ∈ ({1, 2, 6} : Set ℕ))))
    ∧ ¬Function.Injective
      (restrict ℤ (Set.singleton_subset_iff.2 (by simp : 1 ∈ ({1, 6} : Set ℕ)))) := by
  have h12 : CycloAdjacent ℤ 1 2 := cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, by simp⟩)
  have h26 : CycloAdjacent ℤ 2 6 := cycloAdjacent_int_iff.2 (.inr ⟨3, Nat.prime_three, 1, by simp⟩)
  have h2 : ReflTransGen (fun a b ↦ a ∈ ({1, 2, 6} : Set ℕ) ∧ b ∈ ({1, 2, 6} : Set ℕ) ∧
      CycloAdjacent ℤ a b) 1 2 := .single ⟨by simp, by simp, h12⟩
  refine ⟨(restrict_injective_iff_chain_of_isNoetherianRing _).2 ?_, fun h ↦ ?_⟩
  · rintro n (rfl | rfl | rfl) -
    exacts [⟨1, rfl, .refl⟩, ⟨1, rfl, h2⟩, ⟨1, rfl, h2.tail ⟨by simp, by simp, h26⟩⟩]
  · obtain ⟨m, rfl, hm⟩ :=
      (restrict_injective_iff_chain_of_isNoetherianRing _).1 h 6 (by simp) (by norm_num)
    exact mk_one_ne_mk_six (Quotient.sound (cycloComaximalSetoid_of_reflTransGen
      (m := ⟨1, by simp⟩) (n := ⟨6, by simp⟩) hm))

/-- Over `ℚ`, restriction from `{1, 2}` to `{1}` has a nonzero kernel: distinct orders are not
adjacent. -/
example : ∃ x : CycloCompletion ℚ {1, 2}, x ≠ 0 ∧
    restrict ℚ (Set.singleton_subset_iff.2 (by simp : 1 ∈ ({1, 2} : Set ℕ))) x = 0 := by
  by_contra! hker
  have hinj := (injective_iff_map_eq_zero _).2 fun x hx ↦ by_contra fun h0 ↦ hker x h0 hx
  obtain ⟨m, rfl, hm⟩ :=
    (restrict_injective_iff_chain_of_isNoetherianRing _).1 hinj 2 (by simp) two_pos
  have h12 : CycloAdjacent ℚ 1 2 := isChainConnectedOn_pair_iff.1 <|
    isChainConnectedOn_iff_exists.2 ⟨1, by simp, by
      rintro b (rfl | rfl)
      exacts [.refl, hm]⟩
  exact absurd (cycloAdjacent_iff_eq.1 h12) (by decide)

/-- Over `ℤ × ℚ`, restriction from `{1, 2}` to `{1}` is not injective, although `{1, 2}` is a single
comaximal class. -/
example : ¬Function.Injective
    (restrict (ℤ × ℚ) (Set.singleton_subset_iff.2 (by simp : 1 ∈ ({1, 2} : Set ℕ)))) := fun h ↦ by
  have h1 : ({1} : Set ℕ) ⊆ {1, 2} := by simp
  have h2 : ({2} : Set ℕ) ⊆ {1, 2} := by simp
  -- Over `ℚ` some element `e` is `0` at the order `1` and `1` at the order `2`.
  obtain ⟨e, he1, he2⟩ : ∃ e : CycloCompletion ℚ {1, 2}, restrict ℚ h1 e = 0 ∧
      restrict ℚ h2 e = 1 := by
    have hS : ({1, 2} : Set ℕ).Pairwise fun m n ↦ IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ) :=
      Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _
    refine ⟨(piSingletonEquiv hS).symm (Pi.single ⟨2, by simp⟩ 1), ?_, ?_⟩
    · simpa using restrict_piSingletonEquiv_symm hS (Pi.single ⟨2, by simp⟩ 1) ⟨1, by simp⟩
    · simpa using restrict_piSingletonEquiv_symm hS (Pi.single ⟨2, by simp⟩ 1) ⟨2, by simp⟩
  -- Lift `e` to `y` over `ℤ × ℚ`, and make the component over `ℤ` zero.
  obtain ⟨y, hy⟩ := map_surjective (φ := RingHom.snd ℤ ℚ) Prod.snd_surjective {1, 2} e
  have hker : RingHom.ker (RingHom.snd ℤ ℚ) = Ideal.span {(1, 0)} := by
    ext ⟨a, b⟩
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact ⟨fun h ↦ ⟨(a, 0), by ext <;> simp_all⟩, fun ⟨z, hz⟩ ↦ by simp [hz]⟩
  have hx : restrict (ℤ × ℚ) h1 (algebraMap (ℤ × ℚ) _ (0, 1) * y) = 0 := by
    have hmem : restrict (ℤ × ℚ) h1 y ∈ RingHom.ker (map (RingHom.snd ℤ ℚ) {1}) := by
      rw [RingHom.mem_ker, ← restrict_map, hy, he1]
    rw [ker_map (hker ▸ Submodule.fg_span_singleton _), hker, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hmem
    obtain ⟨z, hz⟩ := hmem
    simp [hz, ← Algebra.smul_def, smul_smul, Prod.mk_zero_zero]
  have hx0 : e = 0 := by
    simpa [map_algebraMap, hy] using
      congrArg (map (RingHom.snd ℤ ℚ) {1, 2}) (h (hx.trans (map_zero _).symm))
  have := nontrivial_of_pos (R := ℚ) (Set.mem_singleton 2) two_pos
  exact one_ne_zero (he2.symm.trans (by rw [hx0, map_zero]))

end TauCeti.Examples
