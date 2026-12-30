/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Colimit.Ring.Basic

/-!
# Divisibility in directed colimits of rings

For a compatible family of elements `π i` in a directed system of commutative rings, write
`δ` for their common image in the colimit. Suppose the stage maps to a ring `A` send these
elements to `ϖ` and commute with the transitions.

## Main results

* `TauCeti.Ring.DirectLimit.of_dvd_of_iff` detects divisibility at a later stage.
* `TauCeti.Ring.DirectLimit.quotientMapLift` is the comparison map, with its action on
  representatives given by `TauCeti.Ring.DirectLimit.quotientMapLift_mk`.
* `TauCeti.Ring.DirectLimit.quotientMapLift_injective_iff` characterizes injectivity of the
  comparison modulo `δ ^ n` and `ϖ ^ n` by eventual divisibility at the stages.
* `TauCeti.Ring.DirectLimit.quotientMapLift_bijective` gives bijectivity when the stage maps
  are injective and their images cover `A`.

The injectivity criterion applies to congruence detection in a system of rings of definition,
with `A` the ambient ring of definition.

## References

For the stage construction motivating the comparison, see Kiran S. Kedlaya and Ruochuan Liu,
*Relative p-adic Hodge theory: foundations*, §2.6, Definition 2.6.1 and Lemma 2.6.2.
The colimit argument uses `Ring.DirectLimit.exists_of`, `Ring.DirectLimit.of_f` and
`TauCeti.Ring.DirectLimit.of_eq_of_iff`. The comparison uses `Ring.DirectLimit.lift` and
`Ideal.quotientMap` with its injectivity and surjectivity criteria.

AI assistance: OpenAI Codex.
-/

public section

namespace TauCeti.Ring.DirectLimit

open _root_.Ring.DirectLimit

variable {ι : Type*} [Preorder ι]
  {G : ι → Type*} [∀ i, CommRing (G i)] {f : ∀ i j, i ≤ j → G i →+* G j}

/-- Divisibility by the common image of a compatible family can be tested at a later stage. -/
theorem of_dvd_of_iff [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    (a : ∀ i, G i) (ha : ∀ i j hij, f i j hij (a i) = a j)
    (k : ι) {i : ι} {x : G i} :
    of G (f · · ·) k (a k) ∣ of G (f · · ·) i x ↔
      ∃ j, ∃ hij : i ≤ j, a j ∣ f i j hij x := by
  constructor
  · rintro ⟨z, hz⟩
    have : Nonempty ι := ⟨i⟩
    obtain ⟨m, y, rfl⟩ := exists_of z
    obtain ⟨l, hkl, hml⟩ := exists_ge_ge k m
    rw [← of_f hkl, ← of_f hml, ha, ← map_mul] at hz
    obtain ⟨j, hij, hlj, hj⟩ := of_eq_of_iff.mp hz
    exact ⟨j, hij, f l j hlj (f m l hml y), by rw [hj, map_mul, ha]⟩
  · rintro ⟨j, hij, hj⟩
    obtain ⟨l, hkl, hjl⟩ := exists_ge_ge k j
    rw [← of_f hkl, ha, ← of_f hij, ← of_f hjl, ← ha j l hjl]
    exact map_dvd _ (map_dvd _ hj)

variable {A : Type*} [CommRing A] (π : ∀ i, G i)
  (hπ : ∀ i j hij, f i j hij (π i) = π j)
  (φ : ∀ i, G i →+* A) (hφ : ∀ i j hij x, φ j (f i j hij x) = φ i x)
  {ϖ : A} (hϖ : ∀ i, φ i (π i) = ϖ) (k : ι) (n : ℕ)

/-- The map from the colimit modulo the common parameter power to `A` modulo `ϖ ^ n`. -/
noncomputable def quotientMapLift :
    (_root_.Ring.DirectLimit G (f · · ·) ⧸ Ideal.span {of G (f · · ·) k (π k) ^ n}) →+*
      A ⧸ Ideal.span {ϖ ^ n} :=
  Ideal.quotientMap _ (lift G (f · · ·) A φ hφ) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, lift_of, hϖ]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- The quotient comparison sends the class of `z` to the class of its image under the lift. -/
@[simp]
theorem quotientMapLift_mk (z : _root_.Ring.DirectLimit G (f · · ·)) :
    quotientMapLift π φ hφ hϖ k n (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (lift G (f · · ·) A φ hφ z) :=
  Ideal.quotientMap_mk

variable [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]

include hπ

/-- Injectivity modulo the parameter power is equivalent to detection of divisibility at
a later stage. The stage maps need not be injective. -/
theorem quotientMapLift_injective_iff :
    Function.Injective (quotientMapLift π φ hφ hϖ k n) ↔
      ∀ i x, ϖ ^ n ∣ φ i x → ∃ j, ∃ hij : i ≤ j, π j ^ n ∣ f i j hij x := by
  have hdvd (i : ι) (x : G i) :
      of G (f · · ·) k (π k) ^ n ∣ of G (f · · ·) i x ↔
        ∃ j, ∃ hij : i ≤ j, π j ^ n ∣ f i j hij x := by
    rw [← map_pow]
    exact of_dvd_of_iff (fun j ↦ π j ^ n) (fun j l hjl ↦ by rw [map_pow, hπ]) k
  constructor
  · intro hinj i x hx
    apply (hdvd i x).mp
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply hinj
    rw [map_zero, quotientMapLift_mk, lift_of, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr hx
  · intro h
    apply Ideal.quotientMap_injective'
    intro z hz
    have : Nonempty ι := ⟨k⟩
    obtain ⟨i, x, rfl⟩ := exists_of z
    rw [Ideal.mem_comap, lift_of, Ideal.mem_span_singleton] at hz
    exact Ideal.mem_span_singleton.mpr ((hdvd i x).mpr (h i x hz))

/-- If the stage maps are injective and their images cover `A`, the quotient comparison
is bijective. -/
theorem quotientMapLift_bijective (hinj : ∀ i, Function.Injective (φ i))
    (hcover : ∀ y, ∃ i x, φ i x = y) :
    Function.Bijective (quotientMapLift π φ hφ hϖ k n) := by
  have : Nonempty ι := ⟨k⟩
  refine ⟨(quotientMapLift_injective_iff π hπ φ hφ hϖ k n).mpr ?_, ?_⟩
  · rintro i x ⟨y, hy⟩
    obtain ⟨m, z, rfl⟩ := hcover y
    obtain ⟨j, hij, hmj⟩ := exists_ge_ge i m
    refine ⟨j, hij, f m j hmj z, hinj j ?_⟩
    rw [map_mul, map_pow, hϖ, hφ, hφ]
    exact hy
  · apply Ideal.quotientMap_surjective
    intro y
    obtain ⟨i, x, rfl⟩ := hcover y
    exact ⟨of G (f · · ·) i x, by rw [lift_of]⟩

end TauCeti.Ring.DirectLimit
