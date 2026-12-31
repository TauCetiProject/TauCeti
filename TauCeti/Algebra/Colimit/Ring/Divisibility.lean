/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.Ring.Ideal

/-!
# Divisibility in directed colimits of rings

Let `φ i : G i →+* A` be ring homomorphisms from commutative rings indexed by a preorder.
Suppose they commute with the transition functions. Fix `a : G k` with `φ k a = ϖ` and an
exponent `n`. Only the injectivity criteria require a directed system of ring homomorphisms.

## Main results

* `TauCeti.Ring.DirectLimit.quotientMapLift` compares the colimit modulo the nth power of the
  image of `a` with `A` modulo `ϖ ^ n`.
  `TauCeti.Ring.DirectLimit.quotientMapLift_mk` gives its value on representatives.
* `TauCeti.Ring.DirectLimit.quotientMapLift_injective_iff_exists_dvd` characterizes injectivity
  by divisibility at a common later stage for a single parameter representative.
* `TauCeti.Ring.DirectLimit.quotientMapLift_injective_iff` specializes this criterion to a
  compatible parameter family, for testing congruences in rings of definition.
* `TauCeti.Ring.DirectLimit.quotientMapLift_bijective` gives bijectivity for a directed preorder
  when the images cover `A` and elements of a stage with equal images agree at a later stage.

## References

For the stage construction motivating the comparison, see Kiran S. Kedlaya and Ruochuan Liu,
*Relative p-adic Hodge theory: foundations*, §2.6, Definition 2.6.1 and Lemma 2.6.2.
The comparison uses `Ring.DirectLimit.lift`, `Ideal.quotientMap` and `Ideal.quotientEquiv`,
with `TauCeti.Ring.DirectLimit.of_dvd_of_iff`, `TauCeti.Ring.DirectLimit.of_mem_iSup_map_of_iff`
and `TauCeti.Ring.DirectLimit.ringEquivOfExhaustive`.

AI assistance: OpenAI Codex.
-/

public section

namespace TauCeti.Ring.DirectLimit

open _root_.Ring.DirectLimit

variable {ι : Type*} [Preorder ι]
  {G : ι → Type*} [∀ i, CommRing (G i)]
  {A : Type*} [CommRing A]

section Comparison

variable {f : ∀ i j, i ≤ j → G i → G j} (φ : ∀ i, G i →+* A)
  (hφ : ∀ i j hij x, φ j (f i j hij x) = φ i x)
  {k : ι} (a : G k) {ϖ : A} (hϖ : φ k a = ϖ) (n : ℕ)

/-- For compatible stage maps sending `a : G k` to `ϖ`, the map from the colimit modulo the
nth power of the image of `a` to `A` modulo `ϖ ^ n`. In a directed system, the members of a
compatible family have a common image in the colimit. -/
noncomputable def quotientMapLift :
    (_root_.Ring.DirectLimit G f ⧸ Ideal.span {of G f k a ^ n}) →+*
      A ⧸ Ideal.span {ϖ ^ n} :=
  Ideal.quotientMap _ (lift G f A φ hφ) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, lift_of, hϖ]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- The quotient comparison sends the class of `z` to the class of its image under the lift. -/
@[simp]
theorem quotientMapLift_mk (z : _root_.Ring.DirectLimit G f) :
    quotientMapLift φ hφ a hϖ n (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (lift G f A φ hφ z) :=
  Ideal.quotientMap_mk

variable [IsDirectedOrder ι]

/-- For compatible stage maps sending `a` to `ϖ`, the quotient comparison is bijective when
the index preorder is directed, the images cover `A` and any two elements of the same stage
with equal images agree at a later stage. -/
theorem quotientMapLift_bijective (hcover : ∀ y, ∃ i x, φ i x = y)
    (hker : ∀ i (x y : G i), φ i x = φ i y → ∃ j, ∃ h : i ≤ j, f i j h x = f i j h y) :
    Function.Bijective (quotientMapLift φ hφ a hϖ n) := by
  let e := ringEquivOfExhaustive hφ hcover hker
  have ha : (e : _ →+* A) (of G f k a) = ϖ :=
    (ringEquivOfExhaustive_of hφ hcover hker k a).trans hϖ
  have hmap : Ideal.span {ϖ ^ n} =
      (Ideal.span {of G f k a ^ n}).map (e : _ →+* A) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, ha]
  have heq : quotientMapLift φ hφ a hϖ n = (Ideal.quotientEquiv _ _ e hmap).toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply _root_.Ring.DirectLimit.hom_ext
    intro i
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, quotientMapLift_mk,
      Ideal.quotientEquiv_mk, e, ringEquivOfExhaustive_of, lift_of]
  rw [heq, RingEquiv.coe_toRingHom]
  exact (Ideal.quotientEquiv _ _ e hmap).bijective

end Comparison

variable [IsDirectedOrder ι] {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]
  (φ : ∀ i, G i →+* A) (hφ : ∀ i j hij x, φ j (f i j hij x) = φ i x)
  {k : ι} (a : G k) {ϖ : A} (hϖ : φ k a = ϖ) (n : ℕ)

/-- For a directed system of rings with compatible maps sending `a : G k` to `ϖ`, the quotient
comparison is injective exactly when divisibility by `ϖ ^ n` in the target can be detected
at a common later stage of the parameter and the element being tested. -/
theorem quotientMapLift_injective_iff_exists_dvd :
    Function.Injective (quotientMapLift (f := (f · · ·)) φ hφ a hϖ n) ↔
      ∀ i x, ϖ ^ n ∣ φ i x → ∃ j, ∃ hkj : k ≤ j, ∃ hij : i ≤ j,
        (f k j hkj a) ^ n ∣ f i j hij x := by
  have hdvd (i : ι) (x : G i) :
      of G (f · · ·) k a ^ n ∣ of G (f · · ·) i x ↔
        ∃ j, ∃ hkj : k ≤ j, ∃ hij : i ≤ j, (f k j hkj a) ^ n ∣ f i j hij x := by
    simpa only [map_pow] using (of_dvd_of_iff (f := f) (a := a ^ n) (x := x))
  refine ⟨fun hinj i x hx ↦ ?_, fun detect ↦ ?_⟩
  · apply (hdvd i x).mp
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply hinj
    rw [map_zero, quotientMapLift_mk, lift_of, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr hx
  · apply Ideal.quotientMap_injective'
    intro z hz
    have : Nonempty ι := ⟨k⟩
    obtain ⟨i, x, rfl⟩ := exists_of z
    rw [Ideal.mem_comap, lift_of, Ideal.mem_span_singleton] at hz
    exact Ideal.mem_span_singleton.mpr ((hdvd i x).mpr (detect i x hz))

/-- In a directed system with compatible parameters `π` and compatible stage maps sending
`π k` to `ϖ`, injectivity modulo the parameter power is equivalent to detection of divisibility
at a later stage. The stage maps need not be injective. -/
theorem quotientMapLift_injective_iff (π : ∀ i, G i)
    (hπ : ∀ i j hij, f i j hij (π i) = π j) (h : φ k (π k) = ϖ) :
    Function.Injective (quotientMapLift (f := (f · · ·)) φ hφ (π k) h n) ↔
      ∀ i x, ϖ ^ n ∣ φ i x → ∃ j, ∃ hij : i ≤ j, π j ^ n ∣ f i j hij x := by
  rw [quotientMapLift_injective_iff_exists_dvd (f := f) φ hφ (π k) h n]
  refine forall_congr' fun i ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have : Nonempty ι := ⟨k⟩
  have hI (i j : ι) (hij : i ≤ j) :
      Ideal.span {π i ^ n} ≤ (Ideal.span {π j ^ n}).comap (f i j hij) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, hπ]
    exact Ideal.subset_span (Set.mem_singleton _)
  have heq (j : ι) : of G (f · · ·) j (π j) = of G (f · · ·) k (π k) := by
    obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
    rw [← of_f hjl, ← of_f hkl, hπ, hπ]
  have hdvd : of G (f · · ·) k (π k ^ n) ∣ of G (f · · ·) i x ↔
      ∃ j, ∃ hij : i ≤ j, π j ^ n ∣ f i j hij x := by
    simpa only [Ideal.map_span, Set.image_singleton, map_pow, heq, iSup_const,
      Ideal.mem_span_singleton] using
        (of_mem_iSup_map_of_iff (I := fun j ↦ Ideal.span {π j ^ n}) hI (x := x))
  simpa only [map_pow] using
    (of_dvd_of_iff (f := f) (a := π k ^ n) (x := x)).symm.trans hdvd

end TauCeti.Ring.DirectLimit
