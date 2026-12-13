/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.Ring.Semireal
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Algebra.QuadraticAlgebra.Star

/-!
# Real and conjugate-pair root counts in a quadratic algebra

Over an ordered field `R`, the distinct roots of a polynomial in
`R[i] = QuadraticAlgebra R (-1) 0` with zero imaginary part correspond to its roots in `R`.
Conjugation pairs roots in the lower and upper half planes. These correspondences preserve
nonvanishing of another polynomial, giving the root counts used to compute the inertia of
Hermite's matrix.

## Main results

* `Polynomial.card_filter_roots_map_im_eq_zero`: the real-root correspondence preserves counts.
* `Polynomial.card_filter_roots_map_im_neg`: the lower and upper half plane counts agree.
* `Polynomial.card_filter_roots_map_quadraticAlgebra`: the total count is the real-root count
  plus twice the upper half plane count.
-/

public section

open QuadraticAlgebra

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The real roots of `f` in `R[i]` at which `g` does not vanish are the images of the roots of
`f` in `R` at which `g` does not vanish. -/
theorem card_filter_roots_map_im_eq_zero (f g : R[X]) :
    ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        aeval β g ≠ 0 ∧ β.im = 0).card =
      (f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).card := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hι (a : R) (p : R[X]) : aeval (ι a) p = ι (p.eval a) := aeval_algebraMap_apply _ a p
  have hinj : Function.Injective ι := algebraMap_injective
  have hre {β : QuadraticAlgebra R (-1) 0} (h : β.im = 0) : ι β.re = β :=
    QuadraticAlgebra.ext (algebraMap_re _) ((algebraMap_im _).trans h.symm)
  refine Finset.card_nbij' (fun β ↦ β.re) ι (fun β hβ ↦ ?_) (fun a ha ↦ ?_)
    (fun β hβ ↦ hre (Finset.mem_filter.1 hβ).2.2) (fun a _ ↦ algebraMap_re a)
  · simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at hβ ⊢
    obtain ⟨hroot, hg, him⟩ := hβ
    obtain ⟨hf, hfβ⟩ := mem_aroots.1 hroot
    rw [← hre him, hι] at hfβ hg
    exact ⟨mem_roots'.2 ⟨hf, (map_eq_zero_iff ι hinj).1 hfβ⟩, fun h ↦ hg (by rw [h, map_zero])⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at ha ⊢
    obtain ⟨hroot, hg⟩ := ha
    obtain ⟨hf, hfa⟩ := mem_roots'.1 hroot
    refine ⟨mem_aroots.2 ⟨hf, by rw [hι, hfa.eq_zero, map_zero]⟩, ?_, algebraMap_im a⟩
    rwa [hι, ne_eq, map_eq_zero_iff ι hinj]

/-- Conjugation exchanges the roots of `f` in `R[i]` in the lower half plane at which `g` does not
vanish with those in the upper half plane. -/
theorem card_filter_roots_map_im_neg (f g : R[X]) :
    ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        β.im < 0 ∧ aeval β g ≠ 0).card =
      ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        0 < β.im ∧ aeval β g ≠ 0).card := by
  have hmem {β : QuadraticAlgebra R (-1) 0}
      (hβ : β ∈ ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
        fun β ↦ aeval β g ≠ 0)) :
      star β ∈ ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter
        fun β ↦ aeval β g ≠ 0) := by
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hβ ⊢
    rw [aeval_star, ne_eq, star_eq_zero]
    exact ⟨star_mem_aroots hβ.1, hβ.2⟩
  refine Finset.card_nbij' star star (fun β hβ ↦ ?_) (fun β hβ ↦ ?_)
    (fun β _ ↦ star_star β) (fun β _ ↦ star_star β)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hβ ⊢
    obtain ⟨hroot, him, hg⟩ := hβ
    obtain ⟨hroot', hg'⟩ := Finset.mem_filter.1 (hmem (Finset.mem_filter.2 ⟨hroot, hg⟩))
    exact ⟨hroot', by rwa [im_star, neg_pos], hg'⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hβ ⊢
    obtain ⟨hroot, him, hg⟩ := hβ
    obtain ⟨hroot', hg'⟩ := Finset.mem_filter.1 (hmem (Finset.mem_filter.2 ⟨hroot, hg⟩))
    exact ⟨hroot', by rwa [im_star, neg_lt_zero], hg'⟩

/-- **Real and non-real roots.** The distinct roots of `f` in `R[i]` at which `g` does not
vanish are the images of the distinct roots `a` of `f` in `R` with `g(a) ≠ 0`, together with the
roots `β` with `Im β > 0` and `g(β) ≠ 0` and their conjugates. -/
theorem card_filter_roots_map_quadraticAlgebra (f g : R[X]) :
    ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
        aeval β g ≠ 0).card =
      (f.roots.toFinset.filter fun a ↦ g.eval a ≠ 0).card +
        2 * ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset.filter fun β ↦
          0 < β.im ∧ aeval β g ≠ 0).card := by
  have h₃ := card_filter_roots_map_im_eq_zero f g
  have h₄ := card_filter_roots_map_im_neg f g
  set S := (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.toFinset
  -- Split the roots by the sign of the imaginary part.
  have h₁ := (S.filter fun β ↦ aeval β g ≠ 0).card_filter_add_card_filter_not fun β ↦ β.im = 0
  have h₂ := ((S.filter fun β ↦ aeval β g ≠ 0).filter
    fun β ↦ ¬β.im = 0).card_filter_add_card_filter_not fun β ↦ 0 < β.im
  have hpos : (S.filter fun β ↦ (aeval β g ≠ 0 ∧ ¬β.im = 0) ∧ 0 < β.im) =
      S.filter fun β ↦ 0 < β.im ∧ aeval β g ≠ 0 :=
    Finset.filter_congr fun β _ ↦ ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.ne'⟩, h.1⟩⟩
  have hneg : (S.filter fun β ↦ (aeval β g ≠ 0 ∧ ¬β.im = 0) ∧ ¬0 < β.im) =
      S.filter fun β ↦ β.im < 0 ∧ aeval β g ≠ 0 :=
    Finset.filter_congr fun β _ ↦ ⟨fun h ↦ ⟨lt_of_le_of_ne (not_lt.1 h.2) h.1.2, h.1.1⟩,
      fun h ↦ ⟨⟨h.2, h.1.ne⟩, not_lt.2 h.1.le⟩⟩
  simp only [Finset.filter_filter] at h₁ h₂
  rw [hpos, hneg] at h₂
  omega

end Polynomial
