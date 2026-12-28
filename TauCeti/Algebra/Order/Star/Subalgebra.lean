/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Star.Polarization

/-!
# Star subalgebras of a star-ordered complex algebra and nonnegative elements

In a unital star-ordered complex algebra every element `x` is a complex combination of four
elements `star z * z`, where `z` is `x ± 1` or `x ± I`, by the polarization identity. These `z` lie
in every star subalgebra containing `x`. So inclusion of star subalgebras can be tested on
nonnegative elements, and the commutant of a star-closed set consists of the scalars as soon as its
nonnegative elements are scalars.

## Main results

* `StarSubalgebra.le_of_forall_nonneg_mem`: inclusion of star subalgebras can be tested on
  nonnegative elements.
* `Set.centralizer_eq_range_algebraMap_of_forall_nonneg_mem`: the commutant of a star-closed set is
  scalar as soon as its nonnegative elements are.
-/

public section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [PartialOrder A]
  [StarOrderedRing A]

/-- Inclusion of star subalgebras of a star-ordered complex algebra can be tested on nonnegative
elements. -/
theorem StarSubalgebra.le_of_forall_nonneg_mem {S T : StarSubalgebra ℂ A}
    (h : ∀ x ∈ S, 0 ≤ x → x ∈ T) : S ≤ T := by
  intro x hx
  have hsq {z : A} (hz : z ∈ S) : star z * z ∈ T :=
    h _ (mul_mem (star_mem hz) hz) (star_mul_self_nonneg z)
  have hI : Complex.I • (1 : A) ∈ S := S.smul_mem (one_mem S) _
  have h4 := TauCeti.star_mul_polarization 1 x
  rw [star_one, one_mul] at h4
  have hx4 : (4 : ℂ) • x ∈ T := h4 ▸ sub_mem
    (sub_mem (add_mem (hsq (add_mem hx (one_mem S))) (T.smul_mem (hsq (add_mem hx hI)) _))
      (hsq (sub_mem hx (one_mem S))))
    (T.smul_mem (hsq (sub_mem hx hI)) _)
  simpa using T.smul_mem hx4 (4⁻¹ : ℂ)

/-- The commutant of a star-closed subset of a star-ordered complex algebra consists of the scalars
as soon as its nonnegative elements are scalars. -/
theorem Set.centralizer_eq_range_algebraMap_of_forall_nonneg_mem {s : Set A}
    (hs : ∀ x ∈ s, star x ∈ s)
    (h : ∀ x ∈ s.centralizer, 0 ≤ x → x ∈ Set.range (algebraMap ℂ A)) :
    s.centralizer = Set.range (algebraMap ℂ A) := by
  have hmem {x : A} : x ∈ StarSubalgebra.centralizer ℂ s ↔ x ∈ s.centralizer :=
    (StarSubalgebra.mem_centralizer_iff ℂ).trans
      ⟨fun hx y hy => (hx y hy).1, fun hx y hy => ⟨hx y hy, hx _ (hs y hy)⟩⟩
  have hle : StarSubalgebra.centralizer ℂ s ≤ ⊥ :=
    StarSubalgebra.le_of_forall_nonneg_mem fun x hx hx₀ =>
      StarSubalgebra.mem_bot.2 (h x (hmem.1 hx) hx₀)
  refine Set.Subset.antisymm (fun x hx => StarSubalgebra.mem_bot.1 (hle (hmem.2 hx))) ?_
  rintro _ ⟨z, rfl⟩
  exact Set.algebraMap_mem_centralizer z
