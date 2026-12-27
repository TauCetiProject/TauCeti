/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# Isotropic vectors of a quadratic form on a plane

Let `Q` be a quadratic form on a two-dimensional vector space over a field `K`, of any
characteristic. In coordinates `Q` is a binary quadratic form `a x² + b x y + c y²`, and unless it
is zero its zeros fill at most two lines through the origin. This file says which lines occur:

* if `Q` is nonzero with nonzero radical, the zeros of `Q` are exactly one line, the radical;
* if `Q` has zero radical and a nonzero zero, the zeros of `Q` are exactly two distinct lines.

In the remaining case, that of a form with only the trivial zero, there is no such line.

The bound by two lines and the case of a nonzero radical hold for quadratic maps with values in any
vector space over `K`.

## Main results

* `QuadraticMap.eq_zero_of_three_isotropic`: a quadratic map on a plane that vanishes at three
  pairwise linearly independent vectors is zero.
* `QuadraticMap.exists_forall_apply_eq_zero_imp_mem_span_singleton_or`: the zeros of a nonzero
  quadratic map on a plane lie on at most two lines.
* `QuadraticMap.exists_forall_apply_eq_zero_iff_mem_span_singleton`: the zeros of a nonzero
  quadratic map on a plane with nonzero radical form one line.
* `QuadraticMap.exists_forall_apply_eq_zero_iff_mem_span_singleton_or`: the zeros of an isotropic
  quadratic form on a plane with zero radical form two distinct lines.
-/

public section

open Module

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Map

variable {N : Type*} [AddCommGroup N] [Module K N] {Q : QuadraticMap K V N}

/-- A quadratic map on a plane that vanishes at two linearly independent vectors `u, v` with
`polar Q u v = 0` is zero. -/
theorem eq_zero_of_isotropic_of_polar_eq_zero (hV : finrank K V = 2) {u v : V}
    (hu : Q u = 0) (hv : Q v = 0) (huv : LinearIndependent K ![u, v]) (h : polar Q u v = 0) :
    Q = 0 := by
  ext x
  have hx : x ∈ Submodule.span K (Set.range ![u, v]) :=
    (huv.span_eq_top_of_card_eq_finrank (by simp [hV])) ▸ Submodule.mem_top
  rw [Matrix.range_cons_cons_empty] at hx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  simp [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_left, polar_smul_right, hu, hv, h]

/-- **Three isotropic lines.** A quadratic map on a plane that vanishes at three pairwise
linearly independent vectors is zero. -/
theorem eq_zero_of_three_isotropic (hV : finrank K V = 2) {u v w : V}
    (hu : Q u = 0) (hv : Q v = 0) (hw : Q w = 0) (huv : LinearIndependent K ![u, v])
    (huw : LinearIndependent K ![u, w]) (hvw : LinearIndependent K ![v, w]) : Q = 0 := by
  refine eq_zero_of_isotropic_of_polar_eq_zero hV hu hv huv ?_
  have hx : w ∈ Submodule.span K (Set.range ![u, v]) :=
    (huv.span_eq_top_of_card_eq_finrank (by simp [hV])) ▸ Submodule.mem_top
  rw [Matrix.range_cons_cons_empty] at hx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  -- `Q (a u + b v) = a b polar Q u v`, and neither `a` nor `b` is zero.
  have ha : a ≠ 0 := by
    rintro rfl
    exact (LinearIndependent.pair_iff' (hvw.ne_zero 0)).1 hvw b (by simp)
  have hb : b ≠ 0 := by
    rintro rfl
    exact (LinearIndependent.pair_iff' (huw.ne_zero 0)).1 huw a (by simp)
  simpa [QuadraticMap.map_add, QuadraticMap.map_smul, polar_smul_left, polar_smul_right, hu, hv,
    ha, hb] using hw

/-- The zeros of a nonzero quadratic map on a plane lie on at most two lines through the
origin. -/
theorem exists_forall_apply_eq_zero_imp_mem_span_singleton_or (hV : finrank K V = 2)
    (hQ : Q ≠ 0) : ∃ v w : V, ∀ u, Q u = 0 → u ∈ K ∙ v ∨ u ∈ K ∙ w := by
  by_contra! h
  -- Choose three isotropic vectors, each outside the lines of the previous ones.
  obtain ⟨u, hu, hu0, -⟩ := h 0 0
  obtain ⟨v, hv, hvu, -⟩ := h u u
  obtain ⟨w, hw, hwu, hwv⟩ := h u v
  rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hu0
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvu (Submodule.zero_mem _)
  have key {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) : LinearIndependent K ![x, y] :=
    (LinearIndependent.pair_iff' hx).2 fun a ha ↦ hy (Submodule.mem_span_singleton.2 ⟨a, ha⟩)
  exact hQ (eq_zero_of_three_isotropic hV hu hv hw (key hu0 hvu) (key hu0 hwu) (key hv0 hwv))

/-- The zeros of a nonzero quadratic map on a plane whose radical is nonzero are exactly one line
through the origin. -/
theorem exists_forall_apply_eq_zero_iff_mem_span_singleton (hV : finrank K V = 2) (hQ : Q ≠ 0)
    (hrad : Q.radical ≠ ⊥) : ∃ v : V, v ≠ 0 ∧ ∀ u, Q u = 0 ↔ u ∈ K ∙ v := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad
  obtain ⟨hQv, hpv⟩ := mem_radical_iff.1 hv
  refine ⟨v, hv0, fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩⟩
  · by_contra huv
    refine hQ (eq_zero_of_isotropic_of_polar_eq_zero hV hQv hu
      ((LinearIndependent.pair_iff' hv0).2 fun a ha ↦ huv ?_) ?_)
    · exact Submodule.mem_span_singleton.2 ⟨a, ha⟩
    · simpa using LinearMap.congr_fun hpv u
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [QuadraticMap.map_smul, hQv, smul_zero]

end Map

/-- The zeros of an isotropic quadratic form on a plane whose radical is zero are exactly two
distinct lines through the origin. -/
theorem exists_forall_apply_eq_zero_iff_mem_span_singleton_or {Q : QuadraticForm K V}
    (hV : finrank K V = 2) (hrad : Q.radical = ⊥) (hiso : ¬Q.Anisotropic) :
    ∃ v w : V, LinearIndependent K ![v, w] ∧ ∀ u, Q u = 0 ↔ u ∈ K ∙ v ∨ u ∈ K ∙ w := by
  obtain ⟨v, w, -, hv, hw, hvw⟩ := exists_isotropic_pair_of_radical_eq_bot hrad hiso
  refine ⟨v, w, QuadraticForm.linearIndependent_pair_of_polar_eq_one hv hw hvw, fun u ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1
    (QuadraticForm.span_pair_eq_top_of_polar_eq_one hV hv hw hvw ▸ Submodule.mem_top (x := u))
  rw [QuadraticForm.apply_smul_add_smul_of_polar_eq_one hv hw hvw, mul_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact .inr (Submodule.mem_span_singleton.2 ⟨b, by simp⟩)
    · exact .inl (Submodule.mem_span_singleton.2 ⟨a, by simp⟩)
  · have hli := LinearIndependent.pair_iff.1
      (QuadraticForm.linearIndependent_pair_of_polar_eq_one hv hw hvw)
    rintro (h | h) <;> obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    · exact .inr (hli (a - c) b (by rw [sub_smul, hc]; abel)).2
    · exact .inl (hli a (b - c) (by rw [sub_smul, hc]; abel)).1

end QuadraticMap
