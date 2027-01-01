/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
-- `Ideal.span` occurs in `Algebra.mem_map_linearMap_span_singleton_iff`.
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Order.Filter.Basic

/-!
# Spans over a subalgebra

A subalgebra `S` of a commutative algebra `A` acts on `A` by multiplication, so a subset of `A`
spans an `S`-submodule of `A`. For a unit `δ` of `A`, the `S`-span of `δ` is `δ S`: an element
`x` lies in it exactly when `δ⁻¹ x ∈ S`. For instance, for the integral adeles `Ô` of a number
field and a finite idele `δ`, the fractional ideal `δ Ô` consists of the adeles `x` with `δ⁻¹ x`
integral. Likewise, for an `R`-algebra `K` that is a field and `r ∈ R` with nonzero image in `K`,
the image of the ideal `rR` in `K` consists of the `y` with `r⁻¹ y` in the image of `R`.

## Main results

* `Subalgebra.mem_span_singleton_iff_inv_mul_mem`: `x ∈ S ∙ δ ↔ δ⁻¹ x ∈ S` for a unit `δ`.
* `Subalgebra.restrictScalars_span_singleton`: the underlying `R`-submodule of `S ∙ x` is `x S`.
* `Submodule.eventually_mem_span_subalgebra`: if the subalgebras `S i` exhaust `A`, then their spans
  of a set exhaust its `A`-span; here `A` need not be commutative.
* `Algebra.mem_map_linearMap_span_singleton_iff`: `y ∈ rR ⊆ K ↔ r⁻¹ y ∈ R`.
-/

public section

namespace Subalgebra

open scoped Pointwise

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Restricting the `S`-span of `x` to `R` gives the pointwise translate of `S` by `x`. -/
theorem restrictScalars_span_singleton (S : Subalgebra R A) (x : A) :
    (Submodule.span S {x}).restrictScalars R = x • S.toSubmodule := by
  rw [← Submodule.smul_one_eq_span, ← restrictScalars_one]
  ext
  simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists]

/-- For a unit `δ` of a commutative algebra `A` and a subalgebra `S`, an element `x` lies in the
`S`-span of `δ` exactly when `δ⁻¹ x ∈ S`. -/
theorem mem_span_singleton_iff_inv_mul_mem (S : Subalgebra R A) (δ : Aˣ) {x : A} :
    x ∈ Submodule.span S {(δ : A)} ↔ ↑δ⁻¹ * x ∈ S := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [smul_def, ← mul_assoc, mul_comm _ (c : A)]
  · intro h
    exact ⟨⟨_, h⟩, by simp [smul_def, mul_comm, ← mul_assoc]⟩

end Subalgebra

namespace Algebra

variable {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]

/-- An element of `K` lies in the image of the ideal `rR` exactly when its quotient by `r` lies in
the image of `R`, for `r ∈ R` with nonzero image in the field `K`. -/
theorem mem_map_linearMap_span_singleton_iff {r : R} (hr : algebraMap R K r ≠ 0) {y : K} :
    y ∈ (Ideal.span {r}).map (Algebra.linearMap R K) ↔
      (algebraMap R K r)⁻¹ * y ∈ (⊥ : Subalgebra R K) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine mem_bot.2 ⟨a, ?_⟩
    rw [linearMap_apply, map_mul, mul_comm (algebraMap R K a), inv_mul_cancel_left₀ hr]
  · intro h
    obtain ⟨a, ha⟩ := mem_bot.1 h
    refine ⟨a * r, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩, ?_⟩
    rw [linearMap_apply, map_mul, ha, mul_comm, mul_inv_cancel_left₀ hr]

end Algebra

/-- Let `S i` be subalgebras of `A` such that every element of `A` lies in `S i` for all large `i`,
with respect to a filter. Then an element of the `A`-span of a set lies in its `S i`-span for all
large `i`. -/
theorem Submodule.eventually_mem_span_subalgebra {R A M ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] {l : Filter ι} {S : ι → Subalgebra R A}
    (hS : ∀ a, ∀ᶠ i in l, a ∈ S i) {s : Set M} {x : M} (hx : x ∈ span A s) :
    ∀ᶠ i in l, x ∈ span (S i) s := by
  induction hx using span_induction with
  | mem x hx => exact .of_forall fun i ↦ subset_span hx
  | zero => simp
  | add x y _ _ hx hy => filter_upwards [hx, hy] with i hx hy using add_mem hx hy
  | smul a x _ hx =>
    filter_upwards [hx, hS a] with i hx ha
    exact smul_mem _ (⟨a, ha⟩ : S i) hx
