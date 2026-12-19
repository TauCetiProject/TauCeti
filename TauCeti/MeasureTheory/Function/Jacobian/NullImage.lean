/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian.ImageBound
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Null images of sets under differentiable real functions

Let `f : ℝ → ℝ` have a derivative `f' x` within an arbitrary set `A` at every point `x ∈ A`.
The theorem `TauCeti.volume_image_eq_zero_of_ae_deriv_eq_zero` shows that `f(A)` is Lebesgue
null when `f' = 0` almost everywhere on `A`. This file proves the converse: if `f(A)` is null, then
`f' = 0` almost everywhere on `A`, for Lebesgue outer measure and without any measurability
assumption on `A`.

## Main results

* `TauCeti.ae_deriv_eq_zero_of_volume_image_eq_zero`: if `f(A)` is null, then `f' = 0` almost
  everywhere on `A`;
* `TauCeti.volume_image_eq_zero_iff_of_hasDerivWithinAt`: `f(A)` is null if and only if
  `{x ∈ A | f' x ≠ 0}` is null.

## Implementation notes

At a point `x ∈ A` with `f' x ≠ 0` the derivative gives a constant `k` and a radius such that
`|y - x| ≤ k |f y - f x|` for the points `y ∈ A` near `x`. Sorting the points of `{f' ≠ 0}` by
`k`, by the radius `1/(n + 1)` and by the integer part of `x (n + 1)` covers this set by countably
many pieces on which `f` is inverse Lipschitz with constant `k`. Each piece then has measure at
most `k` times that of its image, a subset of the null set `f(A)`
(`AntilipschitzWith.le_hausdorffMeasure_image_of_domRestrict` with Lebesgue measure as the
one-dimensional Hausdorff measure).

## References

* J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Birkhäuser, 2009,
  Theorem 4.6.4, p. 198.
-/

public section

open Set Filter Topology Asymptotics MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {f f' : ℝ → ℝ} {A : Set ℝ}

/-- The points `x ∈ A` with `⌊x (n + 1)⌋ = m` at which `|y - x| ≤ k |f y - f x|` for every
`y ∈ A` with `⌊y (n + 1)⌋ = m`. -/
private def invLipPiece (f : ℝ → ℝ) (A : Set ℝ) (k n : ℕ) (m : ℤ) : Set ℝ :=
  {x ∈ A | ⌊x * (n + 1)⌋ = m ∧ ∀ y ∈ A, ⌊y * (n + 1)⌋ = m → dist y x ≤ k * dist (f y) (f x)}

/-- Membership in `invLipPiece f A k n m`. -/
private theorem mem_invLipPiece {k n : ℕ} {m : ℤ} {x : ℝ} :
    x ∈ invLipPiece f A k n m ↔ x ∈ A ∧ ⌊x * (n + 1)⌋ = m ∧
      ∀ y ∈ A, ⌊y * (n + 1)⌋ = m → dist y x ≤ k * dist (f y) (f x) :=
  Iff.rfl

/-- A piece `invLipPiece f A k n m` of a set `A` with null image `f(A)` is null. -/
private theorem volume_invLipPiece (h : volume (f '' A) = 0) (k n : ℕ) (m : ℤ) :
    volume (invLipPiece f A k n m) = 0 := by
  have hi : AntilipschitzWith k ((invLipPiece f A k n m).domRestrict f) :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      have hx := mem_invLipPiece.1 x.property
      simpa only [Subtype.dist_eq, domRestrict_apply, NNReal.coe_natCast] using
        (mem_invLipPiece.1 y.property).2.2 x hx.1 hx.2.1
  have hle := hi.le_hausdorffMeasure_image_of_domRestrict zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one,
    measure_mono_null (image_mono fun x hx ↦ (mem_invLipPiece.1 hx).1) h, mul_zero] at hle
  exact nonpos_iff_eq_zero.1 hle

/-- A point `x ∈ A` at which the derivative within `A` is nonzero lies in some piece
`invLipPiece f A k n m`. -/
private theorem mem_iUnion_invLipPiece {x : ℝ} (hx : x ∈ A)
    (hf : HasDerivWithinAt f (f' x) A x) (h0 : f' x ≠ 0) :
    x ∈ ⋃ (k : ℕ) (n : ℕ) (m : ℤ), invLipPiece f A k n m := by
  -- The increment of `f` is equivalent to that of its linearization, which bounds `y - x`.
  have hO : (fun y ↦ y - x) =O[𝓝[A] x] fun y ↦ f y - f x := by
    have hmul : (fun y ↦ y - x) =O[𝓝[A] x] fun y ↦ (y - x) • f' x :=
      (isBigO_self_const_mul h0 _ _).congr_right fun y ↦ by rw [smul_eq_mul, mul_comm]
    -- `IsEquivalent u v` is by definition `(u - v) =o v`
    have hlin : (fun y ↦ f y - f x) ~[𝓝[A] x] fun y ↦ (y - x) • f' x :=
      hf.isLittleO.trans_isBigO hmul
    exact hmul.trans hlin.isBigO_symm
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hC)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.2 ⟨⌈C⌉₊, mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⌊x * (n + 1)⌋,
    mem_invLipPiece.2 ⟨hx, rfl, fun y hy hm ↦ ?_⟩⟩⟩⟩
  have hdist : dist y x < δ := by
    have hpos : (0 : ℝ) < n + 1 := n.cast_add_one_pos
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hm
    rw [← sub_mul, abs_mul, abs_of_pos hpos, ← lt_div_iff₀ hpos] at h1
    rw [Real.dist_eq]
    exact h1.trans hn
  calc dist y x ≤ C * dist (f y) (f x) := by
        simpa only [Real.dist_eq, Real.norm_eq_abs] using hball hdist hy
    _ ≤ ⌈C⌉₊ * dist (f y) (f x) := by gcongr; exact Nat.le_ceil C

/-- **Null images, forward direction** (Benedetto–Czaja, Theorem 4.6.4, p. 198): if `f` has a
derivative `f' x` within `A` at every point of an arbitrary set `A` and `f(A)` is Lebesgue null,
then `f' = 0` almost everywhere on `A`. -/
theorem ae_deriv_eq_zero_of_volume_image_eq_zero
    (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x) (h : volume (f '' A) = 0) :
    ∀ᵐ x, x ∈ A → f' x = 0 := by
  refine ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) <| measure_iUnion_null fun k ↦
    measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦ volume_invLipPiece h k n m)
  obtain ⟨hxA, hx0⟩ := not_imp.1 hx
  exact mem_iUnion_invLipPiece hxA (hf x hxA) hx0

/-- **Null images** (Benedetto–Czaja, Theorem 4.6.4, p. 198): if `f` has a derivative `f' x`
within `A` at every point of an arbitrary set `A`, then `f(A)` is Lebesgue null if and only if
`f' = 0` almost everywhere on `A`, that is, `{x ∈ A | f' x ≠ 0}` is null. -/
theorem volume_image_eq_zero_iff_of_hasDerivWithinAt
    (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x) :
    volume (f '' A) = 0 ↔ volume {x ∈ A | f' x ≠ 0} = 0 := by
  have hset : {x ∈ A | f' x ≠ 0} = {x | ¬(x ∈ A → f' x = 0)} := by
    ext x
    simp only [mem_ofPred_eq, not_imp, ne_eq]
  rw [hset, ← ae_iff]
  exact ⟨ae_deriv_eq_zero_of_volume_image_eq_zero hf, volume_image_eq_zero_of_ae_deriv_eq_zero hf⟩

end TauCeti
