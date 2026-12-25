/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Displacements of points under an affine map

Let `h` be an affine map from a space to itself. The *displacement* of a point `p` is the vector
`h p - p`. If the linear part of `h` fixes the displacement of `p`, the iterates of `h` move `p`
along a line. If in addition the linear part of `h` preserves a quadratic map `Q` with nonnegative
values, `Q (h x - x)` is minimal at `x = p`. Conjugating `h` by an affine automorphism `s` applies
the linear part of `s` to the displacements; for a reflection `s` that fixes `p`, this reflects the
displacement of `p`.

## Main results

* `TauCeti.iterate_apply_eq_nsmul_vadd_of_linear_apply_vsub_eq`: `hⁿ p = p + n (h p - p)`.
* `TauCeti.apply_vsub_self_le_of_linear_apply_vsub_eq`: `p` has minimal displacement.
* `AffineEquiv.conj_apply_vsub_self`: the displacement of `s p` under `s h s⁻¹` is the image of the
  displacement of `p` under `h` by the linear part of `s`.
* `AffineEquiv.conj_apply_sub_self_of_apply_eq_sub_smul`: conjugation by a reflection in a
  hyperplane through `p` reflects the displacement of `p`.

For the existence of such points in a polyhedron, see
`TauCeti.exists_mem_polyhedron_linear_apply_sub_eq`.
-/

public section

namespace TauCeti

/-- If the linear part of `h` fixes the displacement `h p -ᵥ p`, the iterates of `h` move `p` along
a line: `hⁿ p = n (h p -ᵥ p) +ᵥ p`. -/
theorem iterate_apply_eq_nsmul_vadd_of_linear_apply_vsub_eq {R V P : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddTorsor V P] {h : P →ᵃ[R] P} {p : P}
    (hp : h.linear (h p -ᵥ p) = h p -ᵥ p) (n : ℕ) :
    h^[n] p = n • (h p -ᵥ p) +ᵥ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.map_vadd, map_nsmul, hp, succ_nsmul, add_vadd,
      vsub_vadd]

/-- **If the linear part of an affine isometry `h` fixes the displacement of `p`, then `p` has
minimal displacement.** Distances are measured by a quadratic map with nonnegative values. -/
theorem apply_vsub_self_le_of_linear_apply_vsub_eq {R V N P : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup N] [PartialOrder N] [IsOrderedAddMonoid N]
    [Module R N] [AddTorsor V P] {Q : QuadraticMap R V N} (hQ : ∀ x, 0 ≤ Q x) {h : P →ᵃ[R] P}
    (hh : ∀ x, Q (h.linear x) = Q x) {p : P} (hp : h.linear (h p -ᵥ p) = h p -ᵥ p) (x : P) :
    Q (h p -ᵥ p) ≤ Q (h x -ᵥ x) := by
  have hx : h x -ᵥ x = (h p -ᵥ p) + (h.linear (x -ᵥ p) - (x -ᵥ p)) := by
    rw [h.linear_apply_vsub, ← add_sub_assoc, add_comm, vsub_add_vsub_cancel,
      vsub_sub_vsub_cancel_right]
  have hpolar (y z : V) : QuadraticMap.polar Q (h.linear y) (h.linear z) =
      QuadraticMap.polar Q y z :=
    (⟨h.linear, hh⟩ : Q →qᵢ Q).polar_apply y z
  have hperp : QuadraticMap.polar Q (h p -ᵥ p) (h.linear (x -ᵥ p) - (x -ᵥ p)) = 0 := by
    rw [QuadraticMap.polar_sub_right, ← hpolar (h p -ᵥ p) (x -ᵥ p), hp, sub_self]
  rw [hx, QuadraticMap.map_add Q, hperp, add_zero]
  exact le_add_of_nonneg_right (hQ _)

end TauCeti

namespace AffineEquiv

/-- The displacement of `s p` under the conjugate `s h s⁻¹` is the image, under the linear part of
`s`, of the displacement of `p` under `h`. -/
theorem conj_apply_vsub_self {R V P : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddTorsor V P] (s h : P ≃ᵃ[R] P) (p : P) :
    (s * h * s⁻¹) (s p) -ᵥ s p = s.linear (h p -ᵥ p) := by
  simpa [inv_def] using (s.toAffineMap.linear_apply_vsub (h p) p).symm

/-- **Conjugation by a reflection in a hyperplane through `p` reflects the displacement of `p`.**
Here the reflection `s` has the equation `f x = c` and the direction `v`. -/
theorem conj_apply_sub_self_of_apply_eq_sub_smul {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {f : Module.Dual R V} {c : R} {v p : V} {s : V ≃ᵃ[R] V}
    (hs : ∀ x, s x = x - (f x - c) • v) (hp : f p = c) (h : V ≃ᵃ[R] V) :
    (s * h * s⁻¹) p - p = (h p - p) - f (h p - p) • v := by
  have hsp : s p = p := by rw [hs, hp, sub_self, zero_smul, sub_zero]
  have hlin (w : V) : s.linear w = w - f w • v := by
    rw [← add_right_inj (s p), ← s.map_add_eq_add_linear, hs, hsp, map_add, hp, add_sub_cancel_left,
      add_sub_assoc]
  simpa only [hsp, hlin, vsub_eq_sub] using s.conj_apply_vsub_self h p

end AffineEquiv
