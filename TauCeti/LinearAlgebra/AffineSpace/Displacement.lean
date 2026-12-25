/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Displacements of points under an affine map

Let `h` be an affine map from a space to itself. The *displacement* of a point `p` is the vector
`h p - p`. If the linear part of `h` fixes the displacement of `p`, the iterates of `h` move `p`
along a line. If in addition the linear part of `h` preserves a quadratic form `Q` with nonnegative
values, `Q (h x - x)` is minimal at `x = p`. Conjugating `h` by a reflection that fixes `p` reflects
the displacement of `p`.

## Main results

* `TauCeti.iterate_apply_eq_nsmul_vadd_of_linear_apply_vsub_eq`: `hⁿ p = p + n (h p - p)`.
* `TauCeti.apply_vsub_self_le_of_linear_apply_vsub_eq`: `p` has minimal displacement.
* `TauCeti.conj_apply_sub_self_of_apply_eq_sub_smul`: conjugation by a reflection in a hyperplane
  through `p` reflects the displacement of `p`.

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
minimal displacement.** -/
theorem apply_vsub_self_le_of_linear_apply_vsub_eq {R V P : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [AddTorsor V P]
    {Q : QuadraticForm R V} (hQ : ∀ x, 0 ≤ Q x) {h : P →ᵃ[R] P} (hh : ∀ x, Q (h.linear x) = Q x)
    {p : P} (hp : h.linear (h p -ᵥ p) = h p -ᵥ p) (x : P) : Q (h p -ᵥ p) ≤ Q (h x -ᵥ x) := by
  obtain ⟨B, hB, rfl⟩ := Q.exists_isSymm_toQuadraticMap_eq two_ne_zero.isUnit
  simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hQ hh ⊢
  have hx : h x -ᵥ x = (h p -ᵥ p) + (h.linear (x -ᵥ p) - (x -ᵥ p)) := by
    rw [h.linear_apply_vsub, ← add_sub_assoc, add_comm, vsub_add_vsub_cancel,
      vsub_sub_vsub_cancel_right]
  have hiso : B.IsOrthogonal h.linear := LinearMap.isOrthogonal_of_forall_apply_same _
    (IsRegular.of_ne_zero two_ne_zero).left hB hh
  have hperp : B (h p -ᵥ p) (h.linear (x -ᵥ p) - (x -ᵥ p)) = 0 := by
    rw [map_sub, ← hiso (h p -ᵥ p) (x -ᵥ p), hp, sub_self]
  rw [hx]
  generalize h.linear (x -ᵥ p) - (x -ᵥ p) = y at hperp ⊢
  generalize h p -ᵥ p = d at hperp ⊢
  have hsymm : B y d = B d y := by simpa using hB.eq y d
  simpa [hsymm, hperp] using hQ y

/-- **Conjugation by a reflection in a hyperplane through `p` reflects the displacement of `p`.**
Here the reflection `s` has the equation `f x = c` and the direction `v`. -/
theorem conj_apply_sub_self_of_apply_eq_sub_smul {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {f : Module.Dual R V} {c : R} {v p : V} {s : V ≃ᵃ[R] V} (hs : ∀ x, s x = x - (f x - c) • v)
    (hp : f p = c) (h : V ≃ᵃ[R] V) :
    (s * h * s⁻¹) p - p = (h p - p) - f (h p - p) • v := by
  have hsp : s⁻¹ p = p := by
    rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hs, hp, sub_self, zero_smul, sub_zero]
  simp only [AffineEquiv.coe_mul, Function.comp_apply, hsp, hs, map_sub, hp]
  abel

end TauCeti
