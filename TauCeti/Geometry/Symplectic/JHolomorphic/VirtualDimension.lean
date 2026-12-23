/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# The virtual dimension of a moduli space of marked pseudoholomorphic curves

The *virtual dimension* of the moduli space of closed pseudoholomorphic curves of genus `g` with
`n` marked points and first Chern number `c = ⟨c₁(TX, J), β⟩`, in a target `(X, J)` of real
dimension `2 m`, is the integer

`v(m, g, n, c) = 2 ((m - 3) (1 - g) + c + n)`

(`TauCeti.virtualDimension`). It is a signed integer, with no truncation: it can be negative, and
for an unstable domain it is not read off the empty moduli space of domains. The class `β` and the
almost complex structure enter only through the number `c`.

This file proves the arithmetic of `v` used in the deformation theory of marked and nodal curves:

* `v = D + 2 n`, where `D(g, c) = (m - 3) (2 - 2 g) + 2 c` is the unmarked virtual dimension
  (`TauCeti.unmarkedVirtualDimension`);
* `v` is even, and each marked point adds `2`;
* `v` is the Riemann–Roch index `m (2 - 2 g) + 2 c` of the linearized operator plus
  `6 g - 6 + 2 n`, the signed dimension of the deformations of the marked domain;
* gluing at a node: two marked points are matched, which imposes `2 m` real conditions, and the
  nodal curves have codimension `2` in the glued moduli space.

The virtual dimension of a multiple cover, from the Riemann–Hurwitz formula, is in
`TauCeti.Geometry.Symplectic.JHolomorphic.MultipleCover`.

## Main definitions

* `TauCeti.unmarkedVirtualDimension`: the unmarked virtual dimension `(m - 3) (2 - 2 g) + 2 c`.
* `TauCeti.virtualDimension`: the virtual dimension `2 ((m - 3) (1 - g) + c + n)`.

## Main results

* `TauCeti.virtualDimension_eq_unmarkedVirtualDimension_add`: `v = D + 2 n`.
* `TauCeti.even_virtualDimension`: `v` is even.
* `TauCeti.virtualDimension_eq_index_add`: `v` as an index plus the dimension of the deformations
  of the domain.
* `TauCeti.virtualDimension_add_virtualDimension_sub`,
  `TauCeti.virtualDimension_add_two_marks_sub`: the codimension of the curves with a separating or
  a nonseparating node.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012.
-/

public section

namespace TauCeti

/-- The unmarked virtual dimension `(m - 3)(2 - 2 g) + 2 c` of a closed pseudoholomorphic curve of
genus `g` and first Chern number `c` in a target of complex dimension `m`. -/
def unmarkedVirtualDimension (m : ℤ) (g : ℕ) (c : ℤ) : ℤ :=
  (m - 3) * (2 - 2 * g) + 2 * c

/-- The defining formula of `TauCeti.unmarkedVirtualDimension`. -/
theorem unmarkedVirtualDimension_def (m : ℤ) (g : ℕ) (c : ℤ) :
    unmarkedVirtualDimension m g c = (m - 3) * (2 - 2 * g) + 2 * c := by
  rw [unmarkedVirtualDimension]

/-- **The virtual dimension** `2 ((m - 3) (1 - g) + c + n)` of the moduli space of closed
pseudoholomorphic curves of genus `g` with `n` marked points and first Chern number `c` in a target
of complex dimension `m`. It is a signed integer. -/
def virtualDimension (m : ℤ) (g n : ℕ) (c : ℤ) : ℤ :=
  2 * ((m - 3) * (1 - g) + c + n)

/-- The defining formula of `TauCeti.virtualDimension`. -/
theorem virtualDimension_def (m : ℤ) (g n : ℕ) (c : ℤ) :
    virtualDimension m g n c = 2 * ((m - 3) * (1 - g) + c + n) := by
  rw [virtualDimension]

/-- The virtual dimension with `n` marked points is the unmarked virtual dimension plus `2 n`. -/
theorem virtualDimension_eq_unmarkedVirtualDimension_add (m : ℤ) (g n : ℕ) (c : ℤ) :
    virtualDimension m g n c = unmarkedVirtualDimension m g c + 2 * n := by
  rw [virtualDimension_def, unmarkedVirtualDimension_def]
  ring

/-- Without marked points the virtual dimension is the unmarked virtual dimension. -/
@[simp]
theorem virtualDimension_zero_marks (m : ℤ) (g : ℕ) (c : ℤ) :
    virtualDimension m g 0 c = unmarkedVirtualDimension m g c := by
  simp [virtualDimension_eq_unmarkedVirtualDimension_add]

/-- The virtual dimension is even. -/
theorem even_virtualDimension (m : ℤ) (g n : ℕ) (c : ℤ) : Even (virtualDimension m g n c) :=
  virtualDimension_def m g n c ▸ even_two_mul _

/-- Each marked point adds `2` to the virtual dimension. -/
theorem virtualDimension_succ_marks (m : ℤ) (g n : ℕ) (c : ℤ) :
    virtualDimension m g (n + 1) c = virtualDimension m g n c + 2 := by
  simp only [virtualDimension_def]
  push_cast
  ring

/-- The virtual dimension is the index `m (2 - 2 g) + 2 c` of the linearized Cauchy–Riemann
operator on the closed domain, given by the Riemann–Roch formula, plus `6 g - 6 + 2 n`. The latter
is the signed dimension of the deformations of the marked domain modulo its infinitesimal
automorphisms, also when the domain is unstable. -/
theorem virtualDimension_eq_index_add (m : ℤ) (g n : ℕ) (c : ℤ) :
    virtualDimension m g n c = (m * (2 - 2 * g) + 2 * c) + (6 * g - 6 + 2 * n) := by
  rw [virtualDimension_def]
  ring

/-- For a point target, with `m = 0` and `c = 0`, the virtual dimension is `6 g - 6 + 2 n`, the
real dimension of the moduli space of marked curves in the stable range. -/
theorem virtualDimension_zero_target (g n : ℕ) :
    virtualDimension 0 g n 0 = 6 * g - 6 + 2 * n := by
  rw [virtualDimension_def]
  ring

/-- **A separating node has codimension two.** Curves of genus `g₁` and `g₂`, with `n₁ + 1` and
`n₂ + 1` marked points, are joined at their last marked points: the matching of the two values in
the target imposes `2 m` real conditions. The resulting dimension is `2` less than that for the
glued curve, of genus `g₁ + g₂`, with `n₁ + n₂` marked points and Chern number `c₁ + c₂`. -/
theorem virtualDimension_add_virtualDimension_sub (m : ℤ) (g₁ g₂ n₁ n₂ : ℕ) (c₁ c₂ : ℤ) :
    virtualDimension m g₁ (n₁ + 1) c₁ + virtualDimension m g₂ (n₂ + 1) c₂ - 2 * m =
      virtualDimension m (g₁ + g₂) (n₁ + n₂) (c₁ + c₂) - 2 := by
  simp only [virtualDimension_def]
  push_cast
  ring

/-- **A nonseparating node has codimension two.** Two of the `n + 2` marked points of a curve of
genus `g` are joined: the matching of the two values in the target imposes `2 m` real conditions.
The resulting dimension is `2` less than that for the glued curve, of genus `g + 1`, with `n`
marked points. -/
theorem virtualDimension_add_two_marks_sub (m : ℤ) (g n : ℕ) (c : ℤ) :
    virtualDimension m g (n + 2) c - 2 * m = virtualDimension m (g + 1) n c - 2 := by
  simp only [virtualDimension_def]
  push_cast
  ring

/-! ### Examples -/

/-- Rational curves of Chern number zero in a target of complex dimension three. -/
example : virtualDimension 3 0 0 0 = 0 := by simp [virtualDimension_def]

/-- Degree-one maps to `ℂP¹` with three marked points. -/
example : virtualDimension 1 0 3 2 = 6 := by simp [virtualDimension_def]

/-- An elliptic curve in a K3 surface. -/
example : virtualDimension 2 1 0 0 = 0 := by simp [virtualDimension_def]

/-- The virtual dimension can be negative: curves of genus two and Chern number `-2` in a target of
complex dimension two. -/
example : virtualDimension 2 2 0 (-2) = -2 := by simp [virtualDimension_def]

/-- Lines in `ℂP²` with two marked points: the dimension of `ℂP² × ℂP²`. -/
example : virtualDimension 2 0 2 3 = 8 := by simp [virtualDimension_def]

/-- The constant class with `(g, n) = (0, 3)`: the virtual dimension is the real dimension of the
target. -/
example (m : ℤ) : virtualDimension m 0 3 0 = 2 * m := by simp [virtualDimension_def]

/-- The constant class with `(g, n) = (0, 2)`: the virtual dimension `2 m - 2` is nonnegative for
`m ≥ 1`, although the moduli space is empty because the domain is unstable. -/
example (m : ℤ) : virtualDimension m 0 2 0 = 2 * m - 2 := by
  simp only [virtualDimension_def]
  push_cast
  ring

end TauCeti
