/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.Markoff.Hurwitz

import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Rotations on Markoff–Hurwitz conic sections

Swapping two coordinates and then applying a Markoff–Hurwitz Vieta move gives
`markoffHurwitzRotation`, fixing the third coordinate. We restrict it to
`markoffHurwitzConic` (as `markoffHurwitzConicRotation`) and to the nonzero points of the surface
(as `markoffHurwitzNonzeroRotation`), and compute its iterates using powers of
`markoffHurwitzRotationMatrix`, whose characteristic polynomial is quadratic. The rotation
matrix `!![0, 1; -1, a]` has determinant one and trace `a`, and if `μ` is a root of
`X² - a X + 1` then `(1, μ)` is an eigenvector with eigenvalue `μ`. Periodicity of a triple
under a rotation is periodicity of its two moving coordinates under the matrix action.

For `A, B ∈ SL(2, R)` the Fricke identity puts the trace triple `(tr A, tr B, tr (A B))` on the
surface of coefficient `1` and level `tr ⁅A, B⁆ + 2`, and the rotation about the first coordinate
is the trace transformation of `(A, B) ↦ (A, A B)`.

See Bourgain, Gamburd and Sarnak, *Markoff Surfaces and Strong Approximation: 1*,
arXiv:1607.01530, §2.
-/

public section

namespace TauCeti

open scoped Matrix

variable {R : Type*}

/-- The matrix of a Markoff–Hurwitz rotation on the two unfixed coordinates, in cyclic order.
The parameter `a` is the coefficient times the fixed coordinate. -/
def markoffHurwitzRotationMatrix [Zero R] [One R] [Neg R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, a]

/-- The entries of the rotation matrix in cyclic coordinate order. -/
@[simp] theorem markoffHurwitzRotationMatrix_apply [Zero R] [One R] [Neg R]
    (a : R) (j l : Fin 2) :
    markoffHurwitzRotationMatrix a j l = (!![0, 1; -1, a] : Matrix (Fin 2) (Fin 2) R) j l :=
  (rfl)

variable [CommRing R]

/-- Rotate around coordinate `i` by swapping the other coordinates, then mutating `i + 2`
with coefficient `c`. -/
def markoffHurwitzRotation (c : R) (i : Fin 3) : Equiv.Perm (Fin 3 → R) :=
  markoffHurwitzMovePerm c (i + 2) *
    Equiv.piCongrLeft' (fun _ ↦ R) (Equiv.swap (i + 1) (i + 2))

/-- The rotation fixes the coordinate about which it rotates. -/
@[simp] theorem markoffHurwitzRotation_apply_self (c : R) (i : Fin 3) (x : Fin 3 → R) :
    markoffHurwitzRotation c i x i = x i := by
  rw [markoffHurwitzRotation, Equiv.Perm.mul_apply, markoffHurwitzMovePerm_apply]
  fin_cases i <;>
    simp (disch := decide) [Equiv.piCongrLeft'_apply, Equiv.swap_apply_of_ne_of_ne]

/-- The rotation moves coordinate `i + 2` to coordinate `i + 1`. -/
@[simp] theorem markoffHurwitzRotation_apply_add_one (c : R) (i : Fin 3) (x : Fin 3 → R) :
    markoffHurwitzRotation c i x (i + 1) = x (i + 2) := by
  rw [markoffHurwitzRotation, Equiv.Perm.mul_apply, markoffHurwitzMovePerm_apply]
  fin_cases i <;> simp (disch := decide) [Equiv.piCongrLeft'_apply]

/-- The last rotated coordinate is the coefficient times the product of the fixed coordinate
and the new next coordinate, minus the original next coordinate. -/
@[simp] theorem markoffHurwitzRotation_apply_add_two (c : R) (i : Fin 3) (x : Fin 3 → R) :
    markoffHurwitzRotation c i x (i + 2) = c * x i * x (i + 2) - x (i + 1) := by
  rw [markoffHurwitzRotation, Equiv.Perm.mul_apply, markoffHurwitzMovePerm_apply,
    markoffHurwitzMove_apply_self_fin_three]
  fin_cases i <;>
    simp (disch := decide) [Equiv.piCongrLeft'_apply, Equiv.swap_apply_of_ne_of_ne]

/-- The rotation about the first coordinate in the usual order of the triple. -/
@[simp] theorem markoffHurwitzRotation_zero_apply (c : R) (x : Fin 3 → R) :
    markoffHurwitzRotation c 0 x = ![x 0, x 2, c * x 0 * x 2 - x 1] := by
  ext j
  fin_cases j
  · exact markoffHurwitzRotation_apply_self c 0 x
  · exact markoffHurwitzRotation_apply_add_one c 0 x
  · exact markoffHurwitzRotation_apply_add_two c 0 x

/-- The rotation about the second coordinate in the usual order of the triple. -/
@[simp] theorem markoffHurwitzRotation_one_apply (c : R) (x : Fin 3 → R) :
    markoffHurwitzRotation c 1 x = ![c * x 1 * x 0 - x 2, x 1, x 0] := by
  ext j
  fin_cases j
  · exact markoffHurwitzRotation_apply_add_two c 1 x
  · exact markoffHurwitzRotation_apply_self c 1 x
  · exact markoffHurwitzRotation_apply_add_one c 1 x

/-- The rotation about the third coordinate in the usual order of the triple. -/
@[simp] theorem markoffHurwitzRotation_two_apply (c : R) (x : Fin 3 → R) :
    markoffHurwitzRotation c 2 x = ![x 1, c * x 2 * x 1 - x 0, x 2] := by
  ext j
  fin_cases j
  · exact markoffHurwitzRotation_apply_add_one c 2 x
  · exact markoffHurwitzRotation_apply_add_two c 2 x
  · exact markoffHurwitzRotation_apply_self c 2 x

/-- Rotation fixes the zero triple. -/
@[simp] theorem markoffHurwitzRotation_zero (c : R) (i : Fin 3) :
    markoffHurwitzRotation c i (0 : Fin 3 → R) = 0 := by
  ext j
  fin_cases i <;> fin_cases j <;> simp

/-- Only the zero triple rotates to zero. -/
@[simp] theorem markoffHurwitzRotation_eq_zero_iff (c : R) (i : Fin 3) (x : Fin 3 → R) :
    markoffHurwitzRotation c i x = 0 ↔ x = 0 := by
  simpa only [markoffHurwitzRotation_zero] using
    (markoffHurwitzRotation c i).apply_eq_iff_eq (x := x) (y := 0)

/-- A rotation is a product of two generators of the unsigned group. -/
theorem markoffHurwitzRotation_mem_markoffHurwitzUnsignedGroup (c : R) (i : Fin 3) :
    markoffHurwitzRotation c i ∈ markoffHurwitzUnsignedGroup 3 c :=
  mul_mem (markoffHurwitzMovePerm_mem_markoffHurwitzUnsignedGroup c _)
    (piCongrLeft'_mem_markoffHurwitzUnsignedGroup c _)

/-- Each conic rotation preserves every unsigned orbit. -/
theorem mapsTo_markoffHurwitzRotation_orbit_markoffHurwitzUnsignedGroup
    (c : R) (x : Fin 3 → R) (i : Fin 3) :
    Set.MapsTo (markoffHurwitzRotation c i) (MulAction.orbit (markoffHurwitzUnsignedGroup 3 c) x)
      (MulAction.orbit (markoffHurwitzUnsignedGroup 3 c) x) := by
  simpa only [Subgroup.smul_def, Equiv.Perm.smul_def] using
    MulAction.mapsTo_smul_orbit
      (⟨_, markoffHurwitzRotation_mem_markoffHurwitzUnsignedGroup c i⟩ :
        markoffHurwitzUnsignedGroup 3 c) x

/-- A rotation with coefficient `c` belongs to the corresponding Markoff–Hurwitz group. -/
theorem markoffHurwitzRotation_mem_markoffHurwitzGroup (c : R) (i : Fin 3) :
    markoffHurwitzRotation c i ∈ markoffHurwitzGroup 3 c :=
  markoffHurwitzUnsignedGroup_le_markoffHurwitzGroup 3 c
    (markoffHurwitzRotation_mem_markoffHurwitzUnsignedGroup c i)

/-- The section of the nonzero Markoff–Hurwitz surface of coefficient `c` and level `k`
with `x i = a`. -/
def markoffHurwitzConic (c k : R) (i : Fin 3) (a : R) : Set (Fin 3 → R) :=
  {x | x ∈ markoffHurwitzSet 3 c k ∧ x ≠ 0 ∧ x i = a}

/-- Membership in the conic means being a nonzero point at the given level with the
prescribed coordinate. -/
@[simp] theorem mem_markoffHurwitzConic_iff {c k : R} {i : Fin 3} {a : R} {x : Fin 3 → R} :
    x ∈ markoffHurwitzConic c k i a ↔ x ∈ markoffHurwitzSet 3 c k ∧ x ≠ 0 ∧ x i = a := Iff.rfl

/-- The conic equation in cyclic order, with the fixed coordinate substituted. -/
theorem mem_markoffHurwitzConic_iff_of_apply_eq
    {i : Fin 3} {c k a : R} {x : Fin 3 → R} (hx : x i = a) :
    x ∈ markoffHurwitzConic c k i a ↔
      a ^ 2 + x (i + 1) ^ 2 + x (i + 2) ^ 2 =
        c * a * x (i + 1) * x (i + 2) + k ∧ x ≠ 0 := by
  rw [mem_markoffHurwitzConic_iff, mem_markoffHurwitzSet_three_iff i, and_iff_left hx, hx]

/-- The rotation about `i` preserves the nonzero conic at every value of coordinate `i`. -/
@[simp↓] theorem markoffHurwitzRotation_mem_markoffHurwitzConic_iff (c k : R) (i : Fin 3) (a : R)
    (x : Fin 3 → R) :
    markoffHurwitzRotation c i x ∈ markoffHurwitzConic c k i a ↔
      x ∈ markoffHurwitzConic c k i a := by
  simp only [mem_markoffHurwitzConic_iff, markoffHurwitzRotation_apply_self, ne_eq,
    markoffHurwitzRotation_eq_zero_iff,
    apply_mem_markoffHurwitzSet_iff (markoffHurwitzRotation_mem_markoffHurwitzGroup c i)]

/-- The rotation as a permutation of the conic with coordinate `i` fixed at `a`. -/
def markoffHurwitzConicRotation (c k : R) (i : Fin 3) (a : R) :
    Equiv.Perm (markoffHurwitzConic c k i a) :=
  (markoffHurwitzRotation c i).subtypePerm
    (markoffHurwitzRotation_mem_markoffHurwitzConic_iff c k i a)

/-- The rotation on a conic acts by the ambient rotation on its underlying triple. -/
@[simp] theorem markoffHurwitzConicRotation_apply_coe {c k : R} {i : Fin 3} {a : R}
    (x : markoffHurwitzConic c k i a) :
    ↑(markoffHurwitzConicRotation c k i a x) = markoffHurwitzRotation c i (x : Fin 3 → R) := by
  exact congrArg Subtype.val (Equiv.Perm.subtypePerm_apply _ _ _)

/-- Iteration on a conic acts by the same number of ambient rotations. -/
@[simp] theorem coe_markoffHurwitzConicRotation_pow_apply {c k : R} {i : Fin 3} {a : R}
    (n : ℕ) (x : markoffHurwitzConic c k i a) :
    ↑((markoffHurwitzConicRotation c k i a ^ n) x) =
      (markoffHurwitzRotation c i ^ n) (x : Fin 3 → R) := by
  rw [markoffHurwitzConicRotation, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply]

/-- The rotation `markoffHurwitzRotation c i` about coordinate `i`, as a permutation of the nonzero
points of the Markoff–Hurwitz surface of coefficient `c` and level `k`. -/
def markoffHurwitzNonzeroRotation (c k : R) (i : Fin 3) :
    Equiv.Perm ↥(markoffHurwitzSet 3 c k \ {0}) :=
  (markoffHurwitzRotation c i).subtypePerm fun x ↦ by
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, markoffHurwitzRotation_eq_zero_iff,
      apply_mem_markoffHurwitzSet_iff (markoffHurwitzRotation_mem_markoffHurwitzGroup c i)]

/-- The rotation of a nonzero point is the ambient rotation of the underlying triple. -/
@[simp] theorem coe_markoffHurwitzNonzeroRotation_apply {c k : R} {i : Fin 3}
    (x : ↥(markoffHurwitzSet 3 c k \ {0})) :
    ↑(markoffHurwitzNonzeroRotation c k i x) = markoffHurwitzRotation c i (x : Fin 3 → R) :=
  congrArg Subtype.val (Equiv.Perm.subtypePerm_apply _ _ _)

/-- The powers of the rotation of the nonzero points act as the powers of the ambient rotation. -/
@[simp] theorem coe_markoffHurwitzNonzeroRotation_pow_apply {c k : R} {i : Fin 3} (n : ℕ)
    (x : ↥(markoffHurwitzSet 3 c k \ {0})) :
    ↑((markoffHurwitzNonzeroRotation c k i ^ n) x) =
      (markoffHurwitzRotation c i ^ n) (x : Fin 3 → R) := by
  rw [markoffHurwitzNonzeroRotation, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply]

/-- A nonzero point has the same period under the rotation of the nonzero points as its
underlying triple has under the ambient rotation. -/
theorem minimalPeriod_markoffHurwitzNonzeroRotation {c k : R} {i : Fin 3}
    (x : ↥(markoffHurwitzSet 3 c k \ {0})) :
    Function.minimalPeriod (markoffHurwitzNonzeroRotation c k i) x =
      Function.minimalPeriod (markoffHurwitzRotation c i) (x : Fin 3 → R) :=
  (Function.Semiconj.minimalPeriod_eq_of_injective (f := Subtype.val)
    (fun y ↦ coe_markoffHurwitzNonzeroRotation_apply y) Subtype.val_injective x).symm

/-- Multiplication by the rotation matrix gives the two unfixed coordinates after rotation. -/
theorem markoffHurwitzRotationMatrix_mulVec (c : R) (i : Fin 3) (x : Fin 3 → R) :
    markoffHurwitzRotationMatrix (c * x i) *ᵥ ![x (i + 1), x (i + 2)] =
      ![markoffHurwitzRotation c i x (i + 1), markoffHurwitzRotation c i x (i + 2)] := by
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg, add_comm]

/-- Every iterate of a rotation fixes its chosen coordinate. -/
@[simp] theorem markoffHurwitzRotation_pow_apply_self (c : R) (i : Fin 3) (x : Fin 3 → R)
    (n : ℕ) : (markoffHurwitzRotation c i ^ n) x i = x i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, markoffHurwitzRotation_apply_self, ih]

/-- Powers of the rotation matrix compute the corresponding iterates on the two unfixed
coordinates. -/
theorem markoffHurwitzRotationMatrix_pow_mulVec (c : R) (i : Fin 3) (x : Fin 3 → R) (n : ℕ) :
    markoffHurwitzRotationMatrix (c * x i) ^ n *ᵥ ![x (i + 1), x (i + 2)] =
      ![(markoffHurwitzRotation c i ^ n) x (i + 1),
        (markoffHurwitzRotation c i ^ n) x (i + 2)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    rw [pow_succ', Equiv.Perm.mul_apply, ← markoffHurwitzRotationMatrix_mulVec,
      markoffHurwitzRotation_pow_apply_self]

/-- The rotation matrix has characteristic polynomial `X² - aX + 1`. -/
@[simp↓]
theorem charpoly_markoffHurwitzRotationMatrix (a : R) :
    (markoffHurwitzRotationMatrix a).charpoly =
      Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 := by
  nontriviality R
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp

/-- The rotation commutes with ring homomorphisms, with the coefficient mapped. -/
theorem comp_markoffHurwitzRotation {S : Type*} [CommRing S] (f : R →+* S) (c : R) (i : Fin 3)
    (x : Fin 3 → R) :
    f ∘ markoffHurwitzRotation c i x = markoffHurwitzRotation (f c) i (f ∘ x) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp

/-- The rotation matrix in coordinates. -/
theorem markoffHurwitzRotationMatrix_def (a : R) :
    markoffHurwitzRotationMatrix a = !![0, 1; -1, a] :=
  Matrix.ext (markoffHurwitzRotationMatrix_apply a)

/-- The rotation matrix has determinant one. -/
@[simp]
theorem det_markoffHurwitzRotationMatrix (a : R) : (markoffHurwitzRotationMatrix a).det = 1 := by
  simp [markoffHurwitzRotationMatrix_def, Matrix.det_fin_two_of]

/-- The rotation matrix has trace `a`. -/
@[simp]
theorem trace_markoffHurwitzRotationMatrix (a : R) :
    (markoffHurwitzRotationMatrix a).trace = a := by
  simp [markoffHurwitzRotationMatrix_def, Matrix.trace_fin_two_of]

/-- The rotation matrix sends `(b, c)` to `(c, a c - b)`. Not `@[simp]`: Mathlib's simp lemma
`Matrix.mulVec_fin_two` already rewrites its left-hand side. -/
theorem markoffHurwitzRotationMatrix_mulVec_vecCons (a b c : R) :
    markoffHurwitzRotationMatrix a *ᵥ ![b, c] = ![c, a * c - b] := by
  ext j
  fin_cases j
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- The rotation matrix commutes with ring homomorphisms. -/
@[simp]
theorem markoffHurwitzRotationMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    (markoffHurwitzRotationMatrix a).map f = markoffHurwitzRotationMatrix (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Powers of the rotation matrix acting on vectors commute with ring homomorphisms, with the
trace mapped. -/
theorem comp_markoffHurwitzRotationMatrix_pow_mulVec {S : Type*} [CommRing S] (f : R →+* S)
    (a : R) (n : ℕ) (v : Fin 2 → R) :
    f ∘ (markoffHurwitzRotationMatrix a ^ n *ᵥ v) =
      markoffHurwitzRotationMatrix (f a) ^ n *ᵥ (f ∘ v) := by
  ext j
  rw [Function.comp_apply, RingHom.map_mulVec, Matrix.map_pow, markoffHurwitzRotationMatrix_map]

/-- A triple is `n`-periodic under the rotation about `i` exactly when the `n`-th power of the
rotation matrix of `c * x i` fixes the two other coordinates. -/
theorem isPeriodicPt_markoffHurwitzRotation_iff {c : R} {i : Fin 3} {n : ℕ} {x : Fin 3 → R} :
    Function.IsPeriodicPt (markoffHurwitzRotation c i) n x ↔
      markoffHurwitzRotationMatrix (c * x i) ^ n *ᵥ ![x (i + 1), x (i + 2)] =
        ![x (i + 1), x (i + 2)] := by
  rw [markoffHurwitzRotationMatrix_pow_mulVec, Function.IsPeriodicPt, Function.IsFixedPt,
    Equiv.Perm.iterate_eq_pow]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have h₁ := congrFun h 0
  have h₂ := congrFun h 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  exact funext_fin_three i (markoffHurwitzRotation_pow_apply_self c i x n) h₁ h₂

/-- If `μ` is a root of `X² - a X + 1`, then `(1, μ)` is an eigenvector of the rotation matrix
with eigenvalue `μ`. -/
theorem markoffHurwitzRotationMatrix_mulVec_eigenvector {a μ : R}
    (hμ : μ ^ 2 - a * μ + 1 = 0) :
    markoffHurwitzRotationMatrix a *ᵥ ![1, μ] = μ • ![1, μ] := by
  rw [markoffHurwitzRotationMatrix_mulVec_vecCons]
  ext j
  fin_cases j
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul]
    linear_combination -hμ

/-- If `μ` is a root of `X² - a X + 1`, then the powers of the rotation matrix act on the
eigenvector `(1, μ)` through the powers of `μ`. -/
theorem markoffHurwitzRotationMatrix_pow_mulVec_eigenvector {a μ : R}
    (hμ : μ ^ 2 - a * μ + 1 = 0) (n : ℕ) :
    markoffHurwitzRotationMatrix a ^ n *ᵥ ![1, μ] = μ ^ n • ![1, μ] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      markoffHurwitzRotationMatrix_mulVec_eigenvector hμ, smul_smul, pow_succ]

end TauCeti

/-! ### Trace triples of pairs in `SL(2, R)` -/

namespace Matrix.SpecialLinearGroup

open TauCeti
open scoped commutatorElement MatrixGroups

variable {R : Type*} [CommRing R]

/-- **The Fricke identity on the Markoff–Hurwitz surface.** The trace triple
`(tr A, tr B, tr (A B))` of a pair in `SL(2, R)` lies on the Markoff–Hurwitz surface
`x² + y² + z² = x y z + k` of coefficient `1` and level `k = tr ⁅A, B⁆ + 2`. -/
theorem traceTriple_mem_markoffHurwitzSet (A B : SL(2, R)) :
    ![(A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] ∈
      markoffHurwitzSet 3 1 (((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace + 2) := by
  rw [mem_markoffHurwitzSet, Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, cons_val]
  ring

/-- The rotation `(x, y, z) ↦ (x, z, x z - y)` about the first coordinate sends the trace triple of
`(A, B)` to the trace triple of `(A, A B)`: it is the trace transformation of the transvection
`(a, b) ↦ (a, a b)` of the free group on `a, b`. -/
theorem markoffHurwitzRotation_traceTriple (A B : SL(2, R)) :
    markoffHurwitzRotation 1 0 ![(A : Matrix (Fin 2) (Fin 2) R).trace,
        (B : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] =
      ![(A : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * (A * B) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] := by
  rw [markoffHurwitzRotation_zero_apply, ← mul_assoc, ← sq,
    Matrix.SpecialLinearGroup.trace_sq_mul_fin_two]
  simp

end Matrix.SpecialLinearGroup
