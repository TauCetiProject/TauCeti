/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Timelike, null, causal and spacelike vectors

For a bilinear form `b` on a module over an ordered ring, a vector `v` is *timelike* if
`b v v < 0`, *null* if `b v v = 0` and `v ≠ 0`, *causal* if it is timelike or null, and
*spacelike* if `b v v > 0` or `v = 0`. No symmetry, nondegeneracy, signature or finiteness
hypothesis enters the definitions. The zero vector is spacelike and not causal, and every vector
is exactly one of spacelike and causal.

With the sign convention `(−, +, …, +)`, the timelike vectors of a Lorentzian scalar product are
those of negative square. For a form on a finite-dimensional space over a linearly ordered field,
a timelike vector exists exactly when the negative index of inertia is positive, and a nonzero
spacelike vector exactly when the positive index is positive. A nondegenerate symmetric form has a
null vector only if both indices are positive; over `ℝ` the converse holds for any form.

## Main definitions

* `LinearMap.BilinForm.IsTimelike`, `LinearMap.BilinForm.IsNull`, `LinearMap.BilinForm.IsCausal`
  and `LinearMap.BilinForm.IsSpacelike`: the causal character of a vector.

## Main results

* `LinearMap.BilinForm.isCausal_iff`: a vector is causal iff it is nonzero of nonpositive square.
* `LinearMap.BilinForm.isSpacelike_iff_not_isCausal`: spacelike and causal are complementary.
* `LinearMap.BilinForm.isTimelike_smul_iff` and its companions: over a linearly ordered field the
  causal character of a vector is that of every nonzero multiple.
* `LinearMap.BilinForm.isTimelike_neg_iff` and its companions: negating the form exchanges
  timelike and nonzero spacelike vectors and keeps null vectors.
* `LinearMap.BilinForm.exists_isTimelike_iff` and
  `LinearMap.BilinForm.exists_isSpacelike_ne_zero_iff`: existence of timelike and nonzero
  spacelike vectors in terms of the indices of inertia.
* `LinearMap.BilinForm.exists_isTimelike_and_isSpacelike_of_isNull` and
  `LinearMap.BilinForm.IsNull.sigNeg_pos_and_sigPos_pos`: a symmetric form with a null vector `v`
  pairing nontrivially with some vector has timelike and nonzero spacelike vectors, so a
  nondegenerate symmetric form with a null vector has both indices positive.
* `LinearMap.BilinForm.exists_isNull_of_isTimelike_of_isSpacelike` and
  `LinearMap.BilinForm.exists_isNull_iff_of_isSymm_of_nondegenerate`: over `ℝ`, a form with a
  timelike and a nonzero spacelike vector has a null vector; so a nondegenerate symmetric real form
  on a finite-dimensional space has a null vector exactly when both indices are positive.
-/

public section

open QuadraticMap

namespace LinearMap.BilinForm

section Defs

variable {R M : Type*} [CommRing R] [PartialOrder R] [AddCommGroup M] [Module R M]

/-- A vector `v` is *timelike* for the bilinear form `b` if `b v v < 0`. -/
def IsTimelike (b : LinearMap.BilinForm R M) (v : M) : Prop := b v v < 0

/-- A vector `v` is *null* (lightlike) for the bilinear form `b` if `b v v = 0` and `v ≠ 0`. -/
def IsNull (b : LinearMap.BilinForm R M) (v : M) : Prop := b v v = 0 ∧ v ≠ 0

/-- A vector is *causal* for the bilinear form `b` if it is timelike or null. The zero vector is
not causal. -/
def IsCausal (b : LinearMap.BilinForm R M) (v : M) : Prop := b.IsTimelike v ∨ b.IsNull v

/-- A vector `v` is *spacelike* for the bilinear form `b` if `0 < b v v` or `v = 0`. The zero
vector is spacelike. -/
def IsSpacelike (b : LinearMap.BilinForm R M) (v : M) : Prop := 0 < b v v ∨ v = 0

variable {b : LinearMap.BilinForm R M} {v : M}

/-- Unfolds `IsTimelike`. -/
theorem isTimelike_iff : b.IsTimelike v ↔ b v v < 0 := Iff.rfl

omit [PartialOrder R] in
/-- Unfolds `IsNull`. -/
theorem isNull_iff : b.IsNull v ↔ b v v = 0 ∧ v ≠ 0 := Iff.rfl

/-- Unfolds `IsCausal`. -/
theorem isCausal_iff_or : b.IsCausal v ↔ b.IsTimelike v ∨ b.IsNull v := Iff.rfl

/-- Unfolds `IsSpacelike`. -/
theorem isSpacelike_iff : b.IsSpacelike v ↔ 0 < b v v ∨ v = 0 := Iff.rfl

/-- A timelike vector is nonzero. -/
theorem IsTimelike.ne_zero (h : b.IsTimelike v) : v ≠ 0 := by
  rintro rfl
  simp [IsTimelike] at h

omit [PartialOrder R] in
/-- A null vector is nonzero. -/
theorem IsNull.ne_zero (h : b.IsNull v) : v ≠ 0 := h.2

/-- A causal vector is nonzero. -/
theorem IsCausal.ne_zero (h : b.IsCausal v) : v ≠ 0 :=
  h.elim IsTimelike.ne_zero IsNull.ne_zero

/-- A timelike vector is causal. -/
theorem IsTimelike.isCausal (h : b.IsTimelike v) : b.IsCausal v := Or.inl h

/-- A null vector is causal. -/
theorem IsNull.isCausal (h : b.IsNull v) : b.IsCausal v := Or.inr h

variable (b) in
/-- The zero vector is spacelike. -/
@[simp]
theorem isSpacelike_zero : b.IsSpacelike 0 := Or.inr rfl

variable (b) in
/-- The zero vector is not timelike. -/
@[simp]
theorem not_isTimelike_zero : ¬b.IsTimelike 0 := fun h ↦ h.ne_zero rfl

omit [PartialOrder R] in
variable (b) in
/-- The zero vector is not null. -/
@[simp]
theorem not_isNull_zero : ¬b.IsNull 0 := fun h ↦ h.ne_zero rfl

variable (b) in
/-- The zero vector is not causal. -/
@[simp]
theorem not_isCausal_zero : ¬b.IsCausal 0 := fun h ↦ h.ne_zero rfl

/-- The causal character only depends on the restriction of the form to a submodule containing
the vector: timelike vectors. -/
@[simp]
theorem isTimelike_restrict {W : Submodule R M} {w : W} :
    (b.restrict W).IsTimelike w ↔ b.IsTimelike w := Iff.rfl

omit [PartialOrder R] in
/-- Null character of a vector of a submodule, for the restricted form. -/
@[simp]
theorem isNull_restrict {W : Submodule R M} {w : W} :
    (b.restrict W).IsNull w ↔ b.IsNull w := by
  simp [IsNull]

/-- Causal character of a vector of a submodule, for the restricted form. -/
@[simp]
theorem isCausal_restrict {W : Submodule R M} {w : W} :
    (b.restrict W).IsCausal w ↔ b.IsCausal w := by
  simp [IsCausal]

/-- Spacelike character of a vector of a submodule, for the restricted form. -/
@[simp]
theorem isSpacelike_restrict {W : Submodule R M} {w : W} :
    (b.restrict W).IsSpacelike w ↔ b.IsSpacelike w := by
  simp [IsSpacelike]

/-- Timelike vectors are read off the associated quadratic form. -/
theorem isTimelike_iff_toQuadraticMap : b.IsTimelike v ↔ b.toQuadraticMap v < 0 := Iff.rfl

end Defs

section LinearOrder

variable {R M : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]
  {b : LinearMap.BilinForm R M} {v : M}

/-- A vector is causal iff it is nonzero and has nonpositive square. -/
theorem isCausal_iff : b.IsCausal v ↔ b v v ≤ 0 ∧ v ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.elim (fun h ↦ h.le) (fun h ↦ h.1.le), h.ne_zero⟩, fun ⟨hle, hv⟩ ↦ ?_⟩
  rcases hle.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hv⟩

/-- A vector is spacelike iff it is not causal. -/
theorem isSpacelike_iff_not_isCausal : b.IsSpacelike v ↔ ¬b.IsCausal v := by
  rw [isCausal_iff, IsSpacelike, not_and_or, not_le, not_not]

/-- Every vector is causal or spacelike. -/
theorem isCausal_or_isSpacelike (b : LinearMap.BilinForm R M) (v : M) :
    b.IsCausal v ∨ b.IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal]
  exact em _

/-- No vector is both causal and spacelike. -/
theorem IsCausal.not_isSpacelike (h : b.IsCausal v) : ¬b.IsSpacelike v :=
  fun hs ↦ isSpacelike_iff_not_isCausal.mp hs h

variable [IsOrderedRing R]

/-- Negating the form makes the timelike vectors those of positive square. -/
@[simp]
theorem isTimelike_neg_iff : (-b).IsTimelike v ↔ 0 < b v v := by
  simp [IsTimelike]

omit [LinearOrder R] [IsOrderedRing R] in
/-- Negating the form keeps the null vectors. -/
@[simp]
theorem isNull_neg_iff : (-b).IsNull v ↔ b.IsNull v := by
  simp [IsNull]

/-- Negating the form exchanges timelike vectors and nonzero spacelike vectors. -/
@[simp]
theorem isSpacelike_neg_iff : (-b).IsSpacelike v ↔ b.IsTimelike v ∨ v = 0 := by
  simp [IsSpacelike, IsTimelike]

end LinearOrder

section Field

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] {b : LinearMap.BilinForm K M} {v : M} {c : K}

/-- A nonzero multiple of a timelike vector is timelike. -/
theorem isTimelike_smul_iff (hc : c ≠ 0) : b.IsTimelike (c • v) ↔ b.IsTimelike v := by
  simp only [IsTimelike, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hcc h⟩

/-- A nonzero multiple of a null vector is null. -/
theorem isNull_smul_iff (hc : c ≠ 0) : b.IsNull (c • v) ↔ b.IsNull v := by
  simp [IsNull, hc]

/-- A nonzero multiple of a causal vector is causal. -/
theorem isCausal_smul_iff (hc : c ≠ 0) : b.IsCausal (c • v) ↔ b.IsCausal v := by
  rw [IsCausal, IsCausal, isTimelike_smul_iff hc, isNull_smul_iff hc]

/-- A nonzero multiple of a spacelike vector is spacelike. -/
theorem isSpacelike_smul_iff (hc : c ≠ 0) : b.IsSpacelike (c • v) ↔ b.IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal, isSpacelike_iff_not_isCausal, isCausal_smul_iff hc]

variable [FiniteDimensional K M]

variable (b) in
/-- A timelike vector exists exactly when the negative index of inertia is positive. -/
theorem exists_isTimelike_iff : (∃ v, b.IsTimelike v) ↔ 0 < sigNeg b.toQuadraticMap := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero, not_forall]
  simp [IsTimelike]

variable (b) in
/-- A nonzero spacelike vector exists exactly when the positive index of inertia is positive. -/
theorem exists_isSpacelike_ne_zero_iff :
    (∃ v, b.IsSpacelike v ∧ v ≠ 0) ↔ 0 < sigPos b.toQuadraticMap := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← QuadraticForm.forall_nonpos_iff_sigPos_eq_zero, not_forall]
  refine ⟨fun ⟨v, hv, hv0⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, Or.inl (not_le.mp hv), ?_⟩⟩
  · simpa using hv.resolve_right hv0
  · rintro rfl
    simp at hv

omit [FiniteDimensional K M] in
/-- If a symmetric form has a null vector `v` and pairs `v` nontrivially with some vector, then it
has both a timelike and a nonzero spacelike vector. -/
theorem exists_isTimelike_and_isSpacelike_of_isNull (hb : b.IsSymm) (hv : b.IsNull v) {w : M}
    (hw : b v w ≠ 0) : (∃ u, b.IsTimelike u) ∧ ∃ u, b.IsSpacelike u ∧ u ≠ 0 := by
  set x := w - (b w w / (2 * b v w)) • v
  have hvx : b v x = b v w := by simp [x, hv.1]
  have hxv : b x v = b v w := by rw [← hb.eq, hvx]
  have hxx : b x x = 0 := by
    simp only [x, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hv.1, ← hb.eq v w]
    field_simp
    ring
  have hplus : b (v + x) (v + x) = 2 * b v w := by
    simp only [map_add, LinearMap.add_apply, hv.1, hvx, hxv, hxx]
    ring
  have hminus : b (v - x) (v - x) = -(2 * b v w) := by
    simp only [map_sub, LinearMap.sub_apply, hv.1, hvx, hxv, hxx]
    ring
  have ne_zero_of {u : M} (hu : b u u ≠ 0) : u ≠ 0 := by
    rintro rfl
    simp at hu
  rcases hw.lt_or_gt with h | h
  · refine ⟨⟨v + x, ?_⟩, v - x, Or.inl ?_, ne_zero_of ?_⟩ <;>
      simp only [IsTimelike, hplus, hminus] <;> [linarith; linarith; (intro; linarith)]
  · refine ⟨⟨v - x, ?_⟩, v + x, Or.inl ?_, ne_zero_of ?_⟩ <;>
      simp only [IsTimelike, hplus, hminus] <;> [linarith; linarith; (intro; linarith)]

/-- **Null vectors force both indices.** A nondegenerate symmetric form with a null vector has
positive negative and positive indices of inertia. -/
theorem IsNull.sigNeg_pos_and_sigPos_pos (hb : b.IsSymm) (hnd : b.Nondegenerate)
    (hv : b.IsNull v) : 0 < sigNeg b.toQuadraticMap ∧ 0 < sigPos b.toQuadraticMap := by
  obtain ⟨w, hw⟩ : ∃ w, b v w ≠ 0 := by
    by_contra! h
    exact hv.ne_zero (hnd.1 v h)
  obtain ⟨ht, hs⟩ := exists_isTimelike_and_isSpacelike_of_isNull hb hv hw
  exact ⟨(exists_isTimelike_iff b).mp ht, (exists_isSpacelike_ne_zero_iff b).mp hs⟩

end Field

section Real

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {b : LinearMap.BilinForm ℝ M}

/-- Over `ℝ`, a form with a timelike vector `u` and a nonzero spacelike vector `w` has a null
vector, on the segment from `u` to `w`. -/
theorem exists_isNull_of_isTimelike_of_isSpacelike {u w : M} (hu : b.IsTimelike u)
    (hw : b.IsSpacelike w) (hw0 : w ≠ 0) : ∃ v, b.IsNull v := by
  have hw' : 0 < b w w := hw.resolve_right hw0
  set γ : ℝ → M := fun t ↦ (1 - t) • u + t • w
  have hγ (t : ℝ) : b (γ t) (γ t) =
      (1 - t) ^ 2 * b u u + (1 - t) * t * (b u w + b w u) + t ^ 2 * b w w := by
    simp only [γ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hcont : ContinuousOn (fun t ↦ b (γ t) (γ t)) (Set.Icc 0 1) := by
    simp only [hγ]
    fun_prop
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
    (by simp only [hγ]; norm_num [hu.le, hw'.le] : (0 : ℝ) ∈ Set.Icc _ _)
  refine ⟨γ t, hzero, fun h0 ↦ ?_⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [sub_zero, one_smul, zero_smul, add_zero, γ] at hzero
    exact hu.ne hzero
  have hwu : w = (-(1 - t) / t) • u := by
    rw [div_eq_inv_mul, mul_smul, neg_smul, eq_inv_smul_iff₀ ht0, eq_neg_iff_add_eq_zero,
      add_comm]
    exact h0
  have : b w w ≤ 0 := by
    rw [hwu]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hu.le
  linarith

variable [FiniteDimensional ℝ M]

/-- A nondegenerate symmetric real form on a finite-dimensional space has a null vector exactly
when both its indices of inertia are positive. -/
theorem exists_isNull_iff_of_isSymm_of_nondegenerate (hb : b.IsSymm) (hnd : b.Nondegenerate) :
    (∃ v, b.IsNull v) ↔ 0 < sigNeg b.toQuadraticMap ∧ 0 < sigPos b.toQuadraticMap := by
  refine ⟨fun ⟨v, hv⟩ ↦ hv.sigNeg_pos_and_sigPos_pos hb hnd, fun ⟨hn, hp⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := (exists_isTimelike_iff b).mpr hn
  obtain ⟨w, hw, hw0⟩ := (exists_isSpacelike_ne_zero_iff b).mpr hp
  exact exists_isNull_of_isTimelike_of_isSpacelike hu hw hw0

end Real

end LinearMap.BilinForm
