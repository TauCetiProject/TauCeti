/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Basic.Real.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Timelike, null, causal and spacelike vectors

For a bilinear form `b` on a module over an ordered ring, a vector `v` is *timelike* if
`b v v < 0`, *null* if `b v v = 0` and `v ≠ 0`, *causal* if it is timelike or null, and
*spacelike* if `b v v > 0` or `v = 0`. No symmetry, nondegeneracy, signature or finiteness
hypothesis enters the definitions. The zero vector is spacelike and not causal, and when the order
on the ring is linear, every vector is exactly one of spacelike and causal.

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
* `LinearMap.BilinForm.isTimelike_smul_iff` and its companions: over a linearly ordered ring
  acting without zero divisors, the causal character of a vector is that of every nonzero
  multiple.
* `LinearMap.BilinForm.isTimelike_smul_form_iff` and its companions: a positive multiple of a form
  gives every vector the same causal character.
* `LinearMap.BilinForm.IsTimelike.of_finrank_eq_one`: on a line containing a timelike vector, every
  nonzero vector is timelike.
* `LinearMap.BilinForm.isTimelike_neg_iff` and its companions: negating the form exchanges
  timelike and nonzero spacelike vectors and keeps null vectors, for any order on the ring
  compatible with addition.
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
  on a finite-dimensional space has a null vector exactly when both indices are positive. Both
  follow from the classification of anisotropic real forms,
  `QuadraticForm.anisotropic_iff_posDef_or_negDef` and
  `QuadraticForm.anisotropic_iff_sigNeg_eq_zero_or_sigPos_eq_zero`.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), 3, Section 1.3.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 2.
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
@[grind →]
theorem IsTimelike.ne_zero (h : b.IsTimelike v) : v ≠ 0 := by
  rintro rfl
  simp [IsTimelike] at h

omit [PartialOrder R] in
/-- A null vector is nonzero. -/
@[grind →]
theorem IsNull.ne_zero (h : b.IsNull v) : v ≠ 0 := h.2

/-- A causal vector is nonzero. -/
@[grind →]
theorem IsCausal.ne_zero (h : b.IsCausal v) : v ≠ 0 :=
  h.elim IsTimelike.ne_zero IsNull.ne_zero

/-- A timelike vector is causal. -/
@[grind →]
theorem IsTimelike.isCausal (h : b.IsTimelike v) : b.IsCausal v := Or.inl h

/-- A null vector is causal. -/
@[grind →]
theorem IsNull.isCausal (h : b.IsNull v) : b.IsCausal v := Or.inr h

/-- The negative of a timelike vector is timelike. -/
theorem IsTimelike.neg (h : b.IsTimelike v) : b.IsTimelike (-v) := by
  simpa [isTimelike_iff] using h

/-- A timelike vector is not null. -/
theorem IsTimelike.not_isNull (h : b.IsTimelike v) : ¬b.IsNull v :=
  fun hn ↦ h.ne.symm hn.1.symm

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
    (b.restrict W).IsTimelike w ↔ b.IsTimelike w := by
  simp [IsTimelike]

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
theorem isTimelike_iff_toQuadraticMap : b.IsTimelike v ↔ b.toQuadraticMap v < 0 := by
  rw [BilinMap.toQuadraticMap_apply, IsTimelike]

omit [PartialOrder R] in
/-- Null vectors are read off the associated quadratic form. -/
theorem isNull_iff_toQuadraticMap : b.IsNull v ↔ b.toQuadraticMap v = 0 ∧ v ≠ 0 := by
  rw [BilinMap.toQuadraticMap_apply, IsNull]

/-- Causal vectors are read off the associated quadratic form. -/
theorem isCausal_iff_toQuadraticMap :
    b.IsCausal v ↔ b.toQuadraticMap v < 0 ∨ b.toQuadraticMap v = 0 ∧ v ≠ 0 := by
  rw [IsCausal, isTimelike_iff_toQuadraticMap, isNull_iff_toQuadraticMap]

/-- Spacelike vectors are read off the associated quadratic form. -/
theorem isSpacelike_iff_toQuadraticMap : b.IsSpacelike v ↔ 0 < b.toQuadraticMap v ∨ v = 0 := by
  rw [BilinMap.toQuadraticMap_apply, IsSpacelike]

omit [PartialOrder R] in
/-- Negating the form keeps the null vectors. -/
@[simp]
theorem isNull_neg_iff : (-b).IsNull v ↔ b.IsNull v := by
  simp [IsNull]

omit [PartialOrder R] in
/-- A nonzero multiple of a null vector is null. -/
theorem isNull_smul_iff [NoZeroDivisors R] [Module.IsTorsionFree R M] {c : R} (hc : c ≠ 0) :
    b.IsNull (c • v) ↔ b.IsNull v := by
  simp [IsNull, hc, smul_ne_zero_iff_right hc]

omit [PartialOrder R] in
/-- A nonzero multiple of a form has the same null vectors. -/
theorem isNull_smul_form_iff [NoZeroDivisors R] {c : R} (hc : c ≠ 0) :
    (c • b).IsNull v ↔ b.IsNull v := by
  simp [IsNull, hc]

end Defs

section OrderedAddMonoid

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [AddCommGroup M]
  [Module R M] {b : LinearMap.BilinForm R M} {v : M}

/-- Negating the form makes the timelike vectors the nonzero spacelike ones. -/
@[simp]
theorem isTimelike_neg_iff : (-b).IsTimelike v ↔ b.IsSpacelike v ∧ v ≠ 0 := by
  simp only [IsTimelike, IsSpacelike, LinearMap.neg_apply, neg_lt_zero]
  refine ⟨fun h ↦ ⟨Or.inl h, ?_⟩, fun ⟨h, hv⟩ ↦ h.resolve_right hv⟩
  rintro rfl
  simp at h

/-- Negating the form exchanges timelike vectors and nonzero spacelike vectors. -/
@[simp]
theorem isSpacelike_neg_iff : (-b).IsSpacelike v ↔ b.IsTimelike v ∨ v = 0 := by
  simp [IsSpacelike, IsTimelike]

/-- Negating the form makes the causal vectors the nonzero spacelike and the null ones. -/
@[simp]
theorem isCausal_neg_iff : (-b).IsCausal v ↔ b.IsSpacelike v ∧ v ≠ 0 ∨ b.IsNull v := by
  rw [IsCausal, isTimelike_neg_iff, isNull_neg_iff]

end OrderedAddMonoid

section LinearOrder

variable {R M : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]
  {b : LinearMap.BilinForm R M} {v : M}

/-- A vector is causal iff it is nonzero and has nonpositive square. -/
@[grind =]
theorem isCausal_iff : b.IsCausal v ↔ b v v ≤ 0 ∧ v ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.elim (fun h ↦ h.le) (fun h ↦ h.1.le), h.ne_zero⟩, fun ⟨hle, hv⟩ ↦ ?_⟩
  rcases hle.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hv⟩

/-- A vector is spacelike iff it is not causal. -/
@[grind =]
theorem isSpacelike_iff_not_isCausal : b.IsSpacelike v ↔ ¬b.IsCausal v := by
  grind [IsSpacelike]

/-- Every vector is causal or spacelike. -/
theorem isCausal_or_isSpacelike (b : LinearMap.BilinForm R M) (v : M) :
    b.IsCausal v ∨ b.IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal]
  exact em _

/-- No vector is both causal and spacelike. -/
theorem IsCausal.not_isSpacelike (h : b.IsCausal v) : ¬b.IsSpacelike v :=
  fun hs ↦ isSpacelike_iff_not_isCausal.mp hs h

/-- No timelike vector is spacelike. -/
theorem IsTimelike.not_isSpacelike (h : b.IsTimelike v) : ¬b.IsSpacelike v :=
  h.isCausal.not_isSpacelike

/-- No null vector is spacelike. -/
theorem IsNull.not_isSpacelike (h : b.IsNull v) : ¬b.IsSpacelike v :=
  h.isCausal.not_isSpacelike

end LinearOrder

section StrictOrderedRing

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {b : LinearMap.BilinForm R M} {v : M} {c : R}

/-- A nonzero multiple of a timelike vector is timelike. -/
theorem isTimelike_smul_iff (hc : c ≠ 0) : b.IsTimelike (c • v) ↔ b.IsTimelike v := by
  simp only [IsTimelike, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hcc h⟩

/-- A nonzero multiple of a causal vector is causal. -/
theorem isCausal_smul_iff [Module.IsTorsionFree R M] (hc : c ≠ 0) :
    b.IsCausal (c • v) ↔ b.IsCausal v := by
  rw [IsCausal, IsCausal, isTimelike_smul_iff hc, isNull_smul_iff hc]

/-- A nonzero multiple of a spacelike vector is spacelike. -/
theorem isSpacelike_smul_iff [Module.IsTorsionFree R M] (hc : c ≠ 0) :
    b.IsSpacelike (c • v) ↔ b.IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal, isSpacelike_iff_not_isCausal, isCausal_smul_iff hc]

/-- A positive multiple of a form has the same timelike vectors. -/
theorem isTimelike_smul_form_iff (hc : 0 < c) : (c • b).IsTimelike v ↔ b.IsTimelike v :=
  smul_neg_iff_of_pos_left hc

/-- A positive multiple of a form has the same causal vectors. -/
theorem isCausal_smul_form_iff (hc : 0 < c) : (c • b).IsCausal v ↔ b.IsCausal v := by
  rw [IsCausal, IsCausal, isTimelike_smul_form_iff hc, isNull_smul_form_iff hc.ne']

/-- A positive multiple of a form has the same spacelike vectors. -/
theorem isSpacelike_smul_form_iff (hc : 0 < c) : (c • b).IsSpacelike v ↔ b.IsSpacelike v := by
  rw [isSpacelike_iff_not_isCausal, isSpacelike_iff_not_isCausal, isCausal_smul_form_iff hc]

end StrictOrderedRing

section Field

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] {b : LinearMap.BilinForm K M} {v : M}

/-- If a one-dimensional subspace contains a timelike vector, then each of its nonzero vectors is
timelike. -/
theorem IsTimelike.of_finrank_eq_one (hv : b.IsTimelike v) {W : Submodule K M}
    (hW : Module.finrank K W = 1) (hvW : v ∈ W) {w : M} (hwW : w ∈ W) (hw : w ≠ 0) :
    b.IsTimelike w := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hW (x := ⟨v, hvW⟩)
    (fun h ↦ hv.ne_zero (congrArg Subtype.val h)) ⟨w, hwW⟩
  obtain rfl : a • v = w := congrArg Subtype.val ha
  exact (isTimelike_smul_iff (left_ne_zero_of_smul hw)).2 hv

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
  obtain ⟨e, f, hef, hee, hff⟩ := hb.exists_hyperbolic_of_apply_self_eq_zero hv.1
    (w := (b v w)⁻¹ • w) (d := b ((b v w)⁻¹ • w) ((b v w)⁻¹ • w) / 2)
    (by simp [hw]) (by ring)
  have hfe : b f e = 1 := by rw [← hb.eq, hef]
  have hplus : b (e + f) (e + f) = 2 := by
    simp only [map_add, LinearMap.add_apply, hee, hff, hef, hfe]
    norm_num
  have hminus : b (e - f) (e - f) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hee, hff, hef, hfe]
    norm_num
  refine ⟨⟨e - f, by rw [IsTimelike, hminus]; norm_num⟩, e + f, Or.inl (by rw [hplus]; norm_num),
    ?_⟩
  rintro h
  simp [h] at hplus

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

/-- Over `ℝ`, a form with a timelike vector and a nonzero spacelike vector has a null vector: an
anisotropic real form is definite. -/
theorem exists_isNull_of_isTimelike_of_isSpacelike {u w : M} (hu : b.IsTimelike u)
    (hw : b.IsSpacelike w) (hw0 : w ≠ 0) : ∃ v, b.IsNull v := by
  by_contra! h
  have hani : b.toQuadraticMap.Anisotropic :=
    b.anisotropic_toQuadraticMap_iff.mpr fun x hx ↦ not_not.mp fun hx0 ↦ h x ⟨hx, hx0⟩
  rcases (QuadraticForm.anisotropic_iff_posDef_or_negDef _).mp hani with hpos | hneg
  · exact (hpos.nonneg u).not_gt hu
  · exact (hneg.nonneg w).not_gt (neg_lt_zero.mpr (hw.resolve_right hw0))

variable [FiniteDimensional ℝ M]

/-- A nondegenerate symmetric real form on a finite-dimensional space has a null vector exactly
when both its indices of inertia are positive: such a form is isotropic exactly when it is
indefinite. -/
theorem exists_isNull_iff_of_isSymm_of_nondegenerate (hb : b.IsSymm) (hnd : b.Nondegenerate) :
    (∃ v, b.IsNull v) ↔ 0 < sigNeg b.toQuadraticMap ∧ 0 < sigPos b.toQuadraticMap := by
  have hrad : b.toQuadraticMap.radical = ⊥ :=
    (b.radical_toQuadraticMap hb).trans hnd.ker_eq_bot
  have h := QuadraticForm.anisotropic_iff_sigNeg_eq_zero_or_sigPos_eq_zero hrad
  simp only [isNull_iff_toQuadraticMap, Nat.pos_iff_ne_zero, ← not_or, ← h, Anisotropic,
    not_forall, exists_prop]

end Real

end LinearMap.BilinForm
