/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Causal characters of vectors for a bilinear form

A bilinear form `B` over an ordered ring partitions the vectors of a module into three disjoint
causal types according to the sign of `B v v`:

* `LinearMap.BilinForm.IsTimelike`: `B v v < 0`;
* `LinearMap.BilinForm.IsNull`: `B v v = 0` and `v ≠ 0`;
* `LinearMap.BilinForm.IsSpacelike`: `0 < B v v` or `v = 0`;

with `LinearMap.BilinForm.IsCausal` meaning timelike or null. In particular, the zero vector is
spacelike and not causal (following Minguzzi 2019, §1.3, p. 7).

These predicates apply without any symmetry, nondegeneracy, signature, or finite-dimensionality
hypothesis. In finite dimensions over an ordered field, a timelike vector exists exactly when
`sigNeg B.toQuadraticMap > 0`, and a nonzero vector of positive square exists exactly when
`sigPos B.toQuadraticMap > 0`. For a nondegenerate symmetric real bilinear form on a
finite-dimensional space, a null vector exists exactly when both `sigPos B.toQuadraticMap` and
`sigNeg B.toQuadraticMap` are positive.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), 3, §1.3.
* B. O'Neill, *Semi-Riemannian Geometry* (1983), Chapter 2.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section Definitions

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- A vector `v` is *timelike* for a bilinear form `B` if `B v v < 0`. -/
def IsTimelike [LT R] (B : BilinForm R V) (v : V) : Prop :=
  B v v < 0

/-- A vector `v` is *null* (lightlike) for a bilinear form `B` if `B v v = 0` and `v ≠ 0`. -/
def IsNull (B : BilinForm R V) (v : V) : Prop :=
  B v v = 0 ∧ v ≠ 0

/-- A vector `v` is *causal* for a bilinear form `B` if it is timelike or null; in particular, `0`
is not causal. -/
def IsCausal [LT R] (B : BilinForm R V) (v : V) : Prop :=
  B.IsTimelike v ∨ B.IsNull v

/-- A vector `v` is *spacelike* for a bilinear form `B` if `0 < B v v` or `v = 0`. -/
def IsSpacelike [LT R] (B : BilinForm R V) (v : V) : Prop :=
  0 < B v v ∨ v = 0

end Definitions

section Basic

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- A vector is null if and only if its self-pairing is zero and it is nonzero. -/
theorem isNull_iff (B : BilinForm R V) (v : V) : B.IsNull v ↔ B v v = 0 ∧ v ≠ 0 :=
  Iff.rfl

/-- A null vector has zero self-pairing. -/
theorem IsNull.apply_self_eq_zero {B : BilinForm R V} {v : V} (hv : B.IsNull v) : B v v = 0 :=
  hv.1

/-- A null vector is nonzero. -/
theorem IsNull.ne_zero {B : BilinForm R V} {v : V} (hv : B.IsNull v) : v ≠ 0 :=
  hv.2

/-- The zero vector is not null. -/
@[simp]
theorem not_isNull_zero (B : BilinForm R V) : ¬ B.IsNull 0 :=
  fun h ↦ h.2 rfl

/-- Every nonzero vector with zero self-pairing is null, hence causal. -/
theorem IsNull.of_apply_self_eq_zero {B : BilinForm R V} {v : V} (h0 : B v v = 0) (hv : v ≠ 0) :
    B.IsNull v :=
  ⟨h0, hv⟩

section Preorder

variable [Preorder R] {B : BilinForm R V} {v : V}

/-- A vector is timelike if and only if its self-pairing is negative. -/
theorem isTimelike_iff (B : BilinForm R V) (v : V) : B.IsTimelike v ↔ B v v < 0 :=
  Iff.rfl

/-- A vector is causal if and only if it is timelike or null. -/
theorem isCausal_iff (B : BilinForm R V) (v : V) :
    B.IsCausal v ↔ B.IsTimelike v ∨ B.IsNull v :=
  Iff.rfl

/-- A vector is spacelike if and only if its self-pairing is positive or it is zero. -/
theorem isSpacelike_iff (B : BilinForm R V) (v : V) :
    B.IsSpacelike v ↔ 0 < B v v ∨ v = 0 :=
  Iff.rfl

/-- The zero vector is not timelike. -/
@[simp]
theorem not_isTimelike_zero (B : BilinForm R V) : ¬ B.IsTimelike 0 := by
  simp [IsTimelike]

/-- The zero vector is not causal. -/
@[simp]
theorem not_isCausal_zero (B : BilinForm R V) : ¬ B.IsCausal 0 := by
  simp [IsCausal]

/-- The zero vector is spacelike. -/
@[simp]
theorem isSpacelike_zero (B : BilinForm R V) : B.IsSpacelike 0 :=
  Or.inr rfl

/-- A timelike vector has negative self-pairing. -/
theorem IsTimelike.lt_zero (hv : B.IsTimelike v) : B v v < 0 :=
  hv

/-- A timelike vector is nonzero. -/
theorem IsTimelike.ne_zero (hv : B.IsTimelike v) : v ≠ 0 := by
  rintro rfl
  exact B.not_isTimelike_zero hv

/-- A timelike vector is causal. -/
theorem IsTimelike.isCausal (hv : B.IsTimelike v) : B.IsCausal v :=
  Or.inl hv

/-- A null vector is causal. -/
theorem IsNull.isCausal (hv : B.IsNull v) : B.IsCausal v :=
  Or.inr hv

/-- A causal vector is nonzero. -/
theorem IsCausal.ne_zero (hv : B.IsCausal v) : v ≠ 0 :=
  hv.elim IsTimelike.ne_zero IsNull.ne_zero

/-- A causal vector has nonpositive self-pairing. -/
theorem IsCausal.apply_self_nonpos (hv : B.IsCausal v) : B v v ≤ 0 :=
  hv.elim (fun h ↦ h.le) fun h ↦ h.1.le

/-- A timelike vector is not null. -/
theorem IsTimelike.not_isNull (hv : B.IsTimelike v) : ¬ B.IsNull v :=
  fun h ↦ hv.ne h.1

/-- A timelike vector is not spacelike. -/
theorem IsTimelike.not_isSpacelike (hv : B.IsTimelike v) : ¬ B.IsSpacelike v := by
  rintro (h | rfl)
  · exact hv.asymm h
  · exact B.not_isTimelike_zero hv

/-- A null vector is not timelike. -/
theorem IsNull.not_isTimelike (hv : B.IsNull v) : ¬ B.IsTimelike v :=
  fun h ↦ h.not_isNull hv

/-- A null vector is not spacelike. -/
theorem IsNull.not_isSpacelike (hv : B.IsNull v) : ¬ B.IsSpacelike v := by
  rintro (h | rfl)
  · exact h.ne' hv.1
  · exact hv.2 rfl

/-- A spacelike vector is not timelike. -/
theorem IsSpacelike.not_isTimelike (hv : B.IsSpacelike v) : ¬ B.IsTimelike v :=
  fun h ↦ h.not_isSpacelike hv

/-- A spacelike vector is not null. -/
theorem IsSpacelike.not_isNull (hv : B.IsSpacelike v) : ¬ B.IsNull v :=
  fun h ↦ h.not_isSpacelike hv

/-- A spacelike vector is not causal. -/
theorem IsSpacelike.not_isCausal (hv : B.IsSpacelike v) : ¬ B.IsCausal v :=
  fun h ↦ h.elim hv.not_isTimelike hv.not_isNull

/-- A causal vector is not spacelike. -/
theorem IsCausal.not_isSpacelike (hv : B.IsCausal v) : ¬ B.IsSpacelike v :=
  fun h ↦ h.not_isCausal hv

/-- A spacelike vector has nonnegative self-pairing. -/
theorem IsSpacelike.apply_self_nonneg (hv : B.IsSpacelike v) : 0 ≤ B v v := by
  rcases hv with h | rfl
  · exact h.le
  · simp

end Preorder

section PartialOrder

variable [PartialOrder R]

/-- A vector is causal if and only if it is nonzero with nonpositive self-pairing. -/
theorem isCausal_iff_apply_self_nonpos_and_ne_zero (B : BilinForm R V) (v : V) :
    B.IsCausal v ↔ B v v ≤ 0 ∧ v ≠ 0 := by
  refine ⟨fun hv ↦ ⟨hv.apply_self_nonpos, hv.ne_zero⟩, fun ⟨hle, hne⟩ ↦ ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hne⟩

/-- All vectors are spacelike if and only if the associated quadratic form is positive definite. -/
theorem forall_isSpacelike_iff_posDef (B : BilinForm R V) :
    (∀ v, B.IsSpacelike v) ↔ B.toQuadraticMap.PosDef := by
  refine ⟨fun h v hv ↦ (h v).resolve_right hv, fun h v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact Or.inr rfl
  · exact Or.inl (h v hv)

end PartialOrder

section LinearOrder

variable [LinearOrder R]

/-- Every vector is timelike, null, or spacelike. -/
theorem isTimelike_or_isNull_or_isSpacelike (B : BilinForm R V) (v : V) :
    B.IsTimelike v ∨ B.IsNull v ∨ B.IsSpacelike v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact Or.inr (Or.inr (B.isSpacelike_zero))
  · rcases lt_trichotomy (B v v) 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, hv⟩)
    · exact Or.inr (Or.inr (Or.inl h))

/-- A vector is spacelike if and only if it is not causal. -/
theorem isSpacelike_iff_not_isCausal (B : BilinForm R V) (v : V) :
    B.IsSpacelike v ↔ ¬ B.IsCausal v := by
  refine ⟨IsSpacelike.not_isCausal, fun h ↦ ?_⟩
  rcases B.isTimelike_or_isNull_or_isSpacelike v with ht | hn | hs
  · exact absurd ht.isCausal h
  · exact absurd hn.isCausal h
  · exact hs

end LinearOrder

end Basic

section VectorOperations

section RingVector

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Negating a vector preserves being null. -/
@[simp]
theorem isNull_neg_iff (B : BilinForm R V) (v : V) : B.IsNull (-v) ↔ B.IsNull v := by
  simp [IsNull]

/-- Negating the bilinear form preserves being null. -/
@[simp]
theorem neg_isNull_iff (B : BilinForm R V) (v : V) : (-B).IsNull v ↔ B.IsNull v := by
  simp [IsNull]

variable [Preorder R]

/-- Negating a vector preserves being timelike. -/
@[simp]
theorem isTimelike_neg_iff (B : BilinForm R V) (v : V) : B.IsTimelike (-v) ↔ B.IsTimelike v := by
  simp [IsTimelike]

/-- Negating a vector preserves being causal. -/
@[simp]
theorem isCausal_neg_iff (B : BilinForm R V) (v : V) : B.IsCausal (-v) ↔ B.IsCausal v := by
  simp [IsCausal]

/-- Negating a vector preserves being spacelike. -/
@[simp]
theorem isSpacelike_neg_iff (B : BilinForm R V) (v : V) : B.IsSpacelike (-v) ↔ B.IsSpacelike v := by
  simp [IsSpacelike]

end RingVector

section OrderedRingVector

variable {R V : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- A vector is timelike for `-B` if and only if `0 < B v v`. -/
theorem neg_isTimelike_iff (B : BilinForm R V) (v : V) :
    (-B).IsTimelike v ↔ 0 < B v v := by
  simp [IsTimelike]

/-- A vector is spacelike for `-B` if and only if `B v v < 0 ∨ v = 0`. -/
theorem neg_isSpacelike_iff (B : BilinForm R V) (v : V) :
    (-B).IsSpacelike v ↔ B.IsTimelike v ∨ v = 0 := by
  simp [IsSpacelike, IsTimelike]

end OrderedRingVector

section ScalingForm

variable {R V : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- Scaling a bilinear form by a positive scalar preserves timelike vectors. -/
@[simp]
theorem isTimelike_smul_of_pos {a : R} (ha : 0 < a) (B : BilinForm R V) (v : V) :
    (a • B).IsTimelike v ↔ B.IsTimelike v := by
  simp [IsTimelike, mul_neg_iff, ha, ha.not_gt]

/-- Scaling a bilinear form by a nonzero scalar preserves null vectors. -/
@[simp]
theorem isNull_smul_of_ne_zero {a : R} (ha : a ≠ 0) (B : BilinForm R V) (v : V) :
    (a • B).IsNull v ↔ B.IsNull v := by
  simp [IsNull, ha]

/-- Scaling a bilinear form by a positive scalar preserves causal vectors. -/
@[simp]
theorem isCausal_smul_of_pos {a : R} (ha : 0 < a) (B : BilinForm R V) (v : V) :
    (a • B).IsCausal v ↔ B.IsCausal v := by
  simp [IsCausal, ha, ha.ne']

/-- Scaling a bilinear form by a positive scalar preserves spacelike vectors. -/
@[simp]
theorem isSpacelike_smul_of_pos {a : R} (ha : 0 < a) (B : BilinForm R V) (v : V) :
    (a • B).IsSpacelike v ↔ B.IsSpacelike v := by
  simp [isSpacelike_iff_not_isCausal, ha]

/-- Scaling a bilinear form by a negative scalar sends vectors with `0 < B v v` to timelike
vectors. -/
@[simp]
theorem isTimelike_smul_of_neg {a : R} (ha : a < 0) (B : BilinForm R V) (v : V) :
    (a • B).IsTimelike v ↔ 0 < B v v := by
  simp [IsTimelike, mul_neg_iff, ha, ha.not_gt]

/-- Scaling a bilinear form by a negative scalar sends `B`-timelike vectors (and `0`) to spacelike
vectors. -/
@[simp]
theorem isSpacelike_smul_of_neg {a : R} (ha : a < 0) (B : BilinForm R V) (v : V) :
    (a • B).IsSpacelike v ↔ B.IsTimelike v ∨ v = 0 := by
  simp [IsSpacelike, IsTimelike, mul_pos_iff, ha, ha.not_gt]

end ScalingForm

section ScalingVector

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Scaling a vector by a nonzero scalar preserves being null. -/
@[simp]
theorem isNull_smul_iff {c : K} (hc : c ≠ 0) (B : BilinForm K V) (v : V) :
    B.IsNull (c • v) ↔ B.IsNull v := by
  simp [IsNull, hc]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Scaling a vector by a nonzero scalar preserves being timelike. -/
@[simp]
theorem isTimelike_smul_iff {c : K} (hc : c ≠ 0) (B : BilinForm K V) (v : V) :
    B.IsTimelike (c • v) ↔ B.IsTimelike v := by
  rw [IsTimelike, smul_left, smul_right, ← mul_assoc, mul_neg_iff]
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp [IsTimelike, hc2, hc2.not_gt]

/-- Scaling a vector by a nonzero scalar preserves being causal. -/
@[simp]
theorem isCausal_smul_iff {c : K} (hc : c ≠ 0) (B : BilinForm K V) (v : V) :
    B.IsCausal (c • v) ↔ B.IsCausal v := by
  simp [IsCausal, hc]

/-- Scaling a vector by a nonzero scalar preserves being spacelike. -/
@[simp]
theorem isSpacelike_smul_iff {c : K} (hc : c ≠ 0) (B : BilinForm K V) (v : V) :
    B.IsSpacelike (c • v) ↔ B.IsSpacelike v := by
  simp [isSpacelike_iff_not_isCausal, hc]

end ScalingVector

end VectorOperations

section PullbackAndIsometry

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Pulling a form back along an injective linear map preserves and reflects null vectors. -/
theorem isNull_compl₁₂_iff (B : BilinForm R V) {f : W →ₗ[R] V} (hf : Function.Injective f)
    (w : W) : IsNull (B.compl₁₂ f f) w ↔ B.IsNull (f w) := by
  simp [IsNull, map_eq_zero_iff f hf]

/-- Restriction to a submodule preserves and reflects null vectors. -/
@[simp]
theorem isNull_restrict_iff (B : BilinForm R V) (S : Submodule R V) (w : S) :
    (B.restrict S).IsNull w ↔ B.IsNull (w : V) :=
  B.isNull_compl₁₂_iff S.injective_subtype w

/-- An isometric equivalence preserves and reflects null vectors. -/
@[simp]
theorem IsometryEquiv.isNull_iff {B : BilinForm R V} {B' : BilinForm R W}
    (e : B.IsometryEquiv B') (v : V) : B'.IsNull (e v) ↔ B.IsNull v := by
  simp [IsNull]

variable [LT R]

/-- Pulling a form back along a linear map preserves and reflects timelike vectors. -/
@[simp]
theorem isTimelike_compl₁₂_iff (B : BilinForm R V) (f : W →ₗ[R] V) (w : W) :
    IsTimelike (B.compl₁₂ f f) w ↔ B.IsTimelike (f w) :=
  Iff.rfl

/-- Restriction to a submodule preserves and reflects timelike vectors. -/
@[simp]
theorem isTimelike_restrict_iff (B : BilinForm R V) (S : Submodule R V) (w : S) :
    (B.restrict S).IsTimelike w ↔ B.IsTimelike (w : V) :=
  Iff.rfl

/-- Pulling a form back along an injective linear map preserves and reflects causal vectors. -/
theorem isCausal_compl₁₂_iff (B : BilinForm R V) {f : W →ₗ[R] V} (hf : Function.Injective f)
    (w : W) : IsCausal (B.compl₁₂ f f) w ↔ B.IsCausal (f w) := by
  simp [IsCausal, isNull_compl₁₂_iff, hf]

/-- Restriction to a submodule preserves and reflects causal vectors. -/
@[simp]
theorem isCausal_restrict_iff (B : BilinForm R V) (S : Submodule R V) (w : S) :
    (B.restrict S).IsCausal w ↔ B.IsCausal (w : V) :=
  B.isCausal_compl₁₂_iff S.injective_subtype w

/-- Pulling a form back along an injective linear map preserves and reflects spacelike vectors. -/
theorem isSpacelike_compl₁₂_iff (B : BilinForm R V) {f : W →ₗ[R] V} (hf : Function.Injective f)
    (w : W) : IsSpacelike (B.compl₁₂ f f) w ↔ B.IsSpacelike (f w) := by
  simp [IsSpacelike, map_eq_zero_iff f hf]

/-- Restriction to a submodule preserves and reflects spacelike vectors. -/
@[simp]
theorem isSpacelike_restrict_iff (B : BilinForm R V) (S : Submodule R V) (w : S) :
    (B.restrict S).IsSpacelike w ↔ B.IsSpacelike (w : V) :=
  B.isSpacelike_compl₁₂_iff S.injective_subtype w

/-- An isometric equivalence preserves and reflects timelike vectors. -/
@[simp]
theorem IsometryEquiv.isTimelike_iff {B : BilinForm R V} {B' : BilinForm R W}
    (e : B.IsometryEquiv B') (v : V) : B'.IsTimelike (e v) ↔ B.IsTimelike v := by
  simp [IsTimelike]

/-- An isometric equivalence preserves and reflects causal vectors. -/
@[simp]
theorem IsometryEquiv.isCausal_iff {B : BilinForm R V} {B' : BilinForm R W}
    (e : B.IsometryEquiv B') (v : V) : B'.IsCausal (e v) ↔ B.IsCausal v := by
  simp [IsCausal]

/-- An isometric equivalence preserves and reflects spacelike vectors. -/
@[simp]
theorem IsometryEquiv.isSpacelike_iff {B : BilinForm R V} {B' : BilinForm R W}
    (e : B.IsometryEquiv B') (v : V) : B'.IsSpacelike (e v) ↔ B.IsSpacelike v := by
  simp [IsSpacelike]

end PullbackAndIsometry

section Signature

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A timelike vector exists if and only if the negative index of inertia is positive. -/
theorem exists_isTimelike_iff_sigNeg_pos (B : BilinForm K V) :
    (∃ v, B.IsTimelike v) ↔ 0 < _root_.sigNeg B.toQuadraticMap := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
  simp [IsTimelike]

/-- A nonzero vector of positive self-pairing exists if and only if the positive index of inertia
is positive. -/
theorem exists_apply_self_pos_iff_sigPos_pos (B : BilinForm K V) :
    (∃ v, 0 < B v v) ↔ 0 < _root_.sigPos B.toQuadraticMap := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← QuadraticForm.forall_nonpos_iff_sigPos_eq_zero]
  simp

end Signature

section RealNullExistence

/-- On any real vector space, a bilinear form that takes both a negative and a positive diagonal
value admits a nonzero null vector along the segment joining the two vectors. Symmetry and
finite-dimensionality are not needed. -/
theorem exists_isNull_of_isTimelike_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} {x y : V} (hx : B.IsTimelike x) (hy : 0 < B y y) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, B.IsNull ((1 - t) • x + t • y) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 * B x x + t ^ 2 * B y y + (1 - t) * t * (B x y + B y x)
  have hf (t : ℝ) : B ((1 - t) • x + t • y) ((1 - t) • x + t • y) = f t := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, f,
      pow_two]
    ring
  have hcont : Continuous f := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    refine ⟨?_, ?_⟩
    · simpa [f] using hx.le
    · simpa [f] using hy.le
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  have ht_ne0 : t ≠ 0 := fun h ↦ by
    have : B x x = 0 := by simpa [f, h] using ht
    exact hx.ne this
  have ht_ne1 : t ≠ 1 := fun h ↦ by
    have : B y y = 0 := by simpa [f, h] using ht
    exact hy.ne' this
  refine ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm ht_ne0), lt_of_le_of_ne ht1 ht_ne1⟩, (hf t).trans ht, ?_⟩
  intro hzero
  have hcomb : (1 - t) • x = -(t • y) := eq_neg_of_add_eq_zero_left hzero
  have heq := congrArg (fun v ↦ B v v) hcomb
  simp only [map_smul, LinearMap.smul_apply, map_neg, LinearMap.neg_apply, smul_eq_mul] at heq
  have hle : (1 - t) * ((1 - t) * B x x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hx.le)
  have hpos : 0 < t * (t * B y y) :=
    mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht_ne0))
      (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht_ne0)) hy)
  linarith

/-- For a nondegenerate symmetric real bilinear form on a finite-dimensional space, a null vector
exists if and only if both indices of inertia are positive. -/
theorem exists_isNull_iff_sigPos_pos_and_sigNeg_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hsymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (∃ v, B.IsNull v) ↔
      0 < _root_.sigPos B.toQuadraticMap ∧ 0 < _root_.sigNeg B.toQuadraticMap := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  constructor
  · rintro ⟨v, hv0, hvne⟩
    have hani : ¬ B.toQuadraticMap.Anisotropic := fun h ↦
      hvne (h v (by simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using hv0))
    have hrad : B.toQuadraticMap.radical = ⊥ := by
      rw [B.radical_toQuadraticMap hsymm, hnd.ker_eq_bot]
    rw [QuadraticForm.anisotropic_iff_sigNeg_eq_zero_or_sigPos_eq_zero hrad] at hani
    push Not at hani
    exact ⟨Nat.pos_iff_ne_zero.mpr hani.2, Nat.pos_iff_ne_zero.mpr hani.1⟩
  · rintro ⟨hpos, hneg⟩
    obtain ⟨y, hy⟩ := B.exists_apply_self_pos_iff_sigPos_pos.mpr hpos
    obtain ⟨x, hx⟩ := B.exists_isTimelike_iff_sigNeg_pos.mpr hneg
    obtain ⟨t, -, ht⟩ := exists_isNull_of_isTimelike_of_pos hx hy
    exact ⟨_, ht⟩

end RealNullExistence

end LinearMap.BilinForm
