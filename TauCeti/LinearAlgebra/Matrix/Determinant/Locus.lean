/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.Jacobson.Associated
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The determinant locus of square matrices

Let `B` be a commutative ring, `π ∈ B` and `N : ℕ`. The *determinant locus*
`Matrix.detLocus n π N` is the set of square matrices `A` over `B` whose determinant is `π ^ N`
times a unit. The column span of such a matrix contains `π ^ N B ^ n`, and right multiplication
by `GL n B` preserves both the locus and the column span. For `B = W(R)`, the Witt vectors of a
perfect ring of characteristic `p`, and `π = p`, this is the matrix locus `V_N` through which Zhu
presents the bounded piece of type `(N, 0, …, 0)` of the Witt vector affine Grassmannian of `GL_n`,
the lattice of `A` being its column span. Over `W(R)` the locus is cut out by the Witt coordinates
of the determinant: `det₀ = ⋯ = det_{N-1} = 0` with `det_N` a unit
(`WittVector.associated_p_pow_iff`).

The locus is cut out by finitely many jets. Suppose that `π` lies in the Jacobson radical of `B`,
as `p` does in `W(R)`, and let `h > N`. Then

* a matrix `A + π ^ h • C` congruent to `A ∈ detLocus n π N` modulo `π ^ h` is `A * γ` for an
  invertible `γ ≡ 1` modulo `π ^ (h - N)`, so it lies in the locus and has the same column span;
* whether `A` lies in the locus depends only on its image modulo `π ^ h`, and the image of the
  locus modulo `π ^ h` is the determinant locus of `B ⧸ (π ^ h)` for the image of `π`.

The strict inequality `h > N` is needed: modulo `π ^ N` the determinants `π ^ N` and `0` both
vanish, so the truncation cannot see the leading unit of the determinant.

## Main definitions

* `Matrix.detLocus n π N`: the `n × n` matrices whose determinant is associated to `π ^ N`.
* `Matrix.detLocusZeroEquiv n π`: the determinant locus for `N = 0` is `GL n B`.
* `Matrix.detLocusStabilizer n π N`: the pairs `(A, γ)` with `A` in the determinant locus and
  `γ ∈ GL n B` fixing `A` under right multiplication.
* `Matrix.detLocusStabilizerEquiv n π N`: such pairs as pairs of matrices, the second of which has
  invertible determinant.

## Main results

* `Matrix.mem_detLocus_iff`: `A ∈ detLocus n π N` exactly when `A.det = u * π ^ N` for a unit `u`.
* `Matrix.mul_mem_detLocus`, `Matrix.mul_mem_detLocus_iff_of_isUnit_det`: the locus is
  multiplicative in `N`, and stable under multiplication by invertible matrices on either side.
* `Matrix.isUnit_det_of_mul_mem_detLocus`: if `π` is a nonzerodivisor and `A` and `A * G` lie in
  the locus for the same `N`, then `G` has invertible determinant.
* `Matrix.isUnit_map_of_mem_detLocus`: a matrix in the locus becomes invertible where `π` does.
* `Matrix.map_mem_detLocus`: a ring homomorphism maps the locus for `π` into the locus for its
  image.
* `Matrix.exists_mulVec_eq_pow_smul`, `Matrix.pow_smul_top_le_range_mulVecLin`: the column span of
  a matrix in the locus contains `π ^ N B ^ n`.
* `Matrix.exists_add_pow_smul_eq_mul`: for `h > N` and `π` in the Jacobson radical, a matrix
  congruent modulo `π ^ h` to `A ∈ detLocus n π N` is `A * γ` with `γ` invertible and congruent to
  `1` modulo `π ^ (h - N)`.
* `Matrix.map_mem_detLocus_iff`, `Matrix.image_map_detLocus`: membership in the locus is
  detected modulo `π ^ h`, and the locus surjects onto the locus modulo `π ^ h`.
* `Matrix.exists_mul_eq_iff_exists_map_mul_eq`: divisibility on the left by a matrix in the locus
  is detected modulo `π ^ h`, already for `h ≥ N`.
* `Matrix.range_mulVecLin_eq_of_map_eq`: the column span of a matrix in the locus depends only
  on the matrix modulo `π ^ h`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.1.
-/

public section

open Ideal Pointwise

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n] {B C : Type*} [CommRing B] [CommRing C]

/-- The *determinant locus* `V_N`: the square matrices over `B` whose determinant is `π ^ N` times
a unit of `B`. -/
def detLocus (π : B) (N : ℕ) : Set (Matrix n n B) :=
  {A | Associated (π ^ N) A.det}

variable {n} {π : B} {N M h : ℕ} {A A' : Matrix n n B}

/-- Membership in the determinant locus unfolds to `π ^ N` being associated to the
determinant. -/
theorem mem_detLocus_iff_associated : A ∈ detLocus n π N ↔ Associated (π ^ N) A.det :=
  Iff.rfl

/-- A matrix lies in the determinant locus exactly when its determinant is `π ^ N` times a
unit. -/
theorem mem_detLocus_iff : A ∈ detLocus n π N ↔ ∃ u : Bˣ, A.det = u * π ^ N := by
  simp only [mem_detLocus_iff_associated, Associated, mul_comm]
  exact exists_congr fun _ ↦ eq_comm

/-- The determinant locus for `N = 0` consists of the matrices with invertible determinant. -/
@[simp]
theorem detLocus_zero : detLocus n π 0 = {A | IsUnit A.det} := by
  ext A
  simp [mem_detLocus_iff_associated, Associated.comm, associated_one_iff_isUnit]

variable (n π) in
/-- The determinant locus for `N = 0` is the general linear group. -/
noncomputable def detLocusZeroEquiv : detLocus n π 0 ≃ GL n B where
  toFun A := GeneralLinearGroup.mk'' A.val (by simpa using A.property)
  invFun g := ⟨g.val, by simp⟩
  left_inv A := by ext; simp
  right_inv g := by ext; simp

/-- `detLocusZeroEquiv` does not change the matrix. -/
@[simp]
theorem coe_detLocusZeroEquiv_apply (A : detLocus n π 0) :
    (detLocusZeroEquiv n π A : Matrix n n B) = A.val :=
  (rfl)

/-- The inverse of `detLocusZeroEquiv` does not change the matrix. -/
@[simp]
theorem coe_detLocusZeroEquiv_symm_apply (g : GL n B) :
    ((detLocusZeroEquiv n π).symm g).val = g :=
  (rfl)

/-- The determinant locus is multiplicative: a product of matrices in the loci for `N` and `M`
lies in the locus for `N + M`. -/
theorem mul_mem_detLocus (hA : A ∈ detLocus n π N) (hA' : A' ∈ detLocus n π M) :
    A * A' ∈ detLocus n π (N + M) := by
  rw [mem_detLocus_iff_associated, det_mul, pow_add]
  exact hA.mul_mul hA'

/-- Right multiplication by a matrix with invertible determinant preserves the determinant
locus. -/
theorem mul_mem_detLocus_iff_of_isUnit_det {g : Matrix n n B} (hg : IsUnit g.det) :
    A * g ∈ detLocus n π N ↔ A ∈ detLocus n π N := by
  simp [mem_detLocus_iff_associated, det_mul, associated_mul_isUnit_right_iff hg]

/-- Left multiplication by a matrix with invertible determinant preserves the determinant
locus. -/
theorem mul_mem_detLocus_iff_of_isUnit_det_left {g : Matrix n n B} (hg : IsUnit g.det) :
    g * A ∈ detLocus n π N ↔ A ∈ detLocus n π N := by
  simp [mem_detLocus_iff_associated, det_mul, associated_isUnit_mul_right_iff hg]

/-- Right multiplication by an element of `GL n B` preserves the determinant locus. -/
@[simp]
theorem mul_coe_mem_detLocus_iff (g : GL n B) :
    A * (g : Matrix n n B) ∈ detLocus n π N ↔ A ∈ detLocus n π N :=
  mul_mem_detLocus_iff_of_isUnit_det (isUnit_det_of_invertible _)

/-- Left multiplication by an element of `GL n B` preserves the determinant locus. -/
@[simp]
theorem coe_mul_mem_detLocus_iff (g : GL n B) :
    (g : Matrix n n B) * A ∈ detLocus n π N ↔ A ∈ detLocus n π N :=
  mul_mem_detLocus_iff_of_isUnit_det_left (isUnit_det_of_invertible _)

/-- If `π` is a nonzerodivisor and `A` and `A * G` lie in the same determinant locus, then `G` has
invertible determinant. -/
theorem isUnit_det_of_mul_mem_detLocus {G : Matrix n n B} (hπ : π ∈ nonZeroDivisors B)
    (hA : A ∈ detLocus n π N) (hAG : A * G ∈ detLocus n π N) : IsUnit G.det := by
  obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hA
  obtain ⟨v, hv⟩ := mem_detLocus_iff.mp hAG
  have h : u * G.det = v := (mul_cancel_left_mem_nonZeroDivisors (pow_mem hπ N)).mp <| by
    rw [← mul_assoc, mul_comm _ (u : B), ← hu, ← det_mul, hv, mul_comm]
  exact isUnit_of_mul_isUnit_right (h ▸ v.isUnit)

/-- A ring homomorphism maps the determinant locus for `π` into the determinant locus for the
image of `π`. -/
theorem map_mem_detLocus (f : B →+* C) (hA : A ∈ detLocus n π N) :
    A.map f ∈ detLocus n (f π) N := by
  obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hA
  exact mem_detLocus_iff.mpr ⟨Units.map f u, by simpa [f.map_det] using congrArg f hu⟩

/-- A matrix in the determinant locus for `π` becomes invertible under every ring homomorphism that
makes `π` a unit. -/
theorem isUnit_map_of_mem_detLocus {f : B →+* C} (hπ : IsUnit (f π)) (hA : A ∈ detLocus n π N) :
    IsUnit (A.map f) := by
  obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hA
  rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hu, map_mul, map_pow]
  exact (u.isUnit.map f).mul (hπ.pow N)

variable (n) in
/-- The *stabilizer* over the determinant locus: the pairs `(A, γ)` of a matrix `A` in the
determinant locus and an element `γ` of `GL n B` with `A * γ = A`. -/
def detLocusStabilizer (π : B) (N : ℕ) : Set (Matrix n n B × GL n B) :=
  {q | q.1 ∈ detLocus n π N ∧ q.1 * (q.2 : Matrix n n B) = q.1}

/-- Membership in the stabilizer over the determinant locus. -/
@[simp]
theorem mem_detLocusStabilizer_iff {q : Matrix n n B × GL n B} :
    q ∈ detLocusStabilizer n π N ↔
      q.1 ∈ detLocus n π N ∧ q.1 * (q.2 : Matrix n n B) = q.1 :=
  Iff.rfl

variable (n) in
/-- The elements `(A, γ)` of the stabilizer over the determinant locus are the pairs of matrices
with `A` in the determinant locus, `A * γ = A` and `γ` of invertible determinant. -/
noncomputable def detLocusStabilizerEquiv (π : B) (N : ℕ) :
    detLocusStabilizer n π N ≃ {q : Matrix n n B × Matrix n n B //
      q.1 ∈ detLocus n π N ∧ q.1 * q.2 = q.1 ∧ IsUnit q.2.det} where
  toFun q := ⟨(q.val.1, q.val.2), (mem_detLocusStabilizer_iff.mp q.property).1,
    (mem_detLocusStabilizer_iff.mp q.property).2, isUnit_det_of_invertible _⟩
  invFun q := ⟨(q.val.1, GeneralLinearGroup.mk'' q.val.2 q.property.2.2),
    mem_detLocusStabilizer_iff.mpr ⟨q.property.1, by simpa using q.property.2.1⟩⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- `detLocusStabilizerEquiv` sends `(A, γ)` to the matrix `A` and the matrix of `γ`. -/
@[simp]
theorem coe_detLocusStabilizerEquiv_apply (q : detLocusStabilizer n π N) :
    (detLocusStabilizerEquiv n π N q).val = (q.val.1, (q.val.2 : Matrix n n B)) :=
  (rfl)

/-- The inverse of `detLocusStabilizerEquiv` turns the second matrix of a pair into an element of
`GL n B`. -/
@[simp]
theorem coe_detLocusStabilizerEquiv_symm_apply (q : {q : Matrix n n B × Matrix n n B //
      q.1 ∈ detLocus n π N ∧ q.1 * q.2 = q.1 ∧ IsUnit q.2.det}) :
    ((detLocusStabilizerEquiv n π N).symm q).val =
      (q.val.1, GeneralLinearGroup.mk'' q.val.2 q.property.2.2) :=
  (rfl)

/-- A ring homomorphism maps the stabilizer over the determinant locus for `π` into the one for the
image of `π`. -/
theorem map_mem_detLocusStabilizer (f : B →+* C) {q : Matrix n n B × GL n B}
    (hq : q ∈ detLocusStabilizer n π N) :
    (q.1.map f, GeneralLinearGroup.map f q.2) ∈ detLocusStabilizer n (f π) N := by
  rw [mem_detLocusStabilizer_iff] at hq ⊢
  refine ⟨map_mem_detLocus f hq.1, ?_⟩
  simpa [Matrix.map_mul] using congrArg (fun A : Matrix n n B ↦ A.map f) hq.2

/-- If `A.det = u * π ^ N` with `u` a unit, then the adjugate of `A` divided by `u` is a right
inverse of `A` up to `π ^ N`. -/
private theorem mul_smul_adjugate_eq {u : Bˣ} (hu : A.det = u * π ^ N) :
    A * ((↑u⁻¹ : B) • A.adjugate) = π ^ N • 1 := by
  rw [mul_smul_comm, mul_adjugate, hu, smul_smul, Units.inv_mul_cancel_left]

/-- Every vector times `π ^ N` lies in the column span of a matrix in the determinant locus: the
adjugate divided by the unit part of the determinant is an inverse up to `π ^ N`. -/
theorem exists_mulVec_eq_pow_smul (hA : A ∈ detLocus n π N) (v : n → B) :
    ∃ w, A *ᵥ w = π ^ N • v := by
  obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hA
  exact ⟨((↑u⁻¹ : B) • A.adjugate) *ᵥ v, by
    rw [mulVec_mulVec, mul_smul_adjugate_eq hu, smul_mulVec, one_mulVec]⟩

/-- The column span of a matrix in the determinant locus contains `π ^ N B ^ n`. -/
theorem pow_smul_top_le_range_mulVecLin (hA : A ∈ detLocus n π N) :
    π ^ N • (⊤ : Submodule B (n → B)) ≤ LinearMap.range A.mulVecLin := by
  rintro _ ⟨v, -, rfl⟩
  obtain ⟨w, hw⟩ := exists_mulVec_eq_pow_smul hA v
  exact ⟨w, hw⟩

/-- **Finite jets of the determinant locus.** Let `π` lie in the Jacobson radical and `N < h`. A
matrix congruent modulo `π ^ h` to a matrix `A` of the determinant locus `V_N` is `A * γ` for an
invertible matrix `γ` congruent to `1` modulo `π ^ (h - N)`. -/
theorem exists_add_pow_smul_eq_mul (hπ : π ∈ Ring.jacobson B) (hNh : N < h)
    (hA : A ∈ detLocus n π N) (C : Matrix n n B) :
    ∃ γ : GL n B, A + π ^ h • C = A * γ ∧ ∃ D : Matrix n n B, (γ : Matrix n n B) =
      1 + π ^ (h - N) • D := by
  obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hA
  set D := (↑u⁻¹ : B) • A.adjugate * C
  have hγ : IsUnit (1 + π ^ (h - N) • D).det :=
    isUnit_det_one_add_smul (Ideal.pow_mem_of_mem _ hπ _ (Nat.sub_pos_of_lt hNh)) D
  refine ⟨GeneralLinearGroup.mk'' _ hγ, ?_, D, GeneralLinearGroup.val_mk'' _ hγ⟩
  have hAD : A * D = π ^ N • C := by rw [← mul_assoc, mul_smul_adjugate_eq hu, smul_one_mul]
  simp [mul_add, hAD, smul_smul, pow_sub_mul_pow π hNh.le]

/-- **Left divisibility by a matrix of the determinant locus is detected modulo `π ^ h`.** If
`A ∈ detLocus n π N` with `N ≤ h`, and `f : B → C` is surjective with kernel inside `(π ^ h)`, then
`A` divides `X` on the left exactly when this holds after applying `f`. -/
theorem exists_mul_eq_iff_exists_map_mul_eq {m : Type*} {f : B →+* C}
    (hf : Function.Surjective f) (hker : RingHom.ker f ≤ span {π ^ h}) (hNh : N ≤ h)
    (hA : A ∈ detLocus n π N) {X : Matrix n m B} :
    (∃ G, A * G = X) ↔ ∃ G, A.map f * G = X.map f := by
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G.map f, by rw [← Matrix.map_mul, hG]⟩, fun ⟨G, hG⟩ ↦ ?_⟩
  obtain ⟨G, rfl⟩ := map_surjective hf G
  obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hA
  rw [← Matrix.map_mul] at hG
  -- `X` is `A * G + π ^ h • C`, and `A` divides `π ^ N`.
  obtain ⟨C, rfl⟩ := exists_eq_add_smul_of_map_eq hker hG.symm
  refine ⟨G + (↑u⁻¹ : B) • A.adjugate * (π ^ (h - N) • C), ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc, mul_smul_adjugate_eq hu, smul_mul, Matrix.one_mul,
    smul_smul, ← pow_add, Nat.add_sub_cancel' hNh]

/-- For `π` in the Jacobson radical and `N < h`, a matrix congruent modulo `π ^ h` to a matrix of
the determinant locus `V_N` lies in `V_N`. -/
theorem add_pow_smul_mem_detLocus (hπ : π ∈ Ring.jacobson B) (hNh : N < h)
    (hA : A ∈ detLocus n π N) (C : Matrix n n B) : A + π ^ h • C ∈ detLocus n π N := by
  obtain ⟨γ, hγ, -⟩ := exists_add_pow_smul_eq_mul hπ hNh hA C
  rwa [hγ, mul_coe_mem_detLocus_iff]

/-- For `π` in the Jacobson radical and `N < h`, a matrix congruent modulo `π ^ h` to a matrix of
the determinant locus `V_N` has the same column span. -/
theorem range_mulVecLin_add_pow_smul (hπ : π ∈ Ring.jacobson B) (hNh : N < h)
    (hA : A ∈ detLocus n π N) (C : Matrix n n B) :
    LinearMap.range (A + π ^ h • C).mulVecLin = LinearMap.range A.mulVecLin := by
  obtain ⟨γ, hγ, -⟩ := exists_add_pow_smul_eq_mul hπ hNh hA C
  rw [hγ, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr γ.isUnit)

/-- **The determinant locus is detected by finite jets.** Let `π` lie in the Jacobson radical and
`N < h`, and let `f : B → C` be a surjective ring homomorphism with kernel contained in `(π ^ h)`,
such as the reduction modulo `π ^ h`. A matrix lies in the determinant locus `V_N` exactly when its
image under `f` lies in the determinant locus of `C` for the image of `π`. -/
theorem map_mem_detLocus_iff {f : B →+* C} (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ span {π ^ h}) (hπ : π ∈ Ring.jacobson B) (hNh : N < h) :
    A.map f ∈ detLocus n (f π) N ↔ A ∈ detLocus n π N := by
  rw [mem_detLocus_iff_associated, mem_detLocus_iff_associated, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, TauCeti.associated_map_pow_iff hf hker hπ hNh]

/-- For `π` in the Jacobson radical, `N < h` and a surjective ring homomorphism `f : B → C` with
kernel contained in `(π ^ h)`, the image under `f` of the determinant locus `V_N` of `B` is the
determinant locus of `C` for the image of `π`. -/
theorem image_map_detLocus {f : B →+* C} (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ span {π ^ h}) (hπ : π ∈ Ring.jacobson B) (hNh : N < h) :
    (fun A : Matrix n n B ↦ A.map f) '' detLocus n π N = detLocus n (f π) N := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun A ↦ map_mem_detLocus _) fun A hA ↦ ?_
  obtain ⟨A, rfl⟩ := map_surjective hf A
  exact ⟨A, (map_mem_detLocus_iff hf hker hπ hNh).mp hA, rfl⟩

/-- **The column span is determined by a finite jet.** For `π` in the Jacobson radical and
`N < h`, the column span of a matrix in the determinant locus `V_N` depends only on the image of the
matrix under a ring homomorphism with kernel contained in `(π ^ h)`. -/
theorem range_mulVecLin_eq_of_map_eq {f : B →+* C} (hker : RingHom.ker f ≤ span {π ^ h})
    (hπ : π ∈ Ring.jacobson B) (hNh : N < h) (hA : A ∈ detLocus n π N)
    (hAA' : A'.map f = A.map f) :
    LinearMap.range A'.mulVecLin = LinearMap.range A.mulVecLin := by
  obtain ⟨C, rfl⟩ := exists_eq_add_smul_of_map_eq hker hAA'
  exact range_mulVecLin_add_pow_smul hπ hNh hA C

end Matrix
