/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed mutation of weighted mutable lattice families

A mutable family consists of vectors in a fixed submodule whose positive integer multiples
lie in a second fixed submodule. It can contain repetitions and need not span. Relabelling
this family commutes with mutation, as does transport preserving the rational pairing. For an
alternating rational pairing integral on the required pairs, signed mutation preserves these
conditions. The two signs give mutually inverse transformations, and two positive
mutations act by an integral transvection in the pivot direction. The transvection
preserves the pairing and the mutable submodule, and also the integral submodule
when the mutable and integral submodules pair integrally. The square then equals
transport of the entire weighted family along the ambient transvection.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*,
  Algebraic Geometry 2 (2015), §2, equations (2.3)–(2.4), for positive mutation and its
  exchange entries.
* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster algebras*,
  Appendix B, Remark B.8, for allowing dependent or nonspanning indexed data.
* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*,
  Remark 2.5 and Proposition 2.10, for the unweighted signed formulas, the opposite-sign inverse
  and the same-sign transvection. Here these identities are adapted to weighted families.
-/

public section

namespace TauCeti

variable {K N : Type*} [AddCommGroup N]

/-- An indexed weighted mutable family in two fixed submodules. The weight times each vector
belongs to the integral submodule. -/
@[ext]
structure WeightedLatticeFamily (U L : Submodule ℤ N) (K : Type*) where
  /-- The mutable vectors, regarded as elements of the mutable submodule. -/
  vector : K → U
  /-- The integral weight in each direction. -/
  weight : K → ℤ
  /-- Each weight is positive. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The weighted vectors belong to the integral submodule. -/
  weight_smul_mem : ∀ i, weight i • (vector i : N) ∈ L

namespace WeightedLatticeFamily

variable {U L : Submodule ℤ N}

/-- Relabel the vectors and their weights along an equivalence of the mutable labels. -/
def reindex {K' : Type*} (e : K ≃ K') :
    WeightedLatticeFamily U L K ≃ WeightedLatticeFamily U L K' where
  toFun s :=
    { vector := s.vector ∘ e.symm
      weight := s.weight ∘ e.symm
      weight_pos i := s.weight_pos (e.symm i)
      weight_smul_mem i := s.weight_smul_mem (e.symm i) }
  invFun s :=
    { vector := s.vector ∘ e
      weight := s.weight ∘ e
      weight_pos i := s.weight_pos (e i)
      weight_smul_mem i := s.weight_smul_mem (e i) }
  left_inv s := by
    apply WeightedLatticeFamily.ext <;> funext i <;> simp
  right_inv s := by
    apply WeightedLatticeFamily.ext <;> funext i <;> simp

/-- The vector at a relabelled index is the vector at the original index. -/
@[simp]
theorem reindex_vector {K' : Type*} (e : K ≃ K') (s : WeightedLatticeFamily U L K)
    (i : K') : (reindex e s).vector i = s.vector (e.symm i) :=
  (rfl)

/-- The weight at a relabelled index is the weight at the original index. -/
@[simp]
theorem reindex_weight {K' : Type*} (e : K ≃ K') (s : WeightedLatticeFamily U L K)
    (i : K') : (reindex e s).weight i = s.weight (e.symm i) :=
  (rfl)

/-- The inverse family relabelling uses the inverse index equivalence. -/
@[simp]
theorem reindex_symm {K' : Type*} (e : K ≃ K') :
    (reindex (U := U) (L := L) e).symm = reindex e.symm :=
  (rfl)

/-- Relabelling by the identity acts as the identity on weighted families. -/
@[simp]
theorem reindex_refl :
    reindex (U := U) (L := L) (Equiv.refl K) = Equiv.refl (WeightedLatticeFamily U L K) := by
  apply Equiv.ext
  intro s
  apply WeightedLatticeFamily.ext <;> funext i <;> simp

/-- Composing relabelling equivalences relabels by the composite index equivalence. -/
@[simp]
theorem reindex_trans {K' K'' : Type*} (e : K ≃ K') (e' : K' ≃ K'') :
    (reindex (U := U) (L := L) e).trans (reindex e') = reindex (e.trans e') := by
  apply Equiv.ext
  intro s
  apply WeightedLatticeFamily.ext <;> funext i <;> simp

/-- Two successive relabellings of a family equal relabelling by the composite equivalence. -/
@[simp]
theorem reindex_reindex {K' K'' : Type*} (e : K ≃ K') (e' : K' ≃ K'')
    (s : WeightedLatticeFamily U L K) :
    reindex e' (reindex e s) = reindex (e.trans e') s := by
  simpa only [Equiv.trans_apply] using
    congrArg (fun f : WeightedLatticeFamily U L K ≃ WeightedLatticeFamily U L K'' ↦ f s)
      (reindex_trans e e')

section Transport

variable {N' : Type*} [AddCommGroup N'] {U' L' : Submodule ℤ N'}
  (s : WeightedLatticeFamily U L K) (e : N ≃ₗ[ℤ] N')
  (hU : U.map e.toLinearMap = U') (hL : L.map e.toLinearMap = L')

/-- Transport a weighted family along an ambient linear equivalence carrying its mutable
and integral submodules onto the corresponding submodules. -/
def map : WeightedLatticeFamily U' L' K where
  vector i := e.ofSubmodules U U' hU (s.vector i)
  weight := s.weight
  weight_pos := s.weight_pos
  weight_smul_mem i := by
    rw [LinearEquiv.ofSubmodules_apply, ← map_smul, ← hL]
    exact Submodule.mem_map_of_mem (s.weight_smul_mem i)

/-- The vector of the transported family is the restriction of the ambient image. -/
@[simp]
theorem map_vector (i : K) :
    (s.map e hU hL).vector i = e.ofSubmodules U U' hU (s.vector i) :=
  (rfl)

/-- Transport of a weighted family preserves its weights. -/
@[simp]
theorem map_weight (i : K) :
    (s.map e hU hL).weight i = s.weight i :=
  (rfl)

/-- The ambient identity acts as the identity on the weighted family. -/
@[simp]
theorem map_refl :
    s.map (U' := U) (L' := L) (LinearEquiv.refl ℤ N) (by simp) (by simp) = s := by
  apply WeightedLatticeFamily.ext
  · funext i
    apply Subtype.ext
    simp
  · funext i
    simp

/-- Two consecutive transports of a weighted family equal transport by the composite
ambient equivalence. -/
@[simp]
theorem map_map {N'' : Type*} [AddCommGroup N''] {U'' L'' : Submodule ℤ N''}
    (e' : N' ≃ₗ[ℤ] N'') (hU' : U'.map e'.toLinearMap = U'') (hL' : L'.map e'.toLinearMap = L'') :
    (s.map e hU hL).map e' hU' hL' =
      s.map (e.trans e')
        (by rw [LinearEquiv.coe_trans, Submodule.map_comp, hU, hU'])
        (by rw [LinearEquiv.coe_trans, Submodule.map_comp, hL, hL']) := by
  apply WeightedLatticeFamily.ext
  · funext i
    apply Subtype.ext
    simp
  · funext i
    simp

/-- Relabelling the mutable indices commutes with transport along an ambient equivalence. -/
@[simp]
theorem reindex_map {K' : Type*} (eK : K ≃ K') :
    reindex eK (s.map e hU hL) = (reindex eK s).map e hU hL := by
  apply WeightedLatticeFamily.ext
  · funext i
    apply Subtype.ext
    simp
  · funext i
    simp

end Transport

/-- The integral pairing entry obtained by evaluating a vector against the weighted
mutable vector in direction `k`. -/
noncomputable def weightedPairing (s : WeightedLatticeFamily U L K)
    (B : N →ₗ[ℤ] N →ₗ[ℤ] ℚ)
    (hB : ∀ x y, y ∈ U ⊓ L → ∃ n : ℤ, B x y = n) (x : N) (k : K) : ℤ :=
  (hB x _ (Submodule.mem_inf.mpr
    ⟨U.smul_mem (s.weight k) (s.vector k).property, s.weight_smul_mem k⟩)).choose

/-- Casting the integral entry back to the rationals recovers the original pairing when the
pairing is integer-valued against the intersection of the two submodules. -/
@[simp]
theorem intCast_weightedPairing (s : WeightedLatticeFamily U L K)
    (B : N →ₗ[ℤ] N →ₗ[ℤ] ℚ)
    (hB : ∀ x y, y ∈ U ⊓ L → ∃ n : ℤ, B x y = n) (x : N) (k : K) :
    (s.weightedPairing B hB x k : ℚ) = B x (s.weight k • (s.vector k : N)) := by
  exact (hB x _ (Submodule.mem_inf.mpr
    ⟨U.smul_mem (s.weight k) (s.vector k).property, s.weight_smul_mem k⟩)).choose_spec.symm

variable (s : WeightedLatticeFamily U L K) (B : N →ₗ[ℤ] N →ₗ[ℤ] ℚ)
  (hB : ∀ x y, y ∈ U ⊓ L → ∃ n : ℤ, B x y = n)

/-- Relabelling the family relabels its weighted pairing columns. -/
@[simp]
theorem weightedPairing_reindex {K' : Type*} (e : K ≃ K') (x : N) (k : K') :
    (reindex e s).weightedPairing B hB x k = s.weightedPairing B hB x (e.symm k) := by
  apply Int.cast_injective (α := ℚ)
  simp

section PairingTransport

variable {N' : Type*} [AddCommGroup N'] {U' L' : Submodule ℤ N'}
  (e : N ≃ₗ[ℤ] N') (hU : U.map e.toLinearMap = U') (hL : L.map e.toLinearMap = L')
  (B' : N' →ₗ[ℤ] N' →ₗ[ℤ] ℚ)
  (hB' : ∀ x y, y ∈ U' ⊓ L' → ∃ n : ℤ, B' x y = n)

/-- Transport preserving the rational forms preserves the integral weighted pairing. -/
theorem weightedPairing_map (he : ∀ x y, B' (e x) (e y) = B x y) (x : N) (k : K) :
    (s.map e hU hL).weightedPairing B' hB' (e x) k =
      s.weightedPairing B hB x k := by
  apply Int.cast_injective (α := ℚ)
  simp only [intCast_weightedPairing, map_weight, map_vector,
    LinearEquiv.ofSubmodules_apply, ← map_smul, he]

end PairingTransport

/-- The integral functional pairing against the weighted mutable vector at `k`. -/
noncomputable def weightedPairingHom (k : K) : N →ₗ[ℤ] ℤ where
  toFun x := s.weightedPairing B hB x k
  map_add' x y := by
    apply Int.cast_injective (α := ℚ)
    simp [LinearMap.add_apply]
  map_smul' n x := by
    apply Int.cast_injective (α := ℚ)
    simp [LinearMap.smul_apply, zsmul_eq_mul]
    ring

/-- Evaluating the integral pivot functional gives the corresponding pairing entry. -/
@[simp low]
theorem weightedPairingHom_apply (k : K) (x : N) :
    s.weightedPairingHom B hB k x = s.weightedPairing B hB x k := by
  simp [weightedPairingHom]

/-- Alternation forces each integral self-pairing to vanish. -/
@[simp]
theorem weightedPairing_self (hAlt : B.IsAlt) (k : K) :
    s.weightedPairing B hB (s.vector k) k = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [s.intCast_weightedPairing B hB]
  simp [hAlt.self_eq_zero]

/-- The zero vector pairs to zero with every weighted pivot. -/
@[simp]
theorem weightedPairing_zero (k : K) : s.weightedPairing B hB 0 k = 0 := by
  simp only [← weightedPairingHom_apply, map_zero]

/-- Pairing against a weighted pivot is additive in the ambient vector. -/
@[simp]
theorem weightedPairing_add (x y : N) (k : K) :
    s.weightedPairing B hB (x + y) k =
      s.weightedPairing B hB x k + s.weightedPairing B hB y k := by
  simp only [← weightedPairingHom_apply, map_add]

/-- Pairing a difference with a weighted pivot subtracts the corresponding entries. -/
@[simp]
theorem weightedPairing_sub (x y : N) (k : K) :
    s.weightedPairing B hB (x - y) k =
      s.weightedPairing B hB x k - s.weightedPairing B hB y k := by
  simp only [← weightedPairingHom_apply, map_sub]

/-- Pairing a scaled vector multiplies the integral entry by the same scalar. -/
@[simp]
theorem weightedPairing_zsmul (n : ℤ) (x : N) (k : K) :
    s.weightedPairing B hB (n • x) k = n • s.weightedPairing B hB x k := by
  simp only [← weightedPairingHom_apply, map_smul]

/-- Pairing the negative of a vector with the weighted pivot negates the integer entry. -/
@[simp]
theorem weightedPairing_neg (x : N) (k : K) :
    s.weightedPairing B hB (-x) k = -s.weightedPairing B hB x k := by
  simp only [← weightedPairingHom_apply, map_neg]

/-- Adding a multiple of the pivot to a vector does not change its pairing with the pivot. -/
@[simp↓]
theorem weightedPairing_add_smul_self (hAlt : B.IsAlt) (x : N) (a : ℤ) (k : K) :
    s.weightedPairing B hB (x + a • (s.vector k : N)) k = s.weightedPairing B hB x k := by
  simp only [← weightedPairingHom_apply, map_add, map_smul]
  simp [hAlt]

/-- The positive weights skew-symmetrize the matrix of integral pairing entries, with
row index the unweighted vector and column index the weighted vector. -/
theorem weight_mul_weightedPairing (hAlt : B.IsAlt) (i k : K) :
    s.weight i * s.weightedPairing B hB (s.vector i) k =
      -(s.weight k * s.weightedPairing B hB (s.vector k) i) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_neg, s.intCast_weightedPairing B hB, map_zsmul,
    zsmul_eq_mul]
  rw [← hAlt.neg (s.vector i : N) (s.vector k : N)]
  ring

private theorem weight_smul_signedPositivePart (hAlt : B.IsAlt) (sign : ℤ) (i k : K) :
    s.weight i • (max (sign * s.weightedPairing B hB (s.vector i) k) 0 •
      (s.vector k : N)) =
      max (-sign * s.weightedPairing B hB (s.vector k) i) 0 •
        (s.weight k • (s.vector k : N)) := by
  have hmul : s.weight i * (sign * s.weightedPairing B hB (s.vector i) k) =
      s.weight k * (-sign * s.weightedPairing B hB (s.vector k) i) := by
    calc
      _ = sign * (s.weight i * s.weightedPairing B hB (s.vector i) k) := by ring
      _ = _ := by rw [s.weight_mul_weightedPairing B hB hAlt i k]; ring
  simp only [smul_smul]
  congr 1
  rw [mul_comm _ (s.weight k)]
  simp only [mul_max_of_nonneg _ _ (s.weight_pos i).le,
    mul_max_of_nonneg _ _ (s.weight_pos k).le, mul_zero, hmul]

open scoped Classical in
/-- Mutate the family at `k`, negating the chosen vector and adding the positive part of
the signed pairing entry times that vector at other indices. The signs `1` and `-1`
give the positive and negative mutations. The weights are unchanged. -/
noncomputable def signedMutation (hAlt : B.IsAlt) (sign : ℤ) (k : K) :
    WeightedLatticeFamily U L K where
  vector i :=
    if i = k then -s.vector k
    else s.vector i + max (sign * s.weightedPairing B hB (s.vector i) k) 0 • s.vector k
  weight := s.weight
  weight_pos := s.weight_pos
  weight_smul_mem i := by
    by_cases hik : i = k
    · subst i
      simpa using L.neg_mem (s.weight_smul_mem k)
    · simp only [ite_eq_right hik, Submodule.coe_add, Submodule.coe_smul, smul_add]
      rw [s.weight_smul_signedPositivePart B hB hAlt sign i k]
      exact L.add_mem (s.weight_smul_mem i) (L.smul_mem _ (s.weight_smul_mem k))

/-- Signed mutation preserves every weight. -/
@[simp]
theorem signedMutation_weight (hAlt : B.IsAlt) (sign : ℤ) (k i : K) :
    (s.signedMutation B hB hAlt sign k).weight i = s.weight i := by
  simp [signedMutation]

/-- Signed mutation negates its pivot vector. -/
@[simp]
theorem signedMutation_vector_self (hAlt : B.IsAlt) (sign : ℤ) (k : K) :
    (s.signedMutation B hB hAlt sign k).vector k = -s.vector k := by
  simp [signedMutation]

/-- Away from the pivot, signed mutation adds a multiple of the pivot vector. -/
@[simp]
theorem signedMutation_vector_of_ne (hAlt : B.IsAlt) (sign : ℤ) {i k : K} (hik : i ≠ k) :
    (s.signedMutation B hB hAlt sign k).vector i =
      s.vector i + max (sign * s.weightedPairing B hB (s.vector i) k) 0 • s.vector k := by
  simp [signedMutation, hik]

/-- Relabelling commutes with signed mutation at the corresponding pivot. -/
@[simp]
theorem reindex_signedMutation {K' : Type*} (e : K ≃ K') (hAlt : B.IsAlt) (sign : ℤ) (k : K) :
    reindex e (s.signedMutation B hB hAlt sign k) =
      (reindex e s).signedMutation B hB hAlt sign (e k) := by
  apply WeightedLatticeFamily.ext
  · funext j
    by_cases hj : j = e k
    · subst j
      simp
    · have h : e.symm j ≠ k := fun heq ↦ hj (by simpa using congrArg e heq)
      simp [hj, h]
  · funext j
    simp

/-- Transport preserving the rational forms commutes with signed mutation. -/
theorem map_signedMutation {N' : Type*} [AddCommGroup N'] {U' L' : Submodule ℤ N'}
    (e : N ≃ₗ[ℤ] N') (hU : U.map e.toLinearMap = U') (hL : L.map e.toLinearMap = L')
    (B' : N' →ₗ[ℤ] N' →ₗ[ℤ] ℚ) (hB' : ∀ x y, y ∈ U' ⊓ L' → ∃ n : ℤ, B' x y = n)
    (he : ∀ x y, B' (e x) (e y) = B x y) (hAlt : B.IsAlt) (sign : ℤ) (k : K) :
    let hAlt' : B'.IsAlt := fun y ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (he x x).trans (hAlt.self_eq_zero x)
    (s.signedMutation B hB hAlt sign k).map e hU hL =
      (s.map e hU hL).signedMutation B' hB' hAlt' sign k := by
  intro hAlt'
  apply WeightedLatticeFamily.ext
  · funext i
    apply Subtype.ext
    simp only [map_vector, LinearEquiv.ofSubmodules_apply]
    by_cases hi : i = k
    · subst i
      rw [s.signedMutation_vector_self B hB hAlt sign,
        (s.map e hU hL).signedMutation_vector_self B' hB' hAlt' sign]
      simp
    · rw [s.signedMutation_vector_of_ne B hB hAlt sign hi,
        (s.map e hU hL).signedMutation_vector_of_ne B' hB' hAlt' sign hi]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
        map_vector, LinearEquiv.ofSubmodules_apply,
        s.weightedPairing_map B hB e hU hL B' hB' he]
  · funext i
    rw [map_weight, s.signedMutation_weight B hB hAlt sign,
      (s.map e hU hL).signedMutation_weight B' hB' hAlt' sign, map_weight]

/-- For every ambient vector, mutation negates the pairing against the weighted pivot. -/
@[simp]
theorem weightedPairing_signedMutation_self (hAlt : B.IsAlt) (sign : ℤ) (k : K)
    (x : N) :
    (s.signedMutation B hB hAlt sign k).weightedPairing B hB x k =
      -s.weightedPairing B hB x k := by
  apply Int.cast_injective (α := ℚ)
  simp [map_neg]

/-- A mutated vector has the same pairing against the original weighted pivot. -/
@[simp]
theorem weightedPairing_signedMutation_vector (hAlt : B.IsAlt) (sign : ℤ) (i k : K) :
    s.weightedPairing B hB ((s.signedMutation B hB hAlt sign k).vector i) k =
      s.weightedPairing B hB (s.vector i) k := by
  rcases eq_or_ne i k with rfl | hik
  · simp [hAlt]
  · simp [hik, hAlt]

/-- The pairing of a mutated vector against the mutated weighted pivot negates the original
entry. The simplifier obtains this equation from the two changes separately. -/
theorem weightedPairing_signedMutation_pivot_col (hAlt : B.IsAlt) (sign : ℤ) (i k : K) :
    (s.signedMutation B hB hAlt sign k).weightedPairing B hB
      ((s.signedMutation B hB hAlt sign k).vector i) k =
      -s.weightedPairing B hB (s.vector i) k := by
  simp

/-- The pairing row of the pivot negates under signed mutation. This is the column
negation identity in the transposed exchange-matrix convention. -/
@[simp↓]
theorem weightedPairing_signedMutation_pivot_row (hAlt : B.IsAlt) (sign : ℤ) (k i : K) :
    (s.signedMutation B hB hAlt sign k).weightedPairing B hB
      ((s.signedMutation B hB hAlt sign k).vector k) i =
      -s.weightedPairing B hB (s.vector k) i := by
  apply mul_left_cancel₀ (s.weight_pos k).ne'
  calc
    _ = s.weight i * s.weightedPairing B hB (s.vector i) k := by
      simpa only [signedMutation_weight, weightedPairing_signedMutation_pivot_col, mul_neg, neg_neg]
        using (s.signedMutation B hB hAlt sign k).weight_mul_weightedPairing B hB hAlt k i
    _ = _ := by rw [s.weight_mul_weightedPairing B hB hAlt i k, mul_neg]

/-- Pairing an arbitrary ambient vector with a weighted column away from the pivot adds a
multiple of its original weighted pivot pairing. -/
@[simp]
theorem weightedPairing_signedMutation_of_ne (hAlt : B.IsAlt) (sign : ℤ)
    {j k : K} (hj : j ≠ k) (x : N) :
    (s.signedMutation B hB hAlt sign k).weightedPairing B hB x j =
      s.weightedPairing B hB x j +
        max (-sign * s.weightedPairing B hB (s.vector k) j) 0 * s.weightedPairing B hB x k := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_mul, intCast_weightedPairing, signedMutation_weight,
    s.signedMutation_vector_of_ne B hB hAlt sign hj, Submodule.coe_add, Submodule.coe_smul,
    smul_add, s.weight_smul_signedPositivePart B hB hAlt sign j k,
    map_add, map_zsmul, zsmul_eq_mul]

/-- Away from the pivot row and column, either mutation sign gives the exchange-matrix
entry update in the convention of the family pairing. -/
theorem weightedPairing_signedMutation_vector_of_ne (hAlt : B.IsAlt) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) {i j k : K} (hi : i ≠ k) (hj : j ≠ k) :
    (s.signedMutation B hB hAlt sign k).weightedPairing B hB
      ((s.signedMutation B hB hAlt sign k).vector i) j =
      s.weightedPairing B hB (s.vector i) j +
        (s.weightedPairing B hB (s.vector i) k)⁺ * (s.weightedPairing B hB (s.vector k) j)⁺ -
        (s.weightedPairing B hB (s.vector i) k)⁻ * (s.weightedPairing B hB (s.vector k) j)⁻ := by
  rw [s.weightedPairing_signedMutation_of_ne B hB hAlt sign hj,
    s.weightedPairing_signedMutation_vector B hB hAlt sign i k,
    s.signedMutation_vector_of_ne B hB hAlt sign hi]
  simp only [Submodule.coe_add, Submodule.coe_smul, weightedPairing_add, weightedPairing_zsmul,
    Int.zsmul_eq_mul]
  generalize s.weightedPairing B hB (s.vector i) k = a
  generalize s.weightedPairing B hB (s.vector k) j = b
  rw [← posPart_def (sign * a), ← posPart_def (-sign * b)]
  rcases hsign with rfl | rfl
  · simp only [one_mul, neg_one_mul, posPart_neg]
    linear_combination -a⁺ * (posPart_sub_negPart b) - b⁻ * (posPart_sub_negPart a)
  · simp only [neg_one_mul, neg_neg, one_mul, posPart_neg]
    linear_combination -a⁻ * (posPart_sub_negPart b) - b⁺ * (posPart_sub_negPart a)

/-- At a nonpivot index, two mutations at the same pivot add the difference of the
two signed positive-part corrections in the original pivot direction. -/
theorem signedMutation_signedMutation_vector_of_ne (hAlt : B.IsAlt) (sign sign' : ℤ)
    {i k : K} (hik : i ≠ k) :
    ((s.signedMutation B hB hAlt sign k).signedMutation B hB hAlt sign' k).vector i =
      s.vector i +
        (max (sign * s.weightedPairing B hB (s.vector i) k) 0 -
          max (-sign' * s.weightedPairing B hB (s.vector i) k) 0) • s.vector k := by
  rw [(s.signedMutation B hB hAlt sign k).signedMutation_vector_of_ne B hB hAlt sign' hik,
    s.weightedPairing_signedMutation_pivot_col B hB hAlt sign i k,
    s.signedMutation_vector_self B hB hAlt sign k,
    s.signedMutation_vector_of_ne B hB hAlt sign hik, sub_smul]
  simp only [mul_neg, neg_mul, smul_neg, sub_eq_add_neg, add_assoc]

/-- Applying a signed mutation and then the opposite signed mutation at the same pivot
recovers the original weighted family. -/
@[simp]
theorem signedMutation_signedMutation_neg (hAlt : B.IsAlt) (sign : ℤ) (k : K) :
    (s.signedMutation B hB hAlt sign k).signedMutation B hB hAlt (-sign) k = s := by
  apply WeightedLatticeFamily.ext
  · funext i
    rcases eq_or_ne i k with rfl | hik
    · simp
    rw [s.signedMutation_signedMutation_vector_of_ne B hB hAlt sign (-sign) hik]
    simp
  · funext i
    simp

/-- Applying the opposite signed mutation first and then the given signed mutation
at the same pivot also recovers the original family. -/
@[simp]
theorem signedMutation_neg_signedMutation (hAlt : B.IsAlt) (sign : ℤ) (k : K) :
    (s.signedMutation B hB hAlt (-sign) k).signedMutation B hB hAlt sign k = s := by
  simpa only [neg_neg] using s.signedMutation_signedMutation_neg B hB hAlt (-sign) k

/-- Applying two positive mutations sends each vector `x` to the transvection
`x + B(x, dₖ eₖ) • eₖ` in the pivot direction, with the pairing read as an integer. -/
@[simp↓]
theorem signedMutation_one_signedMutation_one_vector (hAlt : B.IsAlt) (k i : K) :
    ((s.signedMutation B hB hAlt 1 k).signedMutation B hB hAlt 1 k).vector i =
      s.vector i + s.weightedPairing B hB (s.vector i) k • s.vector k := by
  rcases eq_or_ne i k with rfl | hik
  · simp [hAlt]
  · rw [s.signedMutation_signedMutation_vector_of_ne B hB hAlt 1 1 hik]
    simp only [one_mul, neg_one_mul, max_zero_sub_max_neg_zero_eq_self]

/-- The ambient integral transvection corresponding to two positive mutations at `k`.
Its functional pairs with the weighted pivot and its direction is the unweighted pivot. -/
noncomputable def mutationSquareEquiv (hAlt : B.IsAlt) (k : K) : N ≃ₗ[ℤ] N :=
  LinearEquiv.transvection (f := s.weightedPairingHom B hB k) (v := (s.vector k : N))
    (by simp [hAlt])

/-- The forward mutation-square transvection adds the pivot correction. -/
@[simp]
theorem mutationSquareEquiv_apply (hAlt : B.IsAlt) (k : K) (x : N) :
    s.mutationSquareEquiv B hB hAlt k x =
      x + s.weightedPairing B hB x k • (s.vector k : N) := by
  rw [mutationSquareEquiv, LinearEquiv.transvection.apply, weightedPairingHom_apply]

/-- The inverse mutation-square transvection subtracts the pivot correction. -/
@[simp]
theorem mutationSquareEquiv_symm_apply (hAlt : B.IsAlt) (k : K) (x : N) :
    (s.mutationSquareEquiv B hB hAlt k).symm x =
      x - s.weightedPairing B hB x k • (s.vector k : N) := by
  have hneg : s.weightedPairingHom B hB k (-(s.vector k : N)) = 0 := by
    rw [map_neg]
    simp [hAlt]
  rw [mutationSquareEquiv, LinearEquiv.transvection.symm_eq _ hneg,
    LinearEquiv.transvection.apply, weightedPairingHom_apply, smul_neg, sub_eq_add_neg]

/-- The mutation-square transvection preserves the alternating rational pairing. -/
@[simp↓]
theorem pairing_mutationSquareEquiv (hAlt : B.IsAlt) (k : K) (x y : N) :
    B (s.mutationSquareEquiv B hB hAlt k x) (s.mutationSquareEquiv B hB hAlt k y) =
      B x y := by
  simp only [mutationSquareEquiv_apply, map_add, map_zsmul, LinearMap.add_apply,
    LinearMap.smul_apply, hAlt.self_eq_zero, zsmul_eq_mul, intCast_weightedPairing]
  rw [← hAlt.neg y (s.vector k : N)]
  ring

/-- The inverse mutation-square transvection preserves the alternating rational pairing. -/
@[simp↓]
theorem pairing_mutationSquareEquiv_symm (hAlt : B.IsAlt) (k : K) (x y : N) :
    B ((s.mutationSquareEquiv B hB hAlt k).symm x)
      ((s.mutationSquareEquiv B hB hAlt k).symm y) = B x y := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (s.pairing_mutationSquareEquiv B hB hAlt k
      ((s.mutationSquareEquiv B hB hAlt k).symm x)
      ((s.mutationSquareEquiv B hB hAlt k).symm y)).symm

/-- The mutation-square transvection preserves the mutable submodule in both directions. -/
@[simp↓]
theorem mutationSquareEquiv_mem_mutable_iff (hAlt : B.IsAlt) (k : K) (x : N) :
    s.mutationSquareEquiv B hB hAlt k x ∈ U ↔ x ∈ U := by
  rw [mutationSquareEquiv_apply]
  exact U.add_mem_iff_left (U.smul_mem _ (s.vector k).property)

/-- The inverse mutation-square transvection preserves the mutable submodule. -/
@[simp↓]
theorem mutationSquareEquiv_symm_mem_mutable_iff (hAlt : B.IsAlt) (k : K) (x : N) :
    (s.mutationSquareEquiv B hB hAlt k).symm x ∈ U ↔ x ∈ U := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (s.mutationSquareEquiv_mem_mutable_iff B hB hAlt k
      ((s.mutationSquareEquiv B hB hAlt k).symm x)).symm

private theorem weightedPairing_smul_mem_integral (hAlt : B.IsAlt)
    (hUL : ∀ x ∈ U, ∀ y ∈ L, ∃ n : ℤ, B x y = n) (k : K) {x : N} (hx : x ∈ L) :
    s.weightedPairing B hB x k • (s.vector k : N) ∈ L := by
  obtain ⟨n, hn⟩ := hUL _ (s.vector k).property x hx
  have hcoeff : s.weightedPairing B hB x k = -n * s.weight k := by
    apply Int.cast_injective (α := ℚ)
    simp only [intCast_weightedPairing, map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_neg]
    linear_combination -(s.weight k : ℚ) * hAlt.neg (s.vector k : N) x -
      (s.weight k : ℚ) * hn
  rw [hcoeff, mul_smul]
  exact L.smul_mem _ (s.weight_smul_mem k)

/-- When the mutable and integral submodules pair integrally, the mutation-square
transvection preserves the integral submodule in both directions. -/
@[simp↓]
theorem mutationSquareEquiv_mem_integral_iff (hAlt : B.IsAlt)
    (hUL : ∀ x ∈ U, ∀ y ∈ L, ∃ n : ℤ, B x y = n) (k : K) (x : N) :
    s.mutationSquareEquiv B hB hAlt k x ∈ L ↔ x ∈ L := by
  constructor
  · intro hx
    have hm := s.weightedPairing_smul_mem_integral B hB hAlt hUL k hx
    have hr := L.sub_mem hx hm
    rwa [← mutationSquareEquiv_symm_apply, LinearEquiv.symm_apply_apply] at hr
  · intro hx
    rw [mutationSquareEquiv_apply]
    exact L.add_mem hx (s.weightedPairing_smul_mem_integral B hB hAlt hUL k hx)

/-- With the same integrality condition, the inverse mutation-square transvection
preserves the integral submodule. -/
@[simp↓]
theorem mutationSquareEquiv_symm_mem_integral_iff (hAlt : B.IsAlt)
    (hUL : ∀ x ∈ U, ∀ y ∈ L, ∃ n : ℤ, B x y = n) (k : K) (x : N) :
    (s.mutationSquareEquiv B hB hAlt k).symm x ∈ L ↔ x ∈ L := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (s.mutationSquareEquiv_mem_integral_iff B hB hAlt hUL k
      ((s.mutationSquareEquiv B hB hAlt k).symm x)).symm

/-- The mutation-square transvection maps the mutable submodule onto itself. -/
@[simp]
theorem map_mutable_mutationSquareEquiv (hAlt : B.IsAlt) (k : K) :
    U.map (s.mutationSquareEquiv B hB hAlt k).toLinearMap = U := by
  ext x
  rw [Submodule.mem_map_equiv]
  exact s.mutationSquareEquiv_symm_mem_mutable_iff B hB hAlt k x

/-- Under the pairing integrality condition the mutation-square transvection
maps the integral submodule onto itself. -/
@[simp]
theorem map_integral_mutationSquareEquiv (hAlt : B.IsAlt)
    (hUL : ∀ x ∈ U, ∀ y ∈ L, ∃ n : ℤ, B x y = n) (k : K) :
    L.map (s.mutationSquareEquiv B hB hAlt k).toLinearMap = L := by
  ext x
  rw [Submodule.mem_map_equiv]
  exact s.mutationSquareEquiv_symm_mem_integral_iff B hB hAlt hUL k x

/-- The mutation-square equivalence transports each vector of the family to the corresponding
vector of the twice positively mutated family, whose weights are unchanged. -/
theorem mutationSquareEquiv_vector (hAlt : B.IsAlt) (k i : K) :
    s.mutationSquareEquiv B hB hAlt k (s.vector i) =
      (((s.signedMutation B hB hAlt 1 k).signedMutation B hB hAlt 1 k).vector i : N) := by
  rw [mutationSquareEquiv_apply, signedMutation_one_signedMutation_one_vector]
  simp only [Submodule.coe_add, Submodule.coe_smul]

/-- Twice positive mutation is transport of the whole weighted family by the pivot transvection
when the mutable and integral submodules pair integrally. -/
theorem signedMutation_one_signedMutation_one_eq_map (hAlt : B.IsAlt)
    (hUL : ∀ x ∈ U, ∀ y ∈ L, ∃ n : ℤ, B x y = n) (k : K) :
    (s.signedMutation B hB hAlt 1 k).signedMutation B hB hAlt 1 k =
      s.map (s.mutationSquareEquiv B hB hAlt k)
        (s.map_mutable_mutationSquareEquiv B hB hAlt k)
        (s.map_integral_mutationSquareEquiv B hB hAlt hUL k) := by
  apply WeightedLatticeFamily.ext
  · funext i
    apply Subtype.ext
    simpa only [map_vector, LinearEquiv.ofSubmodules_apply] using
      (s.mutationSquareEquiv_vector B hB hAlt k i).symm
  · funext i
    simp

end WeightedLatticeFamily

end TauCeti
