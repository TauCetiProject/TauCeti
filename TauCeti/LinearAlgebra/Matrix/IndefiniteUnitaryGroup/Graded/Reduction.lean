/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.BesselGroup
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Cayley
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Reduction of graded Bessel unipotents

Over rings in which `2` and the middle Gram coefficient are units, reduction of the graded
Bessel unipotent group is surjective along surjective ring maps preserving the involution.
This lets one lift residue-field unipotents before counting the image of the integral group.

The local lifting problem occurs in `New.Filling.mem_reducedImage_besselU` in
[lsernau/grh-lean, `New/Spanning/Unfolding/ReducedGroups.lean`][reduced-groups]. Here we use
Cayley coordinates instead of a split-place parametrization. The form of the Cayley transform
is the one in `Matrix.unitaryGroupOf.cayleyEquiv`.

[reduced-groups]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean
-/

public section

open Matrix

namespace TauCeti

variable {X R S : Type*} [DecidableEq X] [CommRing R] [CommRing S] {s : ℕ}
  [Fintype X] [StarRing R] [StarRing S]

/-- Reduction on the graded unipotent group, induced by a coefficient homomorphism commuting
with conjugation. -/
def gradedUnipotentMap {N : R} {f : R →+* S} (hf : ∀ a, f (star a) = star (f a)) :
    gradedUnipotent X s N →* gradedUnipotent X s (f N) where
  toFun g := ⟨⟨GeneralLinearGroup.map f (g.val : GL (X ⊕ Fin s) R), by
      simpa only [gradedGram_map] using map_mem_unitaryGroupOf hf g.val.property⟩,
    mem_gradedUnipotent_iff.mpr fun i j hij ↦ by
      simpa [GeneralLinearGroup.val_map_apply, Matrix.one_apply, apply_ite f] using
        congrArg f (mem_gradedUnipotent_iff.mp g.property i j hij)⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' g h := Subtype.ext (Subtype.ext (map_mul _ (g.val : GL (X ⊕ Fin s) R) h.val))

/-- The underlying invertible matrix of a reduced unipotent is its coefficientwise reduction. -/
@[simp] theorem coe_gradedUnipotentMap {N : R} {f : R →+* S}
    (hf : ∀ a, f (star a) = star (f a)) (g : gradedUnipotent X s N) :
    (↑(gradedUnipotentMap hf g).val : GL (X ⊕ Fin s) S) =
      GeneralLinearGroup.map f (g.val : GL (X ⊕ Fin s) R) := (rfl)

/-- Taking the form adjoint for a graded Gram matrix preserves the degree raised. -/
theorem raisesDegree_formAdjoint_gradedGram {N : R} (hN : IsUnit N) {d : ℤ}
    {A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R} (hA : A.RaisesDegree (gradedGrade X s) d) :
    (formAdjoint (gradedGram X s N) (gradedGram X s N) A).RaisesDegree (gradedGrade X s) d := by
  obtain ⟨u, rfl⟩ := hN
  rw [formAdjoint_def, inv_gradedGram u.mul_inv, Matrix.mul_assoc, raisesDegree_iff]
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [Matrix.mul_apply] at hk
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
  have hik := not_ne_iff.mp (mt (gradedGram_apply_eq_zero_of_add_ne_zero (↑(u⁻¹) : R))
    (left_ne_zero_of_mul hk))
  have hlj := not_ne_iff.mp (mt (gradedGram_apply_eq_zero_of_add_ne_zero (u : R))
    (right_ne_zero_of_mul hl))
  have hkl := (raisesDegree_iff.mp hA) l k
    (fun h ↦ left_ne_zero_of_mul hl (by simp [Matrix.conjTranspose_apply, h]))
  omega

private theorem exists_skew_lift {N : R} (hN : IsUnit N) (hN' : star N = N)
    (h2 : IsUnit (2 : R)) {f : R →+* S} (hf : ∀ a, f (star a) = star (f a))
    (hsurj : Function.Surjective f) {Y : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S}
    (hY : Y.RaisesDegree (gradedGrade X s) 1)
    (hskew : star Y * gradedGram X s (f N) + gradedGram X s (f N) * Y = 0) :
    ∃ B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R, B.RaisesDegree (gradedGrade X s) 1 ∧
      star B * gradedGram X s N + gradedGram X s N * B = 0 ∧ B.map f = Y := by
  classical
  let J := gradedGram X s N
  have hJ : IsUnit J.det := isUnit_det_gradedGram hN
  have hJh : J.IsHermitian := isHermitian_gradedGram hN'
  choose a ha using fun i j ↦ hsurj (Y i j)
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R := Matrix.of fun i j ↦
    if gradedGrade X s i ≤ gradedGrade X s j then 0 else a i j
  have hAmap : A.map f = Y := by
    ext i j
    by_cases h : gradedGrade X s i ≤ gradedGrade X s j
    · simpa [A, Matrix.map_apply, h] using (hY.apply_eq_zero (r := i) (s := j) (by omega)).symm
    · simpa [A, Matrix.map_apply, h] using ha i j
  have hA : A.RaisesDegree (gradedGrade X s) 1 := by
    rw [raisesDegree_iff]
    intro i j hij
    by_contra! h
    exact hij (by simp [A, ite_eq_left (by omega : gradedGrade X s i ≤ gradedGrade X s j)])
  let A' := formAdjoint J J A
  have hA' := raisesDegree_formAdjoint_gradedGram (N := N) hN hA
  have hadd : J * A' = star A * J := mul_formAdjoint hJ
  have hA'map : A'.map f = -Y := by
    have he := congrArg (fun M ↦ M.map f) hadd
    simp only [Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map f hf, hAmap,
      J, gradedGram_map] at he
    apply ((isUnit_iff_isUnit_det _).2 (isUnit_det_gradedGram (hN.map f))).mul_left_cancel
    rw [he, mul_neg, ← add_eq_zero_iff_eq_neg]
    exact hskew
  refine ⟨Ring.inverse 2 • (A - A'), (hA.sub hA').smul _, ?_, ?_⟩
  · have hadd' : star A' * J = J * A := by
      simpa only [star_mul, star_eq_conjTranspose J, hJh.eq, star_star] using congrArg star hadd
    calc
      _ = Ring.inverse (2 : R) • ((star A * J - star A' * J) + (J * A - J * A')) := by
        simp only [star_smul, ← Ring.inverse_star, star_ofNat, star_sub, sub_mul, mul_sub,
          smul_mul_assoc, mul_smul_comm, smul_add, J]
      _ = 0 := by rw [hadd, hadd', sub_add_sub_cancel, sub_self, smul_zero]
  · have he : f (Ring.inverse (2 : R)) * 2 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg f (Ring.inverse_mul_cancel _ h2)
    have heq : (A - A').map f = Y + Y := by
      simpa only [RingHom.mapMatrix_apply, hAmap, hA'map, sub_neg_eq_add] using
        map_sub (f.mapMatrix (m := X ⊕ Fin s)) A A'
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ← Matrix.map_apply (f := f),
      heq, Matrix.add_apply, ← two_mul, ← mul_assoc, he, one_mul]

private theorem exists_gradedUnipotent_cayleyCoord {N : R} (hN : IsUnit N)
    {B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R} (hB : B.RaisesDegree (gradedGrade X s) 1)
    (hskew : star B * gradedGram X s N + gradedGram X s N * B = 0) :
    IsUnit (1 + B) ∧ ∃ g : gradedUnipotent X s N,
      ((g.val : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) = cayleyCoord 1 B := by
  have hnil : IsNilpotent B :=
    isNilpotent_of_apply_eq_zero_of_le (b := OrderDual.toDual ∘ gradedGrade X s) fun _ _ h ↦
      hB.apply_eq_zero (by simp only [Function.comp_apply, OrderDual.toDual_le_toDual] at h; omega)
  have hBu := hnil.isUnit_one_add
  let u := unitaryGroupOf.ofMatrix ((isUnit_iff_isUnit_det _).2 (isUnit_det_gradedGram hN))
    (cayleyCoord 1 B) (star_cayleyCoord_one_mul_mul_cayleyCoord_one hskew hBu)
  refine ⟨hBu, ⟨u, mem_gradedUnipotent_iff_raisesDegree.mpr ?_⟩, unitaryGroupOf.val_ofMatrix ..⟩
  simp only [u, unitaryGroupOf.val_ofMatrix, cayleyCoord_def, ← nonsing_inv_eq_ringInverse]
  have heq : (1 - B) * (1 + B)⁻¹ - 1 = (-B - B) * (1 + B)⁻¹ := calc
    _ = ((1 - B) - (1 + B)) * (1 + B)⁻¹ := by
      conv_rhs => rw [sub_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hBu)]
    _ = _ := by congr 1; abel
  rw [heq]
  simpa only [add_zero] using
    (hB.neg.sub hB).mul ((raisesDegree_one _ le_rfl).add (hB.mono zero_le_one)).inv

/-- Every graded Bessel unipotent over the quotient lifts, provided that two and the middle
Gram coefficient are units before reduction. No field or split-place hypothesis is needed. -/
theorem gradedUnipotentMap_surjective {N : R} (hN : IsUnit N) (hN' : star N = N)
    (h2 : IsUnit (2 : R)) {f : R →+* S} (hf : ∀ a, f (star a) = star (f a))
    (hsurj : Function.Surjective f) :
    Function.Surjective (gradedUnipotentMap (X := X) (s := s) (N := N) hf) := by
  intro g
  let M : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S := (g.val : GL (X ⊕ Fin s) S)
  have hM : (M - 1).RaisesDegree (gradedGrade X s) 1 :=
    mem_gradedUnipotent_iff_raisesDegree.mp g.property
  have h2S : IsUnit (2 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S) := by
    simpa only [map_ofNat] using h2.map ((Matrix.scalar (X ⊕ Fin s)).comp f)
  have hMunit : IsUnit (1 + M) := by
    -- The diagonal of `1 + M` is 2, and its strictly block-triangular part is nilpotent.
    have hnil : IsNilpotent (M - 1) :=
      isNilpotent_of_apply_eq_zero_of_le (b := OrderDual.toDual ∘ gradedGrade X s) fun _ _ h ↦ by
        simp only [Function.comp_apply, OrderDual.toDual_le_toDual] at h
        exact hM.apply_eq_zero (by omega)
    have h := hnil.isUnit_add_left_of_commute h2S (Nat.cast_commute 2 _).symm
    have he : (2 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S) + (M - 1) = 1 + M := by
      rw [← one_add_one_eq_two]
      abel
    exact he ▸ h
  have hY : (cayleyCoord 1 M).RaisesDegree (gradedGrade X s) 1 := by
    rw [cayleyCoord_def, ← nonsing_inv_eq_ringInverse, ← neg_sub]
    simpa only [add_zero] using hM.neg.mul
      ((raisesDegree_one _ le_rfl).add ((hM.mono zero_le_one).of_sub_one)).inv
  have hskew := star_cayleyCoord_one_mul_add_mul_cayleyCoord_one
    (mem_unitaryGroupOf_iff.mp g.val.property)
  obtain ⟨B, hB, hskewB, hmap⟩ := exists_skew_lift hN hN' h2 hf hsurj hY hskew
  obtain ⟨hBu, u, hu⟩ := exists_gradedUnipotent_cayleyCoord hN hB hskewB
  refine ⟨u, Subtype.ext (Subtype.ext (Units.ext ?_))⟩
  rw [coe_gradedUnipotentMap, GeneralLinearGroup.val_map_apply, hu]
  calc
    _ = cayleyCoord 1 (cayleyCoord 1 M) := by
      simpa only [RingHom.mapMatrix_apply, map_one, hmap] using
        map_cayleyCoord_of_isUnit f.mapMatrix hBu
    _ = _ := cayleyCoord_one_cayleyCoord_one h2S hMunit

end TauCeti
