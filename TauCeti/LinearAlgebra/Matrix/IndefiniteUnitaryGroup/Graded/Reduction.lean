/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Cayley
import TauCeti.LinearAlgebra.Matrix.Triangular.Cayley

/-!
# Reduction of the unipotent group of the grades

Reduction of the unipotent group of the grades is surjective along surjective ring maps
preserving the involution when `2` is a unit and the middle Gram coefficient `N` is a
self-adjoint unit. This lets one lift residue-field unipotents before counting the image of the
integral group (`TauCeti.map_gradedUnipotent`).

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
  have hA' := raisesDegree_formAdjoint_gradedGram (N := N) hA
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
    calc
      _ = f (Ring.inverse (2 : R)) • (Y + Y) := by
        rw [Matrix.map_smulₛₗ f f _ (map_mul f _), heq]
      _ = Y := by simp only [← two_smul S Y, smul_smul, he, one_smul]

private theorem exists_gradedUnipotent_cayleyCoord {N : R}
    {B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R} (hB : B.RaisesDegree (gradedGrade X s) 1)
    (hskew : star B * gradedGram X s N + gradedGram X s N * B = 0) :
    IsUnit (1 + B) ∧ ∃ g : gradedUnipotent X s N,
      ((g.val : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) = cayleyCoord 1 B := by
  have hnil := hB.isNilpotent zero_lt_one
  have hBu := hnil.isUnit_one_add
  have hC : IsUnit (cayleyCoord 1 B) := by
    rw [cayleyCoord_def]
    exact hnil.isUnit_one_sub.mul (isUnit_ringInverse.mpr hBu)
  obtain ⟨u, hu⟩ := hC
  have hg := star_cayleyCoord_one_mul_mul_cayleyCoord_one hskew hBu
  refine ⟨hBu, ⟨⟨u, mem_unitaryGroupOf_iff.mpr (hu.symm ▸ hg)⟩,
    mem_gradedUnipotent_iff_raisesDegree.mpr ?_⟩, hu⟩
  exact hu.symm ▸ hB.cayleyCoord_one_sub_one zero_le_one

/-- In the ambient general linear group, the image of the unipotent group of the grades under a
surjective ring homomorphism commuting with `star` is the unipotent group of the reduced form,
provided that the middle Gram coefficient `N` is a self-adjoint unit and `2` is a unit. -/
theorem map_gradedUnipotent {N : R} (hN : IsUnit N) (hN' : star N = N)
    (h2 : IsUnit (2 : R)) {f : R →+* S} (hf : ∀ a, f (star a) = star (f a))
    (hsurj : Function.Surjective f) :
    (gradedUnipotent X s N).map
        ((GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype) =
      (gradedUnipotent X s (f N)).map (unitaryGroupOf (gradedGram X s (f N))).subtype := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.subtype_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    let e : unitaryGroupOf ((gradedGram X s N).map f) ≃* unitaryGroupOf (gradedGram X s (f N)) :=
      MulEquiv.subgroupCongr (by rw [gradedGram_map])
    have hcoe : (e (unitaryGroupOf.map hf u) : GL (X ⊕ Fin s) S) =
        GeneralLinearGroup.map f (u : GL (X ⊕ Fin s) R) := by
      simp only [e, MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_map]
    refine ⟨e (unitaryGroupOf.map hf u), ?_, hcoe⟩
    rw [mem_gradedUnipotent_iff_blockUnitriangular, hcoe, GeneralLinearGroup.val_map_apply]
    exact (mem_gradedUnipotent_iff_blockUnitriangular.mp hu).map f
  · rintro ⟨g, hg, rfl⟩
    let M : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S := (g : GL (X ⊕ Fin s) S)
    have hM : (M - 1).RaisesDegree (gradedGrade X s) 1 := mem_gradedUnipotent_iff_raisesDegree.mp hg
    have h2S : IsUnit (2 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S) := by
      simpa only [map_ofNat] using h2.map ((Matrix.scalar (X ⊕ Fin s)).comp f)
    have hMunit := hM.isUnit_one_add_of_sub_one zero_lt_one h2S
    have hY := hM.cayleyCoord_one zero_le_one
    have hskew := star_cayleyCoord_one_mul_add_mul_cayleyCoord_one
      (mem_unitaryGroupOf_iff.mp g.property)
    obtain ⟨B, hB, hskewB, hmap⟩ := exists_skew_lift hN hN' h2 hf hsurj hY hskew
    obtain ⟨hBu, u, hu⟩ := exists_gradedUnipotent_cayleyCoord hB hskewB
    refine ⟨u.val, u.property, Units.ext ?_⟩
    rw [GeneralLinearGroup.val_map_apply, hu]
    calc
      _ = cayleyCoord 1 (cayleyCoord 1 M) := by
        simpa only [RingHom.mapMatrix_apply, map_one, hmap] using
          map_cayleyCoord_of_isUnit f.mapMatrix hBu
      _ = _ := cayleyCoord_one_cayleyCoord_one h2S hMunit

end TauCeti
