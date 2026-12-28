/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Barycenter
public import TauCeti.Geometry.Toric.Algebraic.Cone.Multiplicity

/-!
# A simplicial cone that is not regular

The cone in `ℝ²` spanned by `(1, 0)` and `(1, 2)`, with the standard lattice `ℤ²`, is the basic
example separating simplicial from regular cones. Its two primitive ray generators are linearly
independent, so it is simplicial, but they lie in the proper sublattice of vectors with even
second coordinate, so they are not an integral basis and the cone is not regular: its multiplicity
in the sense of Danilov is two. Its barycentre `(2, 2)` is not primitive, so the barycentre of a
cone need not be the primitive generator of the ray it spans.

## Main declarations

* `TauCeti.Toric.multiplicityTwoCone`: the cone spanned by `(1, 0)` and `(1, 2)`.
* `TauCeti.Toric.multiplicityTwoConeRayEquiv`: its rays are indexed by the two generators, and
  `TauCeti.Toric.primitiveGenerator_multiplicityTwoConeRayEquiv`: these are its primitive ray
  generators.
* `TauCeti.Toric.isSimplicial_multiplicityTwoCone`: it is simplicial.
* `TauCeti.Toric.not_isRegularCone_multiplicityTwoCone`: it is not regular.
* `TauCeti.Toric.coneMultiplicity_multiplicityTwoCone`: its multiplicity is `2`.
* `TauCeti.Toric.barycenter_multiplicityTwoCone`: its barycentre is `(2, 2)`, and
  `TauCeti.Toric.not_isPrimitive_barycenter_multiplicityTwoCone`: this is not primitive.

## References

* V. I. Danilov, *The geometry of toric varieties*, §8.2.
* W. Fulton, *Introduction to Toric Varieties*, §2.2.
-/

public section

namespace TauCeti.Toric

/-- The lattice vectors `(1, 0)` and `(1, 2)` of `ℤ²`. -/
def multiplicityTwoConeGenerator : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![1, 2]]

theorem multiplicityTwoConeGenerator_def : multiplicityTwoConeGenerator = ![![1, 0], ![1, 2]] :=
  (rfl)

/-- The cone in `ℝ²` spanned by `(1, 0)` and `(1, 2)`. -/
def multiplicityTwoCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (multiplicityTwoConeGenerator k))

theorem multiplicityTwoCone_def : multiplicityTwoCone = PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (multiplicityTwoConeGenerator k)) :=
  (rfl)

/-- The generators `(1, 0)` and `(1, 2)` are linearly independent in `ℝ²`. -/
theorem linearIndependent_multiplicityTwoConeGenerator :
    LinearIndependent ℝ fun k ↦
      (Int.castAddHom ℝ).compLeft (Fin 2) (multiplicityTwoConeGenerator k) := by
  have hv : (fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (multiplicityTwoConeGenerator k)) =
      ![![1, 0], ![1, 2]] := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [multiplicityTwoConeGenerator]
  rw [hv, LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Pi.zero_apply] at h0 h1
  constructor <;> linarith

/-- The cone spanned by `(1, 0)` and `(1, 2)` is toric for the standard lattice. -/
theorem isToricCone_multiplicityTwoCone :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) multiplicityTwoCone := by
  classical
  refine ⟨isLatticeRational_iff.2 ⟨Finset.univ.image multiplicityTwoConeGenerator, ?_⟩,
    multiplicityTwoCone_def ▸
      PointedCone.salient_hull_range linearIndependent_multiplicityTwoConeGenerator⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  exact multiplicityTwoCone_def

/-- The cone spanned by `(1, 0)` and `(1, 2)` is simplicial. -/
theorem isSimplicial_multiplicityTwoCone : multiplicityTwoCone.IsSimplicial :=
  multiplicityTwoCone_def ▸ .hull (Set.finite_range _) ((linearIndepOn_id_range_iff
    linearIndependent_multiplicityTwoConeGenerator.injective).2
      linearIndependent_multiplicityTwoConeGenerator)

/-- The rays of the cone spanned by `(1, 0)` and `(1, 2)` are indexed by its two generators. -/
noncomputable def multiplicityTwoConeRayEquiv : Fin 2 ≃ ToricRay multiplicityTwoCone :=
  (toricRayEquivOfLinearIndependent _ linearIndependent_multiplicityTwoConeGenerator
    multiplicityTwoCone_def).symm

/-- The ray indexed by a generator contains it. -/
@[simp]
theorem multiplicityTwoConeGenerator_mem_multiplicityTwoConeRayEquiv (k : Fin 2) :
    (Int.castAddHom ℝ).compLeft (Fin 2) (multiplicityTwoConeGenerator k) ∈
      multiplicityTwoConeRayEquiv k := by
  rw [apply_mem_iff_toricRayEquivOfLinearIndependent _
    linearIndependent_multiplicityTwoConeGenerator multiplicityTwoCone_def,
    multiplicityTwoConeRayEquiv, Equiv.apply_symm_apply]

/-- The generators `(1, 0)` and `(1, 2)` are the primitive ray generators of the cone they span. -/
@[simp]
theorem primitiveGenerator_multiplicityTwoConeRayEquiv (k : Fin 2) :
    primitiveGenerator (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone
      (multiplicityTwoConeRayEquiv k) = multiplicityTwoConeGenerator k := by
  refine ((isPrimitiveGenerator_iff.2 ⟨multiplicityTwoConeGenerator_mem_multiplicityTwoConeRayEquiv
    k, isPrimitive_def.2 ⟨LinearMap.proj 0, ?_⟩⟩).eq_primitiveGenerator _ _).symm
  fin_cases k <;> simp [multiplicityTwoConeGenerator]

/-- The barycentre of the cone spanned by `(1, 0)` and `(1, 2)` is `(2, 2)`. -/
@[simp]
theorem barycenter_multiplicityTwoCone :
    barycenter (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone = ![2, 2] := by
  have := ToricRay.finite_of_fg isToricCone_multiplicityTwoCone.fg
  let _ := Fintype.ofFinite (ToricRay multiplicityTwoCone)
  rw [barycenter_eq_sum, ← Equiv.sum_comp multiplicityTwoConeRayEquiv]
  simp_rw [primitiveGenerator_multiplicityTwoConeRayEquiv]
  rw [Fin.sum_univ_two]
  ext k
  fin_cases k <;> simp [multiplicityTwoConeGenerator]

/-- The barycentre `(2, 2)` of the cone spanned by `(1, 0)` and `(1, 2)` is not primitive. -/
theorem not_isPrimitive_barycenter_multiplicityTwoCone :
    ¬IsPrimitive (barycenter (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone) := by
  rw [barycenter_multiplicityTwoCone]
  intro h
  have h2 : (![2, 2] : Fin 2 → ℤ) = 2 • ![1, 1] := by simp
  exact absurd (h.eq_one_of_eq_nsmul h2) (by simp)

/-- The cone spanned by `(1, 0)` and `(1, 2)` is not regular: its primitive ray generators only
span the sublattice of vectors with even second coordinate. -/
theorem not_isRegularCone_multiplicityTwoCone :
    ¬IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) multiplicityTwoCone := by
  intro h
  have hspan : Submodule.span ℝ (multiplicityTwoCone : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [multiplicityTwoCone_def, Submodule.span_span_of_tower]
    exact linearIndependent_multiplicityTwoConeGenerator.span_eq_top_of_card_eq_finrank
      (by simp)
  -- The vectors with even second coordinate form a proper sublattice containing every
  -- primitive ray generator.
  let P : Submodule ℤ (Fin 2 → ℤ) :=
    LinearMap.ker ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj 1)
  have hP : Set.range (primitiveGenerator (isIntegralLattice_intCast 2) h.toIsToricCone) ⊆ P := by
    rintro _ ⟨ρ, rfl⟩
    obtain ⟨k, rfl⟩ := multiplicityTwoConeRayEquiv.surjective ρ
    rw [primitiveGenerator_multiplicityTwoConeRayEquiv]
    fin_cases k <;> simp [P, multiplicityTwoConeGenerator, CharTwo.two_eq_zero]
  have hmem : (![0, 1] : Fin 2 → ℤ) ∈ P := by
    refine Submodule.span_le.2 hP ?_
    rw [h.span_primitiveGenerator_eq_top (isIntegralLattice_intCast 2) hspan]
    exact Submodule.mem_top
  simp [P] at hmem

/-- The cone spanned by `(1, 0)` and `(1, 2)` has multiplicity `2`: the determinant of its
primitive ray generators in the standard basis of `ℤ²` is `2`. -/
theorem coneMultiplicity_multiplicityTwoCone :
    coneMultiplicity (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone = 2 := by
  classical
  have := ToricRay.finite_of_fg isToricCone_multiplicityTwoCone.fg
  let _ := Fintype.ofFinite (ToricRay multiplicityTwoCone)
  have hspan : Submodule.span ℝ (multiplicityTwoCone : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [multiplicityTwoCone_def, Submodule.span_span_of_tower]
    exact linearIndependent_multiplicityTwoConeGenerator.span_eq_top_of_card_eq_finrank
      (by simp)
  -- The lattice of the cone is all of `ℤ²`; transport its standard basis.
  have hL : coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) multiplicityTwoCone = ⊤ :=
    eq_top_iff.2 fun n _ ↦ by rw [mem_coneSublattice, hspan]; exact Submodule.mem_top
  let e := (AddEquiv.addSubgroupCongr hL).trans AddSubgroup.topEquiv
  let b := ((Pi.basisFun ℤ (Fin 2)).map e.symm.toIntLinearEquiv).reindex
    multiplicityTwoConeRayEquiv
  rw [coneMultiplicity_eq_natAbs_det _ _ b, Module.Basis.det_reindex, Module.Basis.det_map,
    Pi.basisFun_det]
  have he (x : Fin 2 → ℤ) (hx) : e ⟨x, hx⟩ = x := rfl
  simp only [Function.comp_def, AddEquiv.toIntLinearEquiv_symm, LinearEquiv.symm_symm,
    AddEquiv.coe_toIntLinearEquiv, primitiveGenerator_multiplicityTwoConeRayEquiv, he]
  -- `Matrix.det` is by definition the alternating map `Matrix.detRowAlternating`.
  change (Matrix.of multiplicityTwoConeGenerator).det.natAbs = 2
  rw [Matrix.det_fin_two]
  simp [multiplicityTwoConeGenerator]

end TauCeti.Toric
