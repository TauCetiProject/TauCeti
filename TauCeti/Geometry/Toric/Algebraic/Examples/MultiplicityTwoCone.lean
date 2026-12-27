/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Barycenter
public import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# A simplicial cone that is not regular

The cone in `ℝ²` spanned by `(1, 0)` and `(1, 2)`, with the standard lattice `ℤ²`, is the basic
example separating simplicial from regular cones. Its two primitive ray generators are linearly
independent, so it is simplicial, but they lie in the proper sublattice of vectors with even
second coordinate, so they are not an integral basis and the cone is not regular (its multiplicity
in the sense of Danilov is two). Its barycentre `(2, 2)` is not primitive, so the barycentre of a
cone need not be the primitive generator of the ray it spans.

## Main declarations

* `TauCeti.Toric.multiplicityTwoCone`: the cone spanned by `(1, 0)` and `(1, 2)`.
* `TauCeti.Toric.isSimplicial_multiplicityTwoCone`: it is simplicial.
* `TauCeti.Toric.not_isRegularCone_multiplicityTwoCone`: it is not regular.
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

/-- The cone in `ℝ²` spanned by `(1, 0)` and `(1, 2)`. -/
def multiplicityTwoCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 2) (multiplicityTwoConeGenerator k))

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
    PointedCone.salient_hull_range linearIndependent_multiplicityTwoConeGenerator⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  rfl

/-- The cone spanned by `(1, 0)` and `(1, 2)` is simplicial. -/
theorem isSimplicial_multiplicityTwoCone : multiplicityTwoCone.IsSimplicial :=
  .hull (Set.finite_range _) ((linearIndepOn_id_range_iff
    linearIndependent_multiplicityTwoConeGenerator.injective).2
      linearIndependent_multiplicityTwoConeGenerator)

/-- The rays of the cone spanned by `(1, 0)` and `(1, 2)` are indexed by its two generators. -/
private noncomputable abbrev multiplicityTwoConeRayEquiv : ToricRay multiplicityTwoCone ≃ Fin 2 :=
  toricRayEquivOfLinearIndependent _ linearIndependent_multiplicityTwoConeGenerator rfl

/-- The primitive generator of each ray is the generator indexing it. -/
private theorem primitiveGenerator_multiplicityTwoCone (ρ : ToricRay multiplicityTwoCone) :
    primitiveGenerator (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone ρ =
      multiplicityTwoConeGenerator (multiplicityTwoConeRayEquiv ρ) := by
  refine ((isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩).eq_primitiveGenerator _ _).symm
  · exact (apply_mem_iff_toricRayEquivOfLinearIndependent _
      linearIndependent_multiplicityTwoConeGenerator rfl ρ _).2 rfl
  · refine isPrimitive_def.2 ⟨LinearMap.proj 0, ?_⟩
    generalize multiplicityTwoConeRayEquiv ρ = k
    fin_cases k <;> rfl

/-- The barycentre of the cone spanned by `(1, 0)` and `(1, 2)` is `(2, 2)`. -/
theorem barycenter_multiplicityTwoCone :
    barycenter (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone = ![2, 2] := by
  have := ToricRay.finite_of_fg isToricCone_multiplicityTwoCone.fg
  let _ := Fintype.ofFinite (ToricRay multiplicityTwoCone)
  rw [barycenter_eq_sum, Fintype.sum_equiv multiplicityTwoConeRayEquiv _
    multiplicityTwoConeGenerator primitiveGenerator_multiplicityTwoCone, Fin.sum_univ_two]
  ext k
  fin_cases k <;> rfl

/-- The barycentre `(2, 2)` of the cone spanned by `(1, 0)` and `(1, 2)` is not primitive. -/
theorem not_isPrimitive_barycenter_multiplicityTwoCone :
    ¬IsPrimitive (barycenter (isIntegralLattice_intCast 2) isToricCone_multiplicityTwoCone) := by
  rw [barycenter_multiplicityTwoCone, isPrimitive_def]
  rintro ⟨f, hf⟩
  have h2 : (![2, 2] : Fin 2 → ℤ) = (2 : ℤ) • ![1, 1] := by
    ext k
    fin_cases k <;> rfl
  rw [h2, f.map_smul, smul_eq_mul] at hf
  omega

/-- The cone spanned by `(1, 0)` and `(1, 2)` is not regular: its primitive ray generators only
span the sublattice of vectors with even second coordinate. -/
theorem not_isRegularCone_multiplicityTwoCone :
    ¬IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) multiplicityTwoCone := by
  intro h
  have hspan : Submodule.span ℝ (multiplicityTwoCone : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [multiplicityTwoCone, Submodule.span_span_of_tower]
    exact linearIndependent_multiplicityTwoConeGenerator.span_eq_top_of_card_eq_finrank
      (by simp)
  -- The vectors with even second coordinate form a proper sublattice containing every
  -- primitive ray generator.
  let P : Submodule ℤ (Fin 2 → ℤ) :=
    LinearMap.ker ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj 1)
  have hP : Set.range (primitiveGenerator (isIntegralLattice_intCast 2) h.toIsToricCone) ⊆ P := by
    rintro _ ⟨ρ, rfl⟩
    rw [primitiveGenerator_multiplicityTwoCone]
    generalize multiplicityTwoConeRayEquiv ρ = k
    fin_cases k <;> rw [SetLike.mem_coe, LinearMap.mem_ker] <;> decide
  have hmem : (![0, 1] : Fin 2 → ℤ) ∈ P := by
    refine Submodule.span_le.2 hP ?_
    rw [h.span_primitiveGenerator_eq_top (isIntegralLattice_intCast 2) hspan]
    exact Submodule.mem_top
  simp [P] at hmem

end TauCeti.Toric
