/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Face.Exposed
public import TauCeti.Geometry.Toric.Algebraic.Cone.Barycenter
public import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# The cone over a square

The cone in `ℝ³` over the unit square at height one, spanned by `(0, 0, 1)`, `(1, 0, 1)`,
`(0, 1, 1)` and `(1, 1, 1)`, with the standard lattice `ℤ³`, is the basic example of a toric cone
that is not simplicial: it has four rays in a space of dimension three. Each generator spans a
ray, exposed by a linear functional vanishing at that generator and positive at the other three,
and every ray of the cone contains one of the generators. The generators are primitive, so they
are the primitive ray generators, and the barycentre of the cone is their sum `(2, 2, 4)`.

## Main declarations

* `TauCeti.Toric.squareCone`: the cone over the unit square.
* `TauCeti.Toric.squareConeRayEquiv`: its rays are indexed by the four generators.
* `TauCeti.Toric.not_isSimplicial_squareCone`: it is not simplicial.
* `TauCeti.Toric.barycenter_squareCone`: its barycentre is `(2, 2, 4)`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §1.2 and §2.2.
-/

public section

namespace TauCeti.Toric

/-- The lattice vectors `(0, 0, 1)`, `(1, 0, 1)`, `(0, 1, 1)` and `(1, 1, 1)` of `ℤ³`: the vertices
of the unit square at height one. -/
def squareConeGenerator : Fin 4 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

theorem squareConeGenerator_def :
    squareConeGenerator = ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]] :=
  (rfl)

/-- The cone in `ℝ³` over the unit square at height one. -/
def squareCone : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 3) (squareConeGenerator k))

theorem squareCone_def : squareCone = PointedCone.hull ℝ
    (Set.range fun k ↦ (Int.castAddHom ℝ).compLeft (Fin 3) (squareConeGenerator k)) :=
  (rfl)

/-- The generators of the cone over the square, as vectors of `ℝ³`. -/
private abbrev squareConeVertex (k : Fin 4) : Fin 3 → ℝ :=
  (Int.castAddHom ℝ).compLeft (Fin 3) (squareConeGenerator k)

/-- The height functional takes the value one at every generator. -/
private theorem proj_two_squareConeVertex (k : Fin 4) :
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 (squareConeVertex k) = 1 := by
  fin_cases k <;> simp [squareConeGenerator]

private theorem squareConeVertex_ne_zero (k : Fin 4) : squareConeVertex k ≠ 0 := fun h ↦ by
  simpa [h] using proj_two_squareConeVertex k

/-- The cone over the square is toric for the standard lattice. -/
theorem isToricCone_squareCone :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 3)) squareCone := by
  classical
  refine ⟨isLatticeRational_iff.2 ⟨Finset.univ.image squareConeGenerator, ?_⟩, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    exact squareCone_def
  · rw [squareCone_def]
    refine PointedCone.salient_hull_of_forall_pos (f := LinearMap.proj 2) ?_
    rintro _ ⟨k, rfl⟩
    rw [proj_two_squareConeVertex]
    exact one_pos

/-- The coefficients of the linear functionals exposing the four rays of the cone over the
square: `x + y`, `-x + y + z`, `x - y + z` and `-x - y + 2z`. -/
private def squareConeRayFunctionalMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 1, 0; -1, 1, 1; 1, -1, 1; -1, -1, 2]

/-- The linear functional exposing the ray through the `k`-th generator. -/
private def squareConeRayFunctional (k : Fin 4) : Module.Dual ℝ (Fin 3 → ℝ) :=
  LinearMap.proj k ∘ₗ squareConeRayFunctionalMatrix.mulVecLin

private theorem squareConeRayFunctional_nonneg (k l : Fin 4) :
    0 ≤ squareConeRayFunctional k (squareConeVertex l) := by
  fin_cases k <;> fin_cases l <;>
    norm_num [squareConeRayFunctional, squareConeRayFunctionalMatrix, squareConeGenerator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem squareConeRayFunctional_eq_zero_iff (k l : Fin 4) :
    squareConeRayFunctional k (squareConeVertex l) = 0 ↔ l = k := by
  fin_cases k <;> fin_cases l <;>
    norm_num [squareConeRayFunctional, squareConeRayFunctionalMatrix, squareConeGenerator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The face of the cone over the square cut out by the `k`-th functional is the ray through the
`k`-th generator. -/
private theorem squareCone_inf_ker (k : Fin 4) :
    squareCone ⊓ PointedCone.ofSubmodule (LinearMap.ker (squareConeRayFunctional k)) =
      PointedCone.hull ℝ {squareConeVertex k} := by
  have hnonneg : ∀ x ∈ squareCone, 0 ≤ squareConeRayFunctional k x := fun x hx ↦
    PointedCone.apply_nonneg_of_mem_hull
      (by rintro _ ⟨l, rfl⟩; exact squareConeRayFunctional_nonneg k l) (squareCone_def ▸ hx)
  rw [(PointedCone.isFaceOf_inf_ker hnonneg).eq_hull_inter_of_eq_hull squareCone_def]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe, Submodule.mem_inf,
    PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨l, rfl⟩, -, hl⟩
    rw [(squareConeRayFunctional_eq_zero_iff k l).1 hl]
  · rintro rfl
    exact ⟨⟨k, rfl⟩, by rw [squareCone_def]; exact PointedCone.subset_hull ⟨k, rfl⟩,
      (squareConeRayFunctional_eq_zero_iff k k).2 rfl⟩

/-- The ray of the cone over the square through the `k`-th generator. -/
private noncomputable def squareConeRay (k : Fin 4) : ToricRay squareCone :=
  ⟨⟨PointedCone.hull ℝ {squareConeVertex k}, squareCone_inf_ker k ▸
      PointedCone.isFaceOf_inf_ker fun x hx ↦ PointedCone.apply_nonneg_of_mem_hull
        (by rintro _ ⟨l, rfl⟩; exact squareConeRayFunctional_nonneg k l) (squareCone_def ▸ hx)⟩,
    PointedCone.finrank_span_coe_hull_singleton (squareConeVertex_ne_zero k)⟩

private theorem toPointedCone_squareConeRay (k : Fin 4) :
    (squareConeRay k).toPointedCone = PointedCone.hull ℝ {squareConeVertex k} :=
  (rfl)

private theorem bijective_squareConeRay : Function.Bijective squareConeRay := by
  refine ⟨fun k l hkl ↦ ?_, fun ρ ↦ ?_⟩
  · -- The `l`-th generator lies on the ray through the `k`-th one, where only the `k`-th
    -- functional vanishes.
    have hl : squareConeVertex l ∈ (squareConeRay k).toPointedCone := by
      rw [hkl, toPointedCone_squareConeRay]
      exact PointedCone.subset_hull (Set.mem_singleton _)
    rw [toPointedCone_squareConeRay, ← squareCone_inf_ker k, Submodule.mem_inf,
      PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker,
      squareConeRayFunctional_eq_zero_iff] at hl
    exact hl.2.symm
  · -- A ray is spanned by the generators it contains, so it contains one of them.
    have hρ := ρ.val.isFaceOf.eq_hull_inter_of_eq_hull squareCone_def
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ : (Set.range squareConeVertex ∩ ρ.toPointedCone).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hρ
      exact ρ.toPointedCone_ne_bot (hρ.trans Submodule.span_empty)
    refine ⟨k, ToricRay.toPointedCone_injective ?_⟩
    rw [toPointedCone_squareConeRay, ρ.eq_hull_singleton
      (isToricCone_squareCone.salient.anti ρ.val.isFaceOf.le) hk (squareConeVertex_ne_zero k)]

/-- The rays of the cone over the square are indexed by its four generators. -/
noncomputable def squareConeRayEquiv : Fin 4 ≃ ToricRay squareCone :=
  .ofBijective squareConeRay bijective_squareConeRay

/-- The ray indexed by a generator contains it. -/
@[simp]
theorem squareConeGenerator_mem_squareConeRayEquiv (k : Fin 4) :
    (Int.castAddHom ℝ).compLeft (Fin 3) (squareConeGenerator k) ∈ squareConeRayEquiv k := by
  rw [squareConeRayEquiv, Equiv.ofBijective_apply]
  -- Membership in a ray is, by the `SetLike` instance, membership in its pointed cone.
  change _ ∈ (squareConeRay k).toPointedCone
  rw [toPointedCone_squareConeRay]
  exact PointedCone.subset_hull (Set.mem_singleton _)

/-- The cone over the square has four rays. -/
@[simp]
theorem card_toricRay_squareCone : Nat.card (ToricRay squareCone) = 4 := by
  rw [← Nat.card_congr squareConeRayEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The cone over the square is not simplicial: it has four rays in a space of dimension three. -/
theorem not_isSimplicial_squareCone : ¬squareCone.IsSimplicial := by
  rw [ToricRay.isSimplicial_iff_card_eq_finrank_span isToricCone_squareCone.fg
    isToricCone_squareCone.salient, card_toricRay_squareCone]
  intro h
  have hle := Submodule.finrank_le (Submodule.span ℝ (squareCone : Set (Fin 3 → ℝ)))
  rw [← h, Module.finrank_fin_fun] at hle
  omega

/-- The generators of the cone over the square are its primitive ray generators. -/
@[simp]
theorem primitiveGenerator_squareConeRayEquiv (k : Fin 4) :
    primitiveGenerator (isIntegralLattice_intCast 3) isToricCone_squareCone
      (squareConeRayEquiv k) = squareConeGenerator k := by
  refine ((isPrimitiveGenerator_iff.2 ⟨squareConeGenerator_mem_squareConeRayEquiv k,
    isPrimitive_def.2 ⟨LinearMap.proj 2, ?_⟩⟩).eq_primitiveGenerator _ _).symm
  fin_cases k <;> simp [squareConeGenerator]

/-- The barycentre of the cone over the square is `(2, 2, 4)`. -/
@[simp]
theorem barycenter_squareCone :
    barycenter (isIntegralLattice_intCast 3) isToricCone_squareCone = ![2, 2, 4] := by
  have := ToricRay.finite_of_fg isToricCone_squareCone.fg
  let _ := Fintype.ofFinite (ToricRay squareCone)
  rw [barycenter_eq_sum, ← Equiv.sum_comp squareConeRayEquiv]
  simp_rw [primitiveGenerator_squareConeRayEquiv]
  rw [Fin.sum_univ_four]
  ext k
  fin_cases k <;> simp [squareConeGenerator]

end TauCeti.Toric
