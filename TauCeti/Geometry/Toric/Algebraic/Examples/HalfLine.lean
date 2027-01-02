/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Category

/-!
# The half-line as a cone with integral structure

The half-line `ℝ_{≥0}`, with the lattice `ℤ` in `ℝ`, is the cone with integral structure that
underlies every ray. Doubling is an injective endomorphism of it that maps the half-line onto
itself, but it is not a face morphism, since its image `2ℤ` is not the whole lattice. So the
condition on lattices in the definition of a face morphism does not follow from the condition on
cones.

## Main declarations

* `TauCeti.Toric.halfLine`: the half-line with the lattice `ℤ`.
* `TauCeti.Toric.halfLineDouble`: its doubling endomorphism.
* `TauCeti.Toric.not_isFace_halfLineDouble`: doubling is not a face morphism, although it is
  injective and maps the half-line onto itself
  (`TauCeti.Toric.map_cone_halfLineDouble`).
-/

public section

open CategoryTheory

namespace TauCeti.Toric

private theorem extend_two_nsmul :
    isIntegralLattice_castAddHom.extend (Int.castAddHom ℝ) (2 • AddMonoidHom.id ℤ) =
      LinearMap.lsmul ℝ ℝ 2 :=
  (isIntegralLattice_castAddHom.eq_extend fun n ↦ by simp).symm

private theorem map_extend_two_nsmul :
    (PointedCone.hull ℝ {(Int.castAddHom ℝ) 1}).map
      (isIntegralLattice_castAddHom.extend (Int.castAddHom ℝ) (2 • AddMonoidHom.id ℤ)) =
        PointedCone.hull ℝ {(Int.castAddHom ℝ) 1} := by
  ext x
  rw [extend_two_nsmul, PointedCone.mem_map, Int.coe_castAddHom, Int.cast_one,
    PointedCone.mem_hull_singleton_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact smul_nonneg zero_le_two (PointedCone.mem_hull_singleton_one.1 hy)
  · exact fun hx ↦ ⟨x / 2, PointedCone.mem_hull_singleton_one.2 (by positivity), by simp; ring⟩

/-- The half-line `ℝ_{≥0}` with the lattice `ℤ`, as a cone with integral structure. -/
@[expose] noncomputable def halfLine : IntegralCone where
  N := ℤ
  V := ℝ
  i := Int.castAddHom ℝ
  isIntegralLattice := isIntegralLattice_castAddHom
  cone := PointedCone.hull ℝ {(Int.castAddHom ℝ) 1}
  isToricCone := isToricCone_hull_singleton _ _
  span_cone := by
    refine (Ideal.eq_top_iff_one _).2 (Submodule.subset_span (PointedCone.subset_hull ?_))
    simp

/-- A real number lies in the half-line exactly when it is nonnegative. -/
@[simp]
theorem mem_cone_halfLine {x : ℝ} : x ∈ halfLine.cone ↔ 0 ≤ x := by
  rw [← PointedCone.mem_hull_singleton_one, ← Int.cast_one, ← Int.coe_castAddHom]
  exact Iff.rfl

/-- Doubling, as an endomorphism of the half-line. -/
noncomputable def halfLineDouble : halfLine ⟶ halfLine :=
  IntegralCone.ofHom (2 • AddMonoidHom.id ℤ) map_extend_two_nsmul.le

private theorem latticeMap_halfLineDouble :
    halfLineDouble.latticeMap = (2 • AddMonoidHom.id ℤ : ℤ →+ ℤ) :=
  IntegralCone.latticeMap_ofHom (X := halfLine) (Y := halfLine) _ _

/-- Doubling sends a lattice vector `n` to `2 n`. -/
@[simp]
theorem latticeMap_halfLineDouble_apply (n : ℤ) :
    halfLineDouble.latticeMap n = (2 * n : ℤ) :=
  (DFunLike.congr_fun latticeMap_halfLineDouble n).trans (nsmul_eq_mul 2 n)

/-- The real extension of doubling sends `x` to `2 x`. -/
@[simp]
theorem realMap_halfLineDouble_apply (x : ℝ) :
    halfLineDouble.realMap x = (2 * x : ℝ) :=
  DFunLike.congr_fun ((IntegralCone.realMap_ofHom (X := halfLine) (Y := halfLine) _ _).trans
    extend_two_nsmul) x

/-- Doubling is injective on the lattice. -/
theorem injective_latticeMap_halfLineDouble : Function.Injective halfLineDouble.latticeMap := by
  intro (a : ℤ) (b : ℤ) h
  rw [latticeMap_halfLineDouble_apply, latticeMap_halfLineDouble_apply] at h
  exact Int.eq_of_mul_eq_mul_left two_ne_zero h

/-- Doubling maps the half-line onto itself. -/
@[simp]
theorem map_cone_halfLineDouble :
    halfLine.cone.map halfLineDouble.realMap = halfLine.cone :=
  (congrArg halfLine.cone.map (halfLineDouble.realMap_def.trans
    (congrArg (halfLine.isIntegralLattice.extend halfLine.i) latticeMap_halfLineDouble))).trans
      map_extend_two_nsmul

/-- **Doubling is not a face morphism of the half-line:** its image consists of the even integers,
and not of all lattice vectors in the span of the image cone. -/
theorem not_isFace_halfLineDouble : ¬ halfLineDouble.IsFace := fun h ↦ by
  have hr := h.range_eq
  rw [← IntegralCone.Hom.realMap_def, map_cone_halfLineDouble,
    IntegralCone.coneSublattice_cone] at hr
  obtain ⟨(n : ℤ), hn⟩ := AddMonoidHom.range_eq_top.1 hr (1 : ℤ)
  have hn' : (2 * n : ℤ) = 1 := (latticeMap_halfLineDouble_apply n).symm.trans hn
  omega

end TauCeti.Toric
