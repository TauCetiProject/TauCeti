/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.CompletelyFundamental
public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import TauCeti.Geometry.Toric.Algebraic.Cone.Finiteness
import TauCeti.Geometry.Toric.Algebraic.FanRing.Cone
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

/-!
# Completely fundamental lattice points of a toric cone

Let `σ` be a toric cone for an integral lattice `i : N →+ V`. The primitive generators of the rays
of `σ` are exactly the completely fundamental elements (`TauCeti.IsCompletelyFundamental`) of the
monoid of lattice points of `σ`: the nonzero lattice points `v` for which `n • v = a + a'`, with
`a` and `a'` lattice points of `σ`, only if `a` and `a'` are multiples of `v`. This describes the
primitive generators in terms of the monoid alone, without mentioning the faces of `σ`.

Every lattice point of `σ` has a positive multiple that is a sum of primitive generators, so the
completely fundamental elements are among the primitive generators. Conversely, if `a + a'` lies on
a ray of `σ`, then so do `a` and `a'`, and the lattice points of a ray are the natural multiples of
its primitive generator.

## Main statements

* `TauCeti.Toric.IsIntegralLattice.latticePoints_rayCone`: the lattice points of the cone spanned by
  a primitive vector are its natural multiples.
* `TauCeti.Toric.IsPrimitiveGenerator.latticePoints_eq_multiples`: the lattice points of a ray are
  the natural multiples of its primitive generator.
* `TauCeti.Toric.IsToricCone.isCompletelyFundamental_latticePoints_iff`: the completely fundamental
  lattice points of a toric cone are the primitive generators of its rays.
* `TauCeti.Toric.IsToricCone.isCompletelyFundamental_latticePoints_iff_exists_mem_toricRay`: they
  are the lattice points on the rays that are not a proper multiple of a lattice point of the cone.
* `TauCeti.Toric.IsToricCone.hull_image_setOf_isCompletelyFundamental`: they generate the cone.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, Proposition 4.5.10, for the cone of solutions of a linear homogeneous Diophantine system.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- For an integral lattice, the lattice points of the cone `ℝ≥0 v` spanned by a primitive vector
`v` are the natural multiples of `v`. -/
theorem IsIntegralLattice.latticePoints_rayCone (hi : IsIntegralLattice i) {v : N}
    (hv : IsPrimitive v) : (rayCone i v).latticePoints i = AddSubmonoid.multiples v := by
  refine le_antisymm (fun n hn => ?_)
    (AddSubmonoid.multiples_le.2 (PointedCone.mem_latticePoints.2 (mem_rayCone_self i v)))
  rw [PointedCone.mem_latticePoints, rayCone_def] at hn
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 <|
    (hi.mem_span_singleton_iff_mem_zmultiples hv).1 (PointedCone.hull_le_span ℝ _ hn)
  -- An integral functional with the value `1` at `v` is nonnegative on the cone.
  obtain ⟨f, hf⟩ := isPrimitive_def.1 hv
  have hk : 0 ≤ k := by
    simpa [hf] using hi.apply_nonneg_of_mem_hull_image (u := f.toAddMonoidHom) (S := {v})
      (n := k • v) (by simp [hf]) (by simpa using hn)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  exact ⟨m, by simp⟩

/-- For an integral lattice, the lattice points of a salient ray are the natural multiples of its
primitive generator. -/
theorem IsPrimitiveGenerator.latticePoints_eq_multiples {ρ : ToricRay σ} {v : N}
    (hv : IsPrimitiveGenerator i ρ v) (hi : IsIntegralLattice i)
    (hρ : (ρ.toPointedCone : ConvexCone ℝ V).Salient) :
    ρ.toPointedCone.latticePoints i = AddSubmonoid.multiples v := by
  rw [ρ.eq_hull_singleton hρ hv.mem (hv.isPrimitive.map_ne_zero hi.injective), ← rayCone_def,
    hi.latticePoints_rayCone hv.isPrimitive]

namespace IsToricCone

/-- **The completely fundamental lattice points of a toric cone are the primitive generators of its
rays.** -/
theorem isCompletelyFundamental_latticePoints_iff (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) {v : N} :
    IsCompletelyFundamental (σ.latticePoints i : Set N) v ↔
      ∃ ρ : ToricRay σ, primitiveGenerator hi hσ ρ = v := by
  have := hi.free
  have := HasUniqueDiv.of_isTorsionFree ℤ N
  refine isCompletelyFundamental_iff_mem_of_le_nsmulSaturation_closure
    (T := Set.range (primitiveGenerator hi hσ)) (Set.forall_mem_range.2 fun ρ => ?_) ?_
  · have hρ := ρ.val.isFaceOf
    refine ((isCompletelyFundamental_iff_of_addSaturated_comap
      (PointedCone.latticePoints_mono hρ.le i) (addSaturated_comap_subtype_latticePoints i
        ((inf_eq_left.2 hρ.le).symm ▸ hρ))).1 ?_).1
    rw [(isPrimitiveGenerator_primitiveGenerator hi hσ ρ).latticePoints_eq_multiples hi
      (hσ.face ρ.val).salient]
    exact (isCompletelyFundamental_multiples_iff (primitiveGenerator_ne_zero hi hσ ρ)).2 rfl
  · rw [← hi.latticePoints_hull_image, i.hull_image_coe_addSubmonoid_closure,
      hσ.hull_primitiveGenerator hi]

/-- The completely fundamental lattice points of a toric cone are the lattice points on its rays
that are not a multiple `m • w` of a lattice point `w` of the cone with `m ≠ 1`. -/
theorem isCompletelyFundamental_latticePoints_iff_exists_mem_toricRay (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) {v : N} :
    IsCompletelyFundamental (σ.latticePoints i : Set N) v ↔
      (∃ ρ : ToricRay σ, i v ∈ ρ) ∧ ∀ (m : ℕ) (w : N), i w ∈ σ → v = m • w → m = 1 := by
  have := hi.free
  have := HasUniqueDiv.of_isTorsionFree ℤ N
  refine ⟨fun h => ⟨?_, fun m w hw hm =>
    h.eq_one_of_eq_nsmul (PointedCone.mem_latticePoints.2 hw) hm⟩, fun ⟨⟨ρ, hρ⟩, hv⟩ => ?_⟩
  · obtain ⟨ρ, rfl⟩ := (hσ.isCompletelyFundamental_latticePoints_iff hi).1 h
    exact ⟨ρ, primitiveGenerator_mem hi hσ ρ⟩
  · have hmem : v ∈ ρ.toPointedCone.latticePoints i := PointedCone.mem_latticePoints.2 hρ
    rw [(isPrimitiveGenerator_primitiveGenerator hi hσ ρ).latticePoints_eq_multiples hi
      (hσ.face ρ.val).salient, AddSubmonoid.mem_multiples_iff] at hmem
    obtain ⟨m, rfl⟩ := hmem
    rw [hv m _ (ρ.val.isFaceOf.le (primitiveGenerator_mem hi hσ ρ)) rfl, one_nsmul]
    exact (hσ.isCompletelyFundamental_latticePoints_iff hi).2 ⟨ρ, rfl⟩

/-- A toric cone is generated by its completely fundamental lattice points. -/
theorem hull_image_setOf_isCompletelyFundamental (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) :
    PointedCone.hull ℝ (i '' {v | IsCompletelyFundamental (σ.latticePoints i : Set N) v}) = σ := by
  simp only [hσ.isCompletelyFundamental_latticePoints_iff hi]
  exact hσ.hull_primitiveGenerator hi

end IsToricCone

end TauCeti.Toric
