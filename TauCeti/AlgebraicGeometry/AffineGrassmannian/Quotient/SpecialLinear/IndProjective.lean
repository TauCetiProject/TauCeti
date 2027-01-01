/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RepresentationBounded.Determinant
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.ClosedImmersion
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Det.Section

/-!
# The loop Grassmannian of `SLₙ` is ind-projective

The inclusion `SLₙ → GLₙ` induces a closed immersion of loop Grassmannians `Gr_{SLₙ} ⟶ Gr_{GLₙ}`,
over every commutative ring `k` and on all commutative `k`-algebras. Its image consists of the
points that satisfy the bounds `0` and `0` on the determinant representation; for the class of a
loop `g` this says that `det g` is a unit of `R⟦t⟧`, not only of `R⸨t⸩`. Such a loop can be
multiplied by an element of `GLₙ(R⟦t⟧)` so that its determinant becomes `1`.

Since `Gr_{GLₙ}` is the lattice functor, which is ind-projective, `Gr_{SLₙ}` is ind-projective as
well. As a quotient sheaf it takes values in a larger universe, so the statement is that it is
isomorphic to the lift of an ind-projective ind-scheme.

## Main results

* `TauCeti.SpecialLinear.range_loopGrassmannianMap_coordinateMap`: the image of `Gr_{SLₙ}` in
  `Gr_{GLₙ}`.
* `TauCeti.SpecialLinear.isClosedImmersion_loopGrassmannianMap_coordinateMap`: the map
  `Gr_{SLₙ} ⟶ Gr_{GLₙ}` is a closed immersion.
* `TauCeti.SpecialLinear.exists_isIndProjectiveIndScheme_iso_loopGrassmannian`: `Gr_{SLₙ}` is
  ind-projective.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1–1.2.
* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198.
-/

public section

open CategoryTheory Opposite TauCeti.HopfAlgebra TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [CommRing k] (n : ℕ)

attribute [local instance] GeneralLinear.determinantComodule

/-- The points of `Gr_{GLₙ}` that come from `Gr_{SLₙ}` satisfy the bounds `0` and `0` on the
determinant representation, because a loop of `SLₙ` has determinant `1`. -/
private theorem range_loopGrassmannianMap_coordinateMap_le :
    Subfunctor.range (coordinateMap k n).loopGrassmannianMap.hom ≤
      representationBound k (GeneralLinear.coordinateHopfAlgebra k n) k 0 0 := by
  rw [← Subfunctor.image_top, Subfunctor.image_le_iff]
  refine le_of_forall_loopGrassmannianClass_mem
    (((isClosedSubfunctor_representationBound k _ k 0 0).preimage _).isSheaf_of_le le_rfl
      ((isSheaf_iff_isSheaf_of_type _ _).1 (loopGrassmannian k _).property)) fun R _ _ g _ ↦ ?_
  have h (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⸨X⸩)) :
      (GeneralLinear.pointToGeneralLinear n
        (BialgHom.mapDomain (coordinateMap k n).hom g)).val.det ∈
          LaurentSeries.lattice k R 0 := by
    rw [(mem_range_mapDomain_coordinateMap_iff k n).1 ⟨g, rfl⟩]
    exact LaurentSeries.mem_lattice_iff.2
      (LaurentSeries.mem_range_ofPowerSeries_iff.1 ⟨1, map_one _⟩)
  rw [Subfunctor.preimage_obj, Set.mem_preimage,
    CommHopfAlgCat.Hom.loopGrassmannianMap_app_loopGrassmannianClass,
    loopGrassmannianClass_mem_representationBound_iff, ← map_inv]
  simp only [mem_representationBoundedLoops_determinantComodule_iff]
  exact ⟨h g, h g⁻¹⟩

/-- Every point of `Gr_{GLₙ}` that satisfies the bounds `0` and `0` on the determinant
representation comes from `Gr_{SLₙ}`: a loop whose determinant is a unit of `R⟦t⟧` can be corrected
by a positive loop so that its determinant becomes `1`. -/
private theorem le_range_loopGrassmannianMap_coordinateMap :
    representationBound k (GeneralLinear.coordinateHopfAlgebra k n) k 0 0 ≤
      Subfunctor.range (coordinateMap k n).loopGrassmannianMap.hom := by
  have : Mono (coordinateMap k n).loopGrassmannianMap.hom :=
    (sheafToPresheaf _ _).map_mono (coordinateMap k n).loopGrassmannianMap
  refine le_of_forall_loopGrassmannianClass_mem
    (Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange _))
      ((isSheaf_iff_isSheaf_of_type _ _).1 (loopGrassmannian k _).property)) fun R _ _ g hg ↦ ?_
  rw [loopGrassmannianClass_mem_representationBound_iff,
    mem_representationBoundedLoops_determinantComodule_iff,
    mem_representationBoundedLoops_determinantComodule_iff,
    GeneralLinear.pointToGeneralLinear_inv, ← Matrix.GeneralLinearGroup.val_det_apply,
    ← Matrix.GeneralLinearGroup.val_det_apply, map_inv] at hg
  let i : R⟦X⟧ →+* R⸨X⸩ := (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)
  have hi : ⇑i = HahnSeries.ofPowerSeries ℤ R := HahnSeries.coe_ofPowerSeriesAlg ℤ k
  have hdet {f : R⸨X⸩} (hf : f ∈ LaurentSeries.lattice k R 0) : f ∈ Set.range i := by
    rw [hi, LaurentSeries.mem_range_ofPowerSeries_iff]
    exact LaurentSeries.mem_lattice_iff.1 hf
  obtain ⟨M, hM⟩ := Matrix.GeneralLinearGroup.exists_det_mul_map_eq_one (f := i)
    (g := GeneralLinear.pointToGeneralLinear n g) <| MonoidHom.mem_range.2 <|
      exists_units_map_eq_of_mem_range (hi ▸ HahnSeries.ofPowerSeries_injective)
        (hdet hg.1) (hdet hg.2)
  let p := AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
    (GeneralLinear.generalLinearToPoint (R := k) n M)
  obtain ⟨g', hg'⟩ := (mem_range_mapDomain_coordinateMap_iff k n (g := g * p)).2 (by
    rw [GeneralLinear.pointToGeneralLinear_mul, GeneralLinear.pointToGeneralLinear_mapValue,
      GeneralLinear.pointToGeneralLinear_generalLinearToPoint,
      ← Matrix.GeneralLinearGroup.val_det_apply, hM, Units.val_one])
  refine ⟨loopGrassmannianClass g', ?_⟩
  rw [CommHopfAlgCat.Hom.loopGrassmannianMap_app_loopGrassmannianClass, hg', eq_comm,
    loopGrassmannianClass_eq_iff, inv_mul_cancel_left, ← mem_range_mapValue_ofPowerSeriesAlg_iff]
  exact ⟨_, rfl⟩

/-- **The loop Grassmannian of `SLₙ` inside that of `GLₙ`.** The map induced by `SLₙ → GLₙ`
identifies `Gr_{SLₙ}` with the subfunctor of `Gr_{GLₙ}` of the points satisfying the bounds `0` and
`0` on the determinant representation. For the class of a loop `g` over `R` this means that `det g`
and `(det g)⁻¹` lie in `R⟦t⟧`. -/
theorem range_loopGrassmannianMap_coordinateMap :
    Subfunctor.range (coordinateMap k n).loopGrassmannianMap.hom =
      representationBound k (GeneralLinear.coordinateHopfAlgebra k n) k 0 0 :=
  le_antisymm (range_loopGrassmannianMap_coordinateMap_le k n)
    (le_range_loopGrassmannianMap_coordinateMap k n)

/-- **The map `Gr_{SLₙ} ⟶ Gr_{GLₙ}` is a closed immersion**, over every commutative ring. -/
theorem isClosedImmersion_loopGrassmannianMap_coordinateMap :
    FunctorOfPoints.IsClosedImmersion (coordinateMap k n).loopGrassmannianMap.hom where
  injective := Sheaf.injective_app_of_mono (coordinateMap k n).loopGrassmannianMap
  isClosedSubfunctor_range := range_loopGrassmannianMap_coordinateMap k n ▸
    isClosedSubfunctor_representationBound k _ k 0 0

/-- **The loop Grassmannian of `SLₙ` is ind-projective** over every commutative ring, up to lifting
the values to a larger universe. -/
theorem exists_isIndProjectiveIndScheme_iso_loopGrassmannian :
    ∃ F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u, F.IsIndProjectiveIndScheme ∧
      Nonempty ((loopGrassmannian k (coordinateHopfAlgebra k n)).obj ≅
        F ⋙ uliftFunctor.{u + 1}) :=
  HopfAlgebra.exists_isIndProjectiveIndScheme_iso_loopGrassmannian_of_isClosedImmersion
    (isClosedImmersion_loopGrassmannianMap_coordinateMap k n)

end TauCeti.SpecialLinear
