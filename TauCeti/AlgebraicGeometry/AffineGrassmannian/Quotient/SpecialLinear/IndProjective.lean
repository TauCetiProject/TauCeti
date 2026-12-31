/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.ClosedImmersion
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
import TauCeti.CategoryTheory.Sites.EpiMono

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

/-- The map of loop Grassmannians induced by `SLₙ → GLₙ` is a monomorphism. -/
instance mono_loopGrassmannianMap_coordinateMap :
    Mono (coordinateMap k n).loopGrassmannianMap :=
  (coordinateMap k n).mono_loopGrassmannianMap_of_formallyUnramified
    (.of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _))
    (.of_surjective (CommHopfAlgCat.mkQuotient_surjective _ _))

/-- If the determinant of an invertible matrix over `R⸨t⸩` and its inverse have no polar part, then
some invertible matrix over `R⟦t⟧` corrects the determinant to `1`. -/
private theorem exists_det_mul_map_eq_one {R : Type*} [CommRing R] [Algebra k R]
    (g : GL (Fin n) R⸨X⸩) (hg : g.val.det ∈ LaurentSeries.lattice k R 0)
    (hg' : (g⁻¹).val.det ∈ LaurentSeries.lattice k R 0) :
    ∃ M : GL (Fin n) R⟦X⟧, (g * M.map
      ((HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩) : R⟦X⟧ →+* R⸨X⸩)).val.det = 1 := by
  cases n with
  | zero => exact ⟨1, Matrix.det_fin_zero⟩
  | succ n =>
    let φ : R⟦X⟧ →+* R⸨X⸩ := ((HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩) : R⟦X⟧ →+* R⸨X⸩)
    have hφ {f : R⸨X⸩} (hf : f ∈ LaurentSeries.lattice k R 0) : f ∈ Set.range φ :=
      LaurentSeries.mem_range_ofPowerSeries_iff.2 (LaurentSeries.mem_lattice_iff.1 hf)
    obtain ⟨w, hw⟩ := exists_units_map_eq_of_mem_range (f := φ) (u := g.det)
      HahnSeries.ofPowerSeries_injective (hφ hg) (hφ (by simpa using hg'))
    obtain ⟨M, hM⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (n + 1)) w⁻¹
    have h : (g * M.map φ).det = 1 := by
      rw [map_mul, Matrix.GeneralLinearGroup.map_det, hM, map_inv, hw, mul_inv_cancel]
    exact ⟨M, by rw [← Matrix.GeneralLinearGroup.val_det_apply, h, Units.val_one]⟩

/-- **The loop Grassmannian of `SLₙ` inside that of `GLₙ`.** The map induced by `SLₙ → GLₙ`
identifies `Gr_{SLₙ}` with the subfunctor of `Gr_{GLₙ}` of the points satisfying the bounds `0` and
`0` on the determinant representation. For the class of a loop `g` over `R` this means that `det g`
and `(det g)⁻¹` lie in `R⟦t⟧`. -/
theorem range_loopGrassmannianMap_coordinateMap :
    Subfunctor.range (coordinateMap k n).loopGrassmannianMap.hom =
      representationBound k (GeneralLinear.coordinateHopfAlgebra k n) k 0 0 := by
  have : Mono (coordinateMap k n).loopGrassmannianMap.hom :=
    (sheafToPresheaf _ _).map_mono (coordinateMap k n).loopGrassmannianMap
  have hsheaf : Presieve.IsSheaf (CommAlgCat.fpqcTopology k)
      (Subfunctor.range (coordinateMap k n).loopGrassmannianMap.hom).toFunctor :=
    Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange _))
      ((isSheaf_iff_isSheaf_of_type _ _).1 (loopGrassmannian k _).property)
  -- The loops of `GLₙ` that come from `SLₙ` are those of determinant `1`.
  have hdet {R : Type u} [CommRing R] [Algebra k R]
      (g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] R⸨X⸩)) :
      g ∈ Set.range (BialgHom.mapDomain (A := R⸨X⸩) (coordinateMap k n).hom) ↔
        (GeneralLinear.pointToGeneralLinear n g).val.det = 1 := by
    rw [CommHopfAlgCat.range_mapDomain_mkQuotient, ← GeneralLinear.pointsMulEquiv_apply]
    exact mem_definingPointsSubgroup_iff_det_eq_one k n g
  refine le_antisymm ?_ (le_of_forall_loopGrassmannianClass_mem hsheaf fun R _ _ g hg ↦ ?_)
  · -- The image of a loop of `SLₙ` has determinant `1`.
    rw [← Subfunctor.image_top, Subfunctor.image_le_iff]
    refine le_of_forall_loopGrassmannianClass_mem
      (((isClosedSubfunctor_representationBound k _ k 0 0).preimage _).isSheaf_of_le le_rfl
        ((isSheaf_iff_isSheaf_of_type _ _).1 (loopGrassmannian k _).property)) fun R _ _ g _ ↦ ?_
    have h (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⸨X⸩)) :
        (GeneralLinear.pointToGeneralLinear n
          (BialgHom.mapDomain (coordinateMap k n).hom g)).val.det ∈
            LaurentSeries.lattice k R 0 := by
      rw [(hdet _).1 ⟨g, rfl⟩]
      exact LaurentSeries.mem_lattice_iff.2
        (LaurentSeries.mem_range_ofPowerSeries_iff.1 ⟨1, map_one _⟩)
    rw [Subfunctor.preimage_obj, Set.mem_preimage,
      CommHopfAlgCat.Hom.loopGrassmannianMap_app_loopGrassmannianClass,
      loopGrassmannianClass_mem_representationBound_iff, ← map_inv]
    simp only [mem_representationBoundedLoops_determinantComodule_iff]
    exact ⟨h g, h g⁻¹⟩
  · -- Correct a loop `g` of `GLₙ` by a positive loop so that its determinant becomes `1`.
    rw [loopGrassmannianClass_mem_representationBound_iff,
      mem_representationBoundedLoops_determinantComodule_iff,
      mem_representationBoundedLoops_determinantComodule_iff,
      GeneralLinear.pointToGeneralLinear_inv] at hg
    obtain ⟨M, hM⟩ := exists_det_mul_map_eq_one k n _ hg.1 hg.2
    let p := AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
      (GeneralLinear.generalLinearToPoint (R := k) n M)
    obtain ⟨g', hg'⟩ := (hdet (g * p)).2 (by
      rw [GeneralLinear.pointToGeneralLinear_mul, GeneralLinear.pointToGeneralLinear_mapValue,
        GeneralLinear.pointToGeneralLinear_generalLinearToPoint, hM])
    refine ⟨loopGrassmannianClass g', ?_⟩
    rw [CommHopfAlgCat.Hom.loopGrassmannianMap_app_loopGrassmannianClass, hg', eq_comm,
      loopGrassmannianClass_eq_iff, inv_mul_cancel_left, ← mem_range_mapValue_ofPowerSeriesAlg_iff]
    exact ⟨_, rfl⟩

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
