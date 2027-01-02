/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl.Translates.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The open cover of a group scheme by the Weyl translates of the open cell

Let `G` be a smooth affine group scheme over a commutative ring `R` with connected geometric fibres,
and let `T` be a split maximal torus of `G` with root groups for a reduced root datum `P`. Let `ψ`
be a cocharacter of `T`. Multiplication `U(-ψ) × Z(ψ) × U(ψ) → G` of the dynamic subgroups of `ψ` is
an open immersion. For every `w` in the Weyl group of `P` let `n_w ∈ G(R)` induce `w` on the
characters of `T`. This file proves that the translates by the `n_w` of this open cell form an open
cover of the scheme `G`.

The cover is an instance of `TauCeti.AlgebraicGeometry.leftTranslationOpenCover`. It is indexed by
the Weyl group, and its members are the morphisms `(v, z, u) ↦ n_w v z u`. It is a cover of the
scheme: a point of `G` over a general ring need not lie in one member, while a point over a local
ring does
(`TauCeti.SplitMaximalTorus.RootGroups.exists_mapValue_mul_mul_mul_eq_of_isLocalRing`).

The construction follows that of `TauCeti.DynkinType.ChevalleyDatum.bigCellOpenCover` for the group
scheme of a Chevalley datum, including the passage from points over fields to points of the scheme
in `TauCeti.DynkinType.ChevalleyDatum.exists_mem_range_blockBigCellι_leftTranslation`. The
difference is the argument over a local ring: there the big cell is a locus where minors are units
and the cover comes from `TauCeti.DynkinType.ChevalleyDatum.exists_inv_mul_mem_range_bigCellMul`.
Here the cell is that of a cocharacter, and the cover is proved with dynamic subgroups.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootGroups.exists_mem_range_bigCell_leftTranslation`: every point
  of the scheme `G` lies in a translate of the open cell.
* `TauCeti.SplitMaximalTorus.RootGroups.weylTranslatesOpenCover`: the open cover of `G`.

## References

* B. Conrad, *Reductive group schemes*, Corollary 1.4.14 and Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

/-- A point `g v z u` of `G`, for a rational point `g`, factors through the translate by `g` of the
open cell of a cocharacter. -/
private theorem exists_comp_bigCell_leftTranslation_eq {R H K : Type u} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommRing K] [Algebra R K] (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) (y : WithConv (H →ₐ[R] K))
    (h : ∃ v ∈ Cocharacter.unipotent K l.oppositeCocharacter, ∃ z ∈ Cocharacter.levi K l,
      ∃ u ∈ Cocharacter.unipotent K l, AlgHom.mapValue (Algebra.ofId R K) g * (v * z * u) = y) :
    ∃ q : Spec (.of K) ⟶ Spec (.of l.TripleBigCellRing),
      q ≫ Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
          l.tripleBigCellCoordinateMap.toRingHom) ≫
        (leftTranslation (G := (Spec (.of H)).asOver (Spec (.of R)))
          g.toGroupSection).hom.left = (Spec.mapMulEquiv y).left := by
  refine (exists_comp_leftTranslation_hom_left_eq_iff _ _ (Spec.mapMulEquiv y)).mpr ?_
  -- The section `g` restricts to the spectrum point of the image of `g` in `G(K)`.
  have hg : toUnit ((Spec (.of K)).asOver (Spec (.of R))) ≫ g.toGroupSection =
      Spec.mapMulEquiv (AlgHom.mapValue (Algebra.ofId R K) g) := by
    rw [← CommHopfAlgCat.specMap_comp_mapMulEquiv, ← toUnit_comp_toGroupSection_eq_mapMulEquiv,
      comp_toUnit_assoc]
  obtain ⟨f, hf⟩ := l.exists_comp_tripleBigCellCoordinateMap_eq_iff
    (g := ((AlgHom.mapValue (Algebra.ofId R K) g)⁻¹ * y).ofConv) |>.mpr (by
      simpa only [toConv_ofConv, eq_inv_mul_iff_mul_eq] using h)
  have hcomp : Spec.map (CommRingCat.ofHom (R := l.TripleBigCellRing) f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
        l.tripleBigCellCoordinateMap.toRingHom) =
      Spec.map (CommRingCat.ofHom (f.comp l.tripleBigCellCoordinateMap : H →+* K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_toRingHom,
      AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe]
  refine ⟨Spec.map (CommRingCat.ofHom (R := l.TripleBigCellRing) f.toRingHom), ?_⟩
  rw [hg, ← map_inv, ← map_mul, CommHopfAlgCat.mapMulEquiv_left, ← hf]
  exact hcomp

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {r : ℕ}
  {J : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus R H r}
  {P : RootDatum J (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced] (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  {rep : P.weylGroup → WithConv (H →ₐ[R] R)}
  (hrep : ∀ w, T.coordinateMap.hom.ConjugatesBy (rep w)⁻¹ (MulDistribMulAction.toMulAut P.Aut
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) w).toMonoidHom)
  (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

include D hconn hrep in
/-- **The Weyl translates of the open cell cover the group scheme.** Let `ψ` be a
cocharacter of `T`, and for every `w` in the Weyl group let `n_w` be a rational point that induces
`w` on the characters of `T`. Every point of the scheme `G` lies in the image of the open immersion
`(v, z, u) ↦ n_w v z u` of `U(-ψ) × Z(ψ) × U(ψ)` for some `w`. -/
theorem exists_mem_range_bigCell_leftTranslation (x : Spec (.of H)) :
    ∃ w, x ∈ Set.range (Spec.map (CommRingCat.ofHom
        (S := (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing)
        (T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap.toRingHom) ≫
      (leftTranslation (G := (Spec (.of H)).asOver (Spec (.of R)))
        (rep w).toGroupSection).hom.left) := by
  refine Scheme.exists_mem_range_of_forall_field _ (fun K _ p ↦ ?_) x
  obtain ⟨p, rfl⟩ := Spec.map_surjective p
  let := (p.hom.comp (algebraMap R H)).toAlgebra
  let y : H →ₐ[R] K := { p.hom with commutes' := fun _ ↦ rfl }
  have := hconn (AlgebraicClosure (IsLocalRing.ResidueField K))
  obtain ⟨w, h⟩ := D.exists_mapValue_mul_mul_mul_eq_of_isLocalRing hrep ψ (toConv y)
  obtain ⟨q, hq⟩ := exists_comp_bigCell_leftTranslation_eq _ (rep w) (toConv y) h
  exact ⟨w, q, hq.trans (CommHopfAlgCat.mapMulEquiv_left _)⟩

/-- **The open cover of a group scheme by the Weyl translates of the open cell.** It is indexed by
the Weyl group of the root datum, and the member at `w` is the open immersion
`(v, z, u) ↦ n_w v z u` of `U(-ψ) × Z(ψ) × U(ψ)`. -/
noncomputable abbrev weylTranslatesOpenCover : (Spec (.of H)).OpenCover :=
  @leftTranslationOpenCover _ ((Spec (.of H)).asOver (Spec (.of R))) _ _ _ _
    (T.coordinateMap.hom.cocharacter ψ).isOpenImmersion_specMap_tripleBigCellCoordinateMap
    (fun w ↦ (rep w).toGroupSection)
    (D.exists_mem_range_bigCell_leftTranslation hconn hrep ψ)

end TauCeti.SplitMaximalTorus.RootGroups
