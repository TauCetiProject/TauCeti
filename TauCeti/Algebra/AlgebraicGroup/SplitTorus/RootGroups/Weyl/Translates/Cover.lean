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
(`TauCeti.SplitMaximalTorus.RootGroups.exists_mul_mul_mul_eq_of_isLocalRing`).

The construction follows that of `TauCeti.DynkinType.ChevalleyDatum.bigCellOpenCover` for the group
scheme of a Chevalley datum, including the passage from points over fields to points of the scheme
in `TauCeti.DynkinType.ChevalleyDatum.exists_mem_range_blockBigCellι_leftTranslation`. The
difference is the argument for points: there the big cell is a locus where minors are units, and the
cover comes from `TauCeti.DynkinType.ChevalleyDatum.exists_inv_mul_mem_range_bigCellMul` over local
rings. Here the cell is that of a cocharacter, and the cover comes from
`TauCeti.SplitMaximalTorus.RootGroups.exists_mul_mul_eq_of_isAlgClosed` over algebraically
closed fields, which is proved with dynamic subgroups.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootGroups.exists_mem_range_specMap_tripleBigCellCoordinateMap_leftTranslation`:
  every point of the scheme `G` lies in the image of a translate of the multiplication map. Here `G`
  need not be smooth, only of finite type with projective cotangent space.
* `TauCeti.SplitMaximalTorus.RootGroups.weylTranslatesOpenCover`: the open cover of `G`.

## References

* B. Conrad, *Reductive group schemes*, Corollary 1.4.14 and Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open TauCeti.AlgebraicGeometry TauCeti.Cocharacter
open scoped CategoryTheory.MonObj TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {r : ℕ} {J : Type v} {Y : Type w}
  [AddCommGroup Y] {P : RootDatum J (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced]
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  {rep : P.weylGroup → WithConv (H →ₐ[R] R)}

section FiniteType

variable [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {T : SplitMaximalTorus R H r} (D : T.RootGroups P)
  (hrep : ∀ w, T.coordinateMap.hom.ConjugatesBy (rep w)⁻¹ (MulDistribMulAction.toMulAut P.Aut
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) w).toMonoidHom)
  (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

include D hconn hrep in
/-- **The Weyl translates of the open cell cover the group scheme.** Let `G` be of finite type over
`R` with projective cotangent space and connected geometric fibres. Let `ψ` be a cocharacter of `T`,
and for every `w` in the Weyl group let `n_w` be a rational point that induces `w` on the characters
of `T`. Every point of the scheme `G` lies in the image of the morphism `(v, z, u) ↦ n_w v z u` from
`U(-ψ) × Z(ψ) × U(ψ)` for some `w`. This morphism is an open immersion if `G` is smooth. -/
theorem exists_mem_range_specMap_tripleBigCellCoordinateMap_leftTranslation
    (x : Spec (.of H)) :
    ∃ w, x ∈ Set.range (Spec.map (CommRingCat.ofHom
        (S := (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing)
        (T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap.toRingHom) ≫
      (leftTranslation (G := (Spec (.of H)).asOver (Spec (.of R)))
        (rep w).toGroupSection).hom.left) := by
  -- The scheme underlying `(Spec A).asOver (Spec R)` is `Spec A` by definition, so `x` is a point of
  -- the target of the left translations.
  obtain ⟨E, _, _, _, y, hy⟩ := Spec.exists_forall_specMap_apply_eq R x
  have := hconn E
  obtain ⟨w, p, hp, q, hq, h⟩ := D.exists_mul_mul_eq_of_isAlgClosed
    (fun w ↦ by simpa only [map_inv] using (hrep w).mapValue (Algebra.ofId R E)) ψ (toConv y)
  rw [BialgHom.cocharacter_inv] at hp
  obtain ⟨v, hv, z, hz, u, hu, hvzu⟩ :=
    exists_unipotent_mul_levi_mul_unipotent_eq_of_mem_parabolic hp hq
  obtain ⟨f, hf⟩ :=
    (BialgHom.exists_comp_specMap_tripleBigCellCoordinateMap_leftTranslation_eq_iff _ (rep w)
      (toConv y)).mpr ⟨v, hv, z, hz, u, hu, by rw [hvzu, h]⟩
  refine ⟨w, f default, ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, CommHopfAlgCat.mapMulEquiv_left, ofConv_toConv]
  exact hy default

end FiniteType

variable [Algebra.Smooth R H] {T : SplitMaximalTorus R H r} (D : T.RootGroups P)
  (hrep : ∀ w, T.coordinateMap.hom.ConjugatesBy (rep w)⁻¹ (MulDistribMulAction.toMulAut P.Aut
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) w).toMonoidHom)
  (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

/-- **The open cover of a group scheme by the Weyl translates of the open cell.** It is indexed by
the Weyl group of the root datum, and the member at `w` is the open immersion
`(v, z, u) ↦ n_w v z u` of `U(-ψ) × Z(ψ) × U(ψ)`. -/
noncomputable abbrev weylTranslatesOpenCover : (Spec (.of H)).OpenCover :=
  -- The scheme underlying `(Spec A).asOver (Spec R)` is `Spec A` by definition. The open immersion is
  -- passed explicitly because instance search does not unfold this identification.
  @leftTranslationOpenCover _ ((Spec (.of H)).asOver (Spec (.of R))) _ _ _ _
    (T.coordinateMap.hom.cocharacter ψ).isOpenImmersion_specMap_tripleBigCellCoordinateMap
    (fun w ↦ (rep w).toGroupSection)
    (D.exists_mem_range_specMap_tripleBigCellCoordinateMap_leftTranslation hconn hrep ψ)

end TauCeti.SplitMaximalTorus.RootGroups
