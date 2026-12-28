/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IndProjective
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic

import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Lattice
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Fpqc.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.Basic
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# The loop Grassmannian of the general linear group

The fpqc quotient of loops by positive loops in `GL_n` is the functor of finite projective
power-series lattices in the Laurent-series space. The comparison sends a loop to its
translate of the standard lattice. Its fibres are the cosets of the positive loops, and
every lattice is in its image Zariski locally on the coefficient algebra.

Consequently the quotient is the filtered colimit of the projective bounded lattice charts
along closed immersions. The comparison uses a universe lift on the lattice functor to match
the universe of sheafification.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  Theorem 1.1.3 and Proposition 1.3.6.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra TauCeti.CategoryTheory

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] ProjectiveLattice.instAlgebraPowerSeries
  ProjectiveLattice.instAlgebraLaurentSeries
  ProjectiveLattice.instIsScalarTowerPowerSeriesLaurentSeries
  ProjectiveLattice.instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

local notation "H" => GeneralLinear.coordinateHopfAlgebra R n

private noncomputable def loopToLattice :
    ((unopUnop (CommAlgCat.{u} R) ⋙ loopGroup R H) ⋙ forget GrpCat.{u}) ⋙ uliftFunctor.{u + 1} ⟶
      (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) ⋙ uliftFunctor.{u + 1} :=
  Functor.whiskerRight (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
    (CartesianMonoidalCategory.lift (𝟙 _) (CartesianMonoidalCategory.toUnit _ ≫
      latticeFunctorStandard R n) ≫ latticeFunctorAction R n)) uliftFunctor

private theorem loopToLattice_app (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (loopGroup R H).obj A.unop.unop) :
    (loopToLattice R n).app A (ULift.up g) =
      ULift.up (GeneralLinear.pointsMulEquiv (A := A.unop.unop⸨X⸩) n g •
        ProjectiveLattice.standard A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n)) := by
  -- The lift pairs the loop with the natural standard lattice before applying the action.
  change ULift.up ((latticeFunctorAction R n).app A.unop.unop
    (g, (latticeFunctorStandard R n).app A.unop.unop PUnit.unit)) = _
  rw [latticeFunctorAction_app, latticeFunctorStandard_app]

private theorem isLocallySurjective_loopToLattice :
    Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology R) (loopToLattice R n) := by
  constructor
  intro X Λ
  obtain ⟨A⟩ := X
  apply CommAlgCat.mem_fpqcTopology_iff_functorPushforward.mpr
  apply GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fpqcTopology
  apply CommAlgCat.functorPushforward_algSpec_mem_of_mem_zariskiTopology
  obtain ⟨s, hs, h⟩ :=
    GeneralLinear.exists_finset_span_eq_top_pointsMulEquiv_smul_standard_eq_baseChange A Λ.down
  classical
  let f := s.equivFin.symm.asEmbedding
  have hrange : Set.range f = (s : Set A) := s.equivFin.symm.asEmbedding_range
  refine CommAlgCat.mem_zariskiTopology_of_away_mem f (by rwa [hrange]) fun i ↦ ?_
  obtain ⟨g, hg⟩ := h (f i) (s.equivFin.symm i).property
  refine ⟨ULift.up g, ?_⟩
  refine (loopToLattice_app R n (op (op (CommAlgCat.of R (Localization.Away (f i))))) g).trans ?_
  apply congrArg ULift.up
  refine hg.trans ?_
  -- The lifted functor map is base change along the principal localization.
  change _ = latticeMap n (CommAlgCat.principalLocalizationMap A (f i)) Λ.down
  rw [latticeMap_eq_baseChange, AlgHom.toRingHom_eq_coe,
    CommAlgCat.principalLocalizationMap_hom_toRingHom, toAlgebra_algebraMap]

private noncomputable def latticeSheaf : Sheaf (CommAlgCat.fpqcTopology R) (Type (u + 1)) where
  obj := (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) ⋙ uliftFunctor.{u + 1}
  property := Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor
    (isIndProjectiveIndScheme_latticeFunctor R n).isSheaf

private theorem loopToLattice_invariant (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (unopUnop (CommAlgCat.{u} R) ⋙ loopGroup R H).obj A)
    (p : ((positiveLoopToLoopPresheaf R H).app A).hom.range) :
    (loopToLattice R n).app A (ULift.up (g * p.val)) =
      (loopToLattice R n).app A (ULift.up g) := by
  rw [loopToLattice_app, loopToLattice_app]
  exact congrArg ULift.up
    (GeneralLinear.pointsMulEquiv_mul_smul_standard_of_mem_range A.unop.unop p.property)

/-- The fpqc loop Grassmannian of `GL_n` is the functor of Laurent-series lattices,
lifted to the universe of the quotient sheaf. -/
noncomputable def loopGrassmannianGeneralLinearIso :
    (loopGrassmannian R H).obj ≅
      (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) ⋙ uliftFunctor.{u + 1} := by
  let e := cosetSheaf.homEquiv.{u + 1, u} (CommAlgCat.fpqcTopology R)
    (positiveLoopToLoopPresheaf R H) (latticeSheaf R n)
  haveI := CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, 0} R
  have : IsIso (e.symm ⟨loopToLattice R n, loopToLattice_invariant R n⟩) := by
    refine @cosetSheaf.isIso_homEquiv_symm.{u + 1, u} (C := _) (J := CommAlgCat.fpqcTopology R)
      (N := _) (G := _) (i := positiveLoopToLoopPresheaf R H) (F := latticeSheaf R n)
      (f := ⟨loopToLattice R n, loopToLattice_invariant R n⟩) (hcoset := ?_)
      inferInstance inferInstance inferInstance (isLocallySurjective_loopToLattice R n)
    intro A g g' h
    -- Expose the orbit map in the coset criterion to use its point formula.
    change (loopToLattice R n).app A (ULift.up g) =
      (loopToLattice R n).app A (ULift.up g') at h
    rw [loopToLattice_app, loopToLattice_app] at h
    exact (GeneralLinear.pointsMulEquiv_smul_standard_eq_iff A.unop.unop).mp
      (congrArg ULift.down h)
  exact (sheafToPresheaf _ _).mapIso
    (asIso (e.symm ⟨loopToLattice R n, loopToLattice_invariant R n⟩))

private theorem loopGrassmannianProjection_comp_generalLinearIso_hom :
    loopGrassmannianProjection R H ≫ (loopGrassmannianGeneralLinearIso R n).hom =
      loopToLattice R n := by
  -- The hom of the mapped isomorphism is the underlying map of the descended sheaf morphism.
  exact cosetSheaf.π_homEquiv_symm.{u + 1, u} (CommAlgCat.fpqcTopology R)
    (positiveLoopToLoopPresheaf R H) (latticeSheaf R n)
    ⟨loopToLattice R n, loopToLattice_invariant R n⟩

/-- Under the lattice comparison, the class of a loop is its translate of the standard lattice. -/
@[simp]
theorem loopGrassmannianGeneralLinearIso_hom_app_projection_app (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (loopGroup R H).obj A.unop.unop) :
    dsimp% (loopGrassmannianGeneralLinearIso R n).hom.app A
      ((loopGrassmannianProjection R H).app A (ULift.up g)) =
      ULift.up (GeneralLinear.pointsMulEquiv (A := A.unop.unop⸨X⸩) n g •
        ProjectiveLattice.standard A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n)) := by
  let x : ((((unopUnop (CommAlgCat.{u} R) ⋙ loopGroup R H) ⋙ forget GrpCat.{u}) ⋙
    uliftFunctor.{u + 1}).obj A) := ULift.up g
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (loopGrassmannianProjection_comp_generalLinearIso_hom R n) A) x
  exact h.trans (loopToLattice_app R n A g)

/-- The lattice comparison sends the base point to the standard lattice. -/
@[simp]
theorem loopGrassmannianGeneralLinearIso_hom_app_basePoint (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    dsimp% (loopGrassmannianGeneralLinearIso R n).hom.app A (loopGrassmannianBasePoint R H A) =
      ULift.up (ProjectiveLattice.standard A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n)) := by
  rw [← loopGrassmannianProjection_app_one, loopGrassmannianGeneralLinearIso_hom_app_projection_app]
  apply congrArg ULift.up
  -- Identify the loop identity with the identity of the convolution group for `map_one`.
  change GeneralLinear.pointsMulEquiv (R := R) (A := A.unop.unop⸨X⸩) n 1 •
    ProjectiveLattice.standard _ _ (Fin n) = _
  rw [map_one, one_smul]

/-- The translate of the standard lattice by a loop corresponds to that loop's class. -/
@[simp]
theorem loopGrassmannianGeneralLinearIso_inv_app_smul_standard (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (loopGroup R H).obj A.unop.unop) :
    dsimp% (loopGrassmannianGeneralLinearIso R n).inv.app A
      (ULift.up (GeneralLinear.pointsMulEquiv (A := A.unop.unop⸨X⸩) n g •
        ProjectiveLattice.standard A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n))) =
      (loopGrassmannianProjection R H).app A (ULift.up g) := by
  rw [← loopGrassmannianGeneralLinearIso_hom_app_projection_app]
  exact Iso.hom_inv_id_app_apply _ _ _

/-- The standard lattice corresponds to the base point of the loop Grassmannian. -/
@[simp]
theorem loopGrassmannianGeneralLinearIso_inv_app_standard (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    dsimp% (loopGrassmannianGeneralLinearIso R n).inv.app A
      (ULift.up (ProjectiveLattice.standard A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n))) =
      loopGrassmannianBasePoint R H A := by
  rw [← loopGrassmannianGeneralLinearIso_hom_app_basePoint]
  exact Iso.hom_inv_id_app_apply _ _ _

/-- The lattice comparison intertwines the left action of loops with the matrix action on
lattices. The lattice type in the formula makes the matrix action available on the
section obtained after removing the universe lift. -/
@[simp]
theorem loopGrassmannianGeneralLinearIso_hom_app_smul (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (loopGroup R H).obj A.unop.unop) (z : (loopGrassmannian R H).obj.obj A) :
    dsimp% (loopGrassmannianGeneralLinearIso R n).hom.app A (x • z) =
      ULift.up (GeneralLinear.pointsMulEquiv (A := A.unop.unop⸨X⸩) n x •
        (show ProjectiveLattice A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n → A.unop.unop⸨X⸩) from
          ((loopGrassmannianGeneralLinearIso R n).hom.app A z).down)) := by
  have := CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, 0} R
  let e := (loopGrassmannianGeneralLinearIso R n).hom
  refine cosetSheaf.eq_of_forall_map_eq_π.{u + 1, u} (CommAlgCat.fpqcTopology R)
    (positiveLoopToLoopPresheaf R H) (latticeSheaf R n) z fun B f g hg ↦ ?_
  let Λ : ProjectiveLattice A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n → A.unop.unop⸨X⸩) :=
    (e.app A z).down
  -- Unfold the map of the lifted lattice functor to apply the lattice base-change law.
  change (_ ⋙ uliftFunctor.{u + 1}).map f (e.app A (x • z)) =
    ULift.up (latticeMap n f.unop.unop (GeneralLinear.pointsMulEquiv n x • Λ))
  rw [← NatTrans.naturality_apply e f, loopGrassmannian_map_smul, latticeMap_loop_smul]
  have hm := (congrArg ULift.down (NatTrans.naturality_apply e f z)).symm
  -- Removing the universe lift from naturality gives an equality of lattices.
  change latticeMap n f.unop.unop Λ = (e.app B ((loopGrassmannian R H).obj.map f z)).down at hm
  -- Express the local representative using the loop projection for the comparison formula.
  change (loopGrassmannian R H).obj.map f z =
    (loopGrassmannianProjection R H).app B (ULift.up g) at hg
  rw [hm, hg]
  dsimp only [e]
  rw [smul_loopGrassmannianProjection_app, loopGrassmannianGeneralLinearIso_hom_app_projection_app,
    loopGrassmannianGeneralLinearIso_hom_app_projection_app]
  apply congrArg ULift.up
  let xB : WithConv (H →ₐ[R] B.unop.unop⸨X⸩) := (loopGroup R H).map f.unop.unop x
  let gB : WithConv (H →ₐ[R] B.unop.unop⸨X⸩) := g
  let L := ProjectiveLattice.standard B.unop.unop⟦X⟧ B.unop.unop⸨X⸩ (Fin n)
  -- Loop multiplication is convolution, so `map_mul` applies in the convolution group.
  change GeneralLinear.pointsMulEquiv n (xB * gB) • L =
    GeneralLinear.pointsMulEquiv n xB • (GeneralLinear.pointsMulEquiv n gB • L)
  rw [map_mul, mul_smul]

/-- The fpqc loop Grassmannian of `GL_n` is the colimit of the functors of points of its
projective lattice charts, along the closed immersions of the lattice chart diagram.
The chart functors of points are lifted to the universe of the quotient sheaf. -/
noncomputable def colimitLatticeChartDiagramIsoLoopGrassmannian :
    colimit ((latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R) ⋙
      (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1}) ≅ (loopGrassmannian R H).obj :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitOfPreserves ((Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1})
      (isColimitLatticeChartCocone R n)) ≪≫ (loopGrassmannianGeneralLinearIso R n).symm

/-- The colimit leg of each chart is the underlying lattice map followed by the comparison
from lattices to the loop Grassmannian. -/
@[reassoc (attr := simp)]
theorem colimit_ι_comp_colimitLatticeChartDiagramIsoLoopGrassmannian_hom (N : ℕ) :
    colimit.ι ((latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R) ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1}) N ≫
      (colimitLatticeChartDiagramIsoLoopGrassmannian R n).hom =
    Functor.whiskerRight ((latticeChartCocone R n).ι.app N) uliftFunctor.{u + 1} ≫
      (loopGrassmannianGeneralLinearIso R n).inv := by
  -- The mapped cocone vertex is definitionally the universe-lifted lattice functor.
  erw [colimitLatticeChartDiagramIsoLoopGrassmannian, Iso.trans_hom,
    colimit.comp_coconePointUniqueUpToIso_hom_assoc]
  -- Each leg of the mapped cocone is the corresponding whiskered leg.
  rfl

end TauCeti.AffineGrassmannian
