/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IndProjective
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic

import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Lattice
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The loop Grassmannian of the general linear group as a lattice functor

The fpqc quotient of the loop group of `GL_n` by its positive loops is the functor of finite
projective Laurent-series lattices. The comparison sends the class of a loop to its translate of
the standard lattice. Every lattice is such a translate on a finite Zariski cover, and two loops
with the same lattice differ by a positive loop. These are the hypotheses of
`TauCeti.CategoryTheory.cosetSheaf.isIso_homEquiv_symm`.

The lattice functor has the ind-projective presentation `latticeChartIsColimit`, which therefore
gives a small model for the loop Grassmannian. The universe lift in the comparison accounts for
the larger universe of the fpqc sheafification.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §§1.1 and 1.3.
-/

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.CategoryTheory TauCeti.HopfAlgebra TauCeti.GeneralLinear
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance 1100] HahnSeries.instAlgebra

private noncomputable abbrev latticePresheaf :=
  (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) ⋙ uliftFunctor.{u + 1}

private noncomputable def loopToLattice :
    ((unopUnop (CommAlgCat.{u} R) ⋙ loopGroup R (coordinateHopfAlgebra R n)) ⋙
      forget GrpCat) ⋙ uliftFunctor.{u + 1} ⟶ latticePresheaf R n :=
  let G := loopGroup R (coordinateHopfAlgebra R n) ⋙ forget GrpCat
  Functor.whiskerRight (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
    ((ρ_ G).inv ≫ (G ◁ latticeFunctorStandard R n) ≫ latticeFunctorAction R n)) uliftFunctor

private theorem loopToLattice_app (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (loopGroup R (coordinateHopfAlgebra R n)).obj A.unop.unop) :
    (loopToLattice R n).app A (ULift.up g) =
      ULift.up (pointsMulEquiv n g •
        ProjectiveLattice.standard A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n)) := by
  -- The right unitor pairs the loop with the unique point of the unit functor.
  change ULift.up ((latticeFunctorAction R n).app A.unop.unop
    (g, (latticeFunctorStandard R n).app A.unop.unop PUnit.unit)) = _
  rw [latticeFunctorStandard_app, latticeFunctorAction_app]

private theorem isLocallySurjective_loopToLattice :
    Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology R) (loopToLattice R n) := by
  constructor
  rintro ⟨A⟩ ⟨Λ⟩
  obtain ⟨s, hs, hΛ⟩ := exists_finset_span_eq_top_pointsMulEquiv_smul_standard_eq_baseChange
    (n := n) A Λ
  let f (i : s) : A ⟶ .of R (Localization.Away (i : A)) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R A _)
  have hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat :=
    RingHom.FaithfullyFlat.pi_algebraMap_localizationAway ((↑) : s → A) (by simpa using hs)
  apply (CommAlgCat.fpqcTopology R).superset_covering _
    (CommAlgCat.generate_ofArrows_mem_fpqcTopology f hf)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  obtain ⟨g, hg⟩ := hΛ i i.property
  let B := CommAlgCat.of R (Localization.Away (i : A))
  exact ⟨ULift.up g, (loopToLattice_app R n (op (op B)) g).trans
    (congrArg ULift.up (hg.trans (latticeMap_eq_baseChange n (f i) Λ).symm))⟩

private noncomputable def latticeSheaf : Sheaf (CommAlgCat.fpqcTopology R) (Type (u + 1)) :=
  ⟨latticePresheaf R n, by
    rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff]
    exact (isSheaf_iff_isSheaf_of_type _ _).mp
      (isIndProjectiveIndScheme_latticeFunctor R n).isSheaf⟩

private noncomputable def loopToLatticeInvariant :
    {f : ((unopUnop (CommAlgCat.{u} R) ⋙ loopGroup R (coordinateHopfAlgebra R n)) ⋙
      forget GrpCat) ⋙ uliftFunctor.{u + 1} ⟶ (latticeSheaf R n).obj //
      ∀ (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
        (g : (loopGroup R (coordinateHopfAlgebra R n)).obj A.unop.unop)
        (p : ((positiveLoopToLoop R (coordinateHopfAlgebra R n)).app A.unop.unop).hom.range),
        f.app A (ULift.up (g * p.val)) = f.app A (ULift.up g)} :=
  ⟨loopToLattice R n, fun A g p ↦ (loopToLattice_app R n A (g * p)).trans <|
    (congrArg ULift.up
      (pointsMulEquiv_mul_smul_standard_of_mem_range A.unop.unop p.property)).trans
      (loopToLattice_app R n A g).symm⟩

/-- The fpqc loop quotient of `GL_n` is the Laurent-series lattice functor, with its values
lifted to the universe of the quotient. The class of a loop corresponds to the translate of the
standard lattice by its matrix. -/
noncomputable def loopGrassmannianIsoLatticeFunctor :
    (loopGrassmannian R (coordinateHopfAlgebra R n)).obj ≅
      (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) ⋙ uliftFunctor.{u + 1} := by
  let J := CommAlgCat.fpqcTopology R
  let i := positiveLoopToLoopPresheaf R (coordinateHopfAlgebra R n)
  let f := loopToLatticeInvariant R n
  have : Presheaf.IsLocallySurjective J f.val := by
    simpa only [J, f, loopToLatticeInvariant, latticeSheaf] using
      isLocallySurjective_loopToLattice R n
  have : J.WEqualsLocallyBijective (Type (u + 1)) :=
    CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, u} R
  have : IsIso ((cosetSheaf.homEquiv.{u + 1, u} J i (latticeSheaf R n)).symm f) :=
    cosetSheaf.isIso_homEquiv_symm.{u + 1, u} J i _ f fun A g g' h ↦ by
      have hh : (loopToLattice R n).app A (ULift.up g) =
          (loopToLattice R n).app A (ULift.up g') := h
      rw [loopToLattice_app, loopToLattice_app] at hh
      exact (pointsMulEquiv_smul_standard_eq_iff A.unop.unop).mp (congrArg ULift.down hh)
  exact (sheafToPresheaf J _).mapIso
    (asIso ((cosetSheaf.homEquiv.{u + 1, u} J i (latticeSheaf R n)).symm f))

/-- The comparison sends the class of `g` to the lattice `g • A⟦X⟧ⁿ`. -/
@[simp]
theorem loopGrassmannianIsoLatticeFunctor_hom_app_projection
    (A : CommAlgCat.{u} R) (g : (loopGroup R (coordinateHopfAlgebra R n)).obj A) :
    dsimp% (loopGrassmannianIsoLatticeFunctor R n).hom.app (op (op A))
      ((loopGrassmannianProjection R (coordinateHopfAlgebra R n)).app (op (op A)) (ULift.up g)) =
      ULift.up (pointsMulEquiv n g • ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n)) := by
  have h := cosetSheaf.π_homEquiv_symm.{u + 1, u}
    (CommAlgCat.fpqcTopology R) (positiveLoopToLoopPresheaf R (coordinateHopfAlgebra R n))
    (latticeSheaf R n) (loopToLatticeInvariant R n)
  exact (congrArg (fun η ↦ η.app (op (op A)) (ULift.up g)) h).trans
    (loopToLattice_app R n (op (op A)) g)

/-- The inverse comparison sends a translate of the standard lattice to the class of the
translating loop. -/
@[simp]
theorem loopGrassmannianIsoLatticeFunctor_inv_app_smul_standard
    (A : CommAlgCat.{u} R) (g : (loopGroup R (coordinateHopfAlgebra R n)).obj A) :
    dsimp% (loopGrassmannianIsoLatticeFunctor R n).inv.app (op (op A))
      (ULift.up (pointsMulEquiv n g • ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n))) =
      (loopGrassmannianProjection R (coordinateHopfAlgebra R n)).app (op (op A)) (ULift.up g) := by
  rw [← loopGrassmannianIsoLatticeFunctor_hom_app_projection, Iso.hom_inv_id_app_apply]

/-- The comparison sends the base point of the loop Grassmannian to the standard lattice. -/
@[simp]
theorem loopGrassmannianIsoLatticeFunctor_hom_app_basePoint (A : CommAlgCat.{u} R) :
    dsimp% (loopGrassmannianIsoLatticeFunctor R n).hom.app (op (op A))
      (loopGrassmannianBasePoint R (coordinateHopfAlgebra R n) (op (op A))) =
      ULift.up (ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n)) := by
  rw [← loopGrassmannianProjection_app_one, loopGrassmannianIsoLatticeFunctor_hom_app_projection]
  exact congrArg ULift.up ((congrArg (· • _) (map_one (pointsMulEquiv (A := A⸨X⸩) n))).trans
    (one_smul _ _))

/-- The inverse comparison sends the standard lattice to the base point of the loop Grassmannian. -/
@[simp]
theorem loopGrassmannianIsoLatticeFunctor_inv_app_standard (A : CommAlgCat.{u} R) :
    dsimp% (loopGrassmannianIsoLatticeFunctor R n).inv.app (op (op A))
      (ULift.up (ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n))) =
      loopGrassmannianBasePoint R (coordinateHopfAlgebra R n) (op (op A)) := by
  rw [← loopGrassmannianIsoLatticeFunctor_hom_app_basePoint, Iso.hom_inv_id_app_apply]

/-- The comparison intertwines the loop action on arbitrary sections with the matrix action
on lattices. -/
@[simp]
theorem loopGrassmannianIsoLatticeFunctor_hom_app_smul (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (loopGroup R (coordinateHopfAlgebra R n)).obj A.unop.unop)
    (z : (loopGrassmannian R (coordinateHopfAlgebra R n)).obj.obj A) :
    dsimp% (loopGrassmannianIsoLatticeFunctor R n).hom.app A (x • z) =
      ULift.up (HSMul.hSMul
        (β := ProjectiveLattice A.unop.unop⟦X⟧ A.unop.unop⸨X⸩ (Fin n → A.unop.unop⸨X⸩))
        (pointsMulEquiv (A := A.unop.unop⸨X⸩) n x)
        ((loopGrassmannianIsoLatticeFunctor R n).hom.app A z).down) := by
  have : (CommAlgCat.fpqcTopology R).WEqualsLocallyBijective (Type (u + 1)) :=
    CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, u} R
  refine cosetSheaf.eq_of_forall_map_eq_π.{u + 1, u} (CommAlgCat.fpqcTopology R)
    (positiveLoopToLoopPresheaf R (coordinateHopfAlgebra R n)) (latticeSheaf R n) z ?_
  intro B f g hg
  let e := loopGrassmannianIsoLatticeFunctor R n
  have hz := NatTrans.naturality_apply e.hom f z
  have hxz := NatTrans.naturality_apply e.hom f (x • z)
  rw [hg, loopGrassmannianIsoLatticeFunctor_hom_app_projection] at hz
  rw [loopGrassmannian_map_smul, hg, smul_loopGrassmannianProjection_app,
    loopGrassmannianIsoLatticeFunctor_hom_app_projection] at hxz
  let y := (loopGroup R (coordinateHopfAlgebra R n)).map f.unop.unop x
  let L : (latticeFunctor R n).obj A.unop.unop := (e.hom.app A z).down
  let p : ((loopGroup R (coordinateHopfAlgebra R n) ⋙ forget GrpCat) ⊗
      latticeFunctor R n).obj A.unop.unop := (x, L)
  have hmul := map_mul (pointsMulEquiv (A := B.unop.unop⸨X⸩) n) y g
  have haction :=
    (latticeFunctorAction_app R n B.unop.unop y (latticeMap n f.unop.unop L)).symm.trans
      ((NatTrans.naturality_apply (latticeFunctorAction R n) f.unop.unop p).trans
        (congrArg (latticeMap n f.unop.unop) (latticeFunctorAction_app R n A.unop.unop x L)))
  refine hxz.symm.trans (congrArg ULift.up ?_)
  let L₀ := ProjectiveLattice.standard B.unop.unop⟦X⟧ B.unop.unop⸨X⸩ (Fin n)
  exact (congrArg (· • L₀) hmul).trans <| (mul_smul _ _ L₀).trans <|
    (congrArg (pointsMulEquiv n y • ·) (congrArg ULift.down hz)).trans haction

/-- The inverse comparison transports the matrix action on lattices to the loop action on
the loop Grassmannian. -/
@[simp]
theorem loopGrassmannianIsoLatticeFunctor_inv_app_smul (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (loopGroup R (coordinateHopfAlgebra R n)).obj A.unop.unop)
    (Λ : (latticeFunctor R n).obj A.unop.unop) :
    dsimp% (loopGrassmannianIsoLatticeFunctor R n).inv.app A
      (ULift.up (pointsMulEquiv n x • Λ)) =
      x • (loopGrassmannianIsoLatticeFunctor R n).inv.app A (ULift.up Λ) := by
  let e := loopGrassmannianIsoLatticeFunctor R n
  have h := loopGrassmannianIsoLatticeFunctor_hom_app_smul R n A x
    (e.inv.app A (ULift.up Λ))
  rw [e.inv_hom_id_app_apply] at h
  exact (congrArg (e.inv.app A) h).symm.trans (e.hom_inv_id_app_apply _ _)

end TauCeti.AffineGrassmannian
