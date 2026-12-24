/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.SectionPowers
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Cohomology
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
import TauCeti.AlgebraicGeometry.Curves.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Genus
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Sections with bounded poles at the origin of a quotient

Over a Noetherian local base, the linear systems of positive multiples of the origin are finite
free and sections lift over every quotient of the base ring. In degree at least two these
sections generate the line bundle. To apply cohomology and base change, we pull back two affine
charts along a finite map from the quotient to the original elliptic curve. We obtain this map
by factoring multiplication by the degree of the projection through the quotient.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom.SubgroupQuotient

/-- Every field-valued fibre of a subgroup quotient has genus one. This also applies when
the projection to the quotient is inseparable. -/
theorem finrank_cohomology_one_trivial_eq_one_of_isPullback {S : Scheme.{u}}
    {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I)
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ Q.carrier} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) Q.structureMap t) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1 := by
  have h₀ : (E.baseChange t).zero ≫ (E.baseChangeIso t).hom ≫ pullback.fst _ _ =
      t ≫ E.zero := by simp
  let B := Q.baseChange (E.isPullback_baseChange t) h₀
  let C := B.toEllipticCurveGeom B.nonempty_pointedWeierstrassAtlas_of_field
  let e := Q.baseChangeIso (E.isPullback_baseChange t) h₀ B ≪≫ H.isoPullback.symm
  let : B.carrier.Over (Spec (.of k)) := ⟨B.structureMap⟩
  have : e.hom.IsOver (Spec (.of k)) := ⟨by
    change ((Q.baseChangeIso (E.isPullback_baseChange t) h₀ B).hom ≫ H.isoPullback.inv) ≫
      (Y ↘ Spec (.of k)) = B.structureMap
    rw [Category.assoc, H.isoPullback_inv_snd, baseChangeIso_hom_snd]⟩
  rw [← e.hom.finrank_cohomology_trivial_of_isIso k 1]
  simpa only [Scheme.genus_def] using! C.genus_eq_one

open scoped MonObj in
/-- Over a preconnected base the kernel of the quotient projection is killed by a positive integer,
namely by the degree of the quotient projection. -/
theorem exists_subschemeι_comp_mulBy {S : Scheme.{u}} [PreconnectedSpace S]
    {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) :
    ∃ n : ℕ, n ≠ 0 ∧ I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero := by
  let f := Q.projectionHom.hom
  have hf : GroupScheme.IsIsogeny f := Q.isIsogeny_projectionHom
  have := hf.isFinite
  have := hf.flat
  have : LocallyOfFinitePresentation f.hom.hom.left := by
    simpa only [f, projectionHom_left] using Q.locallyOfFinitePresentation
  obtain ⟨n, hn, hd⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∀ t, GroupScheme.degree f t = n := by
    rcases isEmpty_or_nonempty S with h | h
    · exact ⟨1, one_ne_zero, fun t ↦ isEmptyElim t⟩
    obtain ⟨s⟩ := h
    exact ⟨_, (GroupScheme.degree_pos f s).ne', fun t ↦
      (GroupScheme.isLocallyConstant_degree f).apply_eq_of_preconnectedSpace t s⟩
  refine ⟨n, hn, ?_⟩
  rw [← homMk_subschemeι_comp_mulBy_eq_one_iff]
  let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  obtain ⟨y, hy⟩ := (GroupScheme.exists_comp_kernel_ι_hom_iff (f := f) i).mpr <| by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, i, Over.homMk_left, f, projectionHom_left, Hom.one_def,
      Over.toUnit_left, toCommGrp_one_left, Over.mk_hom] using
        Q.isPullback_subschemeι_projectionHom.w
  change i ≫ E.mulBy n = 1
  rw [comp_mulBy, zpow_natCast, ← hy, ← MonObj.comp_pow, GroupScheme.kernel_ι_pow_eq_one f hd,
    MonObj.comp_one]

/-- The pole line bundle `𝒪(n[0])` on the quotient, defined by its distinguished section. -/
noncomputable abbrev zeroDivisorLineBundle {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) (n : ℕ) :
    InvertibleSheaf Q.carrier :=
  sectionDivisorLineBundle Q.zero_structureMap n

variable {R : Type u} [CommRing R] {E : EllipticCurveGeom (Spec (.of R))}
  {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) [IsLocalRing R] [IsNoetherianRing R]

/-- **Cohomology and base change for multiples of the origin.** Over a Noetherian local base, the
global sections of a positive multiple of the origin of the quotient form a finite projective module
of rank that multiple, the first cohomology vanishes, and global sections commute with every base
change. -/
theorem cohomology_zeroDivisorLineBundle (n : ℕ) (hn : 0 < n) :
    letI : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
    let L := Q.zeroDivisorLineBundle n
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology L.obj 0) = (fun _ ↦ n) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ Q.carrier) (H : IsPullback g (Y ↘ Spec (.of A)) (Q.carrier ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
        Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  have : IsProper (Q.carrier ↘ Spec (.of R)) := Q.isProper_structureMap
  have : SmoothOfRelativeDimension 1 (Q.carrier ↘ Spec (.of R)) :=
    Q.smoothOfRelativeDimension_structureMap
  have : GeometricallyConnected (Q.carrier ↘ Spec (.of R)) :=
    inferInstanceAs (GeometricallyConnected Q.structureMap)
  obtain ⟨W, _, e, -, -⟩ := E.exists_iso_toEllipticCurveGeom
  let i := e.symm ≪≫ W.toEllipticCurveGeomIso
  have : ConnectedSpace (Spec (.of R)) := by
    have : IsLocalRing Γ(Spec (.of R), ⊤) :=
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.isLocalRing
    exact Scheme.connectedSpace_of_isLocalRing_Γ _
  obtain ⟨m, hm, hkill⟩ := Q.exists_subschemeι_comp_mulBy
  have : NeZero (m : ℤ) := ⟨Int.natCast_ne_zero.mpr hm⟩
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    (Q.factorMulBy hkill ≫ i.hom).exists_two_affine_opens_of_isAffineHom
      ⟨_, _, isAffineOpen_opensRange (W.chartι 1), isAffineOpen_opensRange (W.chartι 2),
        by simpa only [W.opensRange_chartι] using W.basicOpen_coord_one_sup_coord_two_eq_top⟩
  let L := sectionDivisorLineBundle (π := Q.carrier ↘ Spec (.of R)) Q.zero_structureMap n
  have (i : ℕ) : Module.Finite R (Cohomology L.obj i) :=
    finite_cohomology_of_isProper (R := R) _ i
  refine ⟨inferInstanceAs (Module.Finite R (Cohomology L.obj 0)),
    projective_and_subsingleton_cohomology_sectionDivisorLineBundle_of_genus_eq_one
    (X := Q.carrier) Q.zero_structureMap hU hV hUV n hn fun p _ ↦ ?_⟩
  exact Q.finrank_cohomology_one_trivial_eq_one_of_isPullback
    (k := p.asIdeal.ResidueField) (IsPullback.of_hasPullback _ _)

/-- A global section with poles bounded by a positive multiple of the quotient origin
lifts from any quotient of the base ring. -/
theorem surjective_pullbackSections_zeroDivisorLineBundle (n : ℕ) (hn : 0 < n)
    {A : Type u} [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A))
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ Q.carrier}
    (H : IsPullback g (Y ↘ Spec (.of A)) Q.structureMap
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    Function.Surjective (g.pullbackSections (Q.zeroDivisorLineBundle n).obj ⊤) := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  apply surjective_pullbackSections_of_surjective_cohomologyBaseChange_zero
    (X := Q.carrier) H.toCommSq _ hA
  exact ((Q.cohomology_zeroDivisorLineBundle n hn).2.2.2.2 A Y g H).2

/-- The linear system of a multiple of degree at least two of the quotient origin
is generated by its global sections over the local base ring. -/
theorem isGloballyGenerated_zeroDivisorLineBundle (n : ℕ) (hn : 2 ≤ n) :
    InvertibleSheaf.IsGloballyGenerated (Q.zeroDivisorLineBundle n) := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  obtain ⟨_, _, _, _, hbc⟩ := Q.cohomology_zeroDivisorLineBundle n (by omega)
  refine InvertibleSheaf.isGloballyGenerated_of_residueFibers _ Q.structureMap.isClosedMap
    (fun p _ ↦ ?_) fun p _ ↦ (hbc _ _ _ (.of_hasPullback _ _)).2
  let K := p.asIdeal.ResidueField
  let Y := pullback (Q.carrier ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let g : Y ⟶ Q.carrier := pullback.fst _ _
  have H : IsPullback g (Y ↘ Spec (.of K)) Q.structureMap (Spec.algebraMap R K) :=
    .of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H inferInstance
  have := GeometricallyConnected.connectedSpace_of_subsingleton (Y ↘ Spec (.of K))
  rw [InvertibleSheaf.residueFiber_def]
  change InvertibleSheaf.IsGloballyGenerated
    ((InvertibleSheaf.pullback g).obj (Q.zeroDivisorLineBundle n))
  apply InvertibleSheaf.isGloballyGenerated_of_smooth_of_two_mul_genus_le_eulerDegree (k := K)
  have hdeg : ((InvertibleSheaf.pullback g).obj (Q.zeroDivisorLineBundle n)).eulerDegree K = n :=
    eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback Q.zero_structureMap n K H
  rw [hdeg, Q.finrank_cohomology_one_trivial_eq_one_of_isPullback H]
  omega

end EllipticCurveGeom.SubgroupQuotient

end TauCeti.AlgebraicGeometry
