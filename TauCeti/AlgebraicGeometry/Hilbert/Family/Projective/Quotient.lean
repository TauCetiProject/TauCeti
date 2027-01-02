/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Fiber.Vanishing
public import TauCeti.AlgebraicGeometry.Hilbert.Family.GrassmannianClassifier
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Equations.Recovery

/-!
# Recovering projective families from restriction quotients

The Grassmannian morphism of a projective closed family classifies the quotient of the
ambient twisted sections. For a finitely generated defining ideal, factorization of the
restriction maps in a sufficiently large degree gives factorization of the families.
For two finitely generated ideals, equality of the Grassmannian points of the restriction
quotients in such a degree therefore gives an isomorphism over projective space. The test
uses the scheme structure, including over nonreduced rings. Recovery works for graded
algebras with a degree-one standard-open cover. Comparison with the closed family classifier
only needs an invertible twist comparison, epimorphic restriction and quasi-coherent ambient
direct image. The rank calculation uses the quotient itself.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005), arXiv:math/0504590, §5,
  for the classical construction using Grassmannians. Here the bound is for a fixed pair
  of ideals and uses power tests on the chosen cover.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HomogeneousIdeal

universe u

section Graded

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

local notation "p" => Proj.toSpecCoeff 𝒜

local notation "S₀" => Spec (CommRingCat.of R)
local notation "E₀(" d ")" => Functor.obj (pushforward p) (Proj.twistingSheaf 𝒜 d)
local notation "V₀(" K ", " d ")" =>
  Functor.obj (pushforward p) (Functor.obj (pushforward (HomogeneousIdeal.projι K))
    (Proj.twistingSheaf (HomogeneousIdeal.quotientGrading K) d))

/-- Projective restriction transported to an arbitrary module sheaf and the source used
by the relative Grassmannian over the identity of the base. It gives a quotient when
restriction is an epimorphism. -/
def projRestrictionπ {d : ℤ} (K : HomogeneousIdeal 𝒜)
    {Q : Scheme.Modules S₀} (e : V₀(K, d) ≅ Q) :
    (pullback (𝟙 S₀)).obj (E₀(d)) ⟶ Q :=
  (pullbackId S₀).hom.app (E₀(d)) ≫ K.projRestriction d ≫ e.hom

/-- The transported restriction morphism is obtained by composing with the source and
target isomorphisms. It presents a quotient when restriction is an epimorphism. -/
theorem projRestrictionπ_def {d : ℤ} (K : HomogeneousIdeal 𝒜)
    {Q : Scheme.Modules S₀} (e : V₀(K, d) ≅ Q) :
    projRestrictionπ K e =
      (pullbackId S₀).hom.app (E₀(d)) ≫ K.projRestriction d ≫ e.hom := (rfl)

/-- Presenting the target by an isomorphic sheaf preserves and reflects the epimorphism
property of restriction. -/
theorem epi_projRestrictionπ_iff {d : ℤ} (K : HomogeneousIdeal 𝒜)
    {Q : Scheme.Modules S₀} (e : V₀(K, d) ≅ Q) :
    Epi (projRestrictionπ K e) ↔ Epi (K.projRestriction d) := by
  rw [projRestrictionπ_def, epi_comp_iff_of_epi, epi_comp_iff_of_isIso]

instance {d : ℤ} (K : HomogeneousIdeal 𝒜) {Q : Scheme.Modules S₀}
    (e : V₀(K, d) ≅ Q) [Epi (K.projRestriction d)] : Epi (projRestrictionπ K e) :=
  (K.epi_projRestrictionπ_iff e).mpr inferInstance

/-- Projective restriction quotients of the same rank define the same Grassmannian point
exactly when their targets are isomorphic by a map that commutes with restriction. -/
theorem grassmannianClassifyingHom_projRestrictionπ_eq_iff_exists_iso
    {I J : HomogeneousIdeal 𝒜} {d : ℤ} {k : ℕ}
    [(E₀(d)).IsQuasicoherent]
    {QI QJ : FiniteLocallyFreeSheaf S₀}
    (eI : V₀(I, d) ≅ QI.obj) (eJ : V₀(J, d) ≅ QJ.obj)
    [Epi (projRestrictionπ I eI)] [Epi (projRestrictionπ J eJ)]
    (hI : ∀ x, QI.rank x = k) (hJ : ∀ x, QJ.rank x = k) :
    (projRestrictionπ I eI).grassmannianClassifyingHom hI =
      (projRestrictionπ J eJ).grassmannianClassifyingHom hJ ↔
    ∃ e : V₀(I, d) ≅ V₀(J, d), I.projRestriction d ≫ e.hom = J.projRestriction d := by
  rw [Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_exists_iso hI
    (projRestrictionπ J eJ) hJ]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨eI ≪≫ e ≪≫ eJ.symm, (cancel_epi ((pullbackId S₀).hom.app (E₀(d)))).mp ?_⟩
    simpa only [projRestrictionπ_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id] using congrArg (· ≫ eJ.inv) he
  · rintro ⟨e, he⟩
    use eI.symm ≪≫ e ≪≫ eJ
    simp only [projRestrictionπ_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, reassoc_of% he]

/-- Given a cover by degree-one standard opens, above a bound depending only on the two
ideals and the cover, their projective quotients are
isomorphic over projective space if the corresponding restriction quotients define the same
Grassmannian point. Both ideals must be finitely generated. The common rank
is constant on the base in each degree and may vary with the degree. The ambient sections
must be quasi-coherent in the tested degree so that the classifying maps are defined. -/
theorem exists_forall_exists_iso_comp_projι_eq_of_grassmannianClassifyingHom_eq
    (I J : HomogeneousIdeal 𝒜) {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤)
    (hI : I.toIdeal.FG) (hJ : J.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ [(E₀((d : ℤ))).IsQuasicoherent], ∀ {k : ℕ},
      ∀ (QI QJ : FiniteLocallyFreeSheaf S₀)
        (eI : V₀(I, (d : ℤ)) ≅ QI.obj) (eJ : V₀(J, (d : ℤ)) ≅ QJ.obj),
      ∀ [Epi (projRestrictionπ I eI)] [Epi (projRestrictionπ J eJ)],
      ∀ (hI : ∀ x, QI.rank x = k) (hJ : ∀ x, QJ.rank x = k),
      (projRestrictionπ I eI).grassmannianClassifyingHom hI =
        (projRestrictionπ J eJ).grassmannianClassifyingHom hJ →
      ∃ e : Proj I.quotientGrading ≅ Proj J.quotientGrading,
        e.hom ≫ J.projι = I.projι ∧ e.inv ≫ I.projι = J.projι := by
  obtain ⟨DI, hDI⟩ :=
    I.exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors a ha hcover hI
  obtain ⟨DJ, hDJ⟩ :=
    J.exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors a ha hcover hJ
  refine ⟨max DI DJ, fun d hd _ _ QI QJ eI eJ _ _ hI hJ h ↦ ?_⟩
  obtain ⟨e, he⟩ :=
    (grassmannianClassifyingHom_projRestrictionπ_eq_iff_exists_iso eI eJ hI hJ).mp h
  have hb : J.projRestriction d ≫ e.inv = I.projRestriction d := by
    rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨f, hf, _⟩ := hDI d ((le_max_left _ _).trans hd) J e.hom he
  obtain ⟨g, hg, _⟩ := hDJ d ((le_max_right _ _).trans hd) I e.inv hb
  exact ⟨⟨g, f, (cancel_mono I.projι).mp (by simp [Category.assoc, hf, hg]),
      (cancel_mono J.projι).mp (by simp [Category.assoc, hf, hg])⟩, hg, hf⟩

section Comparison

local notation "F₀(" K ", " G ")" => (HomogeneousIdeal.projι K ≫ Proj.toSpecCoeff G)
local notation "M₀(" K ", " d ")" => Proj.twistingSheaf (HomogeneousIdeal.quotientGrading K) d

local notation "w₀" => IsPullback.toCommSq (IsPullback.of_id_fst (f := p))
local notation "U₀" => (fun _ : Unit ↦ (⊤ : Scheme.Opens S₀))
local notation "hU₀" => (fun _ : Unit ↦ isAffineOpen_top S₀)

variable (K : HomogeneousIdeal 𝒜) (d : ℤ)
  {Q : FiniteLocallyFreeSheaf (Spec (CommRingCat.of R))}
  (e : (pushforward (Proj.toSpecCoeff 𝒜)).obj
    ((pushforward K.projι).obj (Proj.twistingSheaf K.quotientGrading d)) ≅ Q.obj)

include e in
/-- A presentation of the direct image of the quotient twist computes its fibre section
dimension at any point where formation of the direct image commutes with residue-field change. -/
theorem rank_eq_of_pushforward_projι_iso (s : S₀)
    (hBC : IsIso ((pushforwardBaseChange (IsPullback.of_hasPullback F₀(K, 𝒜)
      ((Spec (CommRingCat.of R)).fromSpecResidueField s)).toCommSq).app M₀(K, d))) :
    Q.rank s = fiberCohomologyFinrank M₀(K, d) F₀(K, 𝒜) 0 s :=
  (F₀(K, 𝒜)).rank_eq_of_pushforward_iso M₀(K, d) (Q := Q)
    (((pushforwardComp K.projι p).app _).symm ≪≫ e) s hBC

section Vanishing

variable [(M₀(K, d)).IsFinitePresentation]
  [IsProper F₀(K, 𝒜)] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  (hflat : ∀ x : Proj K.quotientGrading,
    letI : Module ((Spec (CommRingCat.of R)).presheaf.stalk (F₀(K, 𝒜) x))
        ((M₀(K, d)).presheaf.stalk x) :=
      Module.compHom _ ((F₀(K, 𝒜)).stalkMap x).hom
    Module.Flat ((Spec (CommRingCat.of R)).presheaf.stalk (F₀(K, 𝒜) x))
      ((M₀(K, d)).presheaf.stalk x))
  (h₁ : (F₀(K, 𝒜)).SubsingletonCohomologyAtChartClosedPoints M₀(K, d)
    (isAffineOpen_top (Spec (CommRingCat.of R))) 1)

include hflat h₁ e in
/-- For a proper quotient over a locally Noetherian affine base, finite presentation, base
flatness and vanishing first cohomology at closed points of the quotient twist suffice to
compute the rank pointwise. No ambient cover or constant rank is required. -/
theorem rank_eq_of_pushforward_projι_iso_of_subsingletonCohomologyAtChartClosedPoints
    (s : S₀) : Q.rank s = fiberCohomologyFinrank M₀(K, d) F₀(K, 𝒜) 0 s := by
  have hcov : ⨆ i, U₀ i = ⊤ := by simp
  exact K.rank_eq_of_pushforward_projι_iso d (Q := Q) e s
    ((F₀(K, 𝒜)).isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
      M₀(K, d) U₀ hU₀ (fun _ x _ ↦ hflat x) (fun _ ↦ h₁)
      (((Spec (CommRingCat.of R)).fromSpecResidueField s).iSup_preimage_eq_top hcov)
      (IsPullback.of_hasPullback F₀(K, 𝒜) ((Spec (CommRingCat.of R)).fromSpecResidueField s)))

end Vanishing

variable {k : ℕ} (hiso : IsIso (Proj.pullbackTwistingSheafMap K.quotientGradingMk
  (irrelevant_le_map_of_surjective _ K.quotientGradingMk_surjective) d))

/-- Given an invertible twist comparison, epimorphic projective restriction and quasi-coherent
ambient sections, the closed family point is the classifying morphism of `projRestrictionπ K e`.
The rank may, for example, be supplied by `rank_eq_of_pushforward_projι_iso`. -/
theorem closedFamilySectionClassifyingHom_eq_grassmannianClassifyingHom
    [(E₀(d)).IsQuasicoherent] [Epi (K.projRestriction d)] (hrank : ∀ s, Q.rank s = k) :
    letI := (K.epi_closedFamilySectionRestriction_iff_epi_projRestriction d hiso).mpr
      inferInstance
    let e' := K.projSectionIso d hiso ≪≫ e
    let hF := (isFiniteLocallyFree S₀).prop_of_iso e'.symm Q.property
    K.projι.ker.closedFamilySectionClassifyingHom w₀ (Proj.twistingSheaf 𝒜 d)
        hF (fun s ↦ (DFunLike.congr_fun
          (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, hF⟩) (F := Q) e') s).trans (hrank s)) =
      (K.projRestrictionπ e).grassmannianClassifyingHom hrank := by
  intro e' hF
  exact @Scheme.IdealSheafData.closedFamilySectionClassifyingHom_eq_of_comp_eq
    S₀ S₀ (Proj 𝒜) (Proj 𝒜) p (𝟙 S₀) p (𝟙 (Proj 𝒜)) w₀ K.projι.ker
    (Proj.twistingSheaf 𝒜 d) inferInstance
    ((K.epi_closedFamilySectionRestriction_iff_epi_projRestriction d hiso).mpr inferInstance)
    hF k (fun s ↦ (DFunLike.congr_fun
      (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, hF⟩) (F := Q) e') s).trans (hrank s))
    Q (K.projRestrictionπ e) inferInstance hrank
    ((K.projSectionIso d hiso).hom ≫ e.hom)
    ((K.closedFamilySectionRestriction_comp_projSectionIso_hom_assoc d hiso e.hom).trans
      (K.projRestrictionπ_def e).symm)

end Comparison

end Graded

end HomogeneousIdeal
