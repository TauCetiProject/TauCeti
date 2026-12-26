/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveSpace.Twist
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Triviality
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Picard
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Local classification of line bundles on split projective space

Over a Noetherian affine base, the restriction of a line bundle to a neighbourhood of each
base point is the twist determined by its class on the residue fibre. After tensoring with
the inverse twist, upper semicontinuity of first cohomology gives a neighbourhood on which
zeroth cohomology commutes with base change. A section lifting a generator on the fibre
generates the line bundle after shrinking the base, by properness.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Proj AlgebraicGeometry.Scheme.Modules
open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {R ι : Type u} [CommRing R] [Finite ι] [Nontrivial ι]

local notation "P(" A ")" => Proj (homogeneousSubmodule A (ι → A))
local notation "π(" A ")" => projToSpec A (ι → A)
local notation "g(" A "," B ")" => symmetricAlgebraPiBaseChangeMap A B ι ι (Equiv.refl ι)

private theorem cohomology_one_of_trivial_class {K : Type u} [Field K]
    (L : InvertibleSheaf P(K)) (hL : LineBundleClass.mk L = 1) :
    Subsingleton (Cohomology L.obj 1) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hL
  let := Fintype.ofFinite ι
  have hm : -(Fintype.card ι : ℤ) < 0 := by
    exact neg_neg_of_pos (by exact_mod_cast Fintype.card_pos)
  have := (Pi.basisFun K ι).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    hm (q := 1) Nat.one_pos
  exact (cohomologyAddEquivOfIso
    (e ≪≫ unitIsoTwistingSheafZero (homogeneousSubmodule K (ι → K))) 1).toEquiv.subsingleton

omit [Nontrivial ι] in
private theorem fiberCohomologyFinrank_one_eq_zero_of_residueField
    (p : PrimeSpectrum R) (L : InvertibleSheaf P(R))
    (hM : Subsingleton (Cohomology
      ((Scheme.Modules.pullback g(R,p.asIdeal.ResidueField)).obj L.obj) 1)) :
    fiberCohomologyFinrank L.obj π(R) 1 (p : Spec (.of R)) = 0 := by
  let K := p.asIdeal.ResidueField
  let : (P(K)).Over (Spec (.of K)) := ⟨π(K)⟩
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  let M := (Scheme.Modules.pullback g(R,K)).obj L.obj
  let : Subsingleton (Cohomology M 1) := hM
  let : CompactSpace (P(K)) := QuasiCompact.compactSpace_of_compactSpace π(K)
  let : QuasiSeparatedSpace (P(K)) := quasiSeparatedSpace_of_quasiSeparated π(K)
  have hg := isPullback_symmetricAlgebraPiBaseChangeMap R K ι ι (Equiv.refl ι)
  have h : fiberCohomologyFinrank M π(K) 1 s = fiberCohomologyFinrank L.obj π(R) 1
      ((Spec.map (CommRingCat.ofHom (algebraMap R K))) s) :=
    hg.fiberCohomologyFinrank_baseChange L.obj 1 s
  have hs : (Spec.map (CommRingCat.ofHom (algebraMap R K))) s = p :=
    Spec.map_algebraMap_residueField_closedPoint p
  exact (congrArg (fiberCohomologyFinrank L.obj π(R) 1) hs.symm).trans
    (h.symm.trans ((fiberCohomologyFinrank_eq_finrank_cohomology M s 1).trans
      (Module.finrank_zero_of_subsingleton (R := K) (M := Cohomology M 1))))

private theorem fiberCohomologyFinrank_one_eq_zero_of_trivial_class
    (p : PrimeSpectrum R) (L : InvertibleSheaf P(R))
    (hL : LineBundleClass.pullback (X := P(p.asIdeal.ResidueField)) (Y := P(R))
      g(R,p.asIdeal.ResidueField) (LineBundleClass.mk L) = 1) :
    fiberCohomologyFinrank L.obj π(R) 1 (p : Spec (.of R)) = 0 := by
  let K := p.asIdeal.ResidueField
  let d : P(K) ⟶ P(R) := g(R,K)
  let M : InvertibleSheaf P(K) := (InvertibleSheaf.pullback d).obj L
  have hM : LineBundleClass.mk M = 1 := (LineBundleClass.pullback_mk d L).symm.trans hL
  exact fiberCohomologyFinrank_one_eq_zero_of_residueField p L
    (cohomology_one_of_trivial_class M hM)

omit [Nontrivial ι] in
private theorem exists_basicOpen_cohomology_one_eq_zero [IsNoetherianRing R]
    (p : PrimeSpectrum R) (L : InvertibleSheaf P(R))
    (hp : fiberCohomologyFinrank L.obj π(R) 1 (p : Spec (.of R)) = 0) :
    ∃ a : R, a ∉ p.asIdeal ∧
      ∀ q : PrimeSpectrum (Localization.Away a),
        fiberCohomologyFinrank ((Scheme.Modules.pullback g(R,Localization.Away a)).obj L.obj)
          π(Localization.Away a) 1 (q : Spec (.of (Localization.Away a))) = 0 := by
  let p₀ : Spec (.of R) := p
  have hflat (x : P(R)) :
      letI := Module.compHom (L.obj.presheaf.stalk x) (π(R).stalkMap x).hom
      Module.Flat ((Spec (.of R)).presheaf.stalk (π(R) x)) (L.obj.presheaf.stalk x) := by
    let := Module.compHom (L.obj.presheaf.stalk x) (π(R).stalkMap x).hom
    let := (π(R).stalkMap x).hom.toAlgebra
    let := IsScalarTower.of_compHom ((Spec (.of R)).presheaf.stalk (π(R) x))
      ((P(R)).presheaf.stalk x) (L.obj.presheaf.stalk x)
    have h := Flat.stalkMap π(R) x
    have : Module.Flat ((Spec (.of R)).presheaf.stalk (π(R) x)) ((P(R)).presheaf.stalk x) :=
      RingHom.flat_algebraMap_iff.mp h
    exact Module.Flat.trans _ ((P(R)).presheaf.stalk x) _
  have hsc := π(R).upperSemicontinuous_fiberCohomologyFinrank L.obj hflat 1
  have hp₁ : p₀ ∈ fiberCohomologyFinrank L.obj π(R) 1 ⁻¹' Set.Iio 1 :=
    -- Membership in this preimage says that the fibre cohomology rank is less than one.
    show fiberCohomologyFinrank L.obj π(R) 1 p₀ < 1 from hp.symm ▸ Nat.one_pos
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    hp₁ (hsc.isOpen_preimage 1)
  refine ⟨a, ha, fun q ↦ ?_⟩
  have H := isPullback_symmetricAlgebraPiBaseChangeMap R (Localization.Away a) ι ι (Equiv.refl ι)
  rw [H.fiberCohomologyFinrank_baseChange L.obj 1 q]
  apply Nat.lt_one_iff.mp
  apply hsub
  rw [← Scheme.Hom.opensRange_localizationAway (R := .of R) a]
  exact ⟨q, rfl⟩

omit [Nontrivial ι] in
private theorem subsingleton_cohomology_one_pullback_of_finrank_eq_zero
    (M : InvertibleSheaf P(R)) (p : PrimeSpectrum R)
    (h : fiberCohomologyFinrank M.obj π(R) 1 p = 0) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst π(R)
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M.obj) 1) := by
  let K := p.asIdeal.ResidueField
  let e := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let : (Limits.pullback π(R) e).Over (Spec (.of K)) := ⟨pullback.snd π(R) e⟩
  let N := (Scheme.Modules.pullback (pullback.fst π(R) e)).obj M.obj
  have : IsProper (pullback π(R) e ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.snd π(R) e))
  have := finite_cohomology_of_isProper K N 1
  exact (Module.finrank_zero_iff (R := K) (M := Cohomology N 1)).mp
    ((fiberCohomologyFinrank_eq_finrank_cohomology_pullback M.obj p 1).symm.trans h)

omit [Nontrivial ι] in
private theorem exists_trivialization_open_of_section_over_residueFiber
    (p : PrimeSpectrum R) (L : InvertibleSheaf P(R)) {Z : Scheme.{u}}
    (d : Z ⟶ P(R)) [IsOpenImmersion d] (j : P(p.asIdeal.ResidueField) ⟶ Z)
    (hj : j ≫ d = g(R,p.asIdeal.ResidueField))
    (s : Γ(((Scheme.Modules.pullback d).obj L.obj), ⊤))
    (hs : Set.range j ⊆ ((Scheme.Modules.pullback d).obj L.obj).nonvanishingLocus s) :
    ∃ U : (Spec (.of R)).Opens, (p : Spec (.of R)) ∈ U ∧
      LineBundleClass.pullback (π(R) ⁻¹ᵁ U).ι (LineBundleClass.mk L) = 1 := by
  let q : Spec (.of R) := p
  apply L.exists_trivialization_open_of_fiber_subset_nonvanishingLocus d s π(R) π(R).isClosedMap q
  have Hg := isPullback_symmetricAlgebraPiBaseChangeMap R p.asIdeal.ResidueField ι ι (Equiv.refl ι)
  have hr : Set.range g(R,p.asIdeal.ResidueField) = π(R) ⁻¹' {q} := by
    rw [Scheme.Pullback.range_fst_of_isPullback Hg]
    exact congrArg (Set.preimage π(R)) (PrimeSpectrum.residueField_comap p)
  rw [← hr]
  rintro _ ⟨y, rfl⟩
  exact ⟨j y, hs ⟨y, rfl⟩, by rw [← Scheme.Hom.comp_apply, hj]⟩

private theorem exists_trivialization_open_of_trivial_residueFiber [IsNoetherianRing R]
    (p : PrimeSpectrum R) (L : InvertibleSheaf P(R))
    (hL : LineBundleClass.pullback (X := P(p.asIdeal.ResidueField)) (Y := P(R))
      g(R,p.asIdeal.ResidueField) (LineBundleClass.mk L) = 1) :
    ∃ U : (Spec (.of R)).Opens, (p : Spec (.of R)) ∈ U ∧
      LineBundleClass.pullback (π(R) ⁻¹ᵁ U).ι (LineBundleClass.mk L) = 1 := by
  obtain ⟨a, ha, hv⟩ := exists_basicOpen_cohomology_one_eq_zero p L
    (fiberCohomologyFinrank_one_eq_zero_of_trivial_class p L hL)
  let A := Localization.Away a
  let K := p.asIdeal.ResidueField
  let : (P(A)).Over (Spec (.of A)) := ⟨π(A)⟩
  let : (P(K)).Over (Spec (.of K)) := ⟨π(K)⟩
  have : Flat (P(A) ↘ Spec (.of A)) := inferInstanceAs (Flat π(A))
  have : IsProper (P(A) ↘ Spec (.of A)) := inferInstanceAs (IsProper π(A))
  have : IsProper (P(K) ↘ Spec (.of K)) := inferInstanceAs (IsProper π(K))
  let b := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let d := g(R,A)
  have H := isPullback_symmetricAlgebraPiBaseChangeMap R A ι ι (Equiv.refl ι)
  have : IsOpenImmersion d := MorphismProperty.of_isPullback H.flip
    (Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of R) a)
  have hunit : IsUnit (algebraMap R K a) :=
    isUnit_iff_ne_zero.mpr (Ideal.algebraMap_residueField_eq_zero.not.mpr ha)
  let ρ : A →+* K := IsLocalization.Away.lift (S := A) a hunit
  let : Algebra A K := ρ.toAlgebra
  let c := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hb : c ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsLocalization.Away.lift_comp a hunit)
  have Hg := isPullback_symmetricAlgebraPiBaseChangeMap R K ι ι (Equiv.refl ι)
  let j := H.lift g(R,K) (π(K) ≫ c) (by rw [Category.assoc, hb, Hg.w])
  have hj : j ≫ d = g(R,K) := H.lift_fst _ _ _
  have Hj : IsPullback j π(K) π(A) c :=
    IsPullback.of_right (by rw [hj, hb]; exact Hg) (H.lift_snd _ _ _) H
  let M := (InvertibleSheaf.pullback d).obj L
  have hM : LineBundleClass.pullback j (LineBundleClass.mk M) = 1 := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hj, hL]
  have hvan (I : Ideal A) [I.IsMaximal] :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst π(A)
        (Spec.map (CommRingCat.ofHom (algebraMap A I.ResidueField))))).obj M.obj) 1) := by
    let q : PrimeSpectrum A := ⟨I, inferInstance⟩
    exact subsingleton_cohomology_one_pullback_of_finrank_eq_zero M q (hv q)
  have := QuasiCompact.compactSpace_of_compactSpace π(A)
  have : IsSeparated (terminal.from P(A)) := by
    rw [← terminal.comp_from π(A)]
    infer_instance
  have hbc := bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    (R := A) M.obj (fun x ↦ M.obj.flat_stalk_over_base A x)
    (finite_cohomology_of_isProper A M.obj) hvan (R' := K) (Y := P(K)) Hj
  obtain ⟨s, hs⟩ := M.exists_section_of_surjective_cohomologyBaseChange Hj.toCommSq hbc.surjective
    (P(K).isField_globalSections_of_isReduced_of_connectedSpace K) hM
  exact exists_trivialization_open_of_section_over_residueFiber p L d j hj s hs

private theorem exists_twist_with_trivial_residueFiber
    (p : PrimeSpectrum R) (a : LineBundleClass P(R)) :
    ∃ (m : ℤ) (L : InvertibleSheaf P(R)),
      LineBundleClass.mk L = a * (projectiveSpaceTwist R ι m)⁻¹ ∧
      LineBundleClass.pullback (X := P(p.asIdeal.ResidueField)) (Y := P(R))
        g(R,p.asIdeal.ResidueField) (LineBundleClass.mk L) = 1 := by
  let K := p.asIdeal.ResidueField
  let := Fintype.ofFinite ι
  have hι : 2 ≤ Module.finrank K (ι → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.one_lt_card
  let a₀ := LineBundleClass.pullback g(R,K) a
  let m := picardTwistEquiv hι (Additive.ofMul a₀)
  have hm : projectiveSpaceTwist K ι m = a₀ := mk_twistingSheaf_picardTwistEquiv hι a₀
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (a * (projectiveSpaceTwist R ι m)⁻¹)
  refine ⟨m, L, hL, ?_⟩
  rw [hL, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    pullback_projectiveSpaceTwist, hm, mul_inv_cancel]

/-- Near every point of a Noetherian affine base, a line-bundle class on split projective
space of positive dimension is a twist. -/
theorem exists_mem_pullback_eq_projectiveSpaceTwist [IsNoetherianRing R]
    (p : PrimeSpectrum R) (a : LineBundleClass P(R)) :
    ∃ (U : (Spec (.of R)).Opens) (m : ℤ), (p : Spec (.of R)) ∈ U ∧
      LineBundleClass.pullback (π(R) ⁻¹ᵁ U).ι a =
        LineBundleClass.pullback (π(R) ⁻¹ᵁ U).ι (projectiveSpaceTwist R ι m) := by
  obtain ⟨m, L, hL, h⟩ := exists_twist_with_trivial_residueFiber p a
  obtain ⟨U, hp, hU⟩ := exists_trivialization_open_of_trivial_residueFiber p L h
  rw [hL, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, mul_inv_eq_one] at hU
  exact ⟨U, m, hp, hU⟩

end

end TauCeti.AlgebraicGeometry
