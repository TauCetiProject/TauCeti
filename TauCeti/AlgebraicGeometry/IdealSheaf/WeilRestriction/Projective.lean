/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Fiber.Vanishing
public import TauCeti.AlgebraicGeometry.IdealSheaf.IncidenceLocus
public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction.Cover
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.SectionZeroLocus
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Closed Weil restrictions for projective families

For a proper flat morphism over a locally Noetherian base with a relatively ample class,
`isWeilRestriction_of_isRelativelyAmple` represents the condition that an arbitrary closed
subscheme contains the whole family after base change. The test schemes are arbitrary.

Over each affine open, a sufficiently high ample twist generates the ideal. Serre vanishing
and cohomology base change give fibrewise vanishing in degree one for the twisting bundle.
Its direct image is therefore finite locally free and commutes with base change. Pairing
the adjoint sections with the dual of this direct image cuts out the desired closed locus.
The local tests glue, so the exponent need not be uniform on the base.

Applying this to a closed family gives `isWeilRestriction_incidenceLocus_of_isRelativelyAmple`.
Two such families agree precisely on the intersection of their two incidence loci.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TauCeti
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- When the direct image is finite locally free and its base change comparisons are monic,
the Weil restriction of a section's zero scheme is cut out by the coefficients of the
adjoint section of the direct image. -/
theorem isWeilRestriction_imageIdealSheaf (f : X ⟶ S) (E : FiniteLocallyFreeSheaf X)
    (F : FiniteLocallyFreeSheaf S) (e : F.obj ≅ (pushforward f).obj E.obj)
    (h : ∀ {T : Scheme.{u}} (b : T ⟶ S),
      Mono ((pushforwardBaseChange (IsPullback.of_hasPullback b f).flip.toCommSq).app E.obj))
    (s : 𝟙_ X.Modules ⟶ E.obj) :
    let r := (pullbackPushforwardAdjunction f).homEquiv _ _ ((pullbackObjUnitIso f).hom ≫ s) ≫ e.inv
    ((λ_ _).inv ≫ r ▷ F.dual.obj ≫ (ihom.ev F.obj).app (𝟙_ S.Modules)).imageIdealSheaf
      |>.IsWeilRestriction f
        ((λ_ _).inv ≫ s ▷ E.dual.obj ≫ (ihom.ev E.obj).app (𝟙_ X.Modules)).imageIdealSheaf := by
  dsimp only
  constructor
  intro T b
  have := h b
  rw [F.evaluation_imageIdealSheaf_le_ker_iff, E.evaluation_imageIdealSheaf_le_ker_iff,
    Functor.map_comp, comp_eq_zero_iff_of_mono]
  exact (IsPullback.of_hasPullback b f).toCommSq.pullback_map_adjunct_section_eq_zero_iff s

/-- If the direct image of a line bundle is finite locally free with monic base change
comparisons, the common zero scheme of any family of sections has a closed Weil restriction. -/
theorem isWeilRestriction_baseIdeal {ι : Type*} (f : X ⟶ S) (L : InvertibleSheaf X)
    (hF : isFiniteLocallyFree S ((pushforward f).obj L.obj))
    (h : ∀ {T : Scheme.{u}} (b : T ⟶ S),
      Mono ((pushforwardBaseChange (IsPullback.of_hasPullback b f).flip.toCommSq).app L.obj))
    (s : ι → Γ(L.obj, ⊤)) :
    ((L.baseIdeal s).weilRestriction f).IsWeilRestriction f (L.baseIdeal s) := by
  let F : FiniteLocallyFreeSheaf S := ⟨_, hF⟩
  have : F.dual.obj.IsQuasicoherent := F.dual.obj.isQuasicoherent_of_isFiniteLocallyFree
    F.dual.property
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let r (i : ι) := (pullbackPushforwardAdjunction f).homEquiv _ _
    ((pullbackObjUnitIso f).hom ≫ L.obj.unitHomEquivTop.symm (s i)) ≫ (Iso.refl F.obj).inv
  let J (i : ι) := ((λ_ _).inv ≫ r i ▷ F.dual.obj ≫
    (ihom.ev F.obj).app (𝟙_ S.Modules)).imageIdealSheaf
  have hJ : (⨆ i, J i).IsWeilRestriction f (L.baseIdeal s) := by
    constructor
    intro T b
    rw [iSup_le_iff, L.baseIdeal_le_iff]
    apply forall_congr'
    intro i
    let t : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm (s i)
    have he := (L.evaluationEquiv_apply (s i)).trans (dualHomUnitEquiv_symm_apply L.obj t)
    rw [L.zeroIdealSheaf_def, he]
    exact (f.isWeilRestriction_imageIdealSheaf E F (Iso.refl F.obj) h
      t).le_ker_iff b
  rw [hJ.weilRestriction_eq]
  exact hJ

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S : Scheme.{u}}

/-- A globally generated ideal after twisting has a closed Weil restriction whenever the
twisting bundle has a finite locally free direct image with monic base change comparisons. -/
theorem isWeilRestriction_of_generatingSections (f : X ⟶ S) (I : X.IdealSheafData)
    (L : InvertibleSheaf X) (σ : (I.sheaf ⊗ L.obj).GeneratingSections)
    (hF : isFiniteLocallyFree S ((pushforward f).obj L.obj))
    (h : ∀ {T : Scheme.{u}} (b : T ⟶ S),
      Mono ((pushforwardBaseChange (IsPullback.of_hasPullback b f).flip.toCommSq).app L.obj)) :
    (I.weilRestriction f).IsWeilRestriction f I := by
  have := σ.epi
  have eq := L.baseIdeal_eq_of_epi_twist I σ.π
  dsimp only at eq
  rw [← eq]
  exact f.isWeilRestriction_baseIdeal L hF h _

variable (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]

private theorem isWeilRestriction_of_isAffine [IsAffine S] (I : X.IdealSheafData)
    (a : LineBundleClass X) (ha : a.IsRelativelyAmple f) :
    (I.weilRestriction f).IsWeilRestriction f I := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have h₁ : ∀ᶠ n : ℕ in Filter.atTop, ∀ s : S, Subsingleton
      (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj (L.objTensorPow n).obj) 1) := by
    filter_upwards [f.eventually_forall_subsingleton_cohomology_fiber_tensor_objTensorPow
      (𝟙_ (FiniteLocallyFreeSheaf X)) ha] with n hn s
    exact (subsingleton_cohomology_congr ((Scheme.Modules.pullback (f.fiberι s)).mapIso
      (λ_ (L.objTensorPow n).obj)) 1).mp (hn s 1 one_pos)
  obtain ⟨n, ⟨σ, _⟩, hn⟩ :=
    ((L.eventually_exists_generatingSections_tensor_tensorPow_of_isAmple ha.isAmple
      I.sheaf).and h₁).exists
  let K : InvertibleSheaf X := L.objTensorPow n
  let U : Unit → S.Opens := fun _ ↦ ⊤
  have hU : ∀ i, IsAffineOpen (U i) := fun _ ↦ isAffineOpen_top S
  have hcov : ⨆ i, U i = ⊤ := by simp [U]
  have hvan : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints K.obj (hU i) 1 :=
    fun _ _ _ ↦ hn _
  have hmono (T : Scheme.{u}) (b : T ⟶ S) :
      Mono ((pushforwardBaseChange (IsPullback.of_hasPullback b f).flip.toCommSq).app K.obj) := by
    have hIso : IsIso ((pushforwardBaseChange
        (IsPullback.of_hasPullback b f).flip.toCommSq).app K.obj) :=
      @Scheme.Hom.isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
        X S f K.obj _ _ K.isFinitePresentation_obj _ U hU
        (fun _ x _ ↦ (L.objTensorPow n).obj.flat_stalk_over_target f x) hvan _ _ _ _ _
        (b.iSup_preimage_eq_top hcov) (IsPullback.of_hasPullback b f).flip
    exact @IsIso.mono_of_iso T.Modules _ _ _ _ hIso
  exact isWeilRestriction_of_generatingSections f I K σ
    (@Scheme.Hom.isFiniteLocallyFree_pushforward_of_subsingletonCohomologyAtChartClosedPoints
      X S f K.obj _ _ K.isFinitePresentation_obj _ U hU hcov
      (fun x ↦ (L.objTensorPow n).obj.flat_stalk_over_target f x) hvan) (hmono _)

/-- For a proper flat family with a relatively ample class over a locally Noetherian base,
the Weil restriction of every closed subscheme is represented by a closed subscheme. -/
theorem isWeilRestriction_of_isRelativelyAmple (I : X.IdealSheafData)
    (a : LineBundleClass X) (ha : a.IsRelativelyAmple f) :
    (I.weilRestriction f).IsWeilRestriction f I := by
  refine isWeilRestriction_of_target_openCover f I S.affineCover
    (fun i ↦ (I.comap (pullback.snd (S.affineCover.f i) f)).weilRestriction
      (pullback.fst (S.affineCover.f i) f)) ?_
  intro i
  let g := S.affineCover.f i
  exact isWeilRestriction_of_isAffine (pullback.fst g f) (I.comap (pullback.snd g f))
    _ (ha.of_isPullback (IsPullback.of_hasPullback g f).flip)

omit [IsProper f] [Flat f] in
/-- For a proper flat closed family in a relatively ample ambient scheme, the incidence
locus represents containment in any other closed family, including on nonreduced test schemes. -/
theorem isWeilRestriction_incidenceLocus_of_isRelativelyAmple (I J : X.IdealSheafData)
    [IsProper (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)]
    (a : LineBundleClass X) (ha : a.IsRelativelyAmple f) :
    (incidenceLocus f I J).IsWeilRestriction (J.subschemeι ≫ f) (I.comap J.subschemeι) := by
  rw [incidenceLocus_eq_weilRestriction]
  exact isWeilRestriction_of_isRelativelyAmple _ _ _ (ha.pullback J.subschemeι)

omit [IsProper f] [Flat f] in
/-- Two proper flat closed families in a relatively ample ambient scheme agree after a base
change exactly when the test map factors through their closed equality locus. -/
theorem equalityLocus_le_ker_iff_of_isRelativelyAmple (I J : X.IdealSheafData)
    [IsProper (I.subschemeι ≫ f)] [Flat (I.subschemeι ≫ f)]
    [IsProper (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)]
    (a : LineBundleClass X) (ha : a.IsRelativelyAmple f) {T : Scheme.{u}} (t : T ⟶ S) :
    equalityLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) = J.comap (pullback.snd t f) :=
  (isWeilRestriction_incidenceLocus_of_isRelativelyAmple f I J a ha).equalityLocus_le_ker_iff
    (isWeilRestriction_incidenceLocus_of_isRelativelyAmple f J I a ha) t

end AlgebraicGeometry.Scheme.IdealSheafData
