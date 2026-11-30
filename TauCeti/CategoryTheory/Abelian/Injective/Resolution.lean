/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.Algebra.Homology.Single.Kernel

/-!
# Injective resolutions: exact functors, comparison maps and short exact extensions

An additive functor `F : C ⥤ D` which preserves homology and injective objects sends an injective
resolution `I` of `Z` to an injective resolution `F.mapInjectiveResolution I` of `F.obj Z`, whose
complex is `F` applied to the complex of `I`. This is the dual of Mathlib's
`CategoryTheory.Functor.mapProjectiveResolution`.

Consequently, choosing injective resolutions commutes with `F` up to homotopy: the functor
`injectiveResolutions C ⋙ F.mapHomotopyCategory _` is naturally isomorphic to
`F ⋙ injectiveResolutions D` (`CategoryTheory.Functor.injectiveResolutionsCompIso`). This is what
makes right derived functors commute with such functors.

A morphism `f : Z ⟶ Y` lifts to a morphism of complexes from any resolution `ι : Z[0] ⟶ K` of `Z`
to an injective resolution `I` of `Y` (`CategoryTheory.InjectiveResolution.descOfQuasiIso`), and
two such lifts agreeing on `Z` are homotopic
(`CategoryTheory.InjectiveResolution.homotopyOfQuasiIso`). The terms of `K` need not be injective.
The constructions follow Mathlib's `CategoryTheory.InjectiveResolution.desc` and
`CategoryTheory.InjectiveResolution.descHomotopy`, whose source is required to be an injective
resolution.

The augmentation of an injective resolution `I` of `Z` is also available as
`CategoryTheory.InjectiveResolution.ι₀ I : Z ⟶ I⁰`, whose source is `Z` itself rather than the
degree `0` object of the single complex on `Z`, so that it composes with morphisms out of `Z`
without unfolding the single complex. Applying an additive functor `H` to `I` gives an augmented
complex `H(Z)[0] ⟶ H(I.cocomplex)` (`CategoryTheory.InjectiveResolution.mapι`), which is a
quasi-isomorphism whenever `H` is exact. For a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I`
injective, an injective resolution `R` of `Q` extends to the injective resolution
`X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `X` (`CategoryTheory.InjectiveResolution.ofShortExact`). A map of such
short exact sequences induces a map of the extended resolutions, the middle map in degree `0` and
the comparison of the resolutions of the quotients in positive degrees
(`CategoryTheory.InjectiveResolution.ofShortExactMap`).
-/

public section

open CategoryTheory Limits

universe v v' u u'

namespace CategoryTheory.InjectiveResolution

section Mapι

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D]

/-- Applying an additive functor `H : C ⥤ D` to an injective resolution `I` of `W` produces the
augmented cochain complex `H(W)[0] ⟶ H(I.cocomplex)`. When `H` is exact (`H.PreservesHomology`),
this augmentation is a quasi-isomorphism. -/
@[expose]
noncomputable def mapι {W : C} (I : InjectiveResolution W) (H : C ⥤ D) [H.Additive] :
    (CochainComplex.single₀ D).obj (H.obj W) ⟶ (H.mapHomologicalComplex _).obj I.cocomplex :=
  (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℕ) 0).inv.app W ≫
    (H.mapHomologicalComplex _).map I.ι

instance [CategoryWithHomology D] {W : C} (I : InjectiveResolution W) (H : C ⥤ D)
    [H.Additive] [H.PreservesHomology] :
    QuasiIso (I.mapι H) := by
  dsimp only [mapι]
  infer_instance

/-- In degree zero, `I.mapι H` is `H` applied to the augmentation `I.ι.f 0`. -/
@[simp]
lemma mapι_f_zero {W : C} (I : InjectiveResolution W) (H : C ⥤ D) [H.Additive] :
    (I.mapι H).f 0 = H.map (I.ι.f 0) := by
  simp [mapι]

/-- `InjectiveResolution.mapι` commutes with chain maps lifting a morphism `f : W ⟶ W'`. -/
@[reassoc]
lemma mapι_naturality {W W' : C} (f : W ⟶ W') (I : InjectiveResolution W)
    (J : InjectiveResolution W') (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) (H : C ⥤ D) [H.Additive] :
    I.mapι H ≫ (H.mapHomologicalComplex _).map φ =
      (CochainComplex.single₀ D).map (H.map f) ≫ J.mapι H := by
  dsimp only [mapι]
  rw [Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp]
  exact ((HomologicalComplex.singleMapHomologicalComplex H
    (ComplexShape.up ℕ) 0).inv.naturality_assoc f _).symm

end Mapι

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Functor

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D] [CategoryWithHomology D]

/-- An additive functor `F` which preserves homology and sends injective objects to injective
objects sends an injective resolution of `Z` to an injective resolution of `F.obj Z`.

The body is exposed so that the complex of the image is definitionally `F` applied to the complex
of `I`, as `injectiveResolutionsCompIso` requires. -/
@[expose, simps cocomplex]
noncomputable def mapInjectiveResolution (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [F.PreservesHomology] {Z : C} (I : InjectiveResolution Z) :
    InjectiveResolution (F.obj Z) where
  cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
  injective n := PreservesInjectiveObjects.injective_obj (I.injective n)
  ι := I.mapι F
  quasiIso := inferInstance

/-- In degree zero, the coaugmentation of `F.mapInjectiveResolution I` is `F` applied to that
of `I`. -/
@[simp]
lemma mapInjectiveResolution_ι_f_zero (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [F.PreservesHomology] {Z : C} (I : InjectiveResolution Z) :
    (F.mapInjectiveResolution I).ι.f 0 = F.map (I.ι.f 0) :=
  I.mapι_f_zero F

end

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects] [F.PreservesHomology]

/-- Choosing injective resolutions commutes, up to homotopy, with an additive functor preserving
homology and injective objects: `F` applied to the chosen resolution of `X` is homotopy
equivalent to the chosen resolution of `F.obj X`, naturally in `X`. -/
noncomputable def injectiveResolutionsCompIso :
    injectiveResolutions C ⋙ F.mapHomotopyCategory _ ≅ F ⋙ injectiveResolutions D :=
  NatIso.ofComponents
    -- `F.mapHomotopyCategory` sends the class of a complex to the class of its image under `F`
    (fun X ↦ (F.mapInjectiveResolution (injectiveResolution X)).iso.symm)
    (fun {X Y} f ↦ by
      -- `(injectiveResolutions C).map f` is the class of `desc f`, and `F.mapHomotopyCategory`
      -- sends it to the class of `F` applied to `desc f`, a lift of `F.map f`
      exact (InjectiveResolution.iso_inv_naturality (F.map f)
        (F.mapInjectiveResolution (injectiveResolution X))
        (F.mapInjectiveResolution (injectiveResolution Y))
        ((F.mapHomologicalComplex _).map (InjectiveResolution.desc f _ _))
        (by
          rw [mapInjectiveResolution_ι_f_zero, mapInjectiveResolution_ι_f_zero,
            mapHomologicalComplex_map_f]
          -- `F.map_comp` is applied by unification: the source of `I.ι.f 0` is `X` only up to
          -- unfolding `CochainComplex.single₀`
          exact (F.map_comp _ _).symm.trans
            ((congrArg F.map (InjectiveResolution.desc_commutes_zero f _ _)).trans
              (F.map_comp _ _)))).symm)

/-- The comparison `injectiveResolutionsCompIso` at `X` is the homotopy equivalence between `F`
applied to the chosen resolution of `X` and the chosen resolution of `F.obj X`. -/
@[simp]
lemma injectiveResolutionsCompIso_hom_app (X : C) :
    (F.injectiveResolutionsCompIso).hom.app X =
      (F.mapInjectiveResolution (injectiveResolution X)).iso.inv :=
  (rfl)

/-- The injective-resolution comparison agrees with transport to any chosen resolution. -/
theorem injectiveResolutionsCompIso_hom_app_comp_iso_hom {X : C} (I : InjectiveResolution X) :
    F.injectiveResolutionsCompIso.hom.app X ≫ (F.mapInjectiveResolution I).iso.hom =
      (F.mapHomotopyCategory (ComplexShape.up ℕ)).map I.iso.hom := by
  rw [Functor.injectiveResolutionsCompIso_hom_app]
  erw [← cancel_epi (F.mapInjectiveResolution (injectiveResolution X)).iso.hom,
    Iso.hom_inv_id_assoc]
  have t := InjectiveResolution.iso_hom_naturality (𝟙 (F.obj X))
    (F.mapInjectiveResolution (injectiveResolution X)) (F.mapInjectiveResolution I)
    ((F.mapHomologicalComplex _).map
      (InjectiveResolution.homotopyEquiv (injectiveResolution X) I).hom) (by
        rw [Functor.mapInjectiveResolution_ι_f_zero,
          Functor.mapInjectiveResolution_ι_f_zero, Functor.mapHomologicalComplex_map_f]
        exact (F.map_comp _ _).symm.trans
          ((congrArg F.map (InjectiveResolution.desc_commutes_zero (𝟙 X) I
            (injectiveResolution X))).trans ((F.map_comp _ _).trans (by
            exact congrArg (· ≫ F.map (I.ι.f 0)) (F.map_id X)))))
  -- The quotient lift evaluates the chosen resolution map on its homotopy class.
  dsimp only [InjectiveResolution.iso, Functor.mapHomotopyCategory]
  erw [Quotient.lift_map_functor_map]
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at t
  exact t

end CategoryTheory.Functor

noncomputable section

namespace CategoryTheory.InjectiveResolution

open CochainComplex HomologicalComplex

section Augmentation

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {Z : C} (I : InjectiveResolution Z)

/-- The augmentation `Z ⟶ I⁰` of an injective resolution, with source `Z` itself rather than the
degree `0` object of the single complex on `Z`, as for `I.ι.f 0`. -/
def ι₀ : Z ⟶ I.cocomplex.X 0 :=
  (fromSingle₀Equiv _ _ I.ι).val

/-- The augmentation `Z ⟶ I⁰` composed with the differential `I⁰ ⟶ I¹` vanishes. -/
@[reassoc (attr := simp)]
lemma ι₀_comp_d : I.ι₀ ≫ I.cocomplex.d 0 1 = 0 :=
  (fromSingle₀Equiv _ _ I.ι).property

/-- The degree `0` component of the augmentation `I.ι` is `I.ι₀`. -/
lemma ι_f_zero : I.ι.f 0 = I.ι₀ :=
  (rfl)

/-- `I.ι₀` is the morphism `Z ⟶ I⁰` corresponding to the augmentation `I.ι` of `I`. -/
@[simp]
lemma fromSingle₀Equiv_ι : fromSingle₀Equiv _ _ I.ι = ⟨I.ι₀, I.ι₀_comp_d⟩ :=
  (rfl)

/-- The augmentation `Z ⟶ I⁰` of an injective resolution is a monomorphism. -/
-- `I.ι₀` is `I.ι.f 0` by unfolding `fromSingle₀Equiv`, and the source `((single₀ C).obj Z).X 0`
-- of `I.ι.f 0` is `Z` by unfolding `single₀`, so Mathlib's instance for `I.ι.f 0` applies
instance : Mono I.ι₀ := inferInstanceAs (Mono (I.ι.f 0))

end Augmentation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An injective resolution `Z ⟶ I⁰ ⟶ I¹` is exact at `I⁰`. -/
-- Mathlib's `exact₀` is stated for `I.ι.f 0`, whose source `((single₀ C).obj Z).X 0` is `Z` by
-- unfolding `single₀`; `I.ι₀` is `I.ι.f 0` by unfolding `fromSingle₀Equiv`
lemma exact_ι₀ {Z : C} (I : InjectiveResolution Z) :
    (ShortComplex.mk _ _ I.ι₀_comp_d).Exact :=
  I.exact₀

/-- The comparison `desc f I J` of injective resolutions lifts `f` along the augmentations. -/
@[reassoc (attr := simp)]
lemma ι₀_comp_desc_f_zero {Y Z : C} (f : Z ⟶ Y)
    (I : InjectiveResolution Y) (J : InjectiveResolution Z) :
    J.ι₀ ≫ (desc f I J).f 0 = f ≫ I.ι₀ := by
  rw [← J.ι_f_zero, desc_commutes_zero, I.ι_f_zero]

section ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
  (R : InjectiveResolution S.X₃)

/-- For a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, the injective resolution
`X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `X` obtained from an injective resolution `R` of `Q`.

The body is exposed so that the degree `0` object of the complex is definitionally `I`, as the
statement of `ofShortExact_ι₀` requires. -/
@[expose]
def ofShortExact : InjectiveResolution S.X₁ where
  cocomplex := R.cocomplex.augment (S.g ≫ R.ι₀) (by simp)
  injective n := by cases n <;> dsimp <;> infer_instance
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨S.f, (S.zero_assoc _).trans zero_comp⟩
  quasiIso := ⟨fun n => by
    rcases n with _ | _ | n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono
            ({ τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := R.ι₀ } :
              S ⟶ ShortComplex.mk S.f (S.g ≫ R.ι₀) (by simp))).1 hS.exact, hS.mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            dsimp
            simp only [Category.id_comp]
            -- `S.X₂` is the degree `0` object of the augmented complex only up to unfolding
            -- `augment`, so `simp` can neither cancel `𝟙 S.X₂` nor rewrite the component
            exact ((Category.comp_id _).trans (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := R.cocomplex.augment (S.g ≫ R.ι₀) (by simp)) S.f _)).symm)
          (by simp)
      -- the differentials into and out of degree `0` vanish, between objects which are those of
      -- the short complexes only up to unfolding `single₀` and `augment`
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
      have : Epi S.g := hS.epi_g
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
        ({ τ₁ := S.g, τ₂ := 𝟙 _, τ₃ := 𝟙 _ } :
          ShortComplex.mk (S.g ≫ R.ι₀) (R.cocomplex.d 0 1) (by simp) ⟶
            ShortComplex.mk R.ι₀ (R.cocomplex.d 0 1) R.ι₀_comp_d)).2 R.exact_ι₀
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
      exact R.exact_succ n⟩

/-- The complex of `R.ofShortExact hS` is that of `R`, augmented by `S.g ≫ R.ι₀ : I ⟶ R⁰`. -/
@[simp]
lemma ofShortExact_cocomplex :
    (R.ofShortExact hS).cocomplex = R.cocomplex.augment (S.g ≫ R.ι₀) (by simp) :=
  (rfl)

/-- The augmentation `X ⟶ I` of `R.ofShortExact hS` is `S.f`. -/
@[simp]
lemma ofShortExact_ι₀ : (R.ofShortExact hS).ι₀ = S.f :=
  congrArg Subtype.val ((fromSingle₀Equiv _ _).apply_symm_apply _)

/-- The differential `I ⟶ R⁰` of `R.ofShortExact hS` is `S.g ≫ R.ι₀`. -/
@[simp]
lemma ofShortExact_cocomplex_d_zero_one : (R.ofShortExact hS).cocomplex.d 0 1 = S.g ≫ R.ι₀ :=
  (rfl)

/-- In positive degrees, the differentials of `R.ofShortExact hS` are those of `R`. -/
@[simp]
lemma ofShortExact_cocomplex_d_succ_succ (i j : ℕ) :
    (R.ofShortExact hS).cocomplex.d (i + 1) (j + 1) = R.cocomplex.d i j :=
  (rfl)

variable {T : ShortComplex C} (hT : T.ShortExact) [Injective T.X₂] (φ : S ⟶ T)
  (Q : InjectiveResolution T.X₃)

/-- The comparison `R.ofShortExact hS ⟶ Q.ofShortExact hT` of extended injective resolutions
induced by a map `φ : S ⟶ T` of short exact sequences with injective middle terms. It is the
middle map `φ.τ₂` in degree `0` and the comparison `desc φ.τ₃ Q R` of the resolutions of the
quotients in positive degrees. -/
def ofShortExactMap : (R.ofShortExact hS).cocomplex ⟶ (Q.ofShortExact hT).cocomplex where
  f
    | 0 => φ.τ₂
    | n + 1 => (desc φ.τ₃ Q R).f n
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    cases i with
    | zero =>
      have h : φ.τ₂ ≫ T.g ≫ Q.ι₀ = (S.g ≫ R.ι₀) ≫ (desc φ.τ₃ Q R).f 0 := by
        rw [← Category.assoc, φ.comm₂₃, Category.assoc, Category.assoc, ι₀_comp_desc_f_zero]
      -- The match defining the components reduces on the literals `0` and `1`. The goal still
      -- composes through the degree `0` and `1` objects of the augmented complexes, which are
      -- `I` and `R⁰` only up to unfolding `augment`, so `h` is applied by unification.
      dsimp only
      rw [ofShortExact_cocomplex_d_zero_one, ofShortExact_cocomplex_d_zero_one]
      exact h
    | succ n =>
      rw [ofShortExact_cocomplex_d_succ_succ, ofShortExact_cocomplex_d_succ_succ]
      exact (desc φ.τ₃ Q R).comm n (n + 1)

/-- The degree `0` component of `R.ofShortExactMap hS hT φ Q` is the middle map `φ.τ₂`. -/
@[simp]
lemma ofShortExactMap_f_zero : (R.ofShortExactMap hS hT φ Q).f 0 = φ.τ₂ :=
  (rfl)

/-- In degree `n + 1`, `R.ofShortExactMap hS hT φ Q` is the comparison of the resolutions of the
quotients in degree `n`. -/
@[simp]
lemma ofShortExactMap_f_succ (n : ℕ) :
    (R.ofShortExactMap hS hT φ Q).f (n + 1) = (desc φ.τ₃ Q R).f n :=
  (rfl)

/-- `R.ofShortExactMap hS hT φ Q` is compatible with the augmentations: it lifts `φ.τ₁`. -/
@[reassoc]
lemma ofShortExact_ι₀_comp_ofShortExactMap_f_zero :
    (R.ofShortExact hS).ι₀ ≫ (R.ofShortExactMap hS hT φ Q).f 0 =
      φ.τ₁ ≫ (Q.ofShortExact hT).ι₀ := by
  rw [ofShortExactMap_f_zero, ofShortExact_ι₀, ofShortExact_ι₀]
  exact φ.comm₁₂.symm

/-- `R.ofShortExactMap hS hT φ Q` is compatible with the augmentations `ι`: it lifts `φ.τ₁`. This
is the form of the compatibility hypothesis `comm` of `isoRightDerivedObj_inv_naturality` and of
the conclusion of `desc_commutes_zero`. -/
-- `I.ι.f 0` is `I.ι₀` by unfolding `fromSingle₀Equiv`, and the source `((single₀ C).obj Z).X 0`
-- of `I.ι.f 0` is `Z` by unfolding `single₀`, so the `ι₀` form of the law has this type
@[reassoc]
lemma ofShortExact_ι_f_zero_comp_ofShortExactMap_f_zero :
    (R.ofShortExact hS).ι.f 0 ≫ (R.ofShortExactMap hS hT φ Q).f 0 =
      φ.τ₁ ≫ (Q.ofShortExact hT).ι.f 0 :=
  R.ofShortExact_ι₀_comp_ofShortExactMap_f_zero hS hT φ Q

/-- The augmentations `ι` of the extended resolutions intertwine `R.ofShortExactMap hS hT φ Q` and
`φ.τ₁`, as `desc_commutes` does for `desc`. -/
@[reassoc (attr := simp)]
lemma ofShortExact_ι_comp_ofShortExactMap :
    (R.ofShortExact hS).ι ≫ R.ofShortExactMap hS hT φ Q =
      (single₀ C).map φ.τ₁ ≫ (Q.ofShortExact hT).ι := by
  ext
  simpa using R.ofShortExact_ι_f_zero_comp_ofShortExactMap_f_zero hS hT φ Q

end ShortExact

section Desc

variable {Y Z : C} {K : CochainComplex C ℕ} (f : Z ⟶ Y) (I : InjectiveResolution Y)
  (ι : (single₀ C).obj Z ⟶ K) [QuasiIso ι]

/-- The degree `0` component of `descOfQuasiIso`. -/
private def descOfQuasiIsoFZero : K.X 0 ⟶ I.cocomplex.X 0 :=
  Injective.factorThru (((single₀ C).map f).f 0 ≫ I.ι.f 0) (ι.f 0)

private lemma ι_f_zero_descOfQuasiIsoFZero :
    ι.f 0 ≫ descOfQuasiIsoFZero f I ι = ((single₀ C).map f).f 0 ≫ I.ι.f 0 :=
  Injective.comp_factorThru _ _

/-- The degree `1` component of `descOfQuasiIso`. -/
private def descOfQuasiIsoFOne : K.X 1 ⟶ I.cocomplex.X 1 :=
  (exact_f_zero_of_quasiIsoAt ι).descToInjective
    (descOfQuasiIsoFZero f I ι ≫ I.cocomplex.d 0 1)
    (by rw [reassoc_of% (ι_f_zero_descOfQuasiIsoFZero f I ι), I.ι_f_zero_comp_complex_d,
      comp_zero])

private lemma d_descOfQuasiIsoFOne :
    K.d 0 1 ≫ descOfQuasiIsoFOne f I ι = descOfQuasiIsoFZero f I ι ≫ I.cocomplex.d 0 1 :=
  (exact_f_zero_of_quasiIsoAt ι).comp_descToInjective _ _

/-- **Lifting to an injective resolution.** A morphism `f : Z ⟶ Y` lifts to a morphism of
complexes from any resolution `ι : Z[0] ⟶ K` of `Z` to an injective resolution `I` of `Y`
(`CategoryTheory.InjectiveResolution.ι_comp_descOfQuasiIso`). The terms of `K` need not be
injective. -/
def descOfQuasiIso : K ⟶ I.cocomplex :=
  mkHom _ _ (descOfQuasiIsoFZero f I ι) (descOfQuasiIsoFOne f I ι)
    (d_descOfQuasiIsoFOne f I ι).symm fun n ⟨_, g', w⟩ ↦
      ⟨(exact_succ_of_quasiIsoAt ι n).descToInjective (g' ≫ I.cocomplex.d (n + 1) (n + 2))
          (by simp [← reassoc_of% w]),
        ((exact_succ_of_quasiIsoAt ι n).comp_descToInjective _ _).symm⟩

/-- The lift `descOfQuasiIso f I ι` is compatible with `f` and the two resolutions. -/
@[reassoc (attr := simp)]
lemma ι_comp_descOfQuasiIso : ι ≫ descOfQuasiIso f I ι = (single₀ C).map f ≫ I.ι := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rcases n with _ | n
  · simpa [descOfQuasiIso] using ι_f_zero_descOfQuasiIsoFZero f I ι
  · exact (isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _

end Desc

section Homotopy

variable {Y : C} {K : CochainComplex C ℕ} {I : InjectiveResolution Y} {Z : C}
  (ι : (single₀ C).obj Z ⟶ K) [QuasiIso ι]

/-- The degree `0` component of `homotopyZeroOfQuasiIso`. -/
private def homotopyZeroOfQuasiIsoZero (g : K ⟶ I.cocomplex) (hg : ι ≫ g = 0) :
    K.X 1 ⟶ I.cocomplex.X 0 :=
  (exact_f_zero_of_quasiIsoAt ι).descToInjective (g.f 0) congr($(hg).f 0)

private lemma d_homotopyZeroOfQuasiIsoZero (g : K ⟶ I.cocomplex) (hg : ι ≫ g = 0) :
    K.d 0 1 ≫ homotopyZeroOfQuasiIsoZero ι g hg = g.f 0 :=
  (exact_f_zero_of_quasiIsoAt ι).comp_descToInjective _ _

/-- A morphism from a resolution of `Z` to an injective resolution, which vanishes on `Z`, is
homotopic to zero. -/
private def homotopyZeroOfQuasiIso (g : K ⟶ I.cocomplex) (hg : ι ≫ g = 0) : Homotopy g 0 :=
  Homotopy.mkCoinductive _ (homotopyZeroOfQuasiIsoZero ι g hg)
    (d_homotopyZeroOfQuasiIsoZero ι g hg).symm
    ((exact_succ_of_quasiIsoAt ι 0).descToInjective
      (g.f 1 - homotopyZeroOfQuasiIsoZero ι g hg ≫ I.cocomplex.d 0 1)
      (by simp [← reassoc_of% d_homotopyZeroOfQuasiIsoZero ι g hg, ← g.comm]))
    (by
      rw [(exact_succ_of_quasiIsoAt ι 0).comp_descToInjective]
      abel)
    fun n ⟨h, h', w⟩ ↦
      ⟨(exact_succ_of_quasiIsoAt ι (n + 1)).descToInjective
          (g.f (n + 2) - h' ≫ I.cocomplex.d (n + 1) (n + 2))
          (by simp [← g.comm, w]),
        by
          rw [(exact_succ_of_quasiIsoAt ι (n + 1)).comp_descToInjective]
          abel⟩

/-- **Lifts to an injective resolution are unique up to homotopy.** Two morphisms from a
resolution `ι : Z[0] ⟶ K` of `Z` to an injective resolution which agree on `Z` are homotopic. -/
def homotopyOfQuasiIso (g h : K ⟶ I.cocomplex) (hgh : ι ≫ g = ι ≫ h) : Homotopy g h :=
  Homotopy.equivSubZero.symm
    (homotopyZeroOfQuasiIso ι (g - h) (by rw [Preadditive.comp_sub, hgh, sub_self]))

end Homotopy

end CategoryTheory.InjectiveResolution

end
