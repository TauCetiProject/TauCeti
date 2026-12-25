/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.CategoryTheory.Abelian.AcyclicResolution
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Acyclic objects for right derived functors

An object is acyclic for `F` if its positive right derived images vanish. These
objects are closed under finite products and cokernels of monomorphisms between
them. If `F` is left exact, a resolution by such objects computes `RⁿF`.
If `F` also preserves injectives, it carries an injective resolution of an acyclic
object to an injective resolution. This compares acyclicity for `G` after `F`
with acyclicity for `F ⋙ G`.

If `F` and `G` are left exact and `F` sends injective objects to `G`-acyclic objects, then
`Rⁿ (F ⋙ G) A ≅ Rⁿ G (F A)` for every `F`-acyclic object `A`
(`Functor.rightDerivedCompObjIsoOfRightAcyclic`).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C]

namespace Functor

variable (F : C ⥤ D) [F.Additive]

/-- The objects whose positive right derived images under `F` vanish. -/
def rightAcyclic : ObjectProperty C :=
  fun A ↦ ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj A)

/-- Acyclicity is vanishing of every positive right derived image. -/
theorem rightAcyclic_iff (A : C) :
    F.rightAcyclic A ↔ ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj A) :=
  Iff.rfl

instance : F.rightAcyclic.IsClosedUnderIsomorphisms where
  of_iso e hA q := (hA q).of_iso ((F.rightDerived (q + 1)).mapIso e.symm)

instance : F.rightAcyclic.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J := by
    refine ⟨?_⟩
    rintro A ⟨h⟩ q
    let G := F.rightDerived (q + 1)
    let P : ObjectProperty C := ObjectProperty.inverseImage (IsZero (C := D)) G
    have : P.IsClosedUnderFiniteProducts := inferInstance
    exact P.prop_of_isLimit h.isLimit fun j ↦ h.prop_diag_obj j q

/-- Injective objects are acyclic for every additive functor. -/
theorem rightAcyclic_of_injective (A : C) [Injective A] : F.rightAcyclic A :=
  fun q ↦ F.isZero_rightDerived_obj_injective_succ q A

end Functor

/-- Mapping an injective resolution of an `F`-acyclic object by `F` gives an exact complex
in every positive degree. -/
theorem InjectiveResolution.exactAt_map_of_rightAcyclic {A : C} (I : InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (hA : F.rightAcyclic A) (q : ℕ) :
    ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).ExactAt (q + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    ((I.isoRightDerivedObj F (q + 1)).isZero_iff.1 (hA q))

namespace ShortComplex.ShortExact

variable {F : C ⥤ D} [F.Additive] {S : ShortComplex C} (hS : S.ShortExact)

include hS in
/-- The cokernel of a monomorphism between `F`-acyclic objects is `F`-acyclic. -/
theorem rightAcyclic_X₃ (h₁ : F.rightAcyclic S.X₁) (h₂ : F.rightAcyclic S.X₂) :
    F.rightAcyclic S.X₃ := by
  intro q
  exact (F.rightDerived_exact₃ hS (q + 1) (q + 2) rfl).isZero_X₂_iff.2
    ⟨(h₂ q).eq_of_src _ _, (h₁ (q + 1)).eq_of_tgt _ _⟩

include hS in
/-- A left exact functor preserves a short exact sequence whose first term is acyclic. -/
theorem map_of_rightAcyclic [PreservesFiniteLimits F] (h₁ : F.rightAcyclic S.X₁) :
    (S.map F).ShortExact := by
  have := hS.mono_f
  have hepi : Epi ((F.rightDerived 0).map S.g) :=
    (F.rightDerived_exact₃ hS 0 1 rfl).epi_f ((h₁ 0).eq_of_tgt _ _)
  have : Epi (F.map S.g) := by
    rw [← NatIso.naturality_1 F.rightDerivedZeroIsoSelf S.g]
    infer_instance
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance)
    (inferInstance : Mono (F.map S.f)) (inferInstance : Epi (F.map S.g))

end ShortComplex.ShortExact

namespace Functor

/-- A left exact functor's right derived images are computed by any acyclic resolution.
This specializes `Functor.rightDerivedObjIsoOfResolution` to the property `F.rightAcyclic`. -/
def rightDerivedObjIsoOfAcyclicResolution (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A : C} {K : CochainComplex C ℕ} (ι : (CochainComplex.single₀ C).obj A ⟶ K)
    [QuasiIso ι] (hK : ∀ n, F.rightAcyclic (K.X n)) (q : ℕ) :
    (F.rightDerived q).obj A ≅ ((F.mapHomologicalComplex _).obj K).homology q :=
  F.rightDerivedObjIsoOfResolution F.rightAcyclic
    (fun A _ ↦ F.rightAcyclic_of_injective A)
    (fun _ hS ↦ hS.rightAcyclic_X₃) (fun _ hS h₁ _ ↦ hS.map_of_rightAcyclic h₁) ι hK q

/-- The acyclic-resolution comparison agrees with the injective-resolution comparison after
applying homology to a map of resolutions. -/
@[reassoc]
theorem rightDerivedObjIsoOfAcyclicResolution_hom_comp_homologyMap
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A : C} {K : CochainComplex C ℕ} (ι : (CochainComplex.single₀ C).obj A ⟶ K)
    [QuasiIso ι] (hK : ∀ n, F.rightAcyclic (K.X n)) (q : ℕ) (I : InjectiveResolution A)
    (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    (F.rightDerivedObjIsoOfAcyclicResolution ι hK q).hom ≫
      (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ q).map φ =
        (I.isoRightDerivedObj F q).hom :=
  F.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ ι hK q I φ hφ

/-- The acyclic-resolution comparison is natural in a map of augmented resolutions. -/
@[reassoc]
theorem rightDerivedObjIsoOfAcyclicResolution_hom_naturality
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} {K L : CochainComplex C ℕ} (ι : (CochainComplex.single₀ C).obj A ⟶ K)
    [QuasiIso ι] (hK : ∀ n, F.rightAcyclic (K.X n))
    (κ : (CochainComplex.single₀ C).obj B ⟶ L) [QuasiIso κ]
    (hL : ∀ n, F.rightAcyclic (L.X n)) (f : A ⟶ B) (φ : K ⟶ L)
    (hφ : ι ≫ φ = (CochainComplex.single₀ C).map f ≫ κ) (q : ℕ) :
    (F.rightDerived q).map f ≫ (F.rightDerivedObjIsoOfAcyclicResolution κ hL q).hom =
      (F.rightDerivedObjIsoOfAcyclicResolution ι hK q).hom ≫
        (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ q).map φ :=
  F.rightDerivedObjIsoOfResolution_hom_naturality _ _ _ _ ι hK κ hL f φ hφ q

/-- A left exact additive functor sends an injective resolution of an acyclic object to a
resolution of its image. -/
theorem quasiIso_mapResolutionι_of_rightAcyclic (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {A : C} (I : InjectiveResolution A) (hA : F.rightAcyclic A) :
    QuasiIso (F.mapResolutionι I) :=
  ⟨fun n ↦ by
    rw [Functor.mapResolutionι_def]
    cases n with
    | zero =>
      exact (CochainComplex.quasiIsoAt_zero_singleMap_comp_iff_exact_and_mono F I.ι).2
        ⟨I.exact₀.map_of_mono_of_preservesKernel F inferInstance inferInstance, inferInstance⟩
    | succ n =>
      exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2
        (I.exactAt_map_of_rightAcyclic F hA n)⟩

/-- A left exact additive functor preserving injective objects sends an injective resolution
of an acyclic object to an injective resolution. The complex is `F` applied to the given
resolution, as in `Functor.mapInjectiveResolution`. -/
def mapInjectiveResolutionOfRightAcyclic (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [PreservesFiniteLimits F] {A : C}
    (I : InjectiveResolution A) (hA : F.rightAcyclic A) : InjectiveResolution (F.obj A) where
  cocomplex := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := F.injective_obj_of_injective (I.injective n)
  ι := F.mapResolutionι I
  quasiIso := F.quasiIso_mapResolutionι_of_rightAcyclic I hA

/-- The cochain complex of the acyclic image resolution is the mapped cochain complex. -/
@[simp]
theorem mapInjectiveResolutionOfRightAcyclic_cocomplex (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [PreservesFiniteLimits F] {A : C}
    (I : InjectiveResolution A) (hA : F.rightAcyclic A) :
    (F.mapInjectiveResolutionOfRightAcyclic I hA).cocomplex =
      (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
  (rfl)

/-- In degree zero, the coaugmentation is the image of the original coaugmentation
after identifying its target with degree zero of the mapped complex. -/
@[reassoc]
theorem mapInjectiveResolutionOfRightAcyclic_ι_f_zero (F : C ⥤ D) [F.Additive]
    [F.PreservesInjectiveObjects] [PreservesFiniteLimits F] {A : C}
    (I : InjectiveResolution A) (hA : F.rightAcyclic A) :
    (F.mapInjectiveResolutionOfRightAcyclic I hA).ι.f 0 ≫
      eqToHom (congrArg (fun K : CochainComplex D ℕ ↦ K.X 0)
        (F.mapInjectiveResolutionOfRightAcyclic_cocomplex I hA)) = F.map (I.ι.f 0) := by
  -- The cocomplex equation is reflexive, so the degree-zero transport is the identity.
  exact (Category.comp_id _).trans (F.mapResolutionι_f_zero I)

/-- If `A` is acyclic for `F` and `F ⋙ G`, then `F.obj A` is acyclic for `G` when `F` is
left exact and preserves injectives. -/
theorem rightAcyclic_obj_of_comp {E : Type*} [Category* E] [Abelian E] [EnoughInjectives D]
    (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects] [PreservesFiniteLimits F]
    (G : D ⥤ E) [G.Additive] {A : C} (hA : F.rightAcyclic A)
    (hFG : (F ⋙ G).rightAcyclic A) : G.rightAcyclic (F.obj A) := by
  intro q
  let I := injectiveResolution A
  let J := F.mapInjectiveResolutionOfRightAcyclic I hA
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)
  exact (hFG q).of_iso (J.isoRightDerivedObj G (q + 1) ≪≫
    HomologicalComplex.homologyMapIso (e.app I.cocomplex) (q + 1) ≪≫
    (I.isoRightDerivedObj (F ⋙ G) (q + 1)).symm)

section Comp

variable {E : Type*} [Category* E] [Abelian E] [EnoughInjectives D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
  (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))

/-- Let `F` and `G` be left exact, and suppose that `F` sends injective objects to `G`-acyclic
objects. If `A` is acyclic for `F`, then the right derived functors of `F ⋙ G` at `A` are those of
`G` at `F.obj A`. The isomorphism is computed on injective resolutions by
`rightDerivedCompObjIsoOfRightAcyclic_hom_comp_isoRightDerivedObj_hom`. -/
def rightDerivedCompObjIsoOfRightAcyclic {A : C} (hA : F.rightAcyclic A) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj A ≅ (G.rightDerived n).obj (F.obj A) :=
  let I := injectiveResolution A
  have := F.quasiIso_mapResolutionι_of_rightAcyclic I hA
  I.isoRightDerivedObj (F ⋙ G) n ≪≫
    (HomologicalComplex.homologyMapIso ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (F ⋙ G)) (.up ℕ)).app I.cocomplex) n).symm ≪≫
    (G.rightDerivedObjIsoOfAcyclicResolution (F.mapResolutionι I)
      (fun m ↦ hFG _ (I.injective m)) n).symm

/-- The isomorphism `Rⁿ (F ⋙ G) A ≅ Rⁿ G (F A)` on injective resolutions `I` of `A` and `J` of
`F A`: for a map `φ : F I ⟶ J` under `F A`, it is the map induced by `G φ` on the cohomology of
`G (F I)` and `G J`. -/
@[reassoc]
theorem rightDerivedCompObjIsoOfRightAcyclic_hom_comp_isoRightDerivedObj_hom {A : C}
    (hA : F.rightAcyclic A) (n : ℕ) (I : InjectiveResolution A)
    (J : InjectiveResolution (F.obj A))
    (φ : (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hφ : F.mapResolutionι I ≫ φ = J.ι) :
    (F.rightDerivedCompObjIsoOfRightAcyclic G hFG hA n).hom ≫ (J.isoRightDerivedObj G n).hom =
      (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (F ⋙ G)) (.up ℕ)).inv.app I.cocomplex) n ≫
        (G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ := by
  let I₀ := injectiveResolution A
  have := F.quasiIso_mapResolutionι_of_rightAcyclic I₀ hA
  -- Compare the chosen resolution `I₀` with `I`.
  let ψ : I₀.cocomplex ⟶ I.cocomplex := InjectiveResolution.desc (𝟙 A) I I₀
  have hψ₀ : I₀.ι.f 0 ≫ ψ.f 0 = 𝟙 A ≫ I.ι.f 0 := InjectiveResolution.desc_commutes_zero (𝟙 A) I I₀
  have h₁ : (I₀.isoRightDerivedObj (F ⋙ G) n).hom ≫
      ((F ⋙ G).mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map ψ =
        (I.isoRightDerivedObj (F ⋙ G) n).hom := by
    rw [← InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 A) I₀ I ψ hψ₀ (F ⋙ G) n,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ := G.rightDerivedObjIsoOfAcyclicResolution_hom_comp_homologyMap (F.mapResolutionι I₀)
    (fun m ↦ hFG _ (I₀.injective m)) n J ((F.mapHomologicalComplex _).map ψ ≫ φ) (by
      rw [← Category.assoc, F.mapResolutionι_comp_map (𝟙 A) I₀ I ψ hψ₀]
      simpa using hφ)
  have h₃ : HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (F ⋙ G)) (.up ℕ)).inv.app I₀.cocomplex) n ≫
      (G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map
        ((F.mapHomologicalComplex _).map ψ) ≫
      (G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ =
      ((F ⋙ G).mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map ψ ≫
        HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (F ⋙ G)) (.up ℕ)).inv.app I.cocomplex) n ≫
        (G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ :=
    ((Functor.whiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)).inv
      (HomologicalComplex.homologyFunctor E (.up ℕ) n)).naturality_assoc ψ _).symm
  rw [← h₁, Category.assoc, ← h₃, ← CategoryTheory.Functor.map_comp, ← h₂]
  simp [rightDerivedCompObjIsoOfRightAcyclic, I₀]

/-- In degree zero the inverse acyclic composition comparison, followed by a derived functor
isomorphism, commutes with the canonical maps to the zeroth derived functors. -/
@[reassoc]
theorem toRightDerivedZero_app_comp_rightDerivedCompObjIsoOfRightAcyclic_inv
    {H : C ⥤ E} [H.Additive] (e : F ⋙ G ≅ H) {A : C} (hA : F.rightAcyclic A) :
    G.toRightDerivedZero.app (F.obj A) ≫
        (F.rightDerivedCompObjIsoOfRightAcyclic G hFG hA 0).inv ≫
        (NatIso.rightDerived e 0).hom.app A = e.hom.app A ≫ H.toRightDerivedZero.app A := by
  let I := injectiveResolution A
  have := F.quasiIso_mapResolutionι_of_rightAcyclic I hA
  let ι := F.mapResolutionι I
  let hK : ∀ m, G.rightAcyclic (F.obj (I.cocomplex.X m)) := fun m ↦ hFG _ (I.injective m)
  let K := (G.mapHomologicalComplex (.up ℕ)).obj ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
  let φ : K ⟶ (H.mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)).hom.app I.cocomplex ≫
      (NatTrans.mapHomologicalComplex e.hom (.up ℕ)).app I.cocomplex
  have hφ : φ.f 0 = e.hom.app (I.cocomplex.X 0) := by
    simp only [φ, HomologicalComplex.comp_f, Functor.mapHomologicalComplexCompIso_hom_app_f,
      Iso.refl_hom, NatTrans.id_app, NatTrans.mapHomologicalComplex_app_f]
    -- The identity is on `(F ⋙ G).obj _`, but the composite goes through the degree-zero term
    -- of `K`, so `simp` does not cancel it syntactically.
    exact Category.id_comp _
  have hcomp : (F.rightDerivedCompObjIsoOfRightAcyclic G hFG hA 0).inv ≫
      (NatIso.rightDerived e 0).hom.app A ≫ (I.isoRightDerivedObj H 0).hom =
      (G.rightDerivedObjIsoOfAcyclicResolution ι hK 0).hom ≫
        HomologicalComplex.homologyMap φ 0 := by
    simp only [rightDerivedCompObjIsoOfRightAcyclic, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      NatIso.rightDerived_hom, ← HomologicalComplex.homologyFunctor_map]
    rw [I.rightDerived_app_eq]
    simp [φ, I, ι, HomologicalComplex.homologyMap_comp]
  have hzero := G.toRightDerivedZero_app_comp_rightDerivedObjIsoOfResolution_hom
    G.rightAcyclic (fun B _ ↦ G.rightAcyclic_of_injective B) (fun _ hS ↦ hS.rightAcyclic_X₃)
    (fun _ hS h₁ _ ↦ hS.map_of_rightAcyclic h₁) ι hK
  -- Specialize the degree-zero formula for adapted resolutions to acyclic resolutions.
  change G.toRightDerivedZero.app (F.obj A) ≫ (G.rightDerivedObjIsoOfAcyclicResolution ι hK 0).hom =
    _ at hzero
  apply (cancel_mono (I.isoRightDerivedObj H 0).hom).1
  simp only [Category.assoc]
  rw [hcomp, reassoc_of% hzero, I.toRightDerivedZero_eq H]
  simp only [HomologicalComplex.isoHomologyπ_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  -- Both maps into degree-zero cycles agree after inclusion into the degree-zero term.
  apply (cancel_mono (((H.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).iCycles 0)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles, hφ, ι]
  rw [CochainComplex.fromSingle₀Equiv_apply_coe, F.mapResolutionι_f_zero I, ← Functor.comp_map]
  exact e.hom.naturality (I.ι.f 0)

include hFG in
/-- Let `F` and `G` be left exact, and suppose that `F` sends injective objects to `G`-acyclic
objects. If `X` is acyclic for `F` and `F.obj X` is acyclic for `G`, then `X` is acyclic for
`F ⋙ G`. -/
theorem rightAcyclic_comp {X : C} (hF : F.rightAcyclic X) (hG : G.rightAcyclic (F.obj X)) :
    (F ⋙ G).rightAcyclic X :=
  ((F ⋙ G).rightAcyclic_iff X).2 fun q ↦ ((G.rightAcyclic_iff _).1 hG q).of_iso
    (F.rightDerivedCompObjIsoOfRightAcyclic G hFG hF (q + 1))

end Comp

end Functor

end CategoryTheory
