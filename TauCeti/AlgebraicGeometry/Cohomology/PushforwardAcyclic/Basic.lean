/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.InjectiveResolution
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.HomologicalComplex
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward

/-!
# Cohomology of an acyclic direct image

For a morphism of schemes `f : X ⟶ Y` and a module sheaf `M` with vanishing positive
higher direct images, `Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` in every degree, naturally in `M`.
The comparison also holds on every open of `Y`, and respects restriction.

The direct image of a module-injective resolution is a resolution of `f_* M`: vanishing
higher direct images gives exactness in positive degrees, and left exactness gives exactness
at degree zero. Its terms are flasque, so its complex of sections computes cohomology.
This is the acyclic case of the Leray comparison.

A flasque module sheaf is acyclic for the direct image along every morphism.
For flat `j` followed by `f`, if a module sheaf is acyclic for both `j_*` and
`(j ≫ f)_*`, then its direct image by `j` is acyclic for `f_*`.
If `f` has affine diagonal and `V.ι ≫ f` is affine, the direct image along `V.ι` of the
restriction of a quasi-coherent module to `V` is acyclic for `f_*`.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Exercise 8.1.
* The Stacks Project, Cohomology on Sites, Section 21.14 (tag 072X).
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Functor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {M : X.Modules}

private def pushforwardResolutionCohomologyIso (P : InjectiveResolution M)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    (((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).obj
      (((Scheme.Modules.pushforward f ⋙ toSheaf Y).mapHomologicalComplex _).obj
        P.cocomplex)).homology n ≅
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj
        ((Scheme.Modules.pushforward f).obj M)).cohomologyPresheaf n := by
  let G := Scheme.Modules.pushforward f ⋙ toSheaf Y
  have : Mono
      (X := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M))
      (G.map (P.ι.f 0)) := Functor.map_mono G (P.ι.f 0)
  exact Sheaf.H'.homologyIsoCohomologyPresheaf
    (F := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M))
    (K := (G.mapHomologicalComplex _).obj P.cocomplex)
    (G.map (P.ι.f 0)) (CochainComplex.map_augmentation_comp_d G P.ι_f_zero_comp_complex_d)
    (P.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance)
    (fun q ↦ (P.exactAt_map_of_rightAcyclic (Scheme.Modules.pushforward f)
      ((Functor.rightAcyclic_iff _ _).2 hM) q).map (toSheaf Y))
    (fun V j k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque
      ((Scheme.Modules.pushforward f).obj (P.cocomplex.X j)) k V) n

private lemma pushforwardResolutionCohomologyIso_naturality {N : X.Modules}
    (P : InjectiveResolution M) (Q : InjectiveResolution N) (φ : M ⟶ N)
    (ψ : P.cocomplex ⟶ Q.cocomplex) (hψ : P.ι.f 0 ≫ ψ.f 0 = φ ≫ Q.ι.f 0)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M))
    (hN : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj N)) (n : ℕ) :
    HomologicalComplex.homologyMap
      (((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).map
        (((Scheme.Modules.pushforward f ⋙ toSheaf Y).mapHomologicalComplex _).map ψ)) n ≫
      (pushforwardResolutionCohomologyIso f Q hN n).hom =
    (pushforwardResolutionCohomologyIso f P hM n).hom ≫
      (Sheaf.cohomologyPresheafFunctor _ n).map
        ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((Scheme.Modules.pushforward f).map φ)) := by
  let G := Scheme.Modules.pushforward f ⋙ toSheaf Y
  have : Mono
      (X := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M))
      (G.map (P.ι.f 0)) := Functor.map_mono G (P.ι.f 0)
  have : Mono
      (X := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj N))
      (G.map (Q.ι.f 0)) := Functor.map_mono G (Q.ι.f 0)
  dsimp only [pushforwardResolutionCohomologyIso]
  exact Sheaf.H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom
    (F := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M))
    (K := (G.mapHomologicalComplex _).obj P.cocomplex)
    (F' := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj N))
    (K' := (G.mapHomologicalComplex _).obj Q.cocomplex)
    (G.map (P.ι.f 0)) (CochainComplex.map_augmentation_comp_d G P.ι_f_zero_comp_complex_d)
    (P.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance)
    (fun q ↦ (P.exactAt_map_of_rightAcyclic (Scheme.Modules.pushforward f)
      ((Functor.rightAcyclic_iff _ _).2 hM) q).map (toSheaf Y))
    (fun V j k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque
      ((Scheme.Modules.pushforward f).obj (P.cocomplex.X j)) k V) n
    (G.map (Q.ι.f 0)) (CochainComplex.map_augmentation_comp_d G Q.ι_f_zero_comp_complex_d)
    (Q.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance)
    (fun q ↦ (Q.exactAt_map_of_rightAcyclic (Scheme.Modules.pushforward f)
      ((Functor.rightAcyclic_iff _ _).2 hN) q).map (toSheaf Y))
    (fun V j k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque
      ((Scheme.Modules.pushforward f).obj (Q.cocomplex.X j)) k V)
    (φ := G.map φ) (ψ := (G.mapHomologicalComplex _).map ψ)
    ((G.map_comp _ _).symm.trans ((congrArg G.map hψ).trans (G.map_comp _ _)))

/-- If all positive higher direct images of `M` vanish, cohomology of its direct image
agrees, over every open, with cohomology of `M` on the inverse image. -/
def cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    ((SheafOfModules.toSheaf Y.ringCatSheaf).obj
      ((Scheme.Modules.pushforward f).obj M)).cohomologyPresheaf n ≅
    (Opens.map f.base).op ⋙
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheaf n := by
  let P := injectiveResolution M
  let W := (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
    (Opens.map f.base).op
  exact (pushforwardResolutionCohomologyIso f P hM n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((f.pushforwardSectionsComplexIso).app P.cocomplex) ≪≫
    (W.mapHomologicalComplexCompHomologyFunctorIso _ n).app
      (((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).obj
        (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)) ≪≫
    W.mapIso (P.cohomologyPresheafIso n)

/-- **The comparison on classes of sections.** Let `P` be the chosen injective resolution of `M`,
where all positive higher direct images of `M` vanish, so that `f_* P` is a resolution of `f_* M`.
The comparison `Hⁿ(U, f_* M) ≅ Hⁿ(f⁻¹ U, M)` sends the class of a section `s` of `f_* Pⁿ` over `U`
killed by the differential to the class of `s` as a section of `Pⁿ` over `f⁻¹ U`. -/
lemma cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage_hom_app_resolutionClass
    (M : X.Modules) (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) {n : ℕ}
    (U : Y.Opens) (s : Γ((injectiveResolution M).cocomplex.X n, f ⁻¹ᵁ U))
    (hs : ((injectiveResolution M).cocomplex.d n (n + 1)).app (f ⁻¹ᵁ U) s = 0) :
    let P := injectiveResolution M
    let G := Scheme.Modules.pushforward f ⋙ toSheaf Y
    (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom.app (.op U)
        (Sheaf.H'.resolutionClass (K := (G.mapHomologicalComplex _).obj P.cocomplex)
          (G.map (P.ι.f 0)) (CochainComplex.map_augmentation_comp_d G P.ι_f_zero_comp_complex_d)
          (P.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance)
          (fun q ↦ (P.exactAt_map_of_rightAcyclic (Scheme.Modules.pushforward f)
            ((Functor.rightAcyclic_iff _ _).2 hM) q).map (toSheaf Y)) U s hs) =
      Sheaf.H'.resolutionClass (K := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
        ((toSheaf X).map (P.ι.f 0))
        (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact _ P.exact₀)
        (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) (f ⁻¹ᵁ U) s hs := by
  intro P G
  let W := (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj (Opens.map f.base).op
  let K := ((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    ((G.mapHomologicalComplex _).obj P.cocomplex)
  let L := ((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
  let e : K ⟶ (W.mapHomologicalComplex _).obj L := f.pushforwardSectionsComplexIso.hom.app _
  obtain ⟨z, rfl⟩ := K.exists_iCycles_app_eq (n + 1) (by simp) s hs
  -- `c` keeps the underlying section. Over `U`, `W.map` is by definition the map over `f⁻¹ U`.
  let c := HomologicalComplex.cyclesMap e n ≫ ((L.sc n).mapCyclesIso W).hom
  have hi : c ≫ W.map (L.iCycles n) = K.iCycles n := by
    rw [Category.assoc, mapCyclesIso_hom_comp_map_iCycles, HomologicalComplex.cyclesMap_i]
    exact (_ ≫= f.pushforwardSectionsComplexIso_hom_app_f P.cocomplex n).trans (Category.comp_id _)
  have hπ : K.homologyπ n ≫ HomologicalComplex.homologyMap e n ≫
      (W.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app L ≫
        W.map (P.cohomologyPresheafIso n).hom =
      c ≫ W.map (L.homologyπ n ≫ (P.cohomologyPresheafIso n).hom) := by
    rw [mapHomologicalComplexCompHomologyFunctorIso_hom_app, W.map_comp, Category.assoc]
    exact W.homologyπ_comp_homologyMap_comp_mapHomologyIso_hom_assoc _ n e _
  refine (congrArg _ (Sheaf.H'.homologyIsoCohomologyPresheaf_hom_app_homologyπ_apply
    _ _ _ _ (fun V j k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque
      ((Scheme.Modules.pushforward f).obj (P.cocomplex.X j)) k V) n (.op U) z).symm).trans ?_
  -- By definition the comparison starts with the inverse of `pushforwardResolutionCohomologyIso`.
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (K.homologyπ n ≫ ·)
    ((pushforwardResolutionCohomologyIso f P hM n).hom_inv_id_assoc _)).trans hπ) (.op U)) z).trans
      ((P.cohomologyPresheafIso_hom_app_homologyπ_apply n (.op (f ⁻¹ᵁ U)) _).trans
        (by congr 1; exact (ConcreteCategory.comp_apply _ _ z).symm.trans congr($(hi).app _ z)))

/-- The acyclic direct-image comparison of cohomology presheaves is natural in coefficients. -/
@[reassoc]
lemma cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage_naturality
    {M N : X.Modules} (φ : M ⟶ N)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M))
    (hN : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj N)) (n : ℕ) :
    (Sheaf.cohomologyPresheafFunctor _ n).map
        ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((Scheme.Modules.pushforward f).map φ)) ≫
      (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f N hN n).hom =
    (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom ≫
      whiskerLeft (Opens.map f.base).op
        ((Sheaf.cohomologyPresheafFunctor _ n).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)) := by
  let P := injectiveResolution M
  let Q := injectiveResolution N
  let ψ := InjectiveResolution.desc φ Q P
  let W := (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
    (Opens.map f.base).op
  have h₁ := pushforwardResolutionCohomologyIso_naturality f P Q φ ψ
    (InjectiveResolution.desc_commutes_zero φ Q P) hM hN n
  have h₁' :
      (Sheaf.cohomologyPresheafFunctor _ n).map
        ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((Scheme.Modules.pushforward f).map φ)) ≫
        (pushforwardResolutionCohomologyIso f Q hN n).inv =
      (pushforwardResolutionCohomologyIso f P hM n).inv ≫
        HomologicalComplex.homologyMap
          (((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).map
            (((Scheme.Modules.pushforward f ⋙ toSheaf Y).mapHomologicalComplex _).map ψ)) n := by
    apply (Iso.eq_inv_comp _).2
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h₁.symm =≫
      (pushforwardResolutionCohomologyIso f Q hN n).inv
  have h₂ := congrArg (HomologicalComplex.homologyFunctor _ _ n).map
    ((f.pushforwardSectionsComplexIso).hom.naturality ψ)
  have h₃ := (W.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.naturality
    (((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).map
      (((toSheaf X).mapHomologicalComplex _).map ψ))
  have h₄ := congrArg W.map (InjectiveResolution.cohomologyPresheafIso_naturality P Q φ ψ
    (InjectiveResolution.desc_commutes_zero φ Q P) n)
  simp only [Functor.map_comp, Functor.comp_map] at h₁' h₂ h₃ h₄
  exact ((CommSq.mk h₁').vert_comp ((CommSq.mk h₂).vert_comp
    ((CommSq.mk h₃).vert_comp (CommSq.mk h₄)))).w

/-- **Cohomology of an acyclic direct image.** If `R^{q+1} f_* M = 0` for every `q`,
then `Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` for every `n`. -/
def cohomologyPushforwardIsoOfIsZeroHigherDirectImage (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((Scheme.Modules.pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (cohomologyOnTopIso ((Scheme.Modules.pushforward f).obj M) n).symm ≪≫
    (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f M hM n).app (.op ⊤) ≪≫
    cohomologyOnTopIso M n

/-- The global comparison is the comparison on the terminal open, transported to global
cohomology. -/
lemma cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    (cohomologyPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom =
      (cohomologyOnTopIso ((Scheme.Modules.pushforward f).obj M) n).inv ≫
        (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom.app (.op ⊤) ≫
        (cohomologyOnTopIso M n).hom :=
  (rfl)

/-- The inverse global comparison is obtained from the inverse comparison on the terminal open. -/
lemma cohomologyPushforwardIsoOfIsZeroHigherDirectImage_inv (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    (cohomologyPushforwardIsoOfIsZeroHigherDirectImage f M hM n).inv =
      (cohomologyOnTopIso M n).inv ≫
        (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage f M hM n).inv.app (.op ⊤) ≫
        (cohomologyOnTopIso ((Scheme.Modules.pushforward f).obj M) n).hom := by
  exact Category.assoc _ _ _

/-- The acyclic direct-image comparison of global cohomology is natural in coefficients. -/
@[reassoc]
lemma cohomologyPushforwardIsoOfIsZeroHigherDirectImage_naturality {M N : X.Modules} (φ : M ⟶ N)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M))
    (hN : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj N)) (n : ℕ) :
    (cohomologyFunctor Y n).map ((Scheme.Modules.pushforward f).map φ) ≫
      (cohomologyPushforwardIsoOfIsZeroHigherDirectImage f N hN n).hom =
    (cohomologyPushforwardIsoOfIsZeroHigherDirectImage f M hM n).hom ≫
      (cohomologyFunctor X n).map φ := by
  have h₁ := (Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n isTerminalTop).inv.naturality
    ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((Scheme.Modules.pushforward f).map φ))
  have h₂ := NatTrans.congr_app
    (cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage_naturality f φ hM hN n) (.op ⊤)
  have h₃ := (Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n isTerminalTop).hom.naturality
    ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)
  simp only [NatTrans.comp_app] at h₂
  exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp (CommSq.mk h₃))).w

/-- Vanishing of cohomology transfers across an acyclic direct image. -/
theorem subsingleton_cohomology_pushforward_iff_of_isZeroHigherDirectImage (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pushforward f).obj M) n) ↔
      Subsingleton (Cohomology M n) :=
  (cohomologyPushforwardIsoOfIsZeroHigherDirectImage f M hM n).addCommGroupIsoToAddEquiv
    |>.toEquiv.subsingleton_congr

/-- A flasque module sheaf is acyclic for the direct image along every morphism. -/
theorem rightAcyclic_pushforward_of_isFlasque (M : X.Modules) [M.presheaf.IsFlasque] :
    (Scheme.Modules.pushforward f).rightAcyclic M :=
  (Functor.rightAcyclic_iff _ _).2 fun q ↦ f.isZero_higherDirectImage_succ_of_isBasis M q
    Y.isBasis_affineOpens fun _ _ ↦ Modules.subsingleton_cohomologyOn_succ_of_isFlasque M q _

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- If a module sheaf is acyclic for a flat morphism and its composite with a second morphism,
its direct image along the flat morphism is acyclic for the second morphism. -/
theorem rightAcyclic_pushforward_of_flat {X Y Z : Scheme.{u}} (j : Z ⟶ X) [Flat j]
    (f : X ⟶ Y) (M : Z.Modules) (hj : (pushforward j).rightAcyclic M)
    (hjf : (pushforward (j ≫ f)).rightAcyclic M) :
    (pushforward f).rightAcyclic ((pushforward j).obj M) := by
  apply Functor.rightAcyclic_obj_of_comp (pushforward j) (pushforward f) hj
  exact (Functor.rightAcyclic_iff _ _).2 fun q ↦
    ((Functor.rightAcyclic_iff _ _).1 hjf q).of_iso
      ((NatIso.rightDerived (pushforwardComp j f) (q + 1)).app M)

/-- For a morphism with affine diagonal, extending a quasi-coherent module by direct image from an
open subscheme affine over the target gives an acyclic module for pushforward. -/
theorem rightAcyclic_restrictPushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom (pullback.diagonal f)]
    (M : X.Modules) [M.IsQuasicoherent] (V : X.Opens) [IsAffineHom (V.ι ≫ f)] :
    (pushforward f).rightAcyclic (V.restrictPushforward.obj M) := by
  have : IsAffineHom V.ι := IsAffineHom.of_comp_of_affine_diagonal V.ι f
  exact rightAcyclic_pushforward_of_flat V.ι f (M.restrict V.ι)
    ((Functor.rightAcyclic_iff _ _).2 fun q ↦
      V.ι.isZero_higherDirectImage_succ_of_isAffineHom _ q)
    ((Functor.rightAcyclic_iff _ _).2 fun q ↦
      (V.ι ≫ f).isZero_higherDirectImage_succ_of_isAffineHom _ q)

end AlgebraicGeometry.Scheme.Modules
