/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.Spec
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import TauCeti.CategoryTheory.Limits.Lattice

/-!
# Higher direct images from Čech resolutions

For a morphism with affine diagonal and a finite open cover whose charts are affine over
the target, the direct image of the sheaf-valued Čech resolution computes the
higher direct images of a quasi-coherent module. Over an affine base this also gives a
comparison with homology of the pulled-back tilde Čech complex for a Cartesian base change.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

variable {ι : Type u} (U : ι → X.Opens)

variable [Finite ι]

private theorem rightAcyclic_cechSheafComplex_X (f : X ⟶ Y)
    [IsAffineHom (pullback.diagonal f)]
    (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    (pushforward f).rightAcyclic (((cechSheafComplexFunctor U).obj M).X n) := by
  let terms (a : Fin (n + 1) → ι) : X.Modules :=
    (Scheme.Opens.restrictPushforward (∏ᶜ fun j ↦ U (a j))).obj M
  have hTerms (a : Fin (n + 1) → ι) : (pushforward f).rightAcyclic (terms a) := by
    have : IsAffineHom ((∏ᶜ fun j ↦ U (a j)).ι ≫ f) :=
      CompleteLattice.finite_product_of_forall_finset_inf
        (p := fun V : X.Opens ↦ IsAffineHom (V.ι ≫ f)) U (IsAffineHom.finset_inf_comp f U hU) a
    exact rightAcyclic_restrictPushforward f M _
  exact (pushforward f).rightAcyclic.prop_of_iso (cechSheafComplexXIso U M n).symm
    ((pushforward f).rightAcyclic.prop_product (f := terms) hTerms)

/-- For a morphism with affine diagonal and a finite cover by opens affine over the target,
the direct image of the Čech resolution computes the higher direct images of a quasi-coherent
module. -/
def higherDirectImageIsoHomologyPushforwardCechSheafComplex (f : X ⟶ Y)
    [IsAffineHom (pullback.diagonal f)]
    (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    (f.higherDirectImage q).obj M ≅
      (((pushforward f).mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor U).obj M)).homology q := by
  have := quasiIso_cechSheafComplexAugmentation U M hcover
  exact (pushforward f).rightDerivedObjIsoOfAcyclicResolution
    (cechSheafComplexAugmentation U M) (rightAcyclic_cechSheafComplex_X U f hU M) q

/-- Comparing the augmented Čech resolution to an injective resolution gives the canonical
injective-resolution identification of the higher direct image. -/
@[reassoc]
theorem higherDirectImageIsoHomologyPushforwardCechSheafComplex_hom_comp_homologyMap
    (f : X ⟶ Y) [IsAffineHom (pullback.diagonal f)]
    (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (I : InjectiveResolution M)
    (φ : (cechSheafComplexFunctor U).obj M ⟶ I.cocomplex)
    (hφ : cechSheafComplexAugmentation U M ≫ φ = I.ι) :
    (higherDirectImageIsoHomologyPushforwardCechSheafComplex U f hU hcover M q).hom ≫
      ((pushforward f).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ q).map φ =
        (I.isoRightDerivedObj (pushforward f) q).hom := by
  have := quasiIso_cechSheafComplexAugmentation U M hcover
  exact (pushforward f).rightDerivedObjIsoOfAcyclicResolution_hom_comp_homologyMap
    _ (rightAcyclic_cechSheafComplex_X U f hU M) q I φ hφ

/-- The Čech computation of higher direct images is natural in the coefficient sheaf. -/
@[reassoc]
theorem higherDirectImageIsoHomologyPushforwardCechSheafComplex_hom_naturality
    (f : X ⟶ Y) [IsAffineHom (pullback.diagonal f)]
    (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (hcover : ⨆ i, U i = ⊤)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) (q : ℕ) :
    (f.higherDirectImage q).map g ≫
      (higherDirectImageIsoHomologyPushforwardCechSheafComplex U f hU hcover N q).hom =
    (higherDirectImageIsoHomologyPushforwardCechSheafComplex U f hU hcover M q).hom ≫
      ((pushforward f).mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ q).map
        ((cechSheafComplexFunctor U).map g) := by
  have := quasiIso_cechSheafComplexAugmentation U M hcover
  have := quasiIso_cechSheafComplexAugmentation U N hcover
  exact (pushforward f).rightDerivedObjIsoOfAcyclicResolution_hom_naturality
    _ (rightAcyclic_cechSheafComplex_X U f hU M) _
    (rightAcyclic_cechSheafComplex_X U f hU N) g _
    (cechSheafComplexAugmentation_naturality U g) q

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open ComplexShape

variable {R : Type u} [CommRing R]

private theorem isAffineHom_coverIntersection {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} {U : ι → X.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (s : Finset ι) (hs : s.Nonempty) :
    IsAffineHom ((s.inf U).ι ≫ (X ↘ Spec (.of R))) := by
  have : IsAffine (s.inf U).toScheme := hU s hs
  infer_instance

private theorem qcqs_coverIntersection {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} {U : ι → X.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (s : Finset ι) (hs : s.Nonempty) :
    QuasiCompact ((s.inf U).ι ≫ (X ↘ Spec (.of R))) ∧
      QuasiSeparated ((s.inf U).ι ≫ (X ↘ Spec (.of R))) := by
  have := isAffineHom_coverIntersection (R := R) hU s hs
  exact ⟨inferInstance, inferInstance⟩

private theorem isAffineHom_preimageCover {X X' S' : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} {U : ι → X.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec (.of R)}
    (H : IsPullback g' f' (X ↘ Spec (.of R)) g) (i : ι) :
    IsAffineHom ((g' ⁻¹ᵁ U i).ι ≫ f') := by
  have : IsAffineHom ((U i).ι ≫ (X ↘ Spec (.of R))) := by
    have h := isAffineHom_coverIntersection (R := R) hU {i} (Finset.singleton_nonempty i)
    rw [Finset.inf_singleton] at h
    exact h
  exact MorphismProperty.of_isPullback (H.restrictSource (U i)) inferInstance

/-- For a finite affine-intersection cover of a scheme with affine diagonal over `Spec R`,
the degree-`n` homology of the pulled-back tilde Čech complex identifies with the
higher direct image of the pulled-back module in the given Cartesian square.
The comparison uses the tilde Čech comparison, cochain extension, and the higher direct
image comparison for the pulled-back cover. -/
def homologyPullbackTildeCechComplexIsoHigherDirectImage {X X' S' : Scheme.{u}}
    [X.Over (Spec (.of R))]
    [IsAffineHom (pullback.diagonal (X ↘ Spec (.of R)))] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec (.of R)}
    (H : IsPullback g' f' (X ↘ Spec (.of R)) g) (n : ℕ) :
    ((((tilde.functor (.of R)).mapHomologicalComplex (.up ℤ) ⋙
      (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).extend
          embeddingUpNat)).homology (n : ℤ)) ≅
      (f'.higherDirectImage n).obj ((Scheme.Modules.pullback g').obj M) := by
  let f := X ↘ Spec (.of R)
  let T := tilde.functor (.of R)
  let G := Scheme.Modules.pullback g
  let M' := (Scheme.Modules.pullback g').obj M
  let U' (i : ι) := g' ⁻¹ᵁ U i
  let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  let D := ((pushforward f).mapHomologicalComplex (.up ℕ)).obj ((cechSheafComplexFunctor U).obj M)
  let D' := ((pushforward f').mapHomologicalComplex (.up ℕ)).obj
    ((cechSheafComplexFunctor U').obj M')
  have : IsIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U) :=
    isIso_cechSheafComplexPushforwardBaseChange H M U (isAffineHom_coverIntersection hU)
  have : IsAffineHom (pullback.diagonal f') := IsAffineHom.diagonal_of_isPullback H
  let e := HomologicalComplex.mapExtendIso T C embeddingUpNat ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      (tildeCechComplexIso R U M (qcqs_coverIntersection hU))
  let b := (G.mapHomologicalComplex (.up ℤ)).mapIso e ≪≫
    HomologicalComplex.mapExtendIso G D embeddingUpNat ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      (asIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U))
  let a := HomologicalComplex.homologyMapIso b (n : ℤ)
  let c := HomologicalComplex.extendHomologyIso D' embeddingUpNat (embeddingUpNat_f n)
  let d := higherDirectImageIsoHomologyPushforwardCechSheafComplex U' f'
    (isAffineHom_preimageCover hU H) (g'.iSup_preimage_eq_top hcover) M' n
  exact a ≪≫ c ≪≫ d.symm

/-- The forward map of the pulled-back Čech homology comparison is the composite of the
base-change comparison on homology, extension of the cochain complex, and the inverse of
the higher direct image comparison for the pulled-back cover. -/
theorem homologyPullbackTildeCechComplexIsoHigherDirectImage_hom {X X' S' : Scheme.{u}}
    [X.Over (Spec (.of R))]
    [IsAffineHom (pullback.diagonal (X ↘ Spec (.of R)))] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec (.of R)}
    (H : IsPullback g' f' (X ↘ Spec (.of R)) g) (n : ℕ) :
    let f := X ↘ Spec (.of R)
    let T := tilde.functor (.of R)
    let G := Scheme.Modules.pullback g
    let M' := (Scheme.Modules.pullback g').obj M
    let U' (i : ι) := g' ⁻¹ᵁ U i
    let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
    let D := ((pushforward f).mapHomologicalComplex (.up ℕ)).obj ((cechSheafComplexFunctor U).obj M)
    let D' := ((pushforward f').mapHomologicalComplex (.up ℕ)).obj
      ((cechSheafComplexFunctor U').obj M')
    letI : IsIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U) := by
      exact isIso_cechSheafComplexPushforwardBaseChange H M U (isAffineHom_coverIntersection hU)
    letI : IsAffineHom (pullback.diagonal f') := by exact IsAffineHom.diagonal_of_isPullback H
    let e := HomologicalComplex.mapExtendIso T C embeddingUpNat ≪≫
      (embeddingUpNat.extendFunctor _).mapIso
        (tildeCechComplexIso R U M (by exact qcqs_coverIntersection hU))
    let b := (G.mapHomologicalComplex (.up ℤ)).mapIso e ≪≫
      HomologicalComplex.mapExtendIso G D embeddingUpNat ≪≫
      (embeddingUpNat.extendFunctor _).mapIso
        (asIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U))
    (homologyPullbackTildeCechComplexIsoHigherDirectImage M U hU hcover H n).hom =
      (HomologicalComplex.homologyMapIso b (n : ℤ)).hom ≫
        (HomologicalComplex.extendHomologyIso D' embeddingUpNat (embeddingUpNat_f n)).hom ≫
        (higherDirectImageIsoHomologyPushforwardCechSheafComplex U' f'
          (by exact isAffineHom_preimageCover hU H)
          (by exact g'.iSup_preimage_eq_top hcover) M' n).inv := by
  simp only [homologyPullbackTildeCechComplexIsoHigherDirectImage, Iso.trans_hom, Iso.symm_hom]

end TauCeti.AlgebraicGeometry
