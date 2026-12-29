/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

/-!
# Global sections of the base changes of a sheaf as cocycles

Let `X` be a scheme over a commutative ring `R`, `M` a quasi-coherent sheaf on `X` and `U` a finite
open cover of `X` with affine finite intersections. Write `d : K⁰ → K¹` for the first differential
of the Čech complex of `R`-modules of `M` for `U`. For every base change `g : Y = X ×_R A ⟶ X` to
an `R`-algebra `A`, the group `H⁰(Y, g^* M)` is the kernel of `A ⊗ K⁰ → A ⊗ K¹`
(`TauCeti.AlgebraicGeometry.cohomologyZeroPullbackEquivKer`): by `cechComplexBaseChangeIso`, the
Čech complex of `g^* M` for `g⁻¹ U` is `A ⊗ K`, and global sections are the Čech cocycles of
degree zero.

These identifications are natural in `A`
(`TauCeti.AlgebraicGeometry.cohomologyZeroPullbackEquivKer_cohomologyPullback`): for a map
`A → B` of `R`-algebras and the corresponding morphism `h : X ×_R B ⟶ X ×_R A`, pullback of
cohomology along `h` corresponds to the map `A ⊗ K⁰ → B ⊗ K⁰`. So the functor of global sections of
the base changes of `M` is described by the single map `d` of `R`-modules, without flatness
hypotheses.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6.
* D. Mumford, *Abelian Varieties*, §5.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The presheaf of `A`-modules of sections of `g^* M`, for a scheme `Y` over `A`. -/
private abbrev pullbackSectionsPresheaf (A : Type u) [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] (g : Y ⟶ X) (M : X.Modules) : Y.Opensᵒᵖ ⥤ ModuleCat.{u} A :=
  (sectionsBasePresheafFunctor A).obj ((Scheme.Modules.pullback g).obj M)

/-- The coordinate of a degree-zero Čech cochain at an open of the cover. -/
private def cochainCoord {A : Type u} [CommRing A] {Y : Scheme.{u}} {ι : Type u} (V : ι → Y.Opens)
    (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} A) (i : Fin 1 → ι) :
    ((cechComplexFunctor V).obj P).X 0 →ₗ[A] P.obj (op (∏ᶜ fun j ↦ V (i j))) :=
  (Pi.π (fun i : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ V (i j)))) i).hom

/-- Degree-zero Čech cochains are determined by their coordinates. -/
private lemma cochain_ext {A : Type u} [CommRing A] {Y : Scheme.{u}} {ι : Type u}
    {V : ι → Y.Opens} {P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} A} {x y : ((cechComplexFunctor V).obj P).X 0}
    (h : ∀ i, cochainCoord V P i x = cochainCoord V P i y) : x = y :=
  Concrete.limit_ext (Discrete.functor fun i : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ V (i j)))) x y
    fun ⟨i⟩ ↦ h i

section Augmentation

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {ι : Type u}
  (V : ι → Y.Opens) (hV : ⨆ i, V i = ⊤) (N : Y.Modules)

/-- The degree-zero Čech cochain of a cohomology class of degree zero: the restrictions to the opens
of the cover of the corresponding global section. -/
private def cochainOfCohomology :
    Cohomology N 0 →ₗ[A] ((cechComplexFunctor V).obj ((sectionsBasePresheafFunctor A).obj N)).X 0 :=
  (cechAugmentation₀ V isTerminalTop ((sectionsBasePresheafFunctor A).obj N)).hom ∘ₗ
    (cohomologyZeroBaseLinearEquiv A Y N ≪≫ₗ globalSectionsLinearEquivSectionsBaseTop A N)

private lemma cochainCoord_cochainOfCohomology (i : Fin 1 → ι) (x : Cohomology N 0) :
    cochainCoord V _ i (cochainOfCohomology (A := A) V N x) =
      ((sectionsBasePresheafFunctor A).obj N).map (isTerminalTop.from (∏ᶜ fun j ↦ V (i j))).op
        (cohomologyZeroEquiv N x) := by
  refine (ConcreteCategory.congr_hom (cechAugmentation₀_comp_π V isTerminalTop
    ((sectionsBasePresheafFunctor A).obj N) i) _).trans (congrArg _ ?_)
  exact (globalSectionsLinearEquivSectionsBaseTop_apply A N _).trans
    (cohomologyZeroBaseLinearEquiv_apply A Y N x)

/-- The cohomology classes of degree zero are the degree-zero Čech cocycles: the global sections are
the kernel of the first Čech differential, by `isIso_kernelLift_cechAugmentation₀_of_coversTop`. -/
private def cohomologyZeroEquivCocycles :
    Cohomology N 0 ≃ₗ[A] LinearMap.ker (((cechComplexFunctor V).obj
      ((sectionsBasePresheafFunctor A).obj N)).d 0 1).hom :=
  have := isIso_kernelLift_cechAugmentation₀_of_coversTop V isTerminalTop
    ((Opens.coversTop_iff Y V).2 hV) ⟨_, isSheaf_sectionsBasePresheafFunctor_obj A N⟩
  cohomologyZeroBaseLinearEquiv A Y N ≪≫ₗ globalSectionsLinearEquivSectionsBaseTop A N ≪≫ₗ
    (asIso (kernel.lift _ _ (cechAugmentation₀_comp_d V isTerminalTop
      ((sectionsBasePresheafFunctor A).obj N))) ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv

/-- The cocycle of a cohomology class is its degree-zero Čech cochain. -/
private lemma coe_cohomologyZeroEquivCocycles (x : Cohomology N 0) :
    (cohomologyZeroEquivCocycles (A := A) V hV N x :
      ((cechComplexFunctor V).obj ((sectionsBasePresheafFunctor A).obj N)).X 0) =
      cochainOfCohomology V N x := by
  have hd := cechAugmentation₀_comp_d V isTerminalTop ((sectionsBasePresheafFunctor A).obj N)
  have h : (kernel.lift _ _ hd ≫ (ModuleCat.kernelIsoKer _).hom) ≫
      ModuleCat.ofHom (LinearMap.ker _).subtype = cechAugmentation₀ V isTerminalTop _ := by
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.lift_ι]
  exact ConcreteCategory.congr_hom h _

end Augmentation

section Restriction

variable {A B : Type u} [CommRing A] [CommRing B] {Y Z : Scheme.{u}} [Y.Over (Spec (.of A))]
  [Z.Over (Spec (.of B))] {f : A →+* B} {h : Z ⟶ Y}
  (hh : h ≫ (Y ↘ Spec (.of A)) = (Z ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom f))
  (g : Y ⟶ X) (M : X.Modules)

/-- Pulling back sections of `g^* M` along `h : Z ⟶ Y`, as sections of `(h ≫ g)^* M`. It is
semilinear for the actions of the base rings. -/
private def pullbackCompSections {V : Y.Opens} {W : Z.Opens} (hW : W ≤ h ⁻¹ᵁ V) :
    (pullbackSectionsPresheaf A g M).obj (op V) →ₛₗ[f]
      (pullbackSectionsPresheaf B (h ≫ g) M).obj (op W) where
  toFun s := ((pullbackComp h g).hom.app M).app W
    (h.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) V W hW s)
  map_add' s t := (congrArg _ (map_add (h.pullbackSectionsLE _ V W hW) s t)).trans (map_add _ _ _)
  map_smul' a s := by
    refine (congrArg _ ((h.pullbackSectionsLE _ V W hW).map_smulₛₗ _ s)).trans ?_
    refine (Hom.app_smul _ _ _).trans ?_
    exact congrArg (HSMul.hSMul (β := Γ((Scheme.Modules.pullback (h ≫ g)).obj M, W)) · _)
      (Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply hh hW a)

/-- `pullbackCompSections` commutes with restriction. -/
private lemma pullbackCompSections_map {V V' : Y.Opens} {W W' : Z.Opens} (hW : W ≤ h ⁻¹ᵁ V)
    (hW' : W' ≤ h ⁻¹ᵁ V') (i : V' ⟶ V) (j : W' ⟶ W)
    (s : (pullbackSectionsPresheaf A g M).obj (op V)) :
    pullbackCompSections hh g M hW' ((pullbackSectionsPresheaf A g M).map i.op s) =
      (pullbackSectionsPresheaf B (h ≫ g) M).map j.op (pullbackCompSections hh g M hW s) := by
  refine (congrArg (((pullbackComp h g).hom.app M).app W') ((h.pullbackSectionsLE_map _ _ _
    (j.le.trans hW) i hW' s).trans (h.presheaf_map_pullbackSectionsLE _ _ _ hW j s).symm)).trans ?_
  exact PresheafOfModules.naturality_apply ((pullbackComp h g).hom.app M).val j.op _

/-- `pullbackCompSections` carries the pullback of a section of `M` along `g` to its pullback along
`h ≫ g`. -/
private lemma pullbackCompSections_pullbackSections {W : X.Opens} (s : Γ(M, W)) :
    pullbackCompSections hh g M (V := g ⁻¹ᵁ W) (W := (h ≫ g) ⁻¹ᵁ W) le_rfl
      (g.pullbackSections M W s) = (h ≫ g).pullbackSections M W s := by
  refine (congrArg (pullbackCompSections hh g M (V := g ⁻¹ᵁ W) (W := (h ≫ g) ⁻¹ᵁ W) le_rfl)
    (g.pullbackSectionsLE_self M W s).symm).trans ?_
  exact (Scheme.Hom.pullbackSectionsLE_comp_hom g M W h _ le_rfl le_rfl s).trans
    ((h ≫ g).pullbackSectionsLE_self M W s)

end Restriction

variable {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  {ι : Type u} [Finite ι] (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))

/-- Degree zero of `cechComplexBaseChangeIso`, as a linear equivalence from the tensor product
`A ⊗[R] K⁰` to the Čech cochains of `g^* M`. -/
private def cechZeroBaseChange :
    A ⊗[R] ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0 ≃ₗ[A]
      ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj (pullbackSectionsPresheaf A g M)).X 0 :=
  ((ModuleCat.extendScalarsAlgebraMapIso (S := A) _).symm ≪≫
    HomologicalComplex.Hom.isoApp (cechComplexBaseChangeIso H U M hU) 0).toLinearEquiv

private lemma cechZeroBaseChange_apply
    (w : A ⊗[R] ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0) :
    cechZeroBaseChange H U M hU w = (cechComplexBaseChangeIso H U M hU).hom.f 0
      ((ModuleCat.extendScalarsAlgebraMapIso (S := A) _).inv w) := rfl

/-- The coordinates of the cochain of `a ⊗ x` are the multiples by `a` of the pullbacks along `g` of
the coordinates of `x`. -/
private lemma cochainCoord_cechZeroBaseChange_tmul (i : Fin 1 → ι) (a : A)
    (x : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0) :
    cochainCoord _ _ i (cechZeroBaseChange H U M hU (a ⊗ₜ x)) =
      a • (pullbackSectionsPresheaf A g M).map
        (homOfLE (g.preimage_finite_product fun j ↦ U (i j)).ge).op
          (g.pullbackSections M _ (cochainCoord _ _ i x)) := by
  have ha : a ⊗ₜ[R] x = a • (1 : A) ⊗ₜ[R] x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ha, _root_.map_smul, _root_.map_smul, cechZeroBaseChange_apply,
    ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  refine congrArg (a • ·) (Eq.trans ?_ (cechComplexBaseChangeIso_hom_f_π_oneTmul H U M hU 0 i x))
  rw [ModuleCat.ExtendScalars.oneTmul_apply]
  rfl

/-- On coordinates of degree-zero Čech cochains, the map `A ⊗ K⁰ → B ⊗ K⁰` given by `f : A → B` is
pullback of sections along the corresponding morphism `h : Z ⟶ Y`. -/
private lemma cochainCoord_cechZeroBaseChange_map {B : Type u} [CommRing B] [Algebra R B]
    {Z : Scheme.{u}} [Z.Over (Spec (.of B))] {f : A →ₐ[R] B} {h : Z ⟶ Y}
    (hh : h ≫ (Y ↘ Spec (.of A)) =
      (Z ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom))
    (H' : IsPullback (h ≫ g) (Z ↘ Spec (.of B)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) (i : Fin 1 → ι)
    (hi : (∏ᶜ fun j ↦ (h ≫ g) ⁻¹ᵁ U (i j)) ≤ h ⁻¹ᵁ ∏ᶜ fun j ↦ g ⁻¹ᵁ U (i j))
    (w : A ⊗[R] ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0) :
    cochainCoord _ _ i (cechZeroBaseChange H' U M hU (f.toLinearMap.rTensor _ w)) =
      pullbackCompSections hh g M hi (cochainCoord _ _ i (cechZeroBaseChange H U M hU w)) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [_root_.map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.rTensor_tmul, cochainCoord_cechZeroBaseChange_tmul,
      cochainCoord_cechZeroBaseChange_tmul, map_smulₛₗ]
    refine congrArg (f a • ·) ?_
    refine Eq.trans ?_ (pullbackCompSections_map hh g M (le_refl ((h ≫ g) ⁻¹ᵁ _)) hi _
      (homOfLE ((h ≫ g).preimage_finite_product fun j ↦ U (i j)).ge) _).symm
    exact congrArg _ (pullbackCompSections_pullbackSections hh g M _).symm

/-- The cochain of `w : A ⊗[R] K⁰` is a cocycle exactly when `A ⊗ d` vanishes at `w`. -/
private lemma d_cechZeroBaseChange_eq_zero_iff
    (w : A ⊗[R] ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0) :
    ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj (pullbackSectionsPresheaf A g M)).d 0 1
        (cechZeroBaseChange H U M hU w) = 0 ↔
      (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).d 0 1).hom.baseChange A
        w = 0 := by
  let K := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  let e := cechComplexBaseChangeIso H U M hU
  let a := (ModuleCat.extendScalarsAlgebraMapIso (S := A) (K.X 1)).symm ≪≫
    HomologicalComplex.Hom.isoApp e 1
  have h₁ := ConcreteCategory.congr_hom (e.hom.comm 0 1)
    ((ModuleCat.extendScalarsAlgebraMapIso (S := A) (K.X 0)).inv w)
  have h₂ := congrArg (e.hom.f 1) (ConcreteCategory.congr_hom
    (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := A) (K.d 0 1)) w)
  exact (h₁.trans h₂.symm).congr_left.trans (LinearEquiv.map_eq_zero_iff a.toLinearEquiv)

/-- **Global sections of a base change as a kernel.** Let `d : K⁰ → K¹` be the first differential of
the Čech complex of `M` for a finite cover `U` of `X` with affine finite intersections. For a base
change `g : Y = X ×_R A ⟶ X`, the zeroth cohomology of `g^* M` is the kernel of
`A ⊗ K⁰ → A ⊗ K¹`: a class corresponds to the element whose Čech cochain, through
`cechComplexBaseChangeIso`, is the family of restrictions of the global section. -/
def cohomologyZeroPullbackEquivKer (hcover : ⨆ i, U i = ⊤) :
    Cohomology ((Scheme.Modules.pullback g).obj M) 0 ≃ₗ[A]
      LinearMap.ker ((((cechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj M)).d 0 1).hom.baseChange A) :=
  cohomologyZeroEquivCocycles (fun i ↦ g ⁻¹ᵁ U i)
      (by rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]) _ ≪≫ₗ
    ((cechZeroBaseChange H U M hU).ofSubmodules _ _ (by
      ext y
      obtain ⟨w, rfl⟩ := (cechZeroBaseChange H U M hU).surjective y
      simpa [Submodule.mem_map_equiv] using
        (d_cechZeroBaseChange_eq_zero_iff H U M hU w).symm)).symm

/-- The cochain of the kernel element attached to a class is the cochain of the class. -/
private lemma cechZeroBaseChange_cohomologyZeroPullbackEquivKer (hcover : ⨆ i, U i = ⊤)
    (x : Cohomology ((Scheme.Modules.pullback g).obj M) 0) :
    cechZeroBaseChange H U M hU (cohomologyZeroPullbackEquivKer H U M hU hcover x) =
      cochainOfCohomology _ _ x :=
  ((cechZeroBaseChange H U M hU).apply_symm_apply _).trans <| coe_cohomologyZeroEquivCocycles _
    (by rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]) _ x

/-- **Naturality in the algebra.** For a map `f : A → B` of `R`-algebras and the corresponding
morphism `h : Z = X ×_R B ⟶ Y = X ×_R A` of base changes, `cohomologyZeroPullbackEquivKer` carries
pullback of cohomology along `h`, followed by the identification `h^* g^* M ≅ (h ≫ g)^* M`, to the
map `A ⊗ K⁰ → B ⊗ K⁰` given by `f`. -/
theorem cohomologyZeroPullbackEquivKer_cohomologyPullback (hcover : ⨆ i, U i = ⊤)
    {B : Type u} [CommRing B] [Algebra R B]
    {Z : Scheme.{u}} [Z.Over (Spec (.of B))] (f : A →ₐ[R] B) {h : Z ⟶ Y}
    (hh : h ≫ (Y ↘ Spec (.of A)) =
      (Z ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom))
    (H' : IsPullback (h ≫ g) (Z ↘ Spec (.of B)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (x : Cohomology ((Scheme.Modules.pullback g).obj M) 0) :
    (cohomologyZeroPullbackEquivKer H' U M hU hcover
        (cohomologyMap ((pullbackComp h g).hom.app M) 0 (h.cohomologyPullback _ 0 x)) :
          B ⊗[R] ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0) =
      f.toLinearMap.rTensor _ (cohomologyZeroPullbackEquivKer H U M hU hcover x : A ⊗[R] _) := by
  apply (cechZeroBaseChange H' U M hU).injective
  refine cochain_ext fun i ↦ ?_
  have hi : (∏ᶜ fun j ↦ (h ≫ g) ⁻¹ᵁ U (i j)) ≤ h ⁻¹ᵁ ∏ᶜ fun j ↦ g ⁻¹ᵁ U (i j) :=
    (h.preimage_finite_product fun j ↦ g ⁻¹ᵁ U (i j)).ge
  rw [cochainCoord_cechZeroBaseChange_map H U M hU hh H' i hi,
    cechZeroBaseChange_cohomologyZeroPullbackEquivKer,
    cechZeroBaseChange_cohomologyZeroPullbackEquivKer, cochainCoord_cochainOfCohomology,
    cochainCoord_cochainOfCohomology]
  refine Eq.trans (congrArg _ ?_) (pullbackCompSections_map hh g M (V := ⊤) (W := ⊤) le_top hi
    _ (isTerminalTop.from _) _).symm
  let y := h.cohomologyPullback _ 0 x
  have hy := ConcreteCategory.congr_hom (cohomologyFunctor_map ((pullbackComp h g).hom.app M) 0) y
  refine (congrArg _ hy.symm).trans <| (cohomologyZeroEquiv_naturality _ y).trans <|
    congrArg (((pullbackComp h g).hom.app M).app ⊤) ?_
  exact (h.cohomologyZeroEquiv_cohomologyPullback _ x).trans (h.pullbackSectionsLE_top _ _).symm

end TauCeti.AlgebraicGeometry
