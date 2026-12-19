/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

/-!
# Base change for the Čech cohomology of quasi-coherent sheaves

Let `X` be a scheme over a commutative ring `R`, let `R → R'` be a ring map and let
`Y = X ×_R R'` be the base change, given as a pullback square `H` with projection `g : Y ⟶ X`.
Let `M` be a quasi-coherent sheaf on `X` and `U` a finite family of opens covering `X` whose
nonempty finite intersections are affine; for instance an affine open cover of a quasi-compact
scheme with affine diagonal. This file shows that the Čech complex `Č(U, M)` of `R`-modules of
sections computes the cohomology of every base change: `Hⁿ(Y, g^* M)` is the `n`-th cohomology of
`R' ⊗_R Č(U, M)`, with no flatness of `R → R'`. When the sections of `M` over the finite
intersections of `U` are flat `R`-modules, for instance when its sections over affine opens are,
every term of `Č(U, M)` is flat (`TauCeti.CategoryTheory.flat_cechComplexFunctor_obj_X`).
Together, for such `M`, these are the first step of the theory of cohomology and base change: the
cohomology of all the base changes of `M`, in particular of all its fibres `X ×_R κ(p)`, is
computed by a single complex of flat `R`-modules.

When `R → R'` is flat, extension of scalars commutes with taking cohomology, which gives flat base
change `Hⁿ(Y, g^* M) ≅ R' ⊗_R Hⁿ(X, M)` in every degree `n`.

The proof computes both sides by Čech complexes. The inverse images `g⁻¹ U` form a cover of `Y` of
the same kind, because `g` is affine. By Leray's theorem, `Hⁿ(X, M)` is the cohomology of
`Č(U, M)`, and likewise on `Y` (`AlgebraicGeometry.Scheme.Modules.homologyCechComplexLinearEquiv`).
On an affine open `W` of `X`, the sections of `g^* M` over `g⁻¹ W` are the base change of the
sections of `M` over `W` (`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections`), with no
flatness hypothesis. As the finite intersections of `U` are affine, `R' ⊗_R Č(U, M)` is therefore
the Čech complex of `g^* M` for `g⁻¹ U`.

The base change of the Čech complex is an explicit isomorphism of complexes
(`TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso`), while the isomorphisms on cohomology are
stated as `Nonempty` linear equivalences: their construction depends on the chosen cover, and no
naturality is claimed. For a quasi-compact scheme with affine diagonal, the
canonical map `R' ⊗_R Hⁿ(X, M) ⟶ Hⁿ(Y, g^* M)` induced by pullback is an isomorphism when `R → R'`
is flat (`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange`); its proof uses flat base
change here to see that `g^*` preserves the vanishing of higher cohomology. Flat base change in
degrees zero and one on a two-affine cover, along any base-ring map in degree one, is in
`TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Basic`.

## Main definitions

* `TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso`: the isomorphism of complexes
  `R' ⊗_R Č(U, M) ≅ Č(g⁻¹ U, g^* M)`, along any ring map `R → R'`. Its factors are the components
  of the map of presheaves `TauCeti.AlgebraicGeometry.sectionsPullbackExtend`
  `R' ⊗_R Γ(M, -) ⟶ Γ(g^* M, g⁻¹ -)` from
  `TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange` (`cechComplexBaseChangeIso_hom_f_π`).

## Main results

All in the namespace `TauCeti.AlgebraicGeometry`:

* `nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top`:
  `Hⁿ(Y, g^* M)` is the cohomology of `R' ⊗_R Č(U, M)`, along any ring map `R → R'`.
* `nonempty_linearEquiv_tensor_cohomology_pullback_of_iSup_eq_top`:
  flat base change for a finite cover with affine intersections.
* `map_cechAugmentation₀_comp_cechComplexBaseChangeIso_hom_f_zero`: `cechComplexBaseChangeIso`
  is compatible with the degree-zero augmentations, through pulling back global sections;
  on elements, `cechComplexBaseChangeIso_hom_f_zero_oneTmul` sends `1 ⊗ ε(s)` to `ε(g^* s)`.
* `isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison`: if extension of scalars
  preserves the kernel of the Čech differential from degree zero to degree one, then pulling back
  global sections identifies `R' ⊗_R Γ(X, M)` with `Γ(Y, g^* M)`.
* `epi_kernelComparison_of_epi_sectionsPullbackExtend_app_top`: if the map from
  `R' ⊗_R Γ(X, M)` onto `Γ(Y, g^* M)` given by pulling back global sections is surjective, then
  the comparison map of extension of scalars on that kernel is an epimorphism.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3 (flat base change), and the Čech
  complex in the proof of Proposition III.12.2 (cohomology of all base changes).
* D. Mumford, *Abelian Varieties*, Section 5 (the Čech complex in the proof of the main lemma).
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section FlatBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

section CechComplex

variable {ι : Type u}

/-- On the finite intersections of `U`, which are affine, sections of `g^* M` are the base change
of sections of `M`, so the map of Čech complexes induced by `sectionsPullbackExtend` is an
isomorphism. -/
private lemma isIso_cechComplexFunctor_map_sectionsPullbackExtend (U : ι → X.Opens)
    (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) :
    IsIso ((cechComplexFunctor U).map (sectionsPullbackExtend H.toCommSq M)) := by
  have (k : ℕ) :
      IsIso (((cechComplexFunctor U).map (sectionsPullbackExtend H.toCommSq M)).f k) := by
    let φ (a : Fin (k + 1) → ι) :=
      (sectionsPullbackExtend H.toCommSq M).app (op (∏ᶜ fun j ↦ U (a j)))
    have (a : Fin (k + 1) → ι) : IsIso (φ a) :=
      isIso_sectionsPullbackExtend_app H M
        (CompleteLattice.finite_product_of_forall_finset_inf U hU a)
    -- In each degree the map of Čech complexes is the product of the components.
    have e : ((cechComplexFunctor U).map (sectionsPullbackExtend H.toCommSq M)).f k =
        Limits.Pi.map φ :=
      Pi.hom_ext _ _ fun a ↦ (cechComplexFunctor_map_f_π U _ _ k a).trans (Pi.map_π φ a).symm
    rw [e]
    exact Pi.map_isIso φ
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **The Čech complex commutes with base change.** Extending scalars from `R` to `R'` in the
Čech complex of the sections of `M` for `U` gives the Čech complex of the sections of `g^* M` for
`g⁻¹ U`. No flatness of `R → R'` is needed, as `U` has affine finite intersections. -/
def cechComplexBaseChangeIso [Finite ι] (U : ι → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)) ≅
      (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj
        ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)) :=
  haveI := isIso_cechComplexFunctor_map_sectionsPullbackExtend H U M hU
  (cechComplexFunctorMapIso U _).app _ ≪≫
    asIso ((cechComplexFunctor U).map (sectionsPullbackExtend H.toCommSq M)) ≪≫
    (CategoryTheory.Functor.cechComplexCompIso (Opens.map g.base) U _
      fun _ _ ↦ inferInstance).symm

/-- The factor indexed by `a` of the degree `n` component of `cechComplexBaseChangeIso` is the
component `R' ⊗_R Γ(M, W) ⟶ Γ(g^* M, g⁻¹ W)` of `sectionsPullbackExtend` at the intersection
`W = U (a 0) ∩ ⋯ ∩ U (a n)`, followed by the identification of `g⁻¹ W` with the intersection of
the `g⁻¹ U (a j)`. -/
@[reassoc]
theorem cechComplexBaseChangeIso_hom_f_π [Finite ι] (U : ι → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent] (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (n : ℕ)
    (a : Fin (n + 1) → ι) :
    (cechComplexBaseChangeIso H U M hU).hom.f n ≫ Pi.π (fun a : Fin (n + 1) → ι ↦
        ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)).obj
          (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a =
      (ModuleCat.extendScalars (algebraMap R R')).map (Pi.π (fun a : Fin (n + 1) → ι ↦
          ((sectionsBasePresheafFunctor R).obj M).obj (op (∏ᶜ fun j ↦ U (a j)))) a) ≫
        (sectionsPullbackExtend H.toCommSq M).app (op (∏ᶜ fun j ↦ U (a j))) ≫
          ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)).map
            (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op := by
  let Q := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
  let E := CategoryTheory.Functor.cechComplexCompIso (Opens.map g.base) U Q fun _ _ ↦ inferInstance
  let r := (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op
  -- The restrictions between the equal opens `∏ g⁻¹ U (a j)` and `g⁻¹ ∏ U (a j)` are inverse.
  have hr : Q.map (Pi.lift fun j ↦ (Opens.map g.base).map (Pi.π (fun j ↦ U (a j)) j)).op ≫
      Q.map r = 𝟙 _ := by
    rw [← Q.map_comp, ← Q.map_id]
    exact congrArg Q.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  -- So the factors of the inverse of `CategoryTheory.Functor.cechComplexCompIso` are restrictions.
  have h : E.hom.f n ≫
      Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (g ⁻¹ᵁ ∏ᶜ fun j ↦ U (a j)))) a ≫ Q.map r =
        Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a :=
    (CategoryTheory.Functor.cechComplexCompIso_hom_f_π_assoc _ U Q _ n a (Q.map r)).trans <|
      (congrArg (_ ≫ ·) hr).trans (Category.comp_id _)
  have hE : E.inv.f n ≫
      Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a =
        Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (g ⁻¹ᵁ ∏ᶜ fun j ↦ U (a j)))) a ≫ Q.map r := by
    rw [← h, ← HomologicalComplex.comp_f_assoc, E.inv_hom_id, HomologicalComplex.id_f]
    exact Category.id_comp _
  -- `cechComplexBaseChangeIso` is the composite of three isomorphisms of complexes.
  simp only [cechComplexBaseChangeIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.app_hom,
    HomologicalComplex.comp_f, cechComplexFunctorMapIso_hom]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  rw [hE]
  -- The middle factor is the component of `sectionsPullbackExtend` at `∏ U (a j)`, and the first
  -- is extension of scalars applied to the projection.
  exact (congrArg (_ ≫ ·) ((cechComplexFunctor_map_f_π_assoc U _ (sectionsPullbackExtend
    H.toCommSq M) n a (Q.map r)).trans (Category.assoc _ _ _))).trans <|
      (Category.assoc _ _ _).symm.trans (cechComplexFunctorMap_app_f_π_assoc U
        (ModuleCat.extendScalars (algebraMap R R')) ((sectionsBasePresheafFunctor R).obj M) n a _)

/-- The degree-zero Čech augmentation commutes with base change: extending scalars in the
augmentation of `M` for `U` and then applying `cechComplexBaseChangeIso` is the same as pulling
back global sections along `g` and then taking the augmentation of `g^* M` for `g⁻¹ U`. -/
@[reassoc]
theorem map_cechAugmentation₀_comp_cechComplexBaseChangeIso_hom_f_zero [Finite ι]
    (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) :
    (ModuleCat.extendScalars (algebraMap R R')).map
        (cechAugmentation₀ U isTerminalTop ((sectionsBasePresheafFunctor R).obj M)) ≫
        (cechComplexBaseChangeIso H U M hU).hom.f 0 =
      (sectionsPullbackExtend H.toCommSq M).app (op ⊤) ≫
        cechAugmentation₀ (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop
          ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  let Q := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  let A := sectionsPullbackExtend H.toCommSq M
  -- Degree-zero Čech cochains are a product over the members of the cover.
  refine Pi.hom_ext (f := fun a : Fin (0 + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) _ _
    fun a ↦ ?_
  refine (Category.assoc _ _ _).trans <| ((_ ≫= cechComplexBaseChangeIso_hom_f_π H U M hU 0 a).trans
    ?_).trans <| (A.app (op ⊤) ≫= (cechAugmentation₀_comp_π (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop
      Q a).symm).trans (Category.assoc _ _ _).symm
  refine (F.map_comp_assoc _ _ _).symm.trans <|
    (congrArg F.map (cechAugmentation₀_comp_π U isTerminalTop P a) =≫ _).trans ?_
  -- Pulling back sections commutes with the restriction from `⊤`, and the two restrictions
  -- from `⊤` to the intersection of the `g⁻¹ U (a j)` agree.
  exact (A.naturality_assoc _ _).trans <| congrArg (A.app (op ⊤) ≫ ·) <|
    (Q.map_comp _ _).symm.trans (Q.congr_map (Subsingleton.elim _ _))

/-- **The augmentation of a global section under base change.** `cechComplexBaseChangeIso`
sends the reduction `1 ⊗ ε(s)` of the degree-zero Čech augmentation of a global section `s` of
`M` for `U` to the augmentation of its pullback `g^* s` for `g⁻¹ U`. -/
theorem cechComplexBaseChangeIso_hom_f_zero_oneTmul [Finite ι] (U : ι → X.Opens)
    (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (s : Γ(M, ⊤)) :
    (cechComplexBaseChangeIso H U M hU).hom.f 0
        (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') _
          (cechAugmentation₀ U isTerminalTop ((sectionsBasePresheafFunctor R).obj M) s)) =
      cechAugmentation₀ (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop
        ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M))
        (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  let A := sectionsPullbackExtend H.toCommSq M
  let ε := cechAugmentation₀ (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop
    ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M))
  -- `A` is adjoint to pulling back sections, so it sends `1 ⊗ s` to `g^* s`.
  have hA : A.app (op ⊤) (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') _ s) =
      g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s :=
    (sectionsPullbackExtend_app_oneTmul H.toCommSq M (op ⊤) s).trans
      (Scheme.Hom.pullbackSectionsLE_top g M s).symm
  -- Evaluate the compatibility of the augmentations with `cechComplexBaseChangeIso` at `1 ⊗ s`.
  let e := (cechComplexBaseChangeIso H U M hU).hom.f 0
  let δ := cechAugmentation₀ U isTerminalTop P
  let t := ModuleCat.ExtendScalars.oneTmul (algebraMap R R') (P.obj (op ⊤)) s
  calc e (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') _ (δ s))
    _ = (F.map δ ≫ e) t := congrArg e (ModuleCat.ExtendScalars.map_oneTmul _ δ s).symm
    _ = (A.app (op ⊤) ≫ ε) t :=
        ConcreteCategory.congr_hom
          (map_cechAugmentation₀_comp_cechComplexBaseChangeIso_hom_f_zero H U M hU) t
    _ = ε (A.app (op ⊤) t) := ConcreteCategory.comp_apply (A.app (op ⊤)) ε t
    _ = ε (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) := congrArg ε hA

/-- Pulling back global sections along the base change, extended to `R' ⊗_R Γ(X, M)`, is
isomorphic as an arrow to the comparison map of extension of scalars on the kernel of the Čech
differential of `M` from degree zero to degree one. Both global sections are identified with these
kernels by the degree-zero augmentations, compatibly with `cechComplexBaseChangeIso`. -/
private noncomputable def sectionsPullbackExtendAppTopArrowIso [Finite ι] (U : ι → X.Opens)
    (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) :
    Arrow.mk ((sectionsPullbackExtend H.toCommSq M).app (op ⊤)) ≅
      Arrow.mk (kernelComparison (((cechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
        (ModuleCat.extendScalars (algebraMap R R'))) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  let Q := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let C := (cechComplexFunctor U).obj P
  let D := (cechComplexFunctor V).obj Q
  let e := cechComplexBaseChangeIso H U M hU
  have hV : ⨆ i, V i = ⊤ := by
    simp only [V, ← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  -- The two augmentations exhibit global sections as the kernels.
  let i := kernel.lift (C.d 0 1) _ (cechAugmentation₀_comp_d U isTerminalTop P)
  let j := kernel.lift (D.d 0 1) _ (cechAugmentation₀_comp_d V isTerminalTop Q)
  have hi : IsIso i := isIso_kernelLift_cechAugmentation₀_of_coversTop U isTerminalTop
    ((Opens.coversTop_iff X U).2 hcover) ⟨P, isSheaf_sectionsBasePresheafFunctor_obj R M⟩
  have hj : IsIso j := isIso_kernelLift_cechAugmentation₀_of_coversTop V isTerminalTop
    ((Opens.coversTop_iff Y V).2 hV) ⟨Q, isSheaf_sectionsBasePresheafFunctor_obj R' _⟩
  let k := kernel.mapIso (F.map (C.d 0 1)) (D.d 0 1) (asIso (e.hom.f 0))
    (asIso (e.hom.f 1)) ((e.hom.comm 0 1).symm)
  have hcomm : (sectionsPullbackExtend H.toCommSq M).app (op ⊤) ≫ j =
      F.map i ≫ kernelComparison (C.d 0 1) F ≫ k.hom := by
    simp only [i, k, map_lift_kernelComparison_assoc, kernel.mapIso_hom, asIso_hom]
    exact (kernel.lift_map _ _ _ _ _ (cechAugmentation₀_comp_d V isTerminalTop Q) _ _ _
      (map_cechAugmentation₀_comp_cechComplexBaseChangeIso_hom_f_zero H U M hU) _).symm
  have hsq : F.map i ≫ kernelComparison (C.d 0 1) F =
      (sectionsPullbackExtend H.toCommSq M).app (op ⊤) ≫ j ≫ k.inv := by
    have h := hcomm =≫ k.inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h.symm
  -- The square required by `Arrow.isoMk` is `hsq` after reducing its projections `Arrow.mk_hom`,
  -- `Functor.mapIso_hom`, `asIso_hom`, `Iso.trans_hom` and `Iso.symm_hom`.
  exact Arrow.isoMk (F.mapIso (@asIso _ _ _ _ i hi)) (@asIso _ _ _ _ j hj ≪≫ k.symm) hsq

/-- If extension of scalars along `R → R'` preserves the kernel of the Čech differential of `M`
from degree zero to degree one, then global sections commute with the base change: the component
at `⊤` of `sectionsPullbackExtend` is an isomorphism. Both global sections are identified with
these kernels by the degree-zero augmentations, compatibly with `cechComplexBaseChangeIso`. -/
theorem isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison [Finite ι]
    (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    [IsIso (kernelComparison (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
      (ModuleCat.extendScalars (algebraMap R R')))] :
    IsIso ((sectionsPullbackExtend H.toCommSq M).app (op ⊤)) :=
  ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (sectionsPullbackExtendAppTopArrowIso H U M hU hcover)).2 ‹_›

/-- If pulling back global sections along the base change, extended to `R' ⊗_R Γ(X, M)`, is
surjective onto `Γ(Y, g^* M)`, then extension of scalars along `R → R'` preserves the kernel of
the Čech differential of `M` from degree zero to degree one up to an epimorphism. -/
theorem epi_kernelComparison_of_epi_sectionsPullbackExtend_app_top [Finite ι]
    (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    [Epi ((sectionsPullbackExtend H.toCommSq M).app (op ⊤))] :
    Epi (kernelComparison (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
      (ModuleCat.extendScalars (algebraMap R R'))) :=
  ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (sectionsPullbackExtendAppTopArrowIso H U M hU hcover)).1 ‹_›

include H in
/-- **The Čech complex computes the cohomology of every base change.** Let `X` be a scheme over
`R`, let `R → R'` be any ring map and let `Y = X ×_R R'`, given as a pullback square. Let `M` be a
quasi-coherent sheaf on `X` and `U` a finite family of opens covering `X` whose nonempty finite
intersections are affine. Then `Hⁿ(Y, g^* M)` is the `n`-th cohomology of the complex
`R' ⊗_R Č(U, M)` obtained by extending scalars in the Čech complex of the sections of `M`, through
the isomorphism of complexes `cechComplexBaseChangeIso`. -/
theorem nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
    (M : X.Modules) [M.IsQuasicoherent] [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ) :
    Nonempty ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        _).obj ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M))).homology n
          ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  have hcoverV : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  exact ⟨(HomologicalComplex.homologyMapIso (cechComplexBaseChangeIso H U M hU) n
      |>.toLinearEquiv) ≪≫ₗ
    homologyCechComplexLinearEquiv _ (g.isAffineOpen_finset_inf_preimage hU) hcoverV _ n⟩

include H in
/-- **Flat base change for the cohomology of quasi-coherent sheaves**, for a finite cover with
affine intersections. Let `X` be a scheme over `R`, let `R → R'` be a flat ring map and let
`Y = X ×_R R'`, given as a pullback square. Let `M` be a
quasi-coherent sheaf on `X` and suppose that `X` is covered by finitely many opens whose nonempty
finite intersections are affine. Then `Hⁿ(Y, g^* M) ≅ R' ⊗_R Hⁿ(X, M)` for every `n`. -/
theorem nonempty_linearEquiv_tensor_cohomology_pullback_of_iSup_eq_top [Module.Flat R R']
    (M : X.Modules) [M.IsQuasicoherent] [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ) :
    Nonempty (R' ⊗[R] Cohomology M n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  -- Extension of scalars along the flat map `R → R'` is exact, so it commutes with homology.
  let E := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R R'›)
  have : E.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E
  let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
      H M U hU hcover n
  -- `R' ⊗[R] Hⁿ(X, M) ≅ R' ⊗[R] Hⁿ(Č(U, M)) ≅ Hⁿ(R' ⊗[R] Č(U, M)) ≅ Hⁿ(Y, g^* M)`.
  exact ⟨LinearEquiv.baseChange R R' _ _ (homologyCechComplexLinearEquiv U hU hcover M n).symm ≪≫ₗ
    (ModuleCat.extendScalarsAlgebraMapIso _).symm.toLinearEquiv ≪≫ₗ
    ((C.sc n).mapHomologyIso E).symm.toLinearEquiv ≪≫ₗ e⟩

section OneTmul

variable [Finite ι] (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))

local notation "P" => Functor.obj (sectionsBasePresheafFunctor R) M
local notation "N" => Functor.obj (Scheme.Modules.pullback g) M
local notation "Q" => Functor.obj (sectionsBasePresheafFunctor R') N
local notation "F" => ModuleCat.extendScalars (algebraMap R R')
local notation "K" => Functor.obj (cechComplexFunctor U) P

/-- On each tuple, base change sends `1 ⊗ₜ x` to the pullback of the corresponding section. -/
lemma cechComplexBaseChangeIso_hom_f_π_oneTmul (n : ℕ) (a : Fin (n + 1) → ι)
    (x : (K).X n) :
    (Pi.π (fun a : Fin (n + 1) → ι ↦ (Q).obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a)
      ((cechComplexBaseChangeIso H U M hU).hom.f n
        (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') ((K).X n) x)) =
      (Q).map (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op (g.pullbackSections M _
        (Pi.π (fun a : Fin (n + 1) → ι ↦ (P).obj (op (∏ᶜ fun j ↦ U (a j)))) a x)) := by
  let W := op (∏ᶜ fun j ↦ U (a j))
  let A := sectionsPullbackExtend H.toCommSq M
  let p := Pi.π (fun a : Fin (n + 1) → ι ↦ (P).obj (op (∏ᶜ fun j ↦ U (a j)))) a
  have h := ConcreteCategory.congr_hom (cechComplexBaseChangeIso_hom_f_π H U M hU n a)
    (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') ((K).X n) x)
  refine h.trans (congrArg ((Q).map _) ?_)
  -- Use the section map before restriction, where it is given by the scalar adjunction.
  change A.app W ((F).map p (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') _ x)) = _
  exact (congrArg (A.app W) (ModuleCat.ExtendScalars.map_oneTmul (algebraMap R R') p x)).trans
    (sectionsPullbackExtend_app_oneTmul H.toCommSq M W (p x))

end OneTmul

end CechComplex

end FlatBaseChange

end TauCeti.AlgebraicGeometry
