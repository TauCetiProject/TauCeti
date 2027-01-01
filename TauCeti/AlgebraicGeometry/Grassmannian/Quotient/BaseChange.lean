/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Bundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Base change of classified quotients

Let `R` be a commutative ring, `M` an `R`-module and `k` a natural number, and write
`G(k, M) = Module.Grassmannian.scheme R M k` for the Grassmannian scheme over `Spec R`. For a
scheme `Y` over `Spec R` with structure morphism `π` and a morphism `f : Y ⟶ G(k, M)` over
`Spec R`, `Module.Grassmannian.classifiedQuotient f hf` is the finite locally free quotient `Q_f`
of `π^* M~` classified by `f`. This file proves that the formation of `Q_f` commutes with
arbitrary base change: for a morphism of schemes `g : Y' ⟶ Y`, the quotient of `(g ≫ π)^* M~`
classified by `g ≫ f` is the pullback `g^* Q_f`, compatibly with the projections from
`(g ≫ π)^* M~ ≅ g^* π^* M~`. Taking `f` to be the identity of `G(k, M)`, the quotient classified
by any `f` is the pullback along `f` of the universal quotient.

Over affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `Y'`, the point of the Grassmannian classified by
the restriction of `g ≫ f` to `V` is the base change of the point classified by the restriction
of `f` to `U` (`Module.Grassmannian.sectionsPoint_comp`), so it is spanned by the image of that
point. Hence the classified kernel of `g ≫ f` is the pullback of the classified kernel of `f`
(`Module.Grassmannian.isPullbackAlong_classifiedKernelData`), and base change of the quotients
follows from the general statement for quotients of `π^* M~` with prescribed kernels
(`AlgebraicGeometry.Scheme.Hom.isPullbackAlong_pullbackTildeSubmoduleData`).

## Main definitions

* `Module.Grassmannian.pullbackClassifiedQuotientπ g hπ f hf`: the pullback along `g` of the
  projection `π^* M~ ⟶ Q_f`, as a morphism `π'^* M~ ⟶ g^* Q_f` for `π' = g ≫ π`.
* `Module.Grassmannian.classifiedQuotientPullbackIso g f hf hf' h`: for `g ≫ f = f'`, the
  isomorphism `Q_{f'} ≅ g^* Q_f`.
* `Module.Grassmannian.classifiedQuotientIsoPullbackSchemeUniversalQuotient f hf`: the
  isomorphism of `Q_f` with the pullback along `f` of the universal quotient.

## Main results

* `Module.Grassmannian.sectionsPoint_comp`: naturality of the classified points along `g`.
* `Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`: the isomorphism
  carries the classified projection of `g ≫ f` to the pullback of the classified projection of
  `f`.
* `Module.Grassmannian.pullbackClassifiedQuotientπ_app_eq_zero_iff`: over affine opens, the kernel
  of the pulled-back projection is the classified kernel of `g ≫ f`.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor and the pullback of its universal quotient.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ}
  {Y Y' : Scheme.{u}} {π : Y ⟶ Spec R} {π' : Y' ⟶ Spec R} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
  (f : Y ⟶ scheme R M k) (hf : f ≫ toSpec R M k = π) {f' : Y' ⟶ scheme R M k}
  (hf' : f' ≫ toSpec R M k = π')

/-- **Naturality of the classified points along a morphism of schemes.** For `g : Y' ⟶ Y` and
affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `Y'`, the point classified by the restriction of
`g ≫ f` to `V` is the base change of the point classified by the restriction of `f` to `U`. -/
theorem sectionsPoint_comp (h : g ≫ f = f') {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    sectionsPoint f' hf' hV = map (Scheme.Hom.appLEₐ g hπ hVU) (sectionsPoint f hf hU) := by
  subst hπ h
  let := π.sectionsAlgebra U
  let := (g ≫ π).sectionsAlgebra V
  refine toSchemeHom_injective ?_
  rw [toSchemeHom_map, ← AlgHom.toRingHom_eq_coe, Scheme.Hom.appLEₐ_toRingHom,
    CommRingCat.ofHom_hom]
  exact toSchemeHom_sectionsPoint_comp f hf g hU hV hVU

/-- The classified kernels are compatible with pullback. -/
theorem isPullbackAlong_classifiedKernelData (h : g ≫ f = f') :
    Scheme.Modules.AffineSubmoduleData.IsPullbackAlong
      ((Scheme.Modules.pullbackCompIsoOfEq hπ).hom.app (tilde M))
      (classifiedKernelData f hf) (classifiedKernelData f' hf') := by
  rw [classifiedKernelData_def, classifiedKernelData_def]
  refine π.isPullbackAlong_pullbackTildeSubmoduleData M _ _ g hπ _ _ fun U V hVU ↦ ?_
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  rw [sectionsPoint_comp g hπ f hf hf' h U.property V.property hVU, map_toSubmodule_eq_span]

/-- The pullback along `g` of the projection onto the quotient classified by `f`, as a quotient
of `π'^* M~` for `π' = g ≫ π`. -/
def pullbackClassifiedQuotientπ :
    (Scheme.Modules.pullback π').obj (tilde M) ⟶
      (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  (Scheme.Modules.pullbackCompIsoOfEq hπ).inv.app _ ≫
    (Scheme.Modules.pullback g).map (classifiedQuotientπ f hf)

/-- The pulled-back projection is the pullback along `g` of `classifiedQuotientπ f hf`, read on
`π'^* M~` through `π'^* M~ ≅ g^* π^* M~`. -/
theorem pullbackClassifiedQuotientπ_def :
    pullbackClassifiedQuotientπ g hπ f hf =
      (Scheme.Modules.pullbackCompIsoOfEq hπ).inv.app _ ≫
        (Scheme.Modules.pullback g).map (classifiedQuotientπ f hf) :=
  (rfl)

instance : Epi (pullbackClassifiedQuotientπ g hπ f hf) := by
  rw [pullbackClassifiedQuotientπ]
  have : (Scheme.Modules.pullback g).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  infer_instance

/-- The pulled-back projection sends the pullback of a global section `m` of `M~` to the
pullback along `g` of the image of `m` in the classified quotient. -/
theorem pullbackClassifiedQuotientπ_app_pullbackTildeSections {U : Y.Opens} {V : Y'.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (m : M) :
    (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSections M V m) =
      g.pullbackSectionsLE (classifiedQuotient f hf) U V hVU
        ((classifiedQuotientπ f hf).app U (π.pullbackTildeSections M U m)) := by
  rw [← Scheme.Hom.pullbackSectionsLE_naturality, pullbackClassifiedQuotientπ,
    Scheme.Modules.Hom.comp_app_apply, Scheme.Hom.pullbackTildeSections_apply,
    Scheme.Hom.pullbackTildeSections_apply,
    ← Scheme.Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE hπ (tilde M) ⊤ U le_top V hVU]
  exact congrArg _ (((Scheme.Modules.pullbackCompIsoOfEq hπ).app
    (tilde M)).modules_hom_inv_id_app_apply V _)

/-- **Base change of classified quotients.** For a morphism `g : Y' ⟶ Y` and `f : Y ⟶ G(k, M)`
over `Spec R`, the quotient of `π'^* M~` classified by `g ≫ f` is the pullback along `g` of the
quotient classified by `f`, compatibly with the projections
(`Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`). -/
def classifiedQuotientPullbackIso (h : g ≫ f = f') :
    classifiedQuotient f' hf' ≅ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  have hπ : g ≫ π = π' := by rw [← hf, ← hf', ← h, Category.assoc]
  eqToIso (classifiedQuotient_eq_quotient f' hf') ≪≫
    (isPullbackAlong_classifiedKernelData g hπ f hf hf' h).quotientIso.symm ≪≫
      eqToIso (congrArg _ (classifiedQuotient_eq_quotient f hf).symm)

/-- The base change isomorphism is the inverse of the one of quotients of `π^* M~`, up to the
identifications of the underlying modules. -/
private theorem classifiedQuotientPullbackIso_hom (h : g ≫ f = f') :
    have hπ : g ≫ π = π' := by rw [← hf, ← hf', ← h, Category.assoc]
    (classifiedQuotientPullbackIso g f hf hf' h).hom =
      eqToHom (classifiedQuotient_eq_quotient f' hf') ≫
        (isPullbackAlong_classifiedKernelData g hπ f hf hf' h).quotientIso.inv ≫
          eqToHom (congrArg _ (classifiedQuotient_eq_quotient f hf).symm) :=
  rfl

/-- Under the base change isomorphism, the classified projection of `g ≫ f` is the pullback of the
classified projection of `f`. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackIso_hom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ (classifiedQuotientPullbackIso g f hf hf' h).hom =
      pullbackClassifiedQuotientπ g (by rw [← hf, ← hf', ← h, Category.assoc]) f hf := by
  have hπ : g ≫ π = π' := by rw [← hf, ← hf', ← h, Category.assoc]
  let H := isPullbackAlong_classifiedKernelData g hπ f hf hf' h
  have hH : (classifiedKernelData f' hf').π ≫ H.quotientIso.inv =
      (Scheme.Modules.pullbackCompIsoOfEq hπ).inv.app (tilde M) ≫
        (Scheme.Modules.pullback g).map (classifiedKernelData f hf).π := by
    rw [Iso.comp_inv_eq, Category.assoc, H.map_π_quotientIso_hom, Iso.inv_hom_id_app_assoc]
  rw [pullbackClassifiedQuotientπ_def, ← classifiedKernelData_π_comp_eqToHom f hf,
    ← classifiedKernelData_π_comp_eqToHom f' hf', Functor.map_comp, eqToHom_map,
    ← reassoc_of% hH, classifiedQuotientPullbackIso_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Over an affine open, the pulled-back projection kills a section of `π'^* M~` exactly when it
lies in the classified kernel of `g ≫ f`. -/
theorem pullbackClassifiedQuotientπ_app_eq_zero_iff (h : g ≫ f = f') (V : Y'.affineOpens)
    (s : Γ((Scheme.Modules.pullback π').obj (tilde M), V)) :
    (pullbackClassifiedQuotientπ g hπ f hf).app V s = 0 ↔
      s ∈ classifiedSectionsKernel f' hf' V := by
  rw [← classifiedQuotientπ_classifiedQuotientPullbackIso_hom g f hf hf' h,
    Scheme.Modules.Hom.comp_app_apply, ← Scheme.Modules.sectionsLinearEquiv_apply,
    LinearEquiv.map_eq_zero_iff, classifiedQuotientπ_app_eq_zero_iff]

/-- **The classified quotient is the pullback of the universal quotient.** For `f : Y ⟶ G(k, M)`
over `Spec R`, the quotient classified by `f` is the pullback along `f` of the universal quotient
of `G(k, M)`. -/
def classifiedQuotientIsoPullbackSchemeUniversalQuotient :
    classifiedQuotient f hf ≅ (Scheme.Modules.pullback f).obj (schemeUniversalQuotient R M k) :=
  classifiedQuotientPullbackIso f (𝟙 _) (Category.id_comp _) hf (Category.comp_id f)

/-- Under the isomorphism with the pullback of the universal quotient, the classified projection of
`f` is the pullback along `f` of the universal projection. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientIsoPullbackSchemeUniversalQuotient_hom :
    classifiedQuotientπ f hf ≫ (classifiedQuotientIsoPullbackSchemeUniversalQuotient f hf).hom =
      pullbackClassifiedQuotientπ f hf (𝟙 _) (Category.id_comp _) :=
  classifiedQuotientπ_classifiedQuotientPullbackIso_hom f (𝟙 _) (Category.id_comp _) hf
    (Category.comp_id f)

end Module.Grassmannian
