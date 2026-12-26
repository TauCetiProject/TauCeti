/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.OfEq
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullbackTilde
import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineKernel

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
of `f` to `U` (`Module.Grassmannian.sectionsPoint_comp`), and the kernel of
`(g ≫ π)^* M~ ⟶ g^* Q_f` over `V` is spanned by the pullbacks of the kernel of `π^* M~ ⟶ Q_f`
over `U` (`AlgebraicGeometry.Scheme.Modules.Hom.ker_appₗ_pullbackOfEq_eq_span_image`). So the
kernel over `V` is the classified kernel of `g ≫ f`, and the induced morphism
`Q_{g ≫ f} ⟶ g^* Q_f` is bijective on the sections over such `V`, which cover `Y'`. It is therefore
an isomorphism, and the kernel is the classified one over every affine open of `Y'`
(`Module.Grassmannian.ker_quotientSectionsMap_pullbackOfEq_classifiedQuotientπ`).

## Main definitions

* `Module.Grassmannian.classifiedQuotientPullbackIso g hπ f hf hf' h`: for `g ≫ f = f'`, the
  isomorphism `Q_{f'} ≅ g^* Q_f`.
* `Module.Grassmannian.classifiedQuotientIsoPullbackSchemeUniversalQuotient f hf`: the
  isomorphism of `Q_f` with the pullback along `f` of the universal quotient.

## Main results

* `Module.Grassmannian.sectionsPoint_comp`: naturality of the classified points along `g`.
* `Module.Grassmannian.ker_quotientSectionsMap_pullbackOfEq_classifiedQuotientπ`:
  over each affine open of `Y'`, the kernel of the pulled-back projection is the point classified
  by `g ≫ f`.
* `Module.Grassmannian.pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff`: over each affine open of
  `Y'`, the pulled-back projection kills exactly the sections in the classified kernel of `g ≫ f`.
* `Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`: the isomorphism
  carries the classified projection of `g ≫ f` to the pullback of the classified projection of
  `f`.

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

/-- Over an affine open `V` of `Y'` that maps into an affine open `U` of `Y`, the pulled-back
projection kills a section of `π'^* M~` exactly when it lies in the classified kernel of `g ≫ f`.
See `pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff` for an arbitrary affine open of `Y'`. -/
private theorem pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff_of_le (h : g ≫ f = f')
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (s : Γ((Scheme.Modules.pullback π').obj (tilde M), V)) :
    ((classifiedQuotientπ f hf).pullbackOfEq hπ).app V s = 0 ↔
      s ∈ classifiedSectionsKernel f' hf' ⟨V, hV⟩ := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  have hU' := (Submodule.map_symm_eq_iff _).1 (classifiedSectionsKernel_map_symm f hf ⟨U, hU⟩)
  have hV' := (Submodule.map_symm_eq_iff _).1 (classifiedSectionsKernel_map_symm f' hf' ⟨V, hV⟩)
  rw [← Scheme.Modules.Hom.appₗ_apply, ← LinearMap.mem_ker,
    (classifiedQuotientπ f hf).ker_appₗ_pullbackOfEq_eq_span_image hπ hU hV hVU,
    ker_appₗ_classifiedQuotientπ f hf ⟨U, hU⟩]
  rw [← hU', ← hV', sectionsPoint_comp g hπ f hf hf' h hU hV hVU, map_toSubmodule_eq_span]
  simp only [Submodule.map_span, Submodule.map_coe, Set.image_image]
  refine iff_of_eq (congrArg (s ∈ Submodule.span _ ·) (Set.image_congr fun x _ ↦ ?_))
  have hx := g.bigSectionsRestrictLE_pullbackTildeToSections hπ hVU x
  rw [← π.pullbackTildeSectionsEquiv_toLinearMap M hU,
    ← π'.pullbackTildeSectionsEquiv_toLinearMap M hV,
    Scheme.Modules.bigSectionsRestrictLE_apply] at hx
  rwa [Iso.trans_hom, NatTrans.comp_app]

/-- **The pulled-back projection kills the classified kernel of `g ≫ f`.** -/
theorem classifiedKernelι_pullbackOfEq_classifiedQuotientπ (h : g ≫ f = f') :
    classifiedKernelι f' hf' ≫ (classifiedQuotientπ f hf).pullbackOfEq hπ = 0 :=
  classifiedKernelι_comp_eq_zero_of_app_eq_zero f' hf' _
    (U := fun V : {V : Y'.affineOpens // ∃ U : Y.affineOpens, V.val ≤ g ⁻¹ᵁ U.val} ↦ V.val.val)
    (fun V ↦ V.val.property) g.iSup_affineOpens_le_preimage_eq_top fun ⟨V, U, hVU⟩ s hs ↦
      (pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff_of_le g hπ f hf hf' h U.property V.property
        hVU s).2 hs

/-- The morphism from the quotient classified by `g ≫ f` to the pullback along `g` of the quotient
classified by `f`, induced by the pulled-back projection. -/
def classifiedQuotientPullbackHom (h : g ≫ f = f') :
    classifiedQuotient f' hf' ⟶ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  classifiedQuotientDesc f' hf' ((classifiedQuotientπ f hf).pullbackOfEq hπ)
    (classifiedKernelι_pullbackOfEq_classifiedQuotientπ g hπ f hf hf' h)

@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackHom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ classifiedQuotientPullbackHom g hπ f hf hf' h =
      (classifiedQuotientπ f hf).pullbackOfEq hπ := by
  rw [classifiedQuotientPullbackHom, classifiedQuotientπ_classifiedQuotientDesc]

instance isIso_classifiedQuotientPullbackHom (h : g ≫ f = f') :
    IsIso (classifiedQuotientPullbackHom g hπ f hf hf' h) := by
  rw [classifiedQuotientPullbackHom]
  exact isIso_classifiedQuotientDesc f' hf' _ _
    (U := fun V : {V : Y'.affineOpens // ∃ U : Y.affineOpens, V.val ≤ g ⁻¹ᵁ U.val} ↦ V.val.val)
    (fun V ↦ V.val.property) g.iSup_affineOpens_le_preimage_eq_top fun ⟨V, U, hVU⟩ s ↦
      (pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff_of_le g hπ f hf hf' h U.property V.property
        hVU s).1

/-- **Base change of classified quotients.** For a morphism `g : Y' ⟶ Y` and `f : Y ⟶ G(k, M)`
over `Spec R`, the quotient of `π'^* M~` classified by `g ≫ f` is the pullback along `g` of the
quotient classified by `f`, compatibly with the projections
(`Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`). -/
def classifiedQuotientPullbackIso (h : g ≫ f = f') :
    classifiedQuotient f' hf' ≅ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  asIso (classifiedQuotientPullbackHom g hπ f hf hf' h)

/-- Under the base change isomorphism, the classified projection of `g ≫ f` is the pullback of the
classified projection of `f`. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackIso_hom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ (classifiedQuotientPullbackIso g hπ f hf hf' h).hom =
      (classifiedQuotientπ f hf).pullbackOfEq hπ := by
  rw [classifiedQuotientPullbackIso, asIso_hom, classifiedQuotientπ_classifiedQuotientPullbackHom]

/-- **The kernel of the pulled-back projection on sections.** Over an affine open `V` of `Y'`, the
pulled-back projection kills a section of `π'^* M~` exactly when it lies in the classified kernel of
`g ≫ f`. -/
theorem pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff (h : g ≫ f = f') {V : Y'.Opens}
    (hV : IsAffineOpen V) (s : Γ((Scheme.Modules.pullback π').obj (tilde M), V)) :
    ((classifiedQuotientπ f hf).pullbackOfEq hπ).app V s = 0 ↔
      s ∈ classifiedSectionsKernel f' hf' ⟨V, hV⟩ := by
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((classifiedQuotientPullbackIso g hπ f hf hf' h).hom.app V)).injective
  rw [← classifiedQuotientπ_classifiedQuotientPullbackIso_hom g hπ f hf hf' h,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, map_eq_zero_iff _ hinj]
  exact classifiedQuotientπ_app_eq_zero_iff f' hf' ⟨V, hV⟩ s

/-- **The kernel of the pulled-back projection over an affine open.** For an affine open `V` of
`Y'`, the kernel of the pulled-back projection on the sections over `V`, read on `Γ(Y', V) ⊗[R] M`,
is the point classified by the restriction of `g ≫ f` to `V`. -/
theorem ker_quotientSectionsMap_pullbackOfEq_classifiedQuotientπ (h : g ≫ f = f') {V : Y'.Opens}
    (hV : IsAffineOpen V) :
    letI := π'.sectionsAlgebra V
    LinearMap.ker (quotientSectionsMap ((classifiedQuotientπ f hf).pullbackOfEq hπ) ⟨V, hV⟩) =
      (sectionsPoint f' hf' hV).toSubmodule := by
  let := π'.sectionsAlgebra V
  ext x
  rw [LinearMap.mem_ker, quotientSectionsMap_apply,
    pullbackOfEq_classifiedQuotientπ_app_eq_zero_iff g hπ f hf hf' h hV,
    pullbackTildeSectionsEquiv_mem_classifiedSectionsKernel_iff f' hf' ⟨V, hV⟩]

/-- **The classified quotient is the pullback of the universal quotient.** For `f : Y ⟶ G(k, M)`
over `Spec R`, the quotient classified by `f` is the pullback along `f` of the universal quotient
of `G(k, M)`. -/
def classifiedQuotientIsoPullbackSchemeUniversalQuotient :
    classifiedQuotient f hf ≅ (Scheme.Modules.pullback f).obj (schemeUniversalQuotient R M k) :=
  classifiedQuotientPullbackIso f hf (𝟙 _) (Category.id_comp _) hf (Category.comp_id f)

/-- Under the isomorphism with the pullback of the universal quotient, the classified projection of
`f` is the pullback along `f` of the universal projection. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientIsoPullbackSchemeUniversalQuotient_hom :
    classifiedQuotientπ f hf ≫ (classifiedQuotientIsoPullbackSchemeUniversalQuotient f hf).hom =
      (classifiedQuotientπ (𝟙 _) (Category.id_comp _)).pullbackOfEq hf := by
  rw [classifiedQuotientIsoPullbackSchemeUniversalQuotient,
    classifiedQuotientπ_classifiedQuotientPullbackIso_hom]

end Module.Grassmannian
