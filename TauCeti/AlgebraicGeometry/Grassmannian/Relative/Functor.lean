/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.CategoryTheory.Category.Basic

import TauCeti.AlgebraicGeometry.Scheme.Sections.Tower
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.RingTheory.TensorProduct.BaseChange.Kernel

/-!
# The relative Grassmannian represents finite locally free quotients

Let `E` be a quasi-coherent sheaf on a scheme `X` and `k` a natural number. For a morphism
`g : T ⟶ X`, morphisms `T ⟶ G(k, E)` over `g` correspond to the finite locally free rank-`k`
quotients of `g^* E` (`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified`). This file
proves that the correspondence is natural in `T`, so that `G(k, E)` represents the functor of such
quotients with universal object the universal quotient (compare EGA I, 9.7.4):

* for `h : T' ⟶ T` and a quotient `q : g^* E ⟶ Q`, the morphism classifying the pullback of `q`
  along `h` is `h` followed by the morphism classifying `q`
  (`AlgebraicGeometry.Scheme.Modules.Hom.comp_grassmannianClassifyingHom`);
* for `f : T ⟶ G(k, E)` over `g`, the quotient classified by `h ≫ f` is the pullback along `h` of
  the quotient classified by `f`
  (`AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedQuotientPullbackIso`);
* in particular the quotient classified by `f` is the pullback along `f` of the universal quotient
  (`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalQuotientPullbackIso`);
* the same holds for the kernels of these quotients
  (`AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedKernelPullbackIso`,
  `AlgebraicGeometry.Scheme.Hom.grassmannianUniversalKernelPullbackIso`), because a short exact
  sequence with finite locally free last term stays exact under pullback;
* a quotient `q` is the pullback of the universal quotient along any morphism that classifies `q`
  (`AlgebraicGeometry.Scheme.Modules.Hom.pullbackGrassmannianUniversalQuotientIsoOfEq`).

Both sides of the first statement are morphisms `T' ⟶ G(k, E)`, compared on the affine opens `V'`
of `T'` mapping into an affine open `V` of `T` which maps into an affine open `W` of `X`. There the
part of `G(k, E)` over `W` is the Grassmannian scheme of `Γ(E, W)`, the two restrictions are points
of it over `Γ(T', V')`, and they agree because `Γ((h ≫ g)^* E, V')` is the base change of
`Γ(g^* E, V)` along `Γ(T, V) → Γ(T', V')`, so that by right exactness of the tensor product the
kernel of the pulled-back quotient over `V'` is spanned by the kernel of `q` over `V`
(`IsBaseChange.ker_eq_span_image_ker_of_surjective`). This adapts the argument for an affine base,
`Module.Grassmannian.classifiedQuotientPullbackIso`
(`TauCeti.AlgebraicGeometry.Grassmannian.Quotient.BaseChange`), to a general base `X`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the quotient
  convention for Grassmannians.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian

namespace AlgebraicGeometry.Scheme

open Modules TauCeti.AlgebraicGeometry

variable {X T T' : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ} {g : T ⟶ X}

namespace Modules.Hom

variable {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj E ⟶ Q.obj) [Epi q]
  (hk : ∀ x, Q.rank x = k)

/-- The restriction of the classifying morphism of `q` to an affine open `V` of `T` lying over an
affine open `W` of `X` is the point of `G(k, Γ(E, W))` over `Γ(T, V)` obtained from the kernel of
`q` over `V` through `Γ(g^* E, V) ≃ Γ(T, V) ⊗[Γ(X, W)] Γ(E, W)`. -/
theorem fromSpec_grassmannianClassifyingHom {W : X.affineOpens} {V : T.affineOpens}
    (hVW : V.val ≤ g ⁻¹ᵁ W.val) :
    letI := (g.appLE W V hVW).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback g).obj E, V) (g.appLE W V hVW).hom
    letI := IsScalarTower.of_compHom Γ(X, W) Γ(T, V) Γ((Modules.pullback g).obj E, V)
    V.property.fromSpec ≫ q.grassmannianClassifyingHom hk =
      toSchemeHom ((g.isBaseChange_pullbackSectionsLE_appLE E W.property V.property
        hVW).grassmannianEquiv Γ(T, V) ((q.grassmannianQuotientPoint hk V).baseChange Γ(T, V))) ≫
        E.grassmannianι k W := by
  let := (g.appLE W V hVW).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback g).obj E, V) (g.appLE W V hVW).hom
  have := IsScalarTower.of_compHom Γ(X, W) Γ(T, V) Γ((Modules.pullback g).obj E, V)
  rw [← g.grassmannianPullbackSection_pullbackGrassmannianHom (q.grassmannianClassifyingHom hk)
      (q.grassmannianClassifyingHom_toBase hk),
    grassmannianPullbackSection_grassmannianClassifyingHom, fromSpec_grassmannianSection_assoc,
    g.grassmannianι_pullbackGrassmannianHom E k hVW,
    IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom_assoc]

variable (h : T' ⟶ T)

/-- Over affine opens `V` of `T` and `V' ≤ h⁻¹ V` of `T'`, for `α : h^* M ⟶ N` inducing an
isomorphism on sections over `V'`, pulling sections of `M` back along `h` and applying `α` is a
`Γ(T, V)`-linear map `ψ` exhibiting `Γ(N, V')` as the base change of `Γ(M, V)` along
`Γ(T, V) → Γ(T', V')`. -/
private theorem exists_isBaseChange_app_pullbackSectionsLE {M : T.Modules} [M.IsQuasicoherent]
    {N : T'.Modules} (α : (Modules.pullback h).obj M ⟶ N) {V : T.affineOpens}
    {V' : T'.affineOpens} (hV'V : V'.val ≤ h ⁻¹ᵁ V.val) [IsIso (α.app V')] :
    letI := (h.appLE V V' hV'V).hom.toAlgebra
    letI := Module.compHom Γ(N, V') (h.appLE V V' hV'V).hom
    letI := IsScalarTower.of_compHom Γ(T, V) Γ(T', V') Γ(N, V')
    ∃ ψ : Γ(M, V) →ₗ[Γ(T, V)] Γ(N, V'),
      (∀ s, ψ s = α.app V' (h.pullbackSectionsLE M V V' hV'V s)) ∧ IsBaseChange Γ(T', V') ψ := by
  let := (h.appLE V V' hV'V).hom.toAlgebra
  let := Module.compHom Γ(N, V') (h.appLE V V' hV'V).hom
  have := IsScalarTower.of_compHom Γ(T, V) Γ(T', V') Γ(N, V')
  let ψ : Γ(M, V) →ₗ[Γ(T, V)] Γ(N, V') :=
    ((α.appₗ V').comp (h.pullbackSectionsLE M V V' hV'V)).toLinearMapOfCompHom fun r s ↦ by
      rw [← algebraMap_smul Γ(T', V') r s, RingHom.algebraMap_toAlgebra]
  have hψ (s : Γ(M, V)) : ψ s = α.app V' (h.pullbackSectionsLE M V V' hV'V s) := by
    rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.comp_apply, Hom.appₗ_apply]
  exact ⟨ψ, hψ, h.isBaseChange_app_pullbackSectionsLE_of_isIso M α V.property V'.property hV'V
    (fun _ ↦ rfl) ψ hψ⟩

/-- Over affine opens `V` of `T` and `V' ≤ h⁻¹ V` of `T'`, the kernel of a pullback `q'` of `q`
along `h` is spanned by the image of the kernel of `q` under pulling sections of `g^* E` back to
`(h ≫ g)^* E`. -/
private theorem ker_appₗ_eq_span_image {Q' : FiniteLocallyFreeSheaf T'}
    (q' : (Modules.pullback (h ≫ g)).obj E ⟶ Q'.obj) (e : (Modules.pullback h).obj Q.obj ≅ Q'.obj)
    (he : (Modules.pullbackComp h g).inv.app E ≫ (Modules.pullback h).map q ≫ e.hom = q')
    {V : T.affineOpens} {V' : T'.affineOpens} (hV'V : V'.val ≤ h ⁻¹ᵁ V.val) :
    LinearMap.ker (q'.appₗ V') = Submodule.span Γ(T', V')
      ((fun s ↦ ((Modules.pullbackComp h g).hom.app E).app V' (h.pullbackSectionsLE _ V V' hV'V s))
        '' LinearMap.ker (q.appₗ V)) := by
  -- Both pullbacks of sections are `Γ(T, V)`-linear for the actions through `h.appLE V V' hV'V`.
  let := (h.appLE V V' hV'V).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback (h ≫ g)).obj E, V') (h.appLE V V' hV'V).hom
  have := IsScalarTower.of_compHom Γ(T, V) Γ(T', V') Γ((Modules.pullback (h ≫ g)).obj E, V')
  let := Module.compHom Γ(Q'.obj, V') (h.appLE V V' hV'V).hom
  have := IsScalarTower.of_compHom Γ(T, V) Γ(T', V') Γ(Q'.obj, V')
  obtain ⟨ψ, hψ, hψbc⟩ :=
    exists_isBaseChange_app_pullbackSectionsLE h ((Modules.pullbackComp h g).hom.app E) hV'V
  obtain ⟨j, hj, hjbc⟩ := exists_isBaseChange_app_pullbackSectionsLE h e.hom hV'V
  rw [← Set.image_congr fun s _ ↦ hψ s]
  refine IsBaseChange.ker_eq_span_image_ker_of_surjective hψbc hjbc
    (q.appₗ_surjective_of_epi_of_isAffineOpen V V.property) (q'.appₗ V') fun t ↦ ?_
  subst he
  simp only [Hom.appₗ_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hψ, hj]
  rw [← Iso.app_hom, ← Iso.app_inv, Iso.modules_hom_inv_id_app_apply,
    Scheme.Hom.pullbackSectionsLE_naturality]

/-- Over affine opens `V' ≤ h⁻¹ V` of `T'` and `V ≤ g⁻¹ W` of `T`, the point of the Grassmannian
scheme of `Γ(E, W)` over `Γ(T', V')` given by the kernel of a pullback `q'` of `q` over `V'` is the
base change along `Γ(T, V) → Γ(T', V')` of the point given by the kernel of `q` over `V`. -/
@[reassoc]
private theorem specMap_appLE_toSchemeHom_grassmannianQuotientPoint
    {Q' : FiniteLocallyFreeSheaf T'} (q' : (Modules.pullback (h ≫ g)).obj E ⟶ Q'.obj) [Epi q']
    (hk' : ∀ x, Q'.rank x = k) (e : (Modules.pullback h).obj Q.obj ≅ Q'.obj)
    (he : (Modules.pullbackComp h g).inv.app E ≫ (Modules.pullback h).map q ≫ e.hom = q')
    {V' : T'.affineOpens} {V : T.affineOpens} {W : X.affineOpens} (hV'V : V'.val ≤ h ⁻¹ᵁ V.val)
    (hVW : V.val ≤ g ⁻¹ᵁ W.val) (hV'W : V'.val ≤ (h ≫ g) ⁻¹ᵁ W.val := fun _ hx ↦ hVW (hV'V hx)) :
    letI := (g.appLE W V hVW).hom.toAlgebra
    letI := ((h ≫ g).appLE W V' hV'W).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback g).obj E, V) (g.appLE W V hVW).hom
    letI := IsScalarTower.of_compHom Γ(X, W) Γ(T, V) Γ((Modules.pullback g).obj E, V)
    letI := Module.compHom Γ((Modules.pullback (h ≫ g)).obj E, V') ((h ≫ g).appLE W V' hV'W).hom
    letI := IsScalarTower.of_compHom Γ(X, W) Γ(T', V') Γ((Modules.pullback (h ≫ g)).obj E, V')
    Spec.map (h.appLE V V' hV'V) ≫
        toSchemeHom ((g.isBaseChange_pullbackSectionsLE_appLE E W.property V.property
          hVW).grassmannianEquiv Γ(T, V) ((q.grassmannianQuotientPoint hk V).baseChange Γ(T, V))) =
      toSchemeHom (((h ≫ g).isBaseChange_pullbackSectionsLE_appLE E W.property V'.property
        hV'W).grassmannianEquiv Γ(T', V') ((q'.grassmannianQuotientPoint hk' V').baseChange
          Γ(T', V'))) := by
  let := (g.appLE W V hVW).hom.toAlgebra
  let := ((h ≫ g).appLE W V' hV'W).hom.toAlgebra
  let := (h.appLE V V' hV'V).hom.toAlgebra
  have := h.isScalarTower_appLE g hVW hV'V
  -- The algebra map `Γ(T, V) → Γ(T', V')` of the scalar tower is `h.appLE V V' hV'V`.
  have happLE : h.appLE V V' hV'V = CommRingCat.ofHom
      ((IsScalarTower.toAlgHom Γ(X, W) Γ(T, V) Γ(T', V') : Γ(T, V) →+* Γ(T', V'))) := by
    ext r
    rw [CommRingCat.hom_ofHom, AlgHom.coe_toRingHom, IsScalarTower.toAlgHom_apply,
      RingHom.algebraMap_toAlgebra]
  rw [happLE, ← toSchemeHom_map]
  congr 1
  -- `Γ((h ≫ g)^* E, V')` is the base change of `Γ(g^* E, V)`, through `ψ`.
  let FE := (Modules.pullback g).obj E
  let FE' := (Modules.pullback (h ≫ g)).obj E
  let := Module.compHom Γ(FE, V) (g.appLE W V hVW).hom
  have := IsScalarTower.of_compHom Γ(X, W) Γ(T, V) Γ(FE, V)
  let := Module.compHom Γ(FE', V') ((h ≫ g).appLE W V' hV'W).hom
  have := IsScalarTower.of_compHom Γ(X, W) Γ(T', V') Γ(FE', V')
  let := Module.compHom Γ(FE', V') (h.appLE V V' hV'V).hom
  have := IsScalarTower.of_compHom Γ(T, V) Γ(T', V') Γ(FE', V')
  have : IsScalarTower Γ(X, W) Γ(T, V) Γ(FE', V') := .to₁₂₄ _ _ Γ(T', V') _
  obtain ⟨ψ, hψs, hψ⟩ :=
    exists_isBaseChange_app_pullbackSectionsLE h ((Modules.pullbackComp h g).hom.app E) hV'V
  have hVW₁ := g.isBaseChange_pullbackSectionsLE_appLE E W.property V.property hVW
  -- The base change `Γ(E, W) → Γ((h ≫ g)^* E, V')` is the composite through `Γ(g^* E, V)`.
  rw [show IsScalarTower.toAlgHom Γ(X, W) Γ(T, V) Γ(T', V') =
      (Algebra.ofId Γ(T, V) Γ(T', V')).restrictScalars Γ(X, W) from AlgHom.ext fun r ↦ by
        rw [IsScalarTower.toAlgHom_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply],
    ← IsBaseChange.grassmannianEquiv_map, map_baseChange,
    ← hVW₁.grassmannianEquiv_grassmannianEquiv hψ _ (LinearMap.ext fun m ↦ by
      simp only [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, Function.comp_apply, hψs]
      exact (Scheme.Hom.pullbackSectionsLE_comp_hom g E W h V hVW hV'V m).symm)]
  refine congrArg _ ((hψ.grassmannianEquiv_self_baseChange_eq_baseChange_iff _ _).2 ?_).symm
  rw [toSubmodule_grassmannianQuotientPoint, toSubmodule_grassmannianQuotientPoint]
  rw [Set.image_congr fun s _ ↦ hψs s]
  exact ker_appₗ_eq_span_image q h q' e he hV'V

variable {g' : T' ⟶ X} (hg : h ≫ g = g')

/-- **The classifying morphism commutes with base change.** Let `h : T' ⟶ T` with `h ≫ g = g'`,
and let `q' : g'^* E ⟶ Q'` be the pullback along `h` of a quotient `q : g^* E ⟶ Q`, in the sense
that `q'` is `h^* q`, read through `g'^* E ≅ (h ≫ g)^* E ≅ h^* g^* E`, followed by an isomorphism
`e : h^* Q ≅ Q'`. Then `h` followed by the morphism classifying `q` is the morphism classifying
`q'`. -/
theorem comp_grassmannianClassifyingHom {Q' : FiniteLocallyFreeSheaf T'}
    (q' : (Modules.pullback g').obj E ⟶ Q'.obj) [Epi q'] (hk' : ∀ x, Q'.rank x = k)
    (e : (Modules.pullback h).obj Q.obj ≅ Q'.obj)
    (he : (Modules.pullbackCongr hg.symm).hom.app E ≫ (Modules.pullbackComp h g).inv.app E ≫
      (Modules.pullback h).map q ≫ e.hom = q') :
    h ≫ q.grassmannianClassifyingHom hk = q'.grassmannianClassifyingHom hk' := by
  subst hg
  replace he : (Modules.pullbackComp h g).inv.app E ≫ (Modules.pullback h).map q ≫ e.hom = q' := by
    simpa only [Modules.pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
      using he
  -- Compare both sides over affine opens `V' ≤ h⁻¹ V` and `V ≤ g⁻¹ W`, as points of the
  -- Grassmannian scheme of `Γ(E, W)` over `Γ(T', V')`.
  refine Scheme.hom_ext_of_isOpenCover_fromSpec (h.isOpenCover_affineTriple g)
    fun ⟨(V', V, W), hV'V, hVW⟩ ↦ ?_
  have hV'W : V'.val ≤ (h ≫ g) ⁻¹ᵁ W.val := fun x hx ↦ hVW (hV'V hx)
  rw [fromSpec_grassmannianClassifyingHom _ _ hV'W,
    ← IsAffineOpen.SpecMap_appLE_fromSpec_assoc h V.property V'.property hV'V,
    fromSpec_grassmannianClassifyingHom _ _ hVW,
    specMap_appLE_toSchemeHom_grassmannianQuotientPoint_assoc q hk h q' hk' e he hV'V hVW]

end Modules.Hom

namespace Hom

variable (h : T' ⟶ T) {g' : T' ⟶ X} (hg : h ≫ g = g') (f : T ⟶ grassmannian E k)
  (hf : f ≫ grassmannianToBase E k = g)

/-- The pullback along `h` of the projection onto the quotient classified by `f`, as a quotient of
`g'^* E` onto a finite locally free sheaf on `T'`. -/
def pullbackGrassmannianClassifiedQuotientπ :
    (Modules.pullback g').obj E ⟶
      ((FiniteLocallyFreeSheaf.pullback h).obj (g.grassmannianClassifiedQuotient f hf)).obj :=
  (Modules.pullbackCongr hg.symm).hom.app E ≫ (Modules.pullbackComp h g).inv.app E ≫
    (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ f hf) ≫
      ((FiniteLocallyFreeSheaf.pullbackCompιIso h).app _).inv

instance epi_pullbackGrassmannianClassifiedQuotientπ :
    Epi (pullbackGrassmannianClassifiedQuotientπ h hg f hf) := by
  have : (Modules.pullback h).IsLeftAdjoint := (pullbackPushforwardAdjunction h).isLeftAdjoint
  rw [pullbackGrassmannianClassifiedQuotientπ]
  infer_instance

/-- As a morphism to the pullback along `h` of the sheaf underlying the quotient classified by `f`,
`pullbackGrassmannianClassifiedQuotientπ` is the pullback along `h` of the projection onto that
quotient. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianClassifiedQuotientπ_eqToHom :
    pullbackGrassmannianClassifiedQuotientπ h hg f hf ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h
          (g.grassmannianClassifiedQuotient f hf)) =
      (Modules.pullbackCongr hg.symm).hom.app E ≫ (Modules.pullbackComp h g).inv.app E ≫
        (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ f hf) := by
  simp [pullbackGrassmannianClassifiedQuotientπ]

/-- The pullback along `h` of the projection onto the quotient classified by `f` is classified by
`h ≫ f`. -/
@[simp]
theorem grassmannianClassifyingHom_pullbackGrassmannianClassifiedQuotientπ :
    (pullbackGrassmannianClassifiedQuotientπ h hg f hf).grassmannianClassifyingHom
        (fun _ ↦ by simp) = h ≫ f := by
  rw [← (g.grassmannianClassifiedQuotientπ f hf).comp_grassmannianClassifyingHom
      (g.rank_grassmannianClassifiedQuotient f hf) h hg _ _
      ((FiniteLocallyFreeSheaf.pullbackCompιIso h).app _).symm
      (by simp [pullbackGrassmannianClassifiedQuotientπ]),
    Modules.Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]

variable {f' : T' ⟶ grassmannian E k} (hf' : f' ≫ grassmannianToBase E k = g')

/-- **Base change of classified quotients.** For `h : T' ⟶ T` and `f : T ⟶ G(k, E)` over
`g : T ⟶ X`, the quotient of `g'^* E` classified by `f' = h ≫ f` is the pullback along `h` of the
quotient classified by `f`, compatibly with the projections from `g'^* E ≅ h^* g^* E`
(`grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom`). -/
def grassmannianClassifiedQuotientPullbackIso (hff : h ≫ f = f') :
    (g'.grassmannianClassifiedQuotient f' hf').obj ≅
      (Modules.pullback h).obj (g.grassmannianClassifiedQuotient f hf).obj :=
  (pullbackGrassmannianClassifiedQuotientπ h hg f hf).grassmannianClassifiedQuotientIsoOfEq
      (fun _ ↦ by simp) f' hf'
      ((grassmannianClassifyingHom_pullbackGrassmannianClassifiedQuotientπ h hg f hf).trans
        hff).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompιIso h).app _

/-- Under the base change isomorphism, the projection onto the quotient classified by `h ≫ f` is
the pullback along `h` of the projection onto the quotient classified by `f`. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom
    (hff : h ≫ f = f') :
    g'.grassmannianClassifiedQuotientπ f' hf' ≫
        (grassmannianClassifiedQuotientPullbackIso h hg f hf hf' hff).hom =
      (Modules.pullbackCongr hg.symm).hom.app E ≫ (Modules.pullbackComp h g).inv.app E ≫
        (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ f hf) := by
  rw [grassmannianClassifiedQuotientPullbackIso, Iso.trans_hom,
    Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom_assoc,
    Iso.app_hom, FiniteLocallyFreeSheaf.pullbackCompιIso_hom_app,
    pullbackGrassmannianClassifiedQuotientπ_eqToHom]

/-- **The classified quotient is the pullback of the universal quotient.** For `f : T ⟶ G(k, E)`
over `g : T ⟶ X`, the quotient of `g^* E` classified by `f` is the pullback along `f` of the
universal quotient on `G(k, E)`, compatibly with the projections
(`grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom`). -/
def grassmannianUniversalQuotientPullbackIso :
    (g.grassmannianClassifiedQuotient f hf).obj ≅
      (Modules.pullback f).obj (grassmannianUniversalQuotient E k).obj :=
  grassmannianClassifiedQuotientPullbackIso (h := f) (hg := hf) (f := 𝟙 _)
    (hf := Category.id_comp _) (hf' := hf) (hff := Category.comp_id f)

/-- Under the isomorphism with the pullback of the universal quotient, the projection onto the
quotient classified by `f` is the pullback along `f` of the universal projection. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom :
    g.grassmannianClassifiedQuotientπ f hf ≫
        (grassmannianUniversalQuotientPullbackIso f hf).hom =
      (Modules.pullbackCongr hf.symm).hom.app E ≫
        (Modules.pullbackComp f (grassmannianToBase E k)).inv.app E ≫
          (Modules.pullback f).map (grassmannianUniversalQuotientπ E k) :=
  grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom (h := f) (hg := hf)
    (f := 𝟙 _) (hf := Category.id_comp _) (hf' := hf) (hff := Category.comp_id f)

end Hom

namespace Modules.Hom

variable {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj E ⟶ Q.obj) [Epi q]
  (hk : ∀ x, Q.rank x = k) {f : T ⟶ grassmannian E k} (h : f = q.grassmannianClassifyingHom hk)

/-- **A quotient is the pullback of the universal quotient along a morphism classifying it.** For
`f = q.grassmannianClassifyingHom hk : T ⟶ G(k, E)`, which lies over `g : T ⟶ X`, the pullback along
`f` of the universal quotient is the target of `q`, compatibly with the projections from `g^* E`
(`pullback_map_grassmannianUniversalQuotientπ_pullbackGrassmannianUniversalQuotientIsoOfEq_hom`). -/
def pullbackGrassmannianUniversalQuotientIsoOfEq :
    (Modules.pullback f).obj (grassmannianUniversalQuotient E k).obj ≅ Q.obj :=
  have hf : f ≫ grassmannianToBase E k = g := by rw [h, grassmannianClassifyingHom_toBase]
  (Scheme.Hom.grassmannianUniversalQuotientPullbackIso f hf).symm ≪≫
    q.grassmannianClassifiedQuotientIsoOfEq hk f hf h

/-- The pullback of the universal projection along a morphism `f` classifying `q`, followed by the
isomorphism onto the target of `q`, is `q`. -/
@[reassoc (attr := simp)]
theorem
    pullback_map_grassmannianUniversalQuotientπ_pullbackGrassmannianUniversalQuotientIsoOfEq_hom :
    (Modules.pullbackCongr (show g = f ≫ grassmannianToBase E k by
        rw [h, grassmannianClassifyingHom_toBase])).hom.app E ≫
      (Modules.pullbackComp f (grassmannianToBase E k)).inv.app E ≫
        (Modules.pullback f).map (grassmannianUniversalQuotientπ E k) ≫
          (q.pullbackGrassmannianUniversalQuotientIsoOfEq hk h).hom = q := by
  have hf : f ≫ grassmannianToBase E k = g := by rw [h, grassmannianClassifyingHom_toBase]
  rw [pullbackGrassmannianUniversalQuotientIsoOfEq, Iso.trans_hom, Iso.symm_hom,
    ← Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom_assoc
      f hf,
    Iso.hom_inv_id_assoc, grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom]

end Modules.Hom

namespace Hom

-- For kernels, `h ≫ g = g'` is derived from the other equations, so it is not a variable here.
variable (h : T' ⟶ T) {g' : T' ⟶ X} (f : T ⟶ grassmannian E k)
  (hf : f ≫ grassmannianToBase E k = g) {f' : T' ⟶ grassmannian E k}
  (hf' : f' ≫ grassmannianToBase E k = g')

/-- The projection onto the quotient classified by `h ≫ f`, as an arrow, is the pullback along `h`
of the projection onto the quotient classified by `f`. -/
private def pullbackGrassmannianClassifiedQuotientπArrowIso (hff : h ≫ f = f') :
    Arrow.mk (g'.grassmannianClassifiedQuotientπ f' hf') ≅
      Arrow.mk ((Modules.pullback h).map (g.grassmannianClassifiedQuotientπ f hf)) :=
  have hg := Category.comp_eq_of_comp_eq hff hf hf'
  Arrow.isoMk ((Modules.pullbackComp h g).app E ≪≫ (Modules.pullbackCongr hg).app E).symm
    (grassmannianClassifiedQuotientPullbackIso h hg f hf hf' hff) (by subst hg; simp)

private theorem pullbackGrassmannianClassifiedQuotientπArrowIso_inv_left (hff : h ≫ f = f') :
    (pullbackGrassmannianClassifiedQuotientπArrowIso h f hf hf' hff).inv.left =
      (Modules.pullbackComp h g).hom.app E ≫
        (Modules.pullbackCongr (Category.comp_eq_of_comp_eq hff hf hf')).hom.app E := by
  simp [pullbackGrassmannianClassifiedQuotientπArrowIso]

/-- **Base change of classified kernels.** For `h : T' ⟶ T` and `f : T ⟶ G(k, E)` over
`g : T ⟶ X`, let `g' = h ≫ g` and `f' = h ≫ f`. The kernel of the quotient of `g'^* E` classified by
`f'` is the pullback along `h` of the kernel of the quotient classified by `f`, compatibly with the
inclusions into `g'^* E ≅ h^* g^* E`
(`grassmannianClassifiedKernelPullbackIso_inv_grassmannianClassifiedKernelι`). -/
def grassmannianClassifiedKernelPullbackIso (hff : h ≫ f = f') :
    g'.grassmannianClassifiedKernel f' hf' ≅
      (Modules.pullback h).obj (g.grassmannianClassifiedKernel f hf) :=
  KernelFork.mapIsoOfIsLimit (g'.shortExact_grassmannianClassifiedKernel f' hf').fIsKernel
    (shortExact_map_pullback_of_isFiniteLocallyFree_X₃ h
      (g.shortExact_grassmannianClassifiedKernel f hf)
      (g.grassmannianClassifiedQuotient f hf).property).fIsKernel
    (pullbackGrassmannianClassifiedQuotientπArrowIso h f hf hf' hff)

/-- Under the base change isomorphism, the inclusion of the kernel classified by `h ≫ f` is the
pullback along `h` of the inclusion of the kernel classified by `f`. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedKernelPullbackIso_inv_grassmannianClassifiedKernelι
    (hff : h ≫ f = f') :
    (grassmannianClassifiedKernelPullbackIso h f hf hf' hff).inv ≫
        g'.grassmannianClassifiedKernelι f' hf' =
      (Modules.pullback h).map (g.grassmannianClassifiedKernelι f hf) ≫
        (Modules.pullbackComp h g).hom.app E ≫
          (Modules.pullbackCongr (Category.comp_eq_of_comp_eq hff hf hf')).hom.app E := by
  rw [← pullbackGrassmannianClassifiedQuotientπArrowIso_inv_left h f hf hf' hff,
    grassmannianClassifiedKernelPullbackIso, KernelFork.mapIsoOfIsLimit_inv]
  exact KernelFork.mapOfIsLimit_ι _ (g'.shortExact_grassmannianClassifiedKernel f' hf').fIsKernel _

/-- **The classified kernel is the pullback of the universal kernel.** For `f : T ⟶ G(k, E)` over
`g : T ⟶ X`, the kernel of the quotient of `g^* E` classified by `f` is the pullback along `f` of
the kernel of the universal quotient on `G(k, E)`, compatibly with the inclusions
(`grassmannianUniversalKernelPullbackIso_inv_grassmannianClassifiedKernelι`). -/
def grassmannianUniversalKernelPullbackIso :
    g.grassmannianClassifiedKernel f hf ≅
      (Modules.pullback f).obj (grassmannianUniversalKernel E k) :=
  grassmannianClassifiedKernelPullbackIso (h := f) (f := 𝟙 _) (hf := Category.id_comp _)
    (hf' := hf) (hff := Category.comp_id f)

/-- Under the isomorphism with the pullback of the universal kernel, the inclusion of the kernel
classified by `f` is the pullback along `f` of the universal inclusion. -/
@[reassoc (attr := simp)]
theorem grassmannianUniversalKernelPullbackIso_inv_grassmannianClassifiedKernelι :
    (grassmannianUniversalKernelPullbackIso f hf).inv ≫ g.grassmannianClassifiedKernelι f hf =
      (Modules.pullback f).map (grassmannianUniversalKernelι E k) ≫
        (Modules.pullbackComp f (grassmannianToBase E k)).hom.app E ≫
          (Modules.pullbackCongr hf).hom.app E :=
  grassmannianClassifiedKernelPullbackIso_inv_grassmannianClassifiedKernelι (h := f) (f := 𝟙 _)
    (hf := Category.id_comp _) (hf' := hf) (hff := Category.comp_id f)

end Hom

end AlgebraicGeometry.Scheme
