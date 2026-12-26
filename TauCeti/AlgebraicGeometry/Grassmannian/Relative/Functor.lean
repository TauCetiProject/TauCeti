/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Modules.Pullback.OfEq
public import TauCeti.CategoryTheory.Category.Basic

import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineKernel
import TauCeti.AlgebraicGeometry.Scheme.Sections.Tower
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# The quotients classified by the relative Grassmannian are natural in the test scheme

Let `E` be a quasi-coherent sheaf on a scheme `X` and `k` a natural number. For a morphism
`g : T ⟶ X`, morphisms `T ⟶ G(k, E)` over `g` correspond to the finite locally free rank-`k`
quotients of `g^* E` (`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified`). This file
proves that the correspondence is natural in `T`, and that every such quotient is the pullback of
the universal quotient along a unique morphism over `g` (compare EGA I, 9.7.4):

* for `h : T' ⟶ T` and a quotient `q : g^* E ⟶ Q`, the morphism classifying the pullback of `q`
  along `h`, or any rank-`k` quotient that factors through it, is `h` followed by the morphism
  classifying `q`
  (`AlgebraicGeometry.Scheme.Modules.Hom.comp_grassmannianClassifyingHom`);
* for `f : T ⟶ G(k, E)` over `g`, the quotient classified by `h ≫ f` is the pullback along `h` of
  the quotient classified by `f`
  (`AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedQuotientPullbackIso`);
* in particular the quotient classified by `f` is the pullback along `f` of the universal quotient
  (`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalQuotientPullbackIso`), and every
  finite locally free rank-`k` quotient is the pullback of the universal quotient along the morphism
  classifying it
  (`AlgebraicGeometry.Scheme.Modules.Hom.pullbackGrassmannianUniversalQuotientIso`). No other
  morphism `T ⟶ G(k, E)` over `g` pulls the universal quotient back to the given one, which is the
  universal property of the universal quotient
  (`AlgebraicGeometry.Scheme.Modules.Hom.existsUnique_pullbackOfEq_grassmannianUniversalQuotientπ`);
* the kernel of the quotient classified by `h ≫ f` is the pullback along `h` of the kernel of the
  quotient classified by `f`
  (`AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedKernelPullbackIso`), and the latter is the
  pullback along `f` of the universal kernel
  (`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalKernelPullbackIso`), because a short exact
  sequence with finite locally free last term stays exact under pullback.

Pullbacks of quotients are formed by `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq`. The
functor itself and its representation by `G(k, E)` are in
`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Representable`.

Both sides of the first statement are morphisms `T' ⟶ G(k, E)`, compared on the affine opens `V'`
of `T'` mapping into an affine open `V` of `T` which maps into an affine open `W` of `X`. There the
part of `G(k, E)` over `W` is the Grassmannian scheme of `Γ(E, W)`, the two restrictions are points
of it over `Γ(T', V')`, and they agree because `Γ((h ≫ g)^* E, V')` is the base change of
`Γ(g^* E, V)` along `Γ(T, V) → Γ(T', V')`, so that by right exactness of the tensor product the
kernel of the pulled-back quotient over `V'` is spanned by the kernel of `q` over `V`
(`AlgebraicGeometry.Scheme.Modules.Hom.ker_appₗ_pullbackOfEq_eq_span_image`). This adapts the
argument for an affine base, `Module.Grassmannian.classifiedQuotientPullbackIso`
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

/-- Over affine opens `V' ≤ h⁻¹ V` of `T'` and `V ≤ g⁻¹ W` of `T`, the point of the Grassmannian
scheme of `Γ(E, W)` over `Γ(T', V')` given by the kernel of the pullback of `q` along `h` over `V'`
is the base change along `Γ(T, V) → Γ(T', V')` of the point given by the kernel of `q` over `V`. -/
@[reassoc]
private theorem specMap_appLE_toSchemeHom_grassmannianQuotientPoint
    (hQ : isFiniteLocallyFree T' ((Modules.pullback h).obj Q.obj))
    (hk' : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Modules.pullback h).obj Q.obj, hQ⟩ x = k)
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
        hV'W).grassmannianEquiv Γ(T', V') ((grassmannianQuotientPoint (Q := ⟨_, hQ⟩)
          (q.pullbackOfEq rfl) hk' V').baseChange Γ(T', V'))) := by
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
  let ψ := h.appPullbackSectionsLEₗ FE ((Modules.pullbackComp h g).hom.app E) hV'V fun _ ↦ rfl
  have hψ : IsBaseChange Γ(T', V') ψ :=
    h.isBaseChange_app_pullbackSectionsLE_of_isIso FE _ V.property V'.property hV'V (fun _ ↦ rfl) ψ
      (h.appPullbackSectionsLEₗ_apply FE _ hV'V _)
  have hVW₁ := g.isBaseChange_pullbackSectionsLE_appLE E W.property V.property hVW
  -- The base change `Γ(E, W) → Γ((h ≫ g)^* E, V')` is the composite through `Γ(g^* E, V)`.
  rw [show IsScalarTower.toAlgHom Γ(X, W) Γ(T, V) Γ(T', V') =
      (Algebra.ofId Γ(T, V) Γ(T', V')).restrictScalars Γ(X, W) from AlgHom.ext fun r ↦ by
        rw [IsScalarTower.toAlgHom_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply],
    ← IsBaseChange.grassmannianEquiv_map, map_baseChange,
    ← hVW₁.grassmannianEquiv_grassmannianEquiv hψ _ (LinearMap.ext fun m ↦ by
      simp only [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, Function.comp_apply, ψ,
        Scheme.Hom.appPullbackSectionsLEₗ_apply]
      exact (Scheme.Hom.pullbackSectionsLE_comp_hom g E W h V hVW hV'V m).symm)]
  refine congrArg _ ((hψ.grassmannianEquiv_self_baseChange_eq_baseChange_iff _ _).2 ?_).symm
  rw [toSubmodule_grassmannianQuotientPoint, toSubmodule_grassmannianQuotientPoint,
    q.ker_appₗ_pullbackOfEq_eq_span_image rfl V.property V'.property hV'V]
  simp [ψ, FE]

variable {g' : T' ⟶ X} (hg : h ≫ g = g')

/-- **The classifying morphism commutes with base change.** Let `h : T' ⟶ T` with `h ≫ g = g'`,
and let `q : g^* E ⟶ Q` be a quotient of rank `k`. If a quotient `q' : g'^* E ⟶ Q'` of rank `k`
factors through the pullback `q.pullbackOfEq hg : g'^* E ⟶ h^* Q` of `q` along `h`, then `h`
followed by the morphism classifying `q` is the morphism classifying `q'`. -/
theorem comp_grassmannianClassifyingHom {Q' : FiniteLocallyFreeSheaf T'}
    (q' : (Modules.pullback g').obj E ⟶ Q'.obj) [Epi q'] (hk' : ∀ x, Q'.rank x = k)
    (m : (Modules.pullback h).obj Q.obj ⟶ Q'.obj) (hm : q.pullbackOfEq hg ≫ m = q') :
    h ≫ q.grassmannianClassifyingHom hk = q'.grassmannianClassifyingHom hk' := by
  subst hg
  -- By `m`, the quotients `q'` and `q.pullbackOfEq rfl` have the same classifying morphism.
  have hk₁ (x : T') : FiniteLocallyFreeSheaf.rank ⟨(Modules.pullback h).obj Q.obj,
      isFiniteLocallyFree_pullback h Q.property⟩ x = k := by
    rw [FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply, hk]
  rw [← grassmannianClassifyingHom_eq_of_comp_eq (Q := ⟨_, _⟩) (q.pullbackOfEq rfl) hk₁ q' hk' m hm]
  -- Compare both sides over affine opens `V' ≤ h⁻¹ V` and `V ≤ g⁻¹ W`, as points of the
  -- Grassmannian scheme of `Γ(E, W)` over `Γ(T', V')`.
  refine Scheme.hom_ext_of_isOpenCover_fromSpec (h.isOpenCover_affineTriple g)
    fun ⟨(V', V, W), hV'V, hVW⟩ ↦ ?_
  have hV'W : V'.val ≤ (h ≫ g) ⁻¹ᵁ W.val := fun x hx ↦ hVW (hV'V hx)
  rw [fromSpec_grassmannianClassifyingHom _ _ hV'W,
    ← IsAffineOpen.SpecMap_appLE_fromSpec_assoc h V.property V'.property hV'V,
    fromSpec_grassmannianClassifyingHom _ _ hVW,
    specMap_appLE_toSchemeHom_grassmannianQuotientPoint_assoc q hk h _ hk₁ hV'V hVW]

end Modules.Hom

namespace Hom

variable (h : T' ⟶ T) {g' : T' ⟶ X} (hg : h ≫ g = g') (f : T ⟶ grassmannian E k)
  (hf : f ≫ grassmannianToBase E k = g)

/-- The pullback along `h` of the projection onto the quotient classified by `f`, as a quotient of
`g'^* E` onto a finite locally free sheaf on `T'`. -/
def pullbackGrassmannianClassifiedQuotientπ :
    (Modules.pullback g').obj E ⟶
      ((FiniteLocallyFreeSheaf.pullback h).obj (g.grassmannianClassifiedQuotient f hf)).obj :=
  (g.grassmannianClassifiedQuotientπ f hf).pullbackOfEq hg ≫
    ((FiniteLocallyFreeSheaf.pullbackCompιIso h).app _).inv

instance epi_pullbackGrassmannianClassifiedQuotientπ :
    Epi (pullbackGrassmannianClassifiedQuotientπ h hg f hf) := by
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
      (g.grassmannianClassifiedQuotientπ f hf).pullbackOfEq hg := by
  simp [pullbackGrassmannianClassifiedQuotientπ]

/-- The pullback along `h` of the projection onto the quotient classified by `f` is classified by
`h ≫ f`. -/
@[simp]
theorem grassmannianClassifyingHom_pullbackGrassmannianClassifiedQuotientπ :
    (pullbackGrassmannianClassifiedQuotientπ h hg f hf).grassmannianClassifyingHom
        (fun _ ↦ by simp) = h ≫ f := by
  rw [← (g.grassmannianClassifiedQuotientπ f hf).comp_grassmannianClassifyingHom
      (g.rank_grassmannianClassifiedQuotient f hf) h hg _ _
      ((FiniteLocallyFreeSheaf.pullbackCompιIso h).app _).inv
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
      (g.grassmannianClassifiedQuotientπ f hf).pullbackOfEq hg := by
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
      (grassmannianUniversalQuotientπ E k).pullbackOfEq hf := by
  rw [grassmannianUniversalQuotientPullbackIso,
    grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom]

end Hom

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
    (grassmannianClassifiedQuotientPullbackIso h hg f hf hf' hff)
    (by subst hg; simp [Modules.Hom.pullbackOfEq_rfl])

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

namespace Modules.Hom

variable {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj E ⟶ Q.obj) [Epi q]
  (hk : ∀ x, Q.rank x = k)

/-- **A quotient is the pullback of the universal quotient along the morphism classifying it**,
compatibly with the projections from `g^* E`
(`pullbackOfEq_grassmannianUniversalQuotientπ_pullbackGrassmannianUniversalQuotientIso_hom`). -/
def pullbackGrassmannianUniversalQuotientIso :
    (Modules.pullback (q.grassmannianClassifyingHom hk)).obj
      (grassmannianUniversalQuotient E k).obj ≅ Q.obj :=
  (Scheme.Hom.grassmannianUniversalQuotientPullbackIso _
    (q.grassmannianClassifyingHom_toBase hk)).symm ≪≫ q.grassmannianClassifiedQuotientIso hk

/-- The pullback of the universal projection along the morphism classifying `q`, followed by the
isomorphism onto the target of `q`, is `q`. -/
@[reassoc (attr := simp)]
theorem pullbackOfEq_grassmannianUniversalQuotientπ_pullbackGrassmannianUniversalQuotientIso_hom :
    (grassmannianUniversalQuotientπ E k).pullbackOfEq (q.grassmannianClassifyingHom_toBase hk) ≫
      (q.pullbackGrassmannianUniversalQuotientIso hk).hom = q := by
  rw [← Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom]
  simp only [pullbackGrassmannianUniversalQuotientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom]

include hk in
/-- **The universal property of the universal quotient.** Every quotient `q : g^* E ⟶ Q` onto a
finite locally free sheaf of constant rank `k` is the pullback of the universal quotient along a
unique morphism `f : T ⟶ G(k, E)` over `g : T ⟶ X`, up to an isomorphism onto `Q` compatible with
the projections from `g^* E`. -/
theorem existsUnique_pullbackOfEq_grassmannianUniversalQuotientπ :
    ∃! f : T ⟶ grassmannian E k, ∃ (hf : f ≫ grassmannianToBase E k = g)
      (e : (pullback f).obj (grassmannianUniversalQuotient E k).obj ≅ Q.obj),
        (grassmannianUniversalQuotientπ E k).pullbackOfEq hf ≫ e.hom = q := by
  refine ⟨q.grassmannianClassifyingHom hk, ⟨q.grassmannianClassifyingHom_toBase hk,
    q.pullbackGrassmannianUniversalQuotientIso hk, by simp⟩, ?_⟩
  rintro f ⟨hf, e, he⟩
  -- The identity of `G(k, E)` classifies the universal quotient, so `f` classifies `q`.
  rw [← (grassmannianUniversalQuotientπ E k).comp_grassmannianClassifyingHom
    (rank_grassmannianUniversalQuotient E k) f hf q hk e.hom he,
    grassmannianClassifyingHom_grassmannianUniversalQuotientπ, Category.comp_id]

end Modules.Hom

end AlgebraicGeometry.Scheme
