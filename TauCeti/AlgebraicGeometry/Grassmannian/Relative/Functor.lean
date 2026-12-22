/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified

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
  (`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalQuotientPullbackIso`).

Both sides of the first statement are morphisms `T' ⟶ G(k, E)`, compared on the affine opens `V'`
of `T'` mapping into an affine open `V` of `T` which maps into an affine open `W` of `X`. There the
part of `G(k, E)` over `W` is the Grassmannian scheme of `Γ(E, W)`, the two restrictions are points
of it over `Γ(T', V')`, and they agree because `Γ((h ≫ g)^* E, V')` is the base change of
`Γ(g^* E, V)` along `Γ(T, V) → Γ(T', V')`, so that by right exactness of the tensor product the
kernel of the pulled-back quotient over `V'` is spanned by the kernel of `q` over `V`
(`IsBaseChange.ker_eq_span_image_ker_of_surjective`).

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
private theorem fromSpec_grassmannianClassifyingHom {W : X.affineOpens} {V : T.affineOpens}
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

/-- Over affine opens `V` of `T` and `V' ≤ h⁻¹ V` of `T'`, the kernel of a pullback `q'` of `q`
along `h` is spanned by the image of the kernel of `q` under a `Γ(T, V)`-linear map `ψ` which
pulls sections of `g^* E` back to `(h ≫ g)^* E`. -/
private theorem ker_appₗ_eq_span_image {Q' : FiniteLocallyFreeSheaf T'}
    (q' : (Modules.pullback (h ≫ g)).obj E ⟶ Q'.obj) (e : (Modules.pullback h).obj Q.obj ≅ Q'.obj)
    (he : (Modules.pullbackComp h g).inv.app E ≫ (Modules.pullback h).map q ≫ e.hom = q')
    {V : T.affineOpens} {V' : T'.affineOpens} (hV'V : V'.val ≤ h ⁻¹ᵁ V.val)
    [Algebra Γ(T, V) Γ(T', V')] (hA : ∀ r, algebraMap Γ(T, V) Γ(T', V') r = h.appLE V V' hV'V r)
    [Module Γ(T, V) Γ((Modules.pullback (h ≫ g)).obj E, V')]
    [IsScalarTower Γ(T, V) Γ(T', V') Γ((Modules.pullback (h ≫ g)).obj E, V')]
    (ψ : Γ((Modules.pullback g).obj E, V) →ₗ[Γ(T, V)] Γ((Modules.pullback (h ≫ g)).obj E, V'))
    (hψ : ∀ s, ψ s = ((Modules.pullbackComp h g).hom.app E).app V'
      (h.pullbackSectionsLE _ V V' hV'V s)) :
    LinearMap.ker (q'.appₗ V') = Submodule.span Γ(T', V') (ψ '' LinearMap.ker (q.appₗ V)) := by
  let := Module.compHom Γ(Q'.obj, V') (algebraMap Γ(T, V) Γ(T', V'))
  have := IsScalarTower.of_compHom Γ(T, V) Γ(T', V') Γ(Q'.obj, V')
  let j : Γ(Q.obj, V) →ₗ[Γ(T, V)] Γ(Q'.obj, V') :=
    { toFun s := e.hom.app V' (h.pullbackSectionsLE Q.obj V V' hV'V s)
      map_add' := by simp
      map_smul' r s := by
        rw [(h.pullbackSectionsLE Q.obj V V' hV'V).map_smulₛₗ, Scheme.Modules.Hom.app_smul, ← hA]
        rfl }
  refine IsBaseChange.ker_eq_span_image_ker_of_surjective
    (h.isBaseChange_pullbackSectionsLE_of_iso _ ((Modules.pullbackComp h g).app E) V.property
      V'.property hV'V hA ψ hψ)
    (h.isBaseChange_pullbackSectionsLE_of_iso Q.obj e V.property V'.property hV'V hA j fun _ ↦ rfl)
    (q.appₗ_surjective_of_epi_of_isAffineOpen V V.property) (q'.appₗ V') fun t ↦ ?_
  subst he
  simp only [Hom.appₗ_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hψ, j,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Iso.app_hom, ← Iso.app_inv, Iso.modules_hom_inv_id_app_apply,
    Scheme.Hom.pullbackSectionsLE_naturality]

variable {h} in
/-- Morphisms out of `T'` agree when they agree on the affine opens `V'` of `T'` mapping into an
affine open `V` of `T` which maps into an affine open of `X`. -/
private theorem hom_ext_of_affineTriples {Z : Scheme.{u}} {a b : T' ⟶ Z}
    (H : ∀ (V' : T'.affineOpens) (V : T.affineOpens) (W : X.affineOpens),
      V'.val ≤ h ⁻¹ᵁ V.val → V.val ≤ g ⁻¹ᵁ W.val →
        V'.property.fromSpec ≫ a = V'.property.fromSpec ≫ b) : a = b := by
  let ι := {V' : T'.affineOpens //
    ∃ (V : T.affineOpens) (W : X.affineOpens), V'.val ≤ h ⁻¹ᵁ V.val ∧ V.val ≤ g ⁻¹ᵁ W.val}
  have hcov : TopologicalSpace.IsOpenCover fun i : ι ↦ i.val.val := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (h x))) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hxW (g ⁻¹ᵁ W).is_open'
    obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'V⟩ :=
      T'.isBasis_affineOpens.exists_subset_of_mem_open hxV (h ⁻¹ᵁ V).is_open'
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨⟨V', hV'⟩, ⟨V, hV⟩, ⟨W, hW⟩, hV'V, hVW⟩, hxV'⟩
  refine (T'.openCoverOfIsOpenCover _ hcov).hom_ext a b fun ⟨V', V, W, hV'V, hVW⟩ ↦ ?_
  have hV' : V'.val.ι ≫ a = V'.val.ι ≫ b := by
    rw [← V'.property.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, H V' V W hV'V hVW]
  exact hV'

/-- Over affine opens `V' ≤ h⁻¹ V` of `T'` and `V ≤ g⁻¹ W` of `T`, the point of the Grassmannian
scheme of `Γ(E, W)` over `Γ(T', V')` given by the kernel of a pullback `q'` of `q` over `V'` is the
base change along `Γ(T, V) → Γ(T', V')` of the point given by the kernel of `q` over `V`. -/
@[reassoc]
private theorem specMap_appLE_toSchemeHom_grassmannianQuotientPoint
    {Q' : FiniteLocallyFreeSheaf T'} (q' : (Modules.pullback (h ≫ g)).obj E ⟶ Q'.obj) [Epi q']
    (hk' : ∀ x, Q'.rank x = k) (e : (Modules.pullback h).obj Q.obj ≅ Q'.obj)
    (he : (Modules.pullbackComp h g).inv.app E ≫ (Modules.pullback h).map q ≫ e.hom = q')
    {V' : T'.affineOpens} {V : T.affineOpens} {W : X.affineOpens} (hV'V : V'.val ≤ h ⁻¹ᵁ V.val)
    (hVW : V.val ≤ g ⁻¹ᵁ W.val) (hV'W : V'.val ≤ (h ≫ g) ⁻¹ᵁ W.val) :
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
  have : IsScalarTower Γ(X, W) Γ(T, V) Γ(T', V') := .of_algebraMap_eq fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  -- The algebra map `Γ(T, V) → Γ(T', V')` of the scalar tower is `h.appLE V V' hV'V`.
  rw [show h.appLE V V' hV'V = CommRingCat.ofHom
      ((IsScalarTower.toAlgHom Γ(X, W) Γ(T, V) Γ(T', V') : Γ(T, V) →+* Γ(T', V'))) from (rfl),
    ← toSchemeHom_map]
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
  have : IsScalarTower Γ(X, W) Γ(T, V) Γ(FE', V') := .of_algebraMap_smul fun r x ↦ by
    rw [← algebraMap_smul Γ(T', V') (algebraMap Γ(X, W) Γ(T, V) r) x,
      ← algebraMap_smul Γ(T', V') r x, ← IsScalarTower.algebraMap_apply]
  let ψ : Γ(FE, V) →ₗ[Γ(T, V)] Γ(FE', V') :=
    { toFun s := ((Modules.pullbackComp h g).hom.app E).app V'
        (h.pullbackSectionsLE _ V V' hV'V s)
      map_add' := by simp
      map_smul' r s := by
        rw [(h.pullbackSectionsLE _ V V' hV'V).map_smulₛₗ, Scheme.Modules.Hom.app_smul]
        rfl }
  have hψ := h.isBaseChange_pullbackSectionsLE_of_iso _ ((Modules.pullbackComp h g).app E)
    V.property V'.property hV'V (fun _ ↦ rfl) ψ fun _ ↦ rfl
  have hVW₁ := g.isBaseChange_pullbackSectionsLE_appLE E W.property V.property hVW
  -- The base change `Γ(E, W) → Γ((h ≫ g)^* E, V')` is the composite through `Γ(g^* E, V)`.
  rw [show IsScalarTower.toAlgHom Γ(X, W) Γ(T, V) Γ(T', V') =
      (Algebra.ofId Γ(T, V) Γ(T', V')).restrictScalars Γ(X, W) from AlgHom.ext fun _ ↦ rfl,
    ← IsBaseChange.grassmannianEquiv_map, map_baseChange,
    ← hVW₁.grassmannianEquiv_grassmannianEquiv hψ _ (LinearMap.ext fun m ↦ by
      simp only [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, Function.comp_apply]
      exact (Scheme.Hom.pullbackSectionsLE_comp_hom g E W h V hVW hV'V m).symm)]
  refine congrArg _ ((hψ.grassmannianEquiv_self_baseChange_eq_baseChange_iff _ _).2 ?_).symm
  rw [toSubmodule_grassmannianQuotientPoint, toSubmodule_grassmannianQuotientPoint]
  exact ker_appₗ_eq_span_image q h q' e he hV'V (fun _ ↦ rfl) ψ fun _ ↦ rfl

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
    simpa [Modules.pullbackCongr] using he
  -- Compare both sides over affine opens `V' ≤ h⁻¹ V` and `V ≤ g⁻¹ W`, as points of the
  -- Grassmannian scheme of `Γ(E, W)` over `Γ(T', V')`.
  refine hom_ext_of_affineTriples (g := g) (h := h) fun V' V W hV'V hVW ↦ ?_
  have hV'W : V'.val ≤ (h ≫ g) ⁻¹ᵁ W.val := fun x hx ↦ hVW (hV'V hx)
  rw [fromSpec_grassmannianClassifyingHom _ _ hV'W,
    ← IsAffineOpen.SpecMap_appLE_fromSpec_assoc h V.property V'.property hV'V,
    fromSpec_grassmannianClassifyingHom _ _ hVW,
    specMap_appLE_toSchemeHom_grassmannianQuotientPoint_assoc q hk h q' hk' e he hV'V hVW hV'W]

end Modules.Hom

namespace Hom

section Congr

variable {f₁ f₂ : T ⟶ grassmannian E k} (hf₁ : f₁ ≫ grassmannianToBase E k = g)
  (hf₂ : f₂ ≫ grassmannianToBase E k = g) (e : f₁ = f₂)

/-- Equal morphisms to `G(k, E)` classify the same quotient. -/
private def grassmannianClassifiedQuotientCongr :
    (g.grassmannianClassifiedQuotient f₁ hf₁).obj ≅ (g.grassmannianClassifiedQuotient f₂ hf₂).obj :=
  eqToIso (by subst e; rfl)

@[reassoc]
private theorem grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientCongr_hom :
    g.grassmannianClassifiedQuotientπ f₁ hf₁ ≫
        (grassmannianClassifiedQuotientCongr hf₁ hf₂ e).hom =
      g.grassmannianClassifiedQuotientπ f₂ hf₂ := by
  subst e
  simp [grassmannianClassifiedQuotientCongr]

end Congr

variable (h : T' ⟶ T) {g' : T' ⟶ X} (hg : h ≫ g = g') (f : T ⟶ grassmannian E k)
  (hf : f ≫ grassmannianToBase E k = g)

/-- The pullback along `h` of the projection onto the quotient classified by `f`, as a quotient of
`g'^* E` onto a finite locally free sheaf on `T'`. -/
private def pullbackGrassmannianClassifiedQuotientπ :
    (Modules.pullback g').obj E ⟶
      ((FiniteLocallyFreeSheaf.pullback h).obj (g.grassmannianClassifiedQuotient f hf)).obj :=
  (Modules.pullbackCongr hg.symm).hom.app E ≫ (Modules.pullbackComp h g).inv.app E ≫
    (Modules.pullback h).map (g.grassmannianClassifiedQuotientπ f hf) ≫
      ((FiniteLocallyFreeSheaf.pullbackCompιIso h).app _).inv

private instance : Epi (pullbackGrassmannianClassifiedQuotientπ h hg f hf) := by
  have : (Modules.pullback h).IsLeftAdjoint := (pullbackPushforwardAdjunction h).isLeftAdjoint
  rw [pullbackGrassmannianClassifiedQuotientπ]
  infer_instance

private theorem rank_pullback_grassmannianClassifiedQuotient (x : T') :
    ((FiniteLocallyFreeSheaf.pullback h).obj (g.grassmannianClassifiedQuotient f hf)).rank x =
      k := by
  simp

/-- The pulled-back projection is classified by `h ≫ f`. -/
private theorem grassmannianClassifyingHom_pullbackGrassmannianClassifiedQuotientπ :
    (pullbackGrassmannianClassifiedQuotientπ h hg f hf).grassmannianClassifyingHom
        (rank_pullback_grassmannianClassifiedQuotient h f hf) = h ≫ f := by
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
  grassmannianClassifiedQuotientCongr hf' (Modules.Hom.grassmannianClassifyingHom_toBase _ _)
      ((grassmannianClassifyingHom_pullbackGrassmannianClassifiedQuotientπ h hg f hf).trans
        hff).symm ≪≫
    (pullbackGrassmannianClassifiedQuotientπ h hg f hf).grassmannianClassifiedQuotientIso
      (rank_pullback_grassmannianClassifiedQuotient h f hf) ≪≫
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
  rw [grassmannianClassifiedQuotientPullbackIso, Iso.trans_hom, Iso.trans_hom,
    grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientCongr_hom_assoc,
    Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom_assoc,
    pullbackGrassmannianClassifiedQuotientπ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {f}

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
        (grassmannianUniversalQuotientPullbackIso hf).hom =
      (Modules.pullbackCongr hf.symm).hom.app E ≫
        (Modules.pullbackComp f (grassmannianToBase E k)).inv.app E ≫
          (Modules.pullback f).map (grassmannianUniversalQuotientπ E k) :=
  grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom (h := f) (hg := hf)
    (f := 𝟙 _) (hf := Category.id_comp _) (hf' := hf) (hff := Category.comp_id f)

end Hom

end AlgebraicGeometry.Scheme
