/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.VaryingRank
public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Relative
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Submodule.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Coproduct
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Submodule.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# The universal quotient on the stable Grassmannians of varying rank

Let `R` be a commutative ring, `M` an `R`-module and `t` an endomorphism of `M`. Consider the finite
coproduct over `0 ≤ r ≤ d` of the closed subschemes of the quotient Grassmannians `G(r, M)` cut out
by stability under `t`. Let `f` be a morphism over `Spec R` from a scheme `π : Y ⟶ Spec R` to this
coproduct. Over every affine open `U` of `Y` it classifies a stable submodule `K_U` of
`Γ(Y, U) ⊗[R] M` with finite projective quotient (`Module.Grassmannian.stableCoproductKernel`),
whose rank need not be constant. These kernels define a quasi-coherent submodule of `π^* M~`
(`Module.Grassmannian.stableClassifiedKernelData`), and its quotient is a finite locally free sheaf
on `Y`, the *quotient classified by `f`* (`Module.Grassmannian.stableClassifiedQuotient`), the
cokernel of the classified kernel (`Module.Grassmannian.isColimitStableClassifiedQuotient`). For the
identity morphism it is the universal quotient on the coproduct.

The construction commutes with arbitrary base change
(`Module.Grassmannian.pullbackStableClassifiedQuotientIso`), coherently for composites
(`Module.Grassmannian.map_pullbackStableClassifiedQuotientIso_hom_comp`). Its rank at `y` is the
index of the summand containing `f y` (`Module.Grassmannian.rank_stableClassifiedQuotient`), and on
the summand of rank `r` it is the quotient classified by the Grassmannian `G(r, M)`
(`Module.Grassmannian.stableClassifiedQuotientCompSigmaιIso`). If `f` is affine and `Y`
is quasi-compact over `Spec R`, the determinant of the classified quotient is ample: this is the
ampleness of the Plücker line bundle over each of the finitely many summands
(`Module.Grassmannian.isAmple_det_stableClassifiedQuotient`).

Short exact sequences between classified quotients for two different modules `M` and `M'` reduce to
linear algebra of the classified kernels over affine opens
(`Module.Grassmannian.exists_shortExact_stableClassifiedQuotient`).

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian, its universal quotient and the Plücker embedding.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1,
  for stable quotient Grassmannians in finite lattice charts.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TensorProduct
open TauCeti.AlgebraicGeometry

namespace Module.Grassmannian

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (d : ℕ) (t : Module.End R M)

variable {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)}

section Classified

variable (f : Y ⟶ schemeStableLocusCoproduct d t)
  (hf : f ≫ schemeStableLocusCoproductToSpec d t = π)

/-- **Naturality of the classified kernels.** For a morphism `g : Y' ⟶ Y` and affine opens `U` of
`Y` and `V ≤ g⁻¹ U` of `Y'`, the kernel classified by the restriction of `g ≫ f` to `V` is spanned
by the image of the kernel classified by the restriction of `f` to `U`. -/
theorem stableCoproductKernel_fromSpec_comp_eq_span {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f')
    (U : Y.affineOpens) (V : Y'.affineOpens) (hVU : V.val ≤ g ⁻¹ᵁ U.val) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    stableCoproductKernel d t (V.property.fromSpec ≫ f')
        (by rw [Category.assoc, hf', π'.fromSpec_toSpec V.property]) =
      Submodule.span Γ(Y', V) ((Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor M ''
        stableCoproductKernel d t (U.property.fromSpec ≫ f)
          (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property])) := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  refine stableCoproductKernel_specMap_comp_eq_span d t _ _ (Scheme.Hom.appLEₐ g hπ hVU) _ ?_
  rw [← h, ← AlgHom.toRingHom_eq_coe, Scheme.Hom.appLEₐ_toRingHom, CommRingCat.ofHom_hom,
    IsAffineOpen.SpecMap_appLE_fromSpec_assoc g U.property V.property hVU]

/-- For affine opens `V ≤ U` of `Y`, the kernel classified by the restriction of `f` to `V` is
spanned by the image of the kernel classified by the restriction of `f` to `U`. -/
theorem stableCoproductKernel_fromSpec_eq_span {U V : Y.affineOpens} (h : V.val ≤ U.val) :
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    stableCoproductKernel d t (V.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec V.property]) =
      Submodule.span Γ(Y, V) ((π.resₐ h).toLinearMap.rTensor M ''
        stableCoproductKernel d t (U.property.fromSpec ≫ f)
          (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property])) := by
  let := π.sectionsAlgebra U
  let := π.sectionsAlgebra V
  refine stableCoproductKernel_specMap_comp_eq_span d t _ _ (π.resₐ h) _ ?_
  rw [← AlgHom.toRingHom_eq_coe, Scheme.Hom.resₐ_toRingHom, CommRingCat.ofHom_hom,
    U.property.map_fromSpec_assoc V.property (homOfLE h).op]

/-- The kernels classified by `f` over the affine opens of `Y`, as a quasi-coherent submodule of
`π^* M~`. -/
def stableClassifiedKernelData :
    ((Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M))).AffineSubmoduleData :=
  π.pullbackTildeSubmoduleData (.of R M)
    (fun U ↦ letI := π.sectionsAlgebra U
      stableCoproductKernel d t (U.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property]))
    fun _ _ h ↦ stableCoproductKernel_fromSpec_eq_span d t f hf h

/-- The classified kernels are the submodule of `π^* M~` which the stable submodules of
`Γ(Y, U) ⊗[R] M` classified by `f` define
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeSubmoduleData`). -/
theorem stableClassifiedKernelData_def :
    stableClassifiedKernelData d t f hf = π.pullbackTildeSubmoduleData (.of R M)
      (fun U ↦ letI := π.sectionsAlgebra U
        stableCoproductKernel d t (U.property.fromSpec ≫ f)
          (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property]))
      fun _ _ h ↦ stableCoproductKernel_fromSpec_eq_span d t f hf h :=
  (rfl)

/-- The section of `π^* M~` over an affine open `U` corresponding to `x : Γ(Y, U) ⊗[R] M` lies in
the classified kernel exactly when `x` lies in the stable kernel classified by the restriction of
`f` to `U`. -/
@[simp]
theorem pullbackTildeSectionsEquiv_mem_stableClassifiedKernelData_iff (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    π.pullbackTildeSectionsEquiv (.of R M) U.property x ∈
        (stableClassifiedKernelData d t f hf).submodule U ↔
      x ∈ stableCoproductKernel d t (U.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property]) :=
  π.pullbackTildeSectionsEquiv_mem_pullbackTildeSubmoduleData_iff (.of R M) _ _ U x

/-- The **quotient of `π^* M~` classified by a morphism** `f` from `Y` to the coproduct of the
stable quotient Grassmannians of ranks `0` to `d`: a finite locally free sheaf of locally constant
rank, with sections `(Γ(Y, U) ⊗[R] M) ⧸ K_U` over an affine open `U`, where `K_U` is the stable
kernel classified by the restriction of `f` to `U`. -/
def stableClassifiedQuotient : FiniteLocallyFreeSheaf Y :=
  ⟨(stableClassifiedKernelData d t f hf).quotient,
    π.isFiniteLocallyFree_pullbackTildeQuotient _ _ _ fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- The sheaf underlying the classified quotient is the quotient of `π^* M~` by the classified
kernel. -/
theorem stableClassifiedQuotient_obj :
    (stableClassifiedQuotient d t f hf).obj = (stableClassifiedKernelData d t f hf).quotient :=
  (rfl)

/-- The projection from `π^* M~` onto the quotient classified by `f`. -/
def stableClassifiedQuotientπ :
    (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M)) ⟶
      (stableClassifiedQuotient d t f hf).obj :=
  (stableClassifiedKernelData d t f hf).π

/-- The projection onto the classified quotient is the projection onto the quotient by
`Module.Grassmannian.stableClassifiedKernelData d t f hf`. -/
theorem stableClassifiedKernelData_π_comp_eqToHom :
    (stableClassifiedKernelData d t f hf).π ≫
        eqToHom (stableClassifiedQuotient_obj d t f hf).symm =
      stableClassifiedQuotientπ d t f hf :=
  Category.comp_id _

instance : Epi (stableClassifiedQuotientπ d t f hf) :=
  inferInstanceAs (Epi (stableClassifiedKernelData d t f hf).π)

/-- The projection onto the classified quotient kills the kernel. -/
@[reassoc (attr := simp)]
theorem ι_stableClassifiedQuotientπ :
    (stableClassifiedKernelData d t f hf).ι ≫ stableClassifiedQuotientπ d t f hf = 0 :=
  (stableClassifiedKernelData d t f hf).ι_π

/-- Over an affine open `U`, the projection onto the classified quotient kills exactly the sections
of the classified kernel. -/
@[simp]
theorem stableClassifiedQuotientπ_app_eq_zero_iff (U : Y.affineOpens)
    (s : Γ((Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M)), U)) :
    (stableClassifiedQuotientπ d t f hf).app U s = 0 ↔
      s ∈ (stableClassifiedKernelData d t f hf).submodule U := by
  rw [← (stableClassifiedKernelData d t f hf).sections_eq]
  exact (stableClassifiedKernelData d t f hf).π_app_eq_zero_iff U s

/-- **The classified quotient is the cokernel of the classified kernel.** -/
def isColimitStableClassifiedQuotient :
    IsColimit (CokernelCofork.ofπ (stableClassifiedQuotientπ d t f hf)
      (ι_stableClassifiedQuotientπ d t f hf)) :=
  (stableClassifiedKernelData d t f hf).isColimit

/-- A morphism out of `π^* M~` killing the classified kernel factors through the classified
quotient. -/
def stableClassifiedQuotientDesc {P : Y.Modules}
    (g : (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M)) ⟶ P)
    (hg : (stableClassifiedKernelData d t f hf).ι ≫ g = 0) :
    (stableClassifiedQuotient d t f hf).obj ⟶ P :=
  (stableClassifiedKernelData d t f hf).desc g hg

/-- The factorization through the classified quotient composes with the projection to the given
morphism. -/
@[reassoc (attr := simp)]
theorem stableClassifiedQuotientπ_stableClassifiedQuotientDesc {P : Y.Modules}
    (g : (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M)) ⟶ P)
    (hg : (stableClassifiedKernelData d t f hf).ι ≫ g = 0) :
    stableClassifiedQuotientπ d t f hf ≫ stableClassifiedQuotientDesc d t f hf g hg = g :=
  (stableClassifiedKernelData d t f hf).π_desc g hg

/-- **Sections of the classified quotient.** Over an affine open `U`, the sections of the quotient
classified by `f` are the quotient of `Γ(Y, U) ⊗[R] M` by the stable kernel classified by the
restriction of `f`. -/
def sectionsStableClassifiedQuotientEquiv {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    Γ((stableClassifiedQuotient d t f hf).obj, U) ≃ₗ[Γ(Y, U)]
      (Γ(Y, U) ⊗[R] M) ⧸ stableCoproductKernel d t (hU.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]) :=
  π.sectionsPullbackTildeQuotientEquiv (.of R M) _ _ ⟨U, hU⟩

/-- Under `sectionsStableClassifiedQuotientEquiv`, the projection from `π^* M~` is the quotient map
from `Γ(Y, U) ⊗[R] M`. -/
@[simp]
theorem sectionsStableClassifiedQuotientEquiv_π_app {U : Y.Opens} (hU : IsAffineOpen U)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    sectionsStableClassifiedQuotientEquiv d t f hf hU
        ((stableClassifiedQuotientπ d t f hf).app U
          (π.pullbackTildeSectionsEquiv (.of R M) hU x)) =
      Submodule.Quotient.mk x :=
  π.sectionsPullbackTildeQuotientEquiv_π_app (.of R M) _ _ ⟨U, hU⟩ x

/-- The classified kernels are compatible with pullback. -/
theorem isPullbackAlong_stableClassifiedKernelData {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    Scheme.Modules.AffineSubmoduleData.IsPullbackAlong
      ((Scheme.Modules.pullbackCompIsoOfEq hπ).hom.app (tilde (ModuleCat.of R M)))
      (stableClassifiedKernelData d t f hf) (stableClassifiedKernelData d t f' hf') :=
  π.isPullbackAlong_pullbackTildeSubmoduleData _ _ _ g hπ _ _ fun U V hVU ↦
    stableCoproductKernel_fromSpec_comp_eq_span d t f hf g hπ hf' h U V hVU

/-- **Base change of classified quotients.** For `g : Y' ⟶ Y` over `Spec R`, the pullback along `g`
of the quotient classified by `f` is the quotient classified by `g ≫ f`. -/
def pullbackStableClassifiedQuotientIso {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    (FiniteLocallyFreeSheaf.pullback g).obj (stableClassifiedQuotient d t f hf) ≅
      stableClassifiedQuotient d t f' hf' :=
  ObjectProperty.isoMk _
    (eqToIso (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj, stableClassifiedQuotient_obj]) ≪≫
      (isPullbackAlong_stableClassifiedKernelData d t f hf g hπ hf' h).quotientIso ≪≫
        eqToIso (stableClassifiedQuotient_obj d t f' hf').symm)

/-- On underlying modules, the base change isomorphism is the one of quotients of `π^* M~`, up to
the identifications of the underlying modules. -/
private theorem pullbackStableClassifiedQuotientIso_hom_hom {Y' : Scheme.{u}}
    {π' : Y' ⟶ Spec (.of R)} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
    {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    (pullbackStableClassifiedQuotientIso d t f hf g hπ hf' h).hom.hom =
      eqToHom (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj, stableClassifiedQuotient_obj]) ≫
        (isPullbackAlong_stableClassifiedKernelData d t f hf g hπ hf' h).quotientIso.hom ≫
          eqToHom (stableClassifiedQuotient_obj d t f' hf').symm :=
  rfl

/-- The base change isomorphism is compatible with the projections from
`g^* π^* M~ ≅ π'^* M~`. -/
@[reassoc (attr := simp)]
theorem map_stableClassifiedQuotientπ_pullbackStableClassifiedQuotientIso_hom {Y' : Scheme.{u}}
    {π' : Y' ⟶ Spec (.of R)} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
    {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    (Scheme.Modules.pullback g).map (stableClassifiedQuotientπ d t f hf) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).symm ≫
          (pullbackStableClassifiedQuotientIso d t f hf g hπ hf' h).hom.hom =
      (Scheme.Modules.pullbackCompIsoOfEq hπ).hom.app _ ≫ stableClassifiedQuotientπ d t f' hf' := by
  rw [pullbackStableClassifiedQuotientIso_hom_hom, ← stableClassifiedKernelData_π_comp_eqToHom,
    ← stableClassifiedKernelData_π_comp_eqToHom, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (isPullbackAlong_stableClassifiedKernelData d t f hf g hπ hf' h).map_π_quotientIso_hom_assoc
    _

/-- The base change isomorphism on sections: over affine opens `V ≤ g⁻¹ U`, it sends the pullback of
the class of a tensor `x` over `U` to the class of the image of `x` over `V`. -/
theorem pullbackStableClassifiedQuotientIso_hom_app_pullbackSectionsLE {Y' : Scheme.{u}}
    {π' : Y' ⟶ Spec (.of R)} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
    {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') {U : Y.Opens}
    (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    (pullbackStableClassifiedQuotientIso d t f hf g hπ hf' h).hom.hom.app V
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _).symm).app V
          (g.pullbackSectionsLE _ U V hVU ((stableClassifiedQuotientπ d t f hf).app U
            (π.pullbackTildeSectionsEquiv (.of R M) hU x)))) =
      (stableClassifiedQuotientπ d t f' hf').app V (π'.pullbackTildeSectionsEquiv (.of R M) hV
        ((Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor M x)) := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  rw [← Scheme.Hom.pullbackSectionsLE_naturality, ← Scheme.Modules.Hom.comp_app_apply,
    ← Scheme.Modules.Hom.comp_app_apply,
    map_stableClassifiedQuotientπ_pullbackStableClassifiedQuotientIso_hom,
    Scheme.Modules.Hom.comp_app_apply]
  have key := g.pullbackCompIsoOfEq_hom_app_pullbackTildeSectionsEquiv (R := CommRingCat.of R)
    (ModuleCat.of R M) hπ hU hV hVU x
  rw [key]

/-- The base change isomorphisms are compatible with composition of morphisms. -/
@[reassoc]
theorem map_pullbackStableClassifiedQuotientIso_hom_comp {Y' Y'' : Scheme.{u}}
    {π' : Y' ⟶ Spec (.of R)} {π'' : Y'' ⟶ Spec (.of R)} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
    {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') (k : Y'' ⟶ Y')
    (hπ' : k ≫ π' = π'') {f'' : Y'' ⟶ schemeStableLocusCoproduct d t}
    (hf'' : f'' ≫ schemeStableLocusCoproductToSpec d t = π'') (h' : k ≫ f' = f'')
    {l : Y'' ⟶ Y} (hl : k ≫ g = l) :
    (FiniteLocallyFreeSheaf.pullback k).map
          (pullbackStableClassifiedQuotientIso d t f hf g hπ hf' h).hom ≫
        (pullbackStableClassifiedQuotientIso d t f' hf' k hπ' hf'' h').hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hl).hom.app _ ≫
        (pullbackStableClassifiedQuotientIso d t f hf l (by rw [← hl, Category.assoc, hπ, hπ'])
          hf'' (by rw [← hl, Category.assoc, h, h'])).hom := by
  subst hl
  -- The isomorphisms of quotients compose because the identifications of the pullbacks of `M~` do.
  have hχ :=
    Scheme.Modules.pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app
      (rfl : k ≫ g = k ≫ g) hπ hπ' (by rw [Category.assoc, hπ, hπ']) (tilde (ModuleCat.of R M))
  rw [Scheme.Modules.pullbackCompIsoOfEq_rfl] at hχ
  have key := Scheme.Modules.AffineSubmoduleData.IsPullbackAlong.quotientIso_comp hχ.symm
    (isPullbackAlong_stableClassifiedKernelData d t f hf g hπ hf' h)
    (isPullbackAlong_stableClassifiedKernelData d t f' hf' k hπ' hf'' h')
  -- It remains to cancel the identifications of the underlying modules.
  have hn := (Scheme.Modules.pullbackComp k g).hom.naturality
    (eqToHom (stableClassifiedQuotient_obj d t f hf))
  simp only [Functor.comp_map, eqToHom_map] at hn
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_hom_app_hom, Category.assoc,
    pullbackStableClassifiedQuotientIso_hom_hom, Functor.map_comp, eqToHom_map,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Scheme.Modules.pullbackCompIsoOfEq_rfl]
  rw [← reassoc_of% key, ← reassoc_of% hn, eqToHom_trans_assoc]

/-- **The rank of the classified quotient.** At a point `y` it is the rank of the summand of the
coproduct containing `f y`. -/
@[simp]
theorem rank_stableClassifiedQuotient (y : Y) :
    (stableClassifiedQuotient d t f hf).rank y =
      sigmaIndex (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) (f y) := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let := π.sectionsAlgebra U
  have hrank := Module.rankAtStalk_eq_of_equiv
    (sectionsStableClassifiedQuotientEquiv d t f hf hU)
  have h := ((stableClassifiedQuotient d t f hf).rankAtStalk_sections_primeIdealOf hU
    ⟨y, hy⟩).symm.trans (congrFun hrank _)
  rw [h, rankAtStalk_stableCoproductKernel, stableCoproductRank_apply]
  exact congrArg (fun z ↦ (sigmaIndex (fun r : Fin (d + 1) ↦
    (schemeStableLocus (r : ℕ) t).subscheme) (f z) : ℕ)) (hU.fromSpec_primeIdealOf ⟨y, hy⟩)

end Classified

section Summand

variable (r : Fin (d + 1)) (c : Y ⟶ (schemeStableLocus (r : ℕ) t).subscheme)
  (hc : c ≫ (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r = π)

include hc in
/-- A morphism over `Spec R` to the summand of rank `r` gives a morphism over `Spec R` to the
coproduct. -/
theorem comp_sigmaι_schemeStableLocusCoproductToSpec :
    (c ≫ Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r) ≫
      schemeStableLocusCoproductToSpec d t = π := by
  rw [Category.assoc, ι_schemeStableLocusCoproductToSpec, hc]

/-- **The classified kernel on a summand.** For a morphism to the summand of rank `r`, the kernel
classified by the coproduct is the kernel classified by the Grassmannian `G(r, M)`. -/
theorem stableClassifiedKernelData_comp_sigmaι :
    stableClassifiedKernelData d t
        (c ≫ Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r)
        (comp_sigmaι_schemeStableLocusCoproductToSpec d t r c hc) =
      classifiedKernelData (R := CommRingCat.of R) (M := ModuleCat.of R M)
        (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι)
        ((Category.assoc _ _ _).trans hc) := by
  refine Scheme.Modules.AffineSubmoduleData.ext (funext fun U ↦ ?_)
  let := π.sectionsAlgebra U
  have hU : IsAffineOpen U.val := U.property
  have hcU : (hU.fromSpec ≫ c) ≫ (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r =
      Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, U))) := by
    rw [Category.assoc, hc, π.fromSpec_toSpec hU]
  let P := (schemeStableLocusHomEquiv (r : ℕ) t Γ(Y, U)).symm ⟨hU.fromSpec ≫ c, hcU⟩
  have hP : (schemeStableLocusHomEquiv (r : ℕ) t Γ(Y, U) P).val = hU.fromSpec ≫ c :=
    congrArg Subtype.val ((schemeStableLocusHomEquiv (r : ℕ) t Γ(Y, U)).apply_symm_apply _)
  have hK := π.pullbackTildeSubmoduleData_submodule_map_symm (.of R M) _ (fun _ _ h ↦
    stableCoproductKernel_fromSpec_eq_span d t _
      (comp_sigmaι_schemeStableLocusCoproductToSpec d t r c hc) h) U
  have hN := classifiedSectionsKernel_map_symm (R := CommRingCat.of R) (M := ModuleCat.of R M)
    (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc) U
  rw [classifiedKernelData_submodule]
  refine Submodule.map_injective_of_injective
    (π.pullbackTildeSectionsEquiv (.of R M) hU).symm.injective (hK.trans (Eq.trans ?_ hN.symm))
  -- Both sides are the point `P` of the stable locus classified by the restriction of `c` to `U`.
  have hpt : P.val = sectionsPoint (R := CommRingCat.of R) (M := ModuleCat.of R M)
      (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc) hU := by
    refine toSchemeHom_injective (Eq.trans ?_ (toSchemeHom_sectionsPoint _ _ hU).symm)
    rw [← schemeStableLocusHomEquiv_apply_comp_subschemeι, hP, Category.assoc]
  refine Eq.trans ?_ (congrArg toSubmodule hpt)
  rw [← stableCoproductKernel_schemeStableLocusHomEquiv_comp_ι d t r P, stableCoproductKernel_inj,
    hP, Category.assoc]

/-- For a morphism to the summand of rank `r`, the quotient classified by the coproduct is the
quotient of rank `r` classified by the Grassmannian `G(r, M)`. -/
def stableClassifiedQuotientCompSigmaιIso :
    stableClassifiedQuotient d t
        (c ≫ Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r)
        (comp_sigmaι_schemeStableLocusCoproductToSpec d t r c hc) ≅
      classifiedQuotientBundle (R := CommRingCat.of R) (M := ModuleCat.of R M)
        (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc) :=
  ObjectProperty.isoMk _ (eqToIso (by
    rw [stableClassifiedQuotient_obj, stableClassifiedKernelData_comp_sigmaι]
    · exact (classifiedQuotient_eq_quotient _ _).symm
    · exact hc))

/-- The comparison on the summand of rank `r` is compatible with the projections from `π^* M~`. -/
@[reassoc (attr := simp)]
theorem stableClassifiedQuotientπ_stableClassifiedQuotientCompSigmaιIso_hom :
    stableClassifiedQuotientπ d t
        (c ≫ Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r)
        (comp_sigmaι_schemeStableLocusCoproductToSpec d t r c hc) ≫
          (stableClassifiedQuotientCompSigmaιIso d t r c hc).hom.hom =
      classifiedQuotientπ (R := CommRingCat.of R) (M := ModuleCat.of R M)
        (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc) := by
  have key {D D' : ((Scheme.Modules.pullback π).obj
      (tilde (ModuleCat.of R M))).AffineSubmoduleData} (h : D = D') {P : Y.Modules}
      (hP : D'.quotient = P) :
      D.π ≫ eqToHom (by rw [h, hP]) = D'.π ≫ eqToHom hP := by
    subst h
    rfl
  -- By definition the comparison is the transport along the equality of the classified kernels.
  exact (key (stableClassifiedKernelData_comp_sigmaι d t r c hc)
    (classifiedQuotient_eq_quotient _ _).symm).trans (classifiedKernelData_π_comp_eqToHom _ _)

end Summand

section Ample

variable (f : Y ⟶ schemeStableLocusCoproduct d t)
  (hf : f ≫ schemeStableLocusCoproductToSpec d t = π)

/-- The determinant of the classified quotient of `g ≫ f` is the pullback along `g` of the
determinant of the classified quotient of `f`. -/
theorem pullback_mk_det_stableClassifiedQuotient {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    LineBundleClass.pullback g (.mk (stableClassifiedQuotient d t f hf).det) =
      .mk (stableClassifiedQuotient d t f' hf').det := by
  have hπ : g ≫ π = π' := by rw [← hf, ← hf', ← h, Category.assoc]
  exact LineBundleClass.pullback_mk_det g (pullbackStableClassifiedQuotientIso d t f hf g hπ hf' h)

/-- **The determinant of the classified quotient is ample.** Let `π : Y ⟶ Spec R` be quasi-compact
and let `f` be an affine morphism over `Spec R` from `Y` to the coproduct of the stable quotient
Grassmannians of `M`, for instance a closed immersion. Then the determinant of the quotient
classified by `f` is ample. -/
theorem isAmple_det_stableClassifiedQuotient [QuasiCompact π] [IsAffineHom f] :
    (LineBundleClass.mk (stableClassifiedQuotient d t f hf).det).IsAmple := by
  rw [LineBundleClass.isAmple_iff_forall_isAmple_pullback_fst_sigmaι f]
  intro r
  -- `c` is the restriction of `f` to a morphism to the summand of rank `r`
  let c := pullback.snd f
    (Sigma.ι (fun r : Fin (d + 1) ↦ (schemeStableLocus (r : ℕ) t).subscheme) r)
  have : IsAffineHom c :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (.of_hasPullback f _) ‹_›
  have hc : c ≫ (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r =
      pullback.fst f (Sigma.ι _ r) ≫ π := by
    rw [← ι_schemeStableLocusCoproductToSpec, ← pullback.condition_assoc, hf]
  rw [pullback_mk_det_stableClassifiedQuotient d t f hf _
      (comp_sigmaι_schemeStableLocusCoproductToSpec d t r c hc) pullback.condition,
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso
      (FiniteLocallyFreeSheaf.detCongr (stableClassifiedQuotientCompSigmaιIso d t r c hc))⟩]
  exact (isRelativelyAmple_det_classifiedQuotient (R := CommRingCat.of R) (M := ModuleCat.of R M)
    (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc)).isAmple

end Ample

section ShortExact

variable {M' C : Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup C] [Module R C] (d' : ℕ)
  (t' : Module.End R M') (f : Y ⟶ schemeStableLocusCoproduct d t)
  (hf : f ≫ schemeStableLocusCoproductToSpec d t = π) (f' : Y ⟶ schemeStableLocusCoproduct d' t')
  (hf' : f' ≫ schemeStableLocusCoproductToSpec d' t' = π)

/-- **A short exact sequence of classified quotients.** Let `f` classify kernels `K_U` in
`Γ(Y, U) ⊗[R] M` and let `f'` classify kernels `K'_U` in `Γ(Y, U) ⊗[R] M'`. Let `φ : M → M'` and
`q : M' → C` be linear maps, `q` surjective, such that over every affine open `U` of `Y` the kernel
`K_U` is the inverse image of `K'_U` along `φ` and the kernel of `q` is `K'_U + φ M`. Then `φ` and
`q` induce a short exact sequence `0 ⟶ Q ⟶ Q' ⟶ π^* C~ ⟶ 0` from the quotient classified by `f` to
the quotient classified by `f'`: its maps are the ones which the pullbacks of `φ~` and `q~` define
through the projections `π^* M~ ⟶ Q` and `π^* M'~ ⟶ Q'`. -/
theorem exists_shortExact_stableClassifiedQuotient (φ : M →ₗ[R] M') (q : M' →ₗ[R] C)
    (hq : Function.Surjective q)
    (hcomap : ∀ (U : Y.Opens) (hU : IsAffineOpen U),
      letI := π.sectionsAlgebra U
      stableCoproductKernel d t (hU.fromSpec ≫ f)
          (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]) =
        (stableCoproductKernel d' t' (hU.fromSpec ≫ f')
          (by rw [Category.assoc, hf', π.fromSpec_toSpec hU])).comap (φ.baseChange Γ(Y, U)))
    (hker : ∀ (U : Y.Opens) (hU : IsAffineOpen U),
      letI := π.sectionsAlgebra U
      LinearMap.ker (q.baseChange Γ(Y, U)) =
        stableCoproductKernel d' t' (hU.fromSpec ≫ f')
          (by rw [Category.assoc, hf', π.fromSpec_toSpec hU]) ⊔
            LinearMap.range (φ.baseChange Γ(Y, U))) :
    ∃ (a : (stableClassifiedQuotient d t f hf).obj ⟶ (stableClassifiedQuotient d' t' f' hf').obj)
      (b : (stableClassifiedQuotient d' t' f' hf').obj ⟶
        (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R C)))
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact ∧
        stableClassifiedQuotientπ d t f hf ≫ a = (Scheme.Modules.pullback π).map
          (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom φ)) ≫
            stableClassifiedQuotientπ d' t' f' hf' ∧
        stableClassifiedQuotientπ d' t' f' hf' ≫ b = (Scheme.Modules.pullback π).map
          (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom q)) := by
  have : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).2 hq
  exact π.exists_shortExact_pullbackTildeQuotient (R := CommRingCat.of R) _ _ _ _
    (ModuleCat.ofHom φ) (ModuleCat.ofHom q) (fun U ↦ hcomap U U.property) fun U ↦ hker U U.property

end ShortExact

end Module.Grassmannian
