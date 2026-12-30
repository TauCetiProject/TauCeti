/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.VaryingRank
public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Relative
public import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineSubmodule
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Coproduct
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule.ShortExact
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
on `Y`, the *quotient classified by `f`* (`Module.Grassmannian.stableClassifiedQuotient`). For the
identity morphism it is the universal quotient on the coproduct.

The construction commutes with arbitrary base change
(`Module.Grassmannian.pullbackStableClassifiedQuotientIso`), its rank at `y` is the index of the
summand containing `f y` (`Module.Grassmannian.rank_stableClassifiedQuotient`), and on the summand
of rank `r` it is the quotient classified by the Grassmannian `G(r, M)`
(`Module.Grassmannian.stableClassifiedQuotientCompSigmaιIso`). If `M` is a finite module, the
determinant of the universal quotient is ample: this is the ampleness of the Plücker line bundle on
each of the finitely many summands (`Module.Grassmannian.isAmple_det_stableClassifiedQuotient`).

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

/-- **The kernel of a composite with a morphism of affine schemes** is spanned by the image of the
kernel. -/
theorem stableCoproductKernel_specMap_comp_eq_span {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (f : Spec (.of A) ⟶ schemeStableLocusCoproduct d t)
    (hf : f ≫ schemeStableLocusCoproductToSpec d t = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {f' : Spec (.of B) ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t =
      Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (h : f' = Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ f) :
    stableCoproductKernel d t f' hf' =
      Submodule.span B (φ.toLinearMap.rTensor M '' stableCoproductKernel d t f hf) := by
  subst h
  algebraize [(φ : A →+* B)]
  have : IsScalarTower R A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact (stableCoproductKernel_specMap_comp d t f hf hf').trans (ker_baseChangeMkQ _)

variable {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)}

section Classified

variable (f : Y ⟶ schemeStableLocusCoproduct d t)
  (hf : f ≫ schemeStableLocusCoproductToSpec d t = π)

/-- The stable kernel in `Γ(Y, U) ⊗[R] M` classified by the restriction of `f` to an affine open
`U`, carried into `Γ(π^* M~, U)`. -/
def stableClassifiedSectionsKernel (U : Y.affineOpens) :
    Submodule Γ(Y, U) Γ((Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M)), U) :=
  letI := π.sectionsAlgebra U
  (stableCoproductKernel d t (U.property.fromSpec ≫ f)
    (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property])).map
      (π.pullbackTildeSectionsEquiv (.of R M) U.property).toLinearMap

/-- Read in `Γ(Y, U) ⊗[R] M`, the classified kernel over an affine open `U` is the stable kernel
classified by the restriction of `f` to `U`. -/
theorem stableClassifiedSectionsKernel_map_symm (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    (stableClassifiedSectionsKernel d t f hf U).map
        ((π.pullbackTildeSectionsEquiv (.of R M) U.property).symm :
          Γ((Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M)), U) →ₗ[Γ(Y, U)]
            Γ(Y, U) ⊗[R] M) =
      stableCoproductKernel d t (U.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property]) :=
  letI := π.sectionsAlgebra U
  (Submodule.map_symm_eq_iff _).2 (rfl)

/-- The section of `π^* M~` over an affine open `U` corresponding to `x : Γ(Y, U) ⊗[R] M` lies in
the classified kernel exactly when `x` lies in the stable kernel classified by the restriction of
`f` to `U`. -/
@[simp]
theorem pullbackTildeSectionsEquiv_mem_stableClassifiedSectionsKernel_iff (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    π.pullbackTildeSectionsEquiv (.of R M) U.property x ∈
        stableClassifiedSectionsKernel d t f hf U ↔
      x ∈ stableCoproductKernel d t (U.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property]) :=
  letI := π.sectionsAlgebra U
  (LinearEquiv.injective _).mem_set_image

/-- **Naturality of the classified kernels.** For a morphism `g : Y' ⟶ Y` and affine opens `U` of
`Y` and `V ≤ g⁻¹ U` of `Y'`, the kernel classified by `g ≫ f` over `V` is spanned by the pullbacks
of the sections in the kernel classified by `f` over `U`. -/
theorem stableClassifiedSectionsKernel_comp_eq_span {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f')
    (U : Y.affineOpens) (V : Y'.affineOpens) (hVU : V.val ≤ g ⁻¹ᵁ U.val) :
    stableClassifiedSectionsKernel d t f' hf' V = Submodule.span Γ(Y', V)
      ((fun s ↦ (g.pullbackTildeCompIso (.of R M) hπ).hom.app V
        (g.pullbackSectionsLE _ U V hVU s)) '' stableClassifiedSectionsKernel d t f hf U) := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  have hU : IsAffineOpen U.val := U.property
  have hV : IsAffineOpen V.val := V.property
  have hspec : hV.fromSpec ≫ f' = Spec.map (CommRingCat.ofHom
      (Scheme.Hom.appLEₐ g hπ hVU : Γ(Y, U) →+* Γ(Y', V))) ≫ hU.fromSpec ≫ f := by
    rw [← h, ← AlgHom.toRingHom_eq_coe, Scheme.Hom.appLEₐ_toRingHom, CommRingCat.ofHom_hom,
      IsAffineOpen.SpecMap_appLE_fromSpec_assoc g hU hV hVU]
  rw [stableClassifiedSectionsKernel, stableClassifiedSectionsKernel,
    stableCoproductKernel_specMap_comp_eq_span d t (Scheme.Hom.appLEₐ g hπ hVU) (hU.fromSpec ≫ f)
      (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]) _ hspec,
    Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ ↦
    (g.pullbackTildeCompIso_hom_app_pullbackSectionsLE (.of R M) hπ hU hV hVU x).symm)

/-- For affine opens `V ≤ U` of `Y`, the kernel classified by `f` over `V` is spanned by the
restrictions of the kernel classified by `f` over `U`. -/
theorem stableClassifiedSectionsKernel_eq_span {U V : Y.affineOpens} (h : V.val ≤ U.val) :
    stableClassifiedSectionsKernel d t f hf V = Submodule.span Γ(Y, V)
      (((Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M))).presheaf.map
        (homOfLE h).op '' stableClassifiedSectionsKernel d t f hf U) := by
  let := π.sectionsAlgebra U
  let := π.sectionsAlgebra V
  have hU : IsAffineOpen U.val := U.property
  have hV : IsAffineOpen V.val := V.property
  have hspec : hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom
      (π.resₐ h : Γ(Y, U) →+* Γ(Y, V))) ≫ hU.fromSpec ≫ f := by
    rw [← AlgHom.toRingHom_eq_coe, Scheme.Hom.resₐ_toRingHom, CommRingCat.ofHom_hom,
      hU.map_fromSpec_assoc hV (homOfLE h).op]
  rw [stableClassifiedSectionsKernel, stableClassifiedSectionsKernel,
    stableCoproductKernel_specMap_comp_eq_span d t (π.resₐ h) (hU.fromSpec ≫ f)
      (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]) _ hspec,
    Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ ↦
    π.pullbackTildeSectionsEquiv_rTensor (.of R M) hU hV h x)

/-- The kernels classified by `f` over the affine opens of `Y`, as a quasi-coherent submodule of
`π^* M~`. -/
def stableClassifiedKernelData :
    ((Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R M))).AffineSubmoduleData where
  submodule := stableClassifiedSectionsKernel d t f hf
  submodule_eq_span h := stableClassifiedSectionsKernel_eq_span d t f hf h

/-- Over an affine open `U`, the submodule of `stableClassifiedKernelData d t f hf` is the kernel
classified by the restriction of `f` to `U`. -/
@[simp]
theorem stableClassifiedKernelData_submodule (U : Y.affineOpens) :
    (stableClassifiedKernelData d t f hf).submodule U = stableClassifiedSectionsKernel d t f hf U :=
  (rfl)

/-- Over an affine open `U`, the sections of the quotient of `π^* M~` by the classified kernel are
the quotient of `Γ(Y, U) ⊗[R] M` by the stable kernel classified by the restriction of `f`. -/
private def sectionsQuotientStableClassifiedKernelDataEquiv (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    Γ((stableClassifiedKernelData d t f hf).quotient, U) ≃ₗ[Γ(Y, U)]
      (Γ(Y, U) ⊗[R] M) ⧸ stableCoproductKernel d t (U.property.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec U.property]) :=
  letI := π.sectionsAlgebra U
  (stableClassifiedKernelData d t f hf).sectionsQuotientEquiv U ≪≫ₗ
    (Submodule.Quotient.equiv _ _ (π.pullbackTildeSectionsEquiv (.of R M) U.property) rfl).symm

/-- The **quotient of `π^* M~` classified by a morphism** `f` from `Y` to the coproduct of the
stable quotient Grassmannians of ranks `0` to `d`: a finite locally free sheaf of locally constant
rank, with sections `(Γ(Y, U) ⊗[R] M) ⧸ K_U` over an affine open `U`, where `K_U` is the stable
kernel classified by the restriction of `f` to `U`. -/
def stableClassifiedQuotient : FiniteLocallyFreeSheaf Y :=
  ⟨(stableClassifiedKernelData d t f hf).quotient,
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen _).2 fun U hU ↦
      letI := π.sectionsAlgebra U
      let e := sectionsQuotientStableClassifiedKernelDataEquiv d t f hf ⟨U, hU⟩
      ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩⟩

/-- The sheaf underlying the classified quotient is the quotient of `π^* M~` by the classified
kernel. -/
theorem stableClassifiedQuotient_obj :
    (stableClassifiedQuotient d t f hf).obj = (stableClassifiedKernelData d t f hf).quotient :=
  (rfl)

/-- **Sections of the classified quotient.** Over an affine open `U`, the sections of the quotient
classified by `f` are the quotient of `Γ(Y, U) ⊗[R] M` by the stable kernel classified by the
restriction of `f`. -/
def sectionsStableClassifiedQuotientEquiv {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    Γ((stableClassifiedQuotient d t f hf).obj, U) ≃ₗ[Γ(Y, U)]
      (Γ(Y, U) ⊗[R] M) ⧸ stableCoproductKernel d t (hU.fromSpec ≫ f)
        (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]) :=
  sectionsQuotientStableClassifiedKernelDataEquiv d t f hf ⟨U, hU⟩

/-- The classified kernels are compatible with pullback. -/
theorem isPullbackAlong_stableClassifiedKernelData {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    Scheme.Modules.AffineSubmoduleData.IsPullbackAlong
      (g.pullbackTildeCompIso (R := .of R) (.of R M) hπ).hom
      (stableClassifiedKernelData d t f hf) (stableClassifiedKernelData d t f' hf') :=
  .of_forall_submodule_eq_span fun U V hVU ↦
    stableClassifiedSectionsKernel_comp_eq_span d t f hf g hπ hf' h U V hVU

/-- **Base change of classified quotients.** For `g : Y' ⟶ Y` over `Spec R`, the pullback along `g`
of the quotient classified by `f` is the quotient classified by `g ≫ f`. -/
def pullbackStableClassifiedQuotientIso {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π') {f' : Y' ⟶ schemeStableLocusCoproduct d t}
    (hf' : f' ≫ schemeStableLocusCoproductToSpec d t = π') (h : g ≫ f = f') :
    (FiniteLocallyFreeSheaf.pullback g).obj (stableClassifiedQuotient d t f hf) ≅
      stableClassifiedQuotient d t f' hf' :=
  ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫
    (isPullbackAlong_stableClassifiedKernelData d t f hf g hπ hf' h).quotientIso)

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
  have hK := stableClassifiedSectionsKernel_map_symm d t _
    (comp_sigmaι_schemeStableLocusCoproductToSpec d t r c hc) U
  have hN := classifiedSectionsKernel_map_symm (R := CommRingCat.of R) (M := ModuleCat.of R M)
    (c ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc) U
  rw [stableClassifiedKernelData_submodule, classifiedKernelData_submodule]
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
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y').ι.mapIso (FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
    (pullbackStableClassifiedQuotientIso d t f hf g hπ hf' h))⟩

/-- **The determinant of the classified quotient is ample.** Let `M` be a finite `R`-module and let
`f` be an affine morphism to the coproduct of the stable quotient Grassmannians of `M`, for instance
the identity or a closed immersion. Then the determinant of the quotient classified by `f` is
ample. -/
theorem isAmple_det_stableClassifiedQuotient [Module.Finite R M] [IsAffineHom f] :
    (LineBundleClass.mk (stableClassifiedQuotient d t f hf).det).IsAmple := by
  rw [← pullback_mk_det_stableClassifiedQuotient d t (𝟙 _) (Category.id_comp _) f hf
    (Category.comp_id f)]
  refine LineBundleClass.IsAmple.pullback ?_ f
  rw [LineBundleClass.isAmple_iff_forall_isAmple_pullback_sigmaι]
  intro r
  have hc : 𝟙 _ ≫ (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r =
    (schemeStableLocus (r : ℕ) t).subschemeι ≫ toSpec R M r := Category.id_comp _
  rw [pullback_mk_det_stableClassifiedQuotient d t (𝟙 _) (Category.id_comp _) _
      (comp_sigmaι_schemeStableLocusCoproductToSpec d t r (𝟙 _) hc)
      ((Category.comp_id _).trans (Category.id_comp _).symm),
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso
      (FiniteLocallyFreeSheaf.detCongr (stableClassifiedQuotientCompSigmaιIso d t r (𝟙 _) hc))⟩]
  exact (isRelativelyAmple_det_classifiedQuotient (R := CommRingCat.of R) (M := ModuleCat.of R M)
    (𝟙 _ ≫ (schemeStableLocus (r : ℕ) t).subschemeι) ((Category.assoc _ _ _).trans hc)).isAmple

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
the quotient classified by `f'`. -/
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
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact := by
  have : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).2 hq
  have : Epi (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom q)) :=
    inferInstanceAs (Epi ((tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom q)))
  refine ⟨_, _, Scheme.Modules.AffineSubmoduleData.shortExact_quotientMap
    (D := stableClassifiedKernelData d t f hf) (D' := stableClassifiedKernelData d' t' f' hf')
    (φ := (Scheme.Modules.pullback π).map (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom φ)))
    ((Scheme.Modules.pullback π).map (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom q)))
    (fun U ↦ ?_) fun U ↦ ?_⟩
  · let := π.sectionsAlgebra U
    have hU : IsAffineOpen U.val := U.property
    ext s
    obtain ⟨x, rfl⟩ := (π.pullbackTildeSectionsEquiv (.of R M) hU).surjective s
    refine (pullbackTildeSectionsEquiv_mem_stableClassifiedSectionsKernel_iff d t f hf U x).trans ?_
    rw [hcomap U.val hU, Submodule.mem_comap, Submodule.mem_comap, Scheme.Modules.Hom.appₗ_apply,
      π.pullbackTildeSectionsEquiv_naturality]
    exact (pullbackTildeSectionsEquiv_mem_stableClassifiedSectionsKernel_iff d' t' f' hf' U _).symm
  · let := π.sectionsAlgebra U
    have hU : IsAffineOpen U.val := U.property
    let e := π.pullbackTildeSectionsEquiv (.of R M) hU
    let e' := π.pullbackTildeSectionsEquiv (.of R M') hU
    have hrange : LinearMap.range (((Scheme.Modules.pullback π).map
        (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom φ))).appₗ U) =
          (LinearMap.range (φ.baseChange Γ(Y, U))).map e'.toLinearMap := by
      rw [← LinearMap.range_comp, ← LinearEquiv.range_comp e]
      exact congrArg LinearMap.range (LinearMap.ext fun x ↦
        (Scheme.Modules.Hom.appₗ_apply _ _ _).trans <|
          π.pullbackTildeSectionsEquiv_naturality (ModuleCat.ofHom φ) hU x)
    rw [stableClassifiedKernelData_submodule, stableClassifiedSectionsKernel, hrange,
      ← Submodule.map_sup, ← hker U.val hU]
    ext s
    obtain ⟨x, rfl⟩ := e'.surjective s
    rw [LinearMap.mem_ker, Scheme.Modules.Hom.appₗ_apply,
      π.pullbackTildeSectionsEquiv_naturality, LinearEquiv.map_eq_zero_iff]
    exact (e'.injective.mem_set_image (s := LinearMap.ker (q.baseChange Γ(Y, U)))).symm

end ShortExact

end Module.Grassmannian
