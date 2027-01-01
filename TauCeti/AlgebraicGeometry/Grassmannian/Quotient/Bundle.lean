/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Submodule.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Mathlib.AlgebraicGeometry.Cover.Directed
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# The universal quotient bundle on the Grassmannian scheme

Let `R` be a commutative ring, `M` an `R`-module and `k` a natural number, and write
`G(k, M) = Module.Grassmannian.scheme R M k` for the Grassmannian scheme over `Spec R`. Let `Y` be
a scheme over `Spec R`, with structure morphism `π`, and let `f : Y ⟶ G(k, M)` be a morphism over
`Spec R`. This file constructs the **quotient of `π^* M~` classified by `f`**: a finite locally
free `𝒪_Y`-module `Q_f` of rank `k` with an epimorphism `π^* M~ ⟶ Q_f`
(`Module.Grassmannian.classifiedQuotientπ`), the cokernel of the inclusion of the **classified
kernel** (`Module.Grassmannian.classifiedKernelι`), whose sections over every affine open `U` of
`Y` are `(Γ(Y, U) ⊗[R] M) ⧸ N_U`, where `N_U` is the point of `G(k, Γ(Y, U) ⊗[R] M)` classified
by the restriction `Spec Γ(Y, U) ⟶ Y ⟶ G(k, M)` of `f` (`Module.Grassmannian.sectionsPoint`). The
classified kernel determines `f` (`Module.Grassmannian.eq_of_classifiedSectionsKernel_eq`). The
**universal quotient** on `G(k, M)` is the quotient classified by the identity of `G(k, M)`.

The construction needs no gluing of modules along charts. The points `N_U` are compatible with
restriction: for affine opens `V ≤ U`, `N_V` is the base change of `N_U` along
`Γ(Y, U) → Γ(Y, V)` (`Module.Grassmannian.map_sectionsPoint`), by naturality of the functor of
points. Over an affine open `U`, pulling back sections exhibits `Γ(π^* M~, U)` as
`Γ(Y, U) ⊗[R] M` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv`), so the `N_U` form
submodules of the sections of `π^* M~` over the affine opens, compatible with restriction. They are
the sections of the quasi-coherent classified kernel
(`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData`), and the classified quotient is the
cokernel of its inclusion.

## Main definitions

* `Module.Grassmannian.classifiedKernelData f hf`: the submodules `N_U` of the sections of
  `π^* M~` over the affine opens `U` of `Y`.
* `Module.Grassmannian.classifiedKernel f hf`: the classified kernel, with its inclusion
  `Module.Grassmannian.classifiedKernelι f hf` into `π^* M~`.
* `Module.Grassmannian.classifiedQuotient f hf`: the classified quotient `Q_f`, with its
  projection `Module.Grassmannian.classifiedQuotientπ f hf : π^* M~ ⟶ Q_f`.
* `Module.Grassmannian.sectionsClassifiedQuotientEquiv f hf U`: over an affine open `U`, the
  sections of `Q_f` are `(Γ(Y, U) ⊗[R] M) ⧸ N_U`.
* `Module.Grassmannian.classifiedQuotientBundle f hf`: the classified quotient as a finite locally
  free sheaf, of rank `k` (`Module.Grassmannian.rank_classifiedQuotientBundle`).
* `Module.Grassmannian.classifiedQuotientDesc f hf g hg`: the factorization through `Q_f` of a
  morphism out of `π^* M~` killing the classified kernel.
* `Module.Grassmannian.schemeUniversalKernel R M k`, `Module.Grassmannian.schemeUniversalQuotient
  R M k`: the universal kernel and quotient, classified by the identity, with the projection
  `Module.Grassmannian.schemeUniversalQuotientπ R M k`. The results on classified quotients apply
  to them with `f = 𝟙 _`.

## Main results

* `Module.Grassmannian.range_sectionsFunctor_map_classifiedKernelι`: over every affine open `U`,
  the sections of the classified kernel are `N_U`.
* `Module.Grassmannian.isColimitClassifiedQuotient`: the classified quotient is the cokernel of
  the classified kernel.
* `Module.Grassmannian.isIso_classifiedQuotientDesc`: an epimorphism from `π^* M~` onto a
  quasi-coherent module whose kernel is `N_U` over the members of an affine open cover of `Y`
  induces an isomorphism from the classified quotient; that it kills the classified kernel is
  checked on the same cover (`Module.Grassmannian.classifiedKernelι_comp_eq_zero_of_app_eq_zero`).
* `Module.Grassmannian.isFiniteLocallyFree_classifiedQuotient`: the classified quotient is finite
  locally free, and its sections over every affine open have rank `k` at every prime
  (`Module.Grassmannian.rankAtStalk_sectionsClassifiedQuotient`).
* `Module.Grassmannian.eq_of_classifiedSectionsKernel_eq`: two morphisms to `G(k, M)` over
  `Spec R` with the same classified kernel are equal.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ}

section Classified

variable {Y : Scheme.{u}} {π : Y ⟶ Spec R} (f : Y ⟶ scheme R M k)
  (hf : f ≫ toSpec R M k = π)

/-- The submodules `N_U` of the sections of `π^* M~` over the affine opens `U` of `Y` classified by
`f`, compatible with restriction. They are the sections of the kernel of the quotient classified by
`f` (`Module.Grassmannian.classifiedKernel`). -/
def classifiedKernelData : ((Scheme.Modules.pullback π).obj (tilde M)).AffineSubmoduleData :=
  π.pullbackTildeSubmoduleData M
    (fun U ↦ letI := π.sectionsAlgebra U; (sectionsPoint f hf U.property).toSubmodule)
    fun U V h ↦ toSubmodule_sectionsPoint_eq_span f hf U.property V.property h

/-- The classified kernels are the submodule of `π^* M~` which the points `N_U` of
`G(k, Γ(Y, U) ⊗[R] M)` define (`AlgebraicGeometry.Scheme.Hom.pullbackTildeSubmoduleData`). -/
theorem classifiedKernelData_def :
    classifiedKernelData f hf = π.pullbackTildeSubmoduleData M
      (fun U ↦ letI := π.sectionsAlgebra U; (sectionsPoint f hf U.property).toSubmodule)
      fun U V h ↦ toSubmodule_sectionsPoint_eq_span f hf U.property V.property h :=
  (rfl)

/-- The point `N_U` of `G(k, Γ(Y, U) ⊗[R] M)` classified by the restriction of `f` to an affine
open `U` of `Y` (`Module.Grassmannian.sectionsPoint`), carried into `Γ(π^* M~, U)` by the
identification `Γ(Y, U) ⊗[R] M ≃ Γ(π^* M~, U)` (`Scheme.Hom.pullbackTildeSectionsEquiv`). -/
def classifiedSectionsKernel (U : Y.affineOpens) :
    Submodule Γ(Y, U) Γ((Scheme.Modules.pullback π).obj (tilde M), U) :=
  (classifiedKernelData f hf).submodule U

/-- Pulling `N_U` back along `Γ(Y, U) ⊗[R] M ≃ Γ(π^* M~, U)` recovers the point classified by the
restriction of `f` to `U`. -/
theorem classifiedSectionsKernel_map_symm (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    (classifiedSectionsKernel f hf U).map
        ((π.pullbackTildeSectionsEquiv M U.property).symm :
          Γ((Scheme.Modules.pullback π).obj (tilde M), U) →ₗ[Γ(Y, U)] Γ(Y, U) ⊗[R] M) =
      (sectionsPoint f hf U.property).toSubmodule :=
  π.pullbackTildeSubmoduleData_submodule_map_symm M _ _ U

/-- For affine opens `V ≤ U` of `Y`, the submodule `N_V` is spanned by the restrictions of
`N_U`. -/
theorem classifiedSectionsKernel_eq_span {U V : Y.affineOpens} (h : (V : Y.Opens) ≤ U) :
    classifiedSectionsKernel f hf V = Submodule.span Γ(Y, V)
      (((Scheme.Modules.pullback π).obj (tilde M)).presheaf.map (homOfLE h).op ''
        classifiedSectionsKernel f hf U) :=
  (classifiedKernelData f hf).submodule_eq_span h

/-- Over an affine open `U`, the submodule of `classifiedKernelData f hf` is `N_U`. -/
@[simp]
theorem classifiedKernelData_submodule (U : Y.affineOpens) :
    (classifiedKernelData f hf).submodule U = classifiedSectionsKernel f hf U :=
  (rfl)

/-- The kernel of the quotient of `π^* M~` classified by `f`: the quasi-coherent submodule whose
sections over each affine open `U` of `Y` are the point `N_U` classified by the restriction of `f`
to `U` (`Module.Grassmannian.range_sectionsFunctor_map_classifiedKernelι`). -/
def classifiedKernel : Y.Modules :=
  (classifiedKernelData f hf).sheaf

/-- The inclusion of the classified kernel into `π^* M~`. -/
def classifiedKernelι : classifiedKernel f hf ⟶ (Scheme.Modules.pullback π).obj (tilde M) :=
  (classifiedKernelData f hf).ι

/-- Over an affine open `U`, the image of the inclusion of the classified kernel is `N_U`. -/
theorem range_sectionsFunctor_map_classifiedKernelι (U : Y.affineOpens) :
    LinearMap.range ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map
      (classifiedKernelι f hf)).hom = classifiedSectionsKernel f hf U :=
  (classifiedKernelData f hf).range_sectionsFunctor_map_ι U

instance : Mono (classifiedKernelι f hf) :=
  inferInstanceAs (Mono (classifiedKernelData f hf).ι)

/-- The classified kernel is quasi-coherent. -/
instance isQuasicoherent_classifiedKernel : (classifiedKernel f hf).IsQuasicoherent :=
  inferInstanceAs (classifiedKernelData f hf).sheaf.IsQuasicoherent

/-- The **quotient classified by `f`**: for a morphism `f : Y ⟶ G(k, M)` over `Spec R`, the
quotient of `π^* M~` by the classified kernel. Its sections over each affine open `U` are
`(Γ(Y, U) ⊗[R] M) ⧸ N_U` (`Module.Grassmannian.sectionsClassifiedQuotientEquiv`), where `N_U` is
the point of the Grassmannian classified by the restriction of `f` to `U`. It is finite locally
free (`Module.Grassmannian.isFiniteLocallyFree_classifiedQuotient`), of rank `k`
(`Module.Grassmannian.rankAtStalk_sectionsClassifiedQuotient`), and it determines `f`
(`Module.Grassmannian.eq_of_classifiedSectionsKernel_eq`). -/
def classifiedQuotient : Y.Modules :=
  (classifiedKernelData f hf).quotient

/-- The classified quotient is the quotient by the submodules `N_U` of
`Module.Grassmannian.classifiedKernelData f hf`. -/
theorem classifiedQuotient_eq_quotient :
    classifiedQuotient f hf = (classifiedKernelData f hf).quotient :=
  (rfl)

/-- The projection `π^* M~ ⟶ Q` onto the quotient classified by `f`. -/
def classifiedQuotientπ : (Scheme.Modules.pullback π).obj (tilde M) ⟶ classifiedQuotient f hf :=
  (classifiedKernelData f hf).π

/-- The projection onto the classified quotient is the projection onto the quotient by
`Module.Grassmannian.classifiedKernelData f hf`. -/
theorem classifiedKernelData_π_comp_eqToHom :
    (classifiedKernelData f hf).π ≫ eqToHom (classifiedQuotient_eq_quotient f hf).symm =
      classifiedQuotientπ f hf :=
  Category.comp_id _

instance : Epi (classifiedQuotientπ f hf) :=
  inferInstanceAs (Epi (classifiedKernelData f hf).π)

/-- The projection onto the classified quotient kills the classified kernel. -/
@[reassoc (attr := simp)]
theorem classifiedKernelι_classifiedQuotientπ :
    classifiedKernelι f hf ≫ classifiedQuotientπ f hf = 0 :=
  (classifiedKernelData f hf).ι_π

/-- The projection onto the classified quotient kills every section of the classified kernel. -/
@[simp]
theorem classifiedQuotientπ_app_classifiedKernelι_app (U : Y.Opens)
    (c : Γ(classifiedKernel f hf, U)) :
    (classifiedQuotientπ f hf).app U ((classifiedKernelι f hf).app U c) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    classifiedKernelι_classifiedQuotientπ, Scheme.Modules.Hom.zero_app]
  simp

/-- Over an affine open `U`, the projection onto the classified quotient kills exactly the sections
in `N_U`. -/
@[simp]
theorem classifiedQuotientπ_app_eq_zero_iff (U : Y.affineOpens)
    (s : Γ((Scheme.Modules.pullback π).obj (tilde M), U)) :
    (classifiedQuotientπ f hf).app U s = 0 ↔ s ∈ classifiedSectionsKernel f hf U := by
  rw [← classifiedKernelData_submodule, ← (classifiedKernelData f hf).sections_eq]
  exact (classifiedKernelData f hf).π_app_eq_zero_iff U s

/-- **The classified quotient is the cokernel of the classified kernel.** -/
def isColimitClassifiedQuotient :
    IsColimit (CokernelCofork.ofπ (classifiedQuotientπ f hf)
      (classifiedKernelι_classifiedQuotientπ f hf)) :=
  (classifiedKernelData f hf).isColimit

/-- A morphism out of `π^* M~` killing the classified kernel factors through the classified
quotient. -/
def classifiedQuotientDesc {P : Y.Modules} (g : (Scheme.Modules.pullback π).obj (tilde M) ⟶ P)
    (hg : classifiedKernelι f hf ≫ g = 0) : classifiedQuotient f hf ⟶ P :=
  (classifiedKernelData f hf).desc g hg

/-- The factorization through the classified quotient composes with the projection to the given
morphism. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientDesc {P : Y.Modules}
    (g : (Scheme.Modules.pullback π).obj (tilde M) ⟶ P) (hg : classifiedKernelι f hf ≫ g = 0) :
    classifiedQuotientπ f hf ≫ classifiedQuotientDesc f hf g hg = g :=
  (classifiedKernelData f hf).π_desc g hg

/-- Two morphisms out of the classified quotient agree when they agree after the projection. -/
@[ext]
theorem classifiedQuotient_hom_ext {P : Y.Modules} {g h : classifiedQuotient f hf ⟶ P}
    (e : classifiedQuotientπ f hf ≫ g = classifiedQuotientπ f hf ≫ h) : g = h :=
  (classifiedKernelData f hf).hom_ext e

/-- The classified quotient is quasi-coherent. -/
instance isQuasicoherent_classifiedQuotient : (classifiedQuotient f hf).IsQuasicoherent :=
  inferInstanceAs (classifiedKernelData f hf).quotient.IsQuasicoherent

/-- A morphism out of `π^* M~` kills the classified kernel as soon as, over the members of an affine
open cover of `Y`, it kills the sections `N_U` of the classified kernel. -/
theorem classifiedKernelι_comp_eq_zero_of_app_eq_zero {P : Y.Modules}
    (φ : (Scheme.Modules.pullback π).obj (tilde M) ⟶ P) {ι : Type*} {U : ι → Y.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (h : ∀ i, ∀ s ∈ classifiedSectionsKernel f hf ⟨U i, hU i⟩, φ.app (U i) s = 0) :
    classifiedKernelι f hf ≫ φ = 0 := by
  -- `φ` kills `N_V` for every affine `V ≤ U i`: `N_V` is spanned by the restrictions of `N_{U i}`
  have hV (V : Y.affineOpens) (i : ι) (hVi : (V : Y.Opens) ≤ U i)
      (s : Γ((Scheme.Modules.pullback π).obj (tilde M), V))
      (hs : s ∈ classifiedSectionsKernel f hf V) : φ.app V s = 0 := by
    rw [classifiedSectionsKernel_eq_span f hf (U := ⟨U i, hU i⟩) hVi] at hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      rw [Scheme.Modules.Hom.naturality_apply, h i t ht, map_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [Scheme.Modules.Hom.app_smul, hx, smul_zero]
  refine Scheme.Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_)
  refine Scheme.Modules.sections_ext_of_iSup_eq_top hcover fun V hV' i hVi hVW ↦ ?_
  have hzero (t : Γ(classifiedKernel f hf, V)) :
      φ.app V ((classifiedKernelι f hf).app V t) = 0 := by
    refine hV ⟨V, hV'⟩ i hVi _ ?_
    rw [← range_sectionsFunctor_map_classifiedKernelι]
    exact ⟨t, rfl⟩
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.zero_app]
  rw [← Scheme.Modules.Hom.naturality_apply, ← Scheme.Modules.Hom.naturality_apply, hzero]
  simp

/-- **Recognising the classified quotient.** An epimorphism `φ` from `π^* M~` onto a
quasi-coherent module `P` whose kernel, over the members of an affine open cover of `Y`, is the
classified kernel `N_U` induces an isomorphism from the classified quotient onto `P`. -/
theorem isIso_classifiedQuotientDesc {P : Y.Modules} [P.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback π).obj (tilde M) ⟶ P) [Epi φ]
    (hφ : classifiedKernelι f hf ≫ φ = 0) {ι : Type*} {U : ι → Y.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (h : ∀ i s, φ.app (U i) s = 0 → s ∈ classifiedSectionsKernel f hf ⟨U i, hU i⟩) :
    IsIso (classifiedQuotientDesc f hf φ hφ) :=
  (classifiedKernelData f hf).isIso_desc φ hφ hU hcover fun i s hs ↦
    (classifiedKernelData_submodule f hf _).ge (h i s hs)

/-- **Sections of the classified quotient over an affine open.** Over an affine open `U` of `Y`,
the sections of the quotient classified by `f` are the quotient of `Γ(Y, U) ⊗[R] M` by the point
`N_U` classified by the restriction of `f` to `U`. -/
def sectionsClassifiedQuotientEquiv (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    Γ(classifiedQuotient f hf, U) ≃ₗ[Γ(Y, U)]
      (Γ(Y, U) ⊗[R] M) ⧸ (sectionsPoint f hf U.property).toSubmodule :=
  π.sectionsPullbackTildeQuotientEquiv M _ _ U

/-- Under `sectionsClassifiedQuotientEquiv`, the projection `π^* M~ ⟶ Q` is the quotient map
`Γ(Y, U) ⊗[R] M → (Γ(Y, U) ⊗[R] M) ⧸ N_U`. -/
@[simp]
theorem sectionsClassifiedQuotientEquiv_π_app (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    sectionsClassifiedQuotientEquiv f hf U ((classifiedQuotientπ f hf).app U
        (π.pullbackTildeSectionsEquiv M U.property x)) =
      Submodule.Quotient.mk x :=
  π.sectionsPullbackTildeQuotientEquiv_π_app M _ _ U x

/-- **The classified quotient is finite locally free**: over every affine open `U` its sections are
the quotient of `Γ(Y, U) ⊗[R] M` by a point of the Grassmannian, which is finitely generated and
projective. -/
theorem isFiniteLocallyFree_classifiedQuotient :
    Scheme.Modules.isFiniteLocallyFree _ (classifiedQuotient f hf) :=
  π.isFiniteLocallyFree_pullbackTildeQuotient M _ _ fun U ↦
    letI := π.sectionsAlgebra U
    ⟨(sectionsPoint f hf U.property).finite_quotient,
      (sectionsPoint f hf U.property).projective_quotient⟩

/-- **The classified quotient has rank `k`**: over every affine open `U`, its sections have rank
`k` at every prime of `Γ(Y, U)`. -/
theorem rankAtStalk_sectionsClassifiedQuotient (U : Y.affineOpens) (p : PrimeSpectrum Γ(Y, U)) :
    Module.rankAtStalk (R := Γ(Y, U)) Γ(classifiedQuotient f hf, U) p = k := by
  let := π.sectionsAlgebra U
  rw [Module.rankAtStalk_eq_of_equiv (sectionsClassifiedQuotientEquiv f hf U)]
  exact (sectionsPoint f hf U.property).rankAtStalk_eq p

/-- The quotient of `π^* M~` classified by a morphism `f : Y ⟶ G(k, M)` over `Spec R`, as a finite
locally free sheaf. -/
abbrev classifiedQuotientBundle : FiniteLocallyFreeSheaf Y :=
  ⟨classifiedQuotient f hf, isFiniteLocallyFree_classifiedQuotient f hf⟩

/-- The quotient classified by a morphism to `G(k, M)` has rank `k`. -/
@[simp]
theorem rank_classifiedQuotientBundle (x : Y) : (classifiedQuotientBundle f hf).rank x = k :=
  ((classifiedQuotientBundle f hf).forall_rankAtStalk_sections_iff (P := (· = k))).1
    (rankAtStalk_sectionsClassifiedQuotient f hf) x

/-- **The classified kernel determines the morphism.** Two morphisms `f, f' : Y ⟶ G(k, M)` over
`Spec R` whose classified kernels have the same sections over every affine open of `Y` are
equal. -/
theorem eq_of_classifiedSectionsKernel_eq {f' : Y ⟶ scheme R M k} (hf' : f' ≫ toSpec R M k = π)
    (h : ∀ U : Y.affineOpens, classifiedSectionsKernel f hf U = classifiedSectionsKernel f' hf' U) :
    f = f' := by
  refine Y.directedAffineCover.hom_ext _ _ fun (U : Y.affineOpens) ↦ ?_
  let := π.sectionsAlgebra U.val
  have hpt : sectionsPoint f hf U.property = sectionsPoint f' hf' U.property := by
    ext1
    have h₁ := classifiedSectionsKernel_map_symm f hf U
    rw [h U] at h₁
    exact h₁.symm.trans (classifiedSectionsKernel_map_symm f' hf' U)
  -- the restrictions of `f` and `f'` to `Spec Γ(Y, U)` agree
  have hfrom : U.property.fromSpec ≫ f = U.property.fromSpec ≫ f' :=
    (toSchemeHom_sectionsPoint f hf U.property).symm.trans
      ((congrArg toSchemeHom hpt).trans (toSchemeHom_sectionsPoint f' hf' U.property))
  rw [Scheme.directedAffineCover_f]
  exact (U.property.isoSpec_hom_fromSpec_assoc f).symm.trans
    ((U.property.isoSpec.hom ≫= hfrom).trans (U.property.isoSpec_hom_fromSpec_assoc f'))

end Classified

variable (M k)

variable (R) in
/-- The pullback `π^* M~` along the structure morphism `π : G(k, M) ⟶ Spec R` of the
quasi-coherent module `M~` on `Spec R`. The universal quotient is a quotient of it. -/
abbrev pullbackTilde : (scheme R M k).Modules :=
  (Scheme.Modules.pullback (toSpec R M k)).obj (tilde M)

variable (R) in
/-- The **universal kernel** on the Grassmannian scheme `G(k, M)`: the classified kernel of the
identity of `G(k, M)`, the quasi-coherent submodule of `π^* M~` whose sections over each affine
open `U` are the point `N_U` classified by `U`
(`Module.Grassmannian.range_sectionsFunctor_map_classifiedKernelι`). -/
abbrev schemeUniversalKernel : (scheme R M k).Modules :=
  classifiedKernel (M := M) (𝟙 (scheme R M k)) (Category.id_comp _)

variable (R) in
/-- The inclusion of the universal kernel into `π^* M~`. -/
abbrev schemeUniversalKernelι : schemeUniversalKernel R M k ⟶ pullbackTilde R M k :=
  classifiedKernelι (𝟙 _) (Category.id_comp _)

variable (R) in
/-- The **universal quotient** on the Grassmannian scheme `G(k, M)`: the quotient of `π^* M~` by
the universal kernel, the quotient classified by the identity of `G(k, M)`. Its sections over each
affine open `U` are `(Γ(G(k, M), U) ⊗[R] M) ⧸ N_U`
(`Module.Grassmannian.sectionsClassifiedQuotientEquiv`). It is finite locally free
(`Module.Grassmannian.isFiniteLocallyFree_classifiedQuotient`), of rank `k`
(`Module.Grassmannian.rankAtStalk_sectionsClassifiedQuotient`). -/
abbrev schemeUniversalQuotient : (scheme R M k).Modules :=
  classifiedQuotient (M := M) (𝟙 (scheme R M k)) (Category.id_comp _)

variable (R) in
/-- The projection `π^* M~ ⟶ Q` onto the universal quotient. -/
abbrev schemeUniversalQuotientπ : pullbackTilde R M k ⟶ schemeUniversalQuotient R M k :=
  classifiedQuotientπ (𝟙 _) (Category.id_comp _)

end Module.Grassmannian
