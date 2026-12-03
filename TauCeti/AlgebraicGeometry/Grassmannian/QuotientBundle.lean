/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.AffineSubmodule
public import TauCeti.AlgebraicGeometry.Modules.Tilde.PullbackSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Mathlib.AlgebraicGeometry.Cover.Directed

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
* `Module.Grassmannian.schemeUniversalKernel R M k`, `Module.Grassmannian.schemeUniversalQuotient
  R M k`: the universal kernel and quotient, classified by the identity, with the projection
  `Module.Grassmannian.schemeUniversalQuotientπ R M k` and the factorization
  `Module.Grassmannian.schemeUniversalQuotientDesc` of morphisms killing the universal kernel.
* `Module.Grassmannian.sectionsSchemeUniversalQuotientEquiv U`: over an affine open `U`, the
  sections of the universal quotient are `(Γ(G(k, M), U) ⊗[R] M) ⧸ N_U`.

## Main results

* `Module.Grassmannian.range_sectionsFunctor_map_classifiedKernelι`: over every affine open `U`,
  the sections of the classified kernel are `N_U`.
* `Module.Grassmannian.isColimitClassifiedQuotient`: the classified quotient is the cokernel of
  the classified kernel.
* `Module.Grassmannian.isFiniteLocallyFree_classifiedQuotient`: the classified quotient is finite
  locally free, and its sections over every affine open have rank `k` at every prime
  (`Module.Grassmannian.rankAtStalk_sectionsClassifiedQuotient`).
* `Module.Grassmannian.eq_of_classifiedSectionsKernel_eq`: two morphisms to `G(k, M)` over
  `Spec R` with the same classified kernel are equal.
* `Module.Grassmannian.toSchemeHom_sectionsPoint_comp`: the points classified by the restrictions
  of `g ≫ f` are those of `f` pulled back along `g`.
* The same statements for the universal quotient:
  `Module.Grassmannian.range_sectionsFunctor_map_schemeUniversalKernelι`,
  `Module.Grassmannian.isColimitSchemeUniversalQuotient`,
  `Module.Grassmannian.isFiniteLocallyFree_schemeUniversalQuotient` and
  `Module.Grassmannian.rankAtStalk_sectionsSchemeUniversalQuotient`.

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

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ}

section Classified

variable {Y : Scheme.{u}} {π : Y ⟶ Spec R} (f : Y ⟶ scheme R M k)
  (hf : f ≫ toSpec R M k = π)

/-- The point `N_U` of `G(k, Γ(Y, U) ⊗[R] M)` classified by the restriction of `f` to an affine
open `U` of `Y` (`Module.Grassmannian.sectionsPoint`), carried into `Γ(π^* M~, U)` by the
identification `Γ(Y, U) ⊗[R] M ≃ Γ(π^* M~, U)` (`Scheme.Hom.pullbackTildeSectionsEquiv`). -/
def classifiedSectionsKernel (U : Y.affineOpens) :
    Submodule Γ(Y, U) Γ((Scheme.Modules.pullback π).obj (tilde M), U) :=
  letI := π.sectionsAlgebra U
  (sectionsPoint f hf U.property).toSubmodule.map
    (π.pullbackTildeSectionsEquiv M U.property).toLinearMap

/-- Pulling `N_U` back along `Γ(Y, U) ⊗[R] M ≃ Γ(π^* M~, U)` recovers the point classified by the
restriction of `f` to `U`. -/
theorem classifiedSectionsKernel_map_symm (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    (classifiedSectionsKernel f hf U).map
        ((π.pullbackTildeSectionsEquiv M U.property).symm :
          Γ((Scheme.Modules.pullback π).obj (tilde M), U) →ₗ[Γ(Y, U)] Γ(Y, U) ⊗[R] M) =
      (sectionsPoint f hf U.property).toSubmodule :=
  letI := π.sectionsAlgebra U
  (Submodule.map_symm_eq_iff _).2 (rfl)

/-- For affine opens `V ≤ U` of `Y`, the submodule `N_V` is spanned by the restrictions of
`N_U`. -/
theorem classifiedSectionsKernel_eq_span {U V : Y.affineOpens} (h : (V : Y.Opens) ≤ U) :
    classifiedSectionsKernel f hf V = Submodule.span Γ(Y, V)
      (((Scheme.Modules.pullback π).obj (tilde M)).presheaf.map (homOfLE h).op ''
        classifiedSectionsKernel f hf U) := by
  let := π.sectionsAlgebra U
  let := π.sectionsAlgebra V
  rw [classifiedSectionsKernel, ← map_sectionsPoint f hf U.property V.property h,
    map_toSubmodule_eq_span, Submodule.map_span, classifiedSectionsKernel, Submodule.map_coe,
    Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ ↦
    π.pullbackTildeSectionsEquiv_rTensor M U.property V.property h x)

/-- The submodules `N_U` of the sections of `π^* M~` over the affine opens `U` of `Y` classified by
`f`, compatible with restriction. They are the sections of the kernel of the quotient classified by
`f` (`Module.Grassmannian.classifiedKernel`). -/
def classifiedKernelData : ((Scheme.Modules.pullback π).obj (tilde M)).AffineSubmoduleData where
  submodule U := classifiedSectionsKernel f hf U
  submodule_eq_span h := classifiedSectionsKernel_eq_span f hf h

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

/-- The projection `π^* M~ ⟶ Q` onto the quotient classified by `f`. -/
def classifiedQuotientπ : (Scheme.Modules.pullback π).obj (tilde M) ⟶ classifiedQuotient f hf :=
  (classifiedKernelData f hf).π

instance : Epi (classifiedQuotientπ f hf) :=
  inferInstanceAs (Epi (classifiedKernelData f hf).π)

/-- The projection onto the classified quotient kills the classified kernel. -/
@[reassoc (attr := simp)]
theorem classifiedKernelι_classifiedQuotientπ :
    classifiedKernelι f hf ≫ classifiedQuotientπ f hf = 0 :=
  (classifiedKernelData f hf).ι_π

/-- **The classified quotient is the cokernel of the classified kernel.** -/
def isColimitClassifiedQuotient :
    IsColimit (CokernelCofork.ofπ (classifiedQuotientπ f hf)
      (classifiedKernelι_classifiedQuotientπ f hf)) :=
  (classifiedKernelData f hf).isColimit

/-- The classified quotient is quasi-coherent. -/
instance isQuasicoherent_classifiedQuotient : (classifiedQuotient f hf).IsQuasicoherent :=
  inferInstanceAs (classifiedKernelData f hf).quotient.IsQuasicoherent

/-- **Sections of the classified quotient over an affine open.** Over an affine open `U` of `Y`,
the sections of the quotient classified by `f` are the quotient of `Γ(Y, U) ⊗[R] M` by the point
`N_U` classified by the restriction of `f` to `U`. -/
def sectionsClassifiedQuotientEquiv (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    Γ(classifiedQuotient f hf, U) ≃ₗ[Γ(Y, U)]
      (Γ(Y, U) ⊗[R] M) ⧸ (sectionsPoint f hf U.property).toSubmodule :=
  letI := π.sectionsAlgebra U
  (classifiedKernelData f hf).sectionsQuotientEquiv U ≪≫ₗ
    Submodule.Quotient.equiv _ _ (π.pullbackTildeSectionsEquiv M U.property).symm
      (classifiedSectionsKernel_map_symm f hf U)

/-- Under `sectionsClassifiedQuotientEquiv`, the projection `π^* M~ ⟶ Q` is the quotient map
`Γ(Y, U) ⊗[R] M → (Γ(Y, U) ⊗[R] M) ⧸ N_U`. -/
@[simp]
theorem sectionsClassifiedQuotientEquiv_π_app (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    sectionsClassifiedQuotientEquiv f hf U ((classifiedQuotientπ f hf).app U
        (π.pullbackTildeSectionsEquiv M U.property x)) =
      Submodule.Quotient.mk x := by
  let := π.sectionsAlgebra U
  -- The goal uses `U.property : U ∈ affineOpens` as a proof of `IsAffineOpen U`, so it is not
  -- type-correct at `implicit` transparency and `rw`/`simp` cannot rewrite with
  -- `LinearEquiv.trans_apply`; we compose the named lemmas instead.
  have h := (classifiedKernelData f hf).sectionsQuotientEquiv_π_app U
    (π.pullbackTildeSectionsEquiv M U.property x)
  refine ((LinearEquiv.trans_apply _).trans (congrArg _ h)).trans ?_
  refine ((Submodule.Quotient.equiv_apply _ _ _ _ _).trans (Submodule.mapQ_apply _ _ _ _)).trans ?_
  exact congrArg Submodule.Quotient.mk (LinearEquiv.symm_apply_apply _ x)

/-- **The classified quotient is finite locally free**: over every affine open `U` its sections are
the quotient of `Γ(Y, U) ⊗[R] M` by a point of the Grassmannian, which is finitely generated and
projective. -/
theorem isFiniteLocallyFree_classifiedQuotient :
    Scheme.Modules.isFiniteLocallyFree _ (classifiedQuotient f hf) :=
  (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen _).2 fun U hU ↦
    letI := π.sectionsAlgebra U
    let e := sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩
    ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- **The classified quotient has rank `k`**: over every affine open `U`, its sections have rank
`k` at every prime of `Γ(Y, U)`. -/
theorem rankAtStalk_sectionsClassifiedQuotient (U : Y.affineOpens) (p : PrimeSpectrum Γ(Y, U)) :
    Module.rankAtStalk (R := Γ(Y, U)) Γ(classifiedQuotient f hf, U) p = k := by
  let := π.sectionsAlgebra U
  rw [Module.rankAtStalk_eq_of_equiv (sectionsClassifiedQuotientEquiv f hf U)]
  exact (sectionsPoint f hf U.property).rankAtStalk_eq p

/-- **The classified kernel determines the morphism.** Two morphisms `f, f' : Y ⟶ G(k, M)` over
`Spec R` whose classified kernels have the same sections over every affine open of `Y` are
equal. -/
theorem eq_of_classifiedSectionsKernel_eq {f' : Y ⟶ scheme R M k} (hf' : f' ≫ toSpec R M k = π)
    (h : ∀ U : Y.affineOpens, classifiedSectionsKernel f hf U = classifiedSectionsKernel f' hf' U) :
    f = f' := by
  refine Y.directedAffineCover.hom_ext _ _ fun U ↦ ?_
  change Y.affineOpens at U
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
  change U.val.ι ≫ f = U.val.ι ≫ f'
  rw [← U.property.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, hfrom]

/-- **Naturality of the classified points.** For a morphism `g : Z ⟶ Y` and affine opens `U` of
`Y` and `V ≤ g⁻¹ U` of `Z`, the restriction of `g ≫ f` to `V` is the restriction of `f` to `U`
precomposed with `Spec Γ(Z, V) ⟶ Spec Γ(Y, U)`. -/
theorem toSchemeHom_sectionsPoint_comp {Z : Scheme.{u}} (g : Z ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : Z.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := (g ≫ π).sectionsAlgebra V
    letI := π.sectionsAlgebra U
    toSchemeHom (sectionsPoint (g ≫ f) (by rw [Category.assoc, hf]) hV) =
      Spec.map (g.appLE U V hVU) ≫ toSchemeHom (sectionsPoint f hf hU) := by
  let := (g ≫ π).sectionsAlgebra V
  let := π.sectionsAlgebra U
  rw [toSchemeHom_sectionsPoint, toSchemeHom_sectionsPoint,
    IsAffineOpen.SpecMap_appLE_fromSpec_assoc g hU hV hVU]

end Classified

variable (M k)

/-- The functions on an open `U` of the Grassmannian scheme `G(k, M)` form an `R`-algebra through
its structure morphism to `Spec R`. -/
local instance (U : (scheme R M k).Opens) : Algebra R Γ(scheme R M k, U) :=
  (toSpec R M k).sectionsAlgebra U

variable (R) in
/-- The pullback `π^* M~` along the structure morphism `π : G(k, M) ⟶ Spec R` of the
quasi-coherent module `M~` on `Spec R`. The universal quotient is a quotient of it. -/
abbrev pullbackTilde : (scheme R M k).Modules :=
  (Scheme.Modules.pullback (toSpec R M k)).obj (tilde M)

/-- The point `N_U` of `G(k, Γ(G(k, M), U) ⊗[R] M)` classified by the inclusion of an affine open
`U` of `G(k, M)`, carried into `Γ(π^* M~, U)` by the identification
`Γ(G(k, M), U) ⊗[R] M ≃ Γ(π^* M~, U)` (`Scheme.Hom.pullbackTildeSectionsEquiv`). It is the
classified kernel of the identity (`Module.Grassmannian.classifiedSectionsKernel`). -/
abbrev sectionsKernel (U : (scheme R M k).affineOpens) :
    Submodule Γ(scheme R M k, U) Γ(pullbackTilde R M k, U) :=
  classifiedSectionsKernel (𝟙 _) (Category.id_comp _) U

/-- Pulling `N_U` back along `Γ(G(k, M), U) ⊗[R] M ≃ Γ(π^* M~, U)` recovers the point classified by
`U`. -/
theorem sectionsKernel_map_symm (U : (scheme R M k).affineOpens) :
    (sectionsKernel M k U).map
        (((toSpec R M k).pullbackTildeSectionsEquiv M U.property).symm :
          Γ(pullbackTilde R M k, U) →ₗ[Γ(scheme R M k, U)] Γ(scheme R M k, U) ⊗[R] M) =
      (sectionsPoint (𝟙 _) (Category.id_comp _) U.property).toSubmodule :=
  classifiedSectionsKernel_map_symm _ _ U

/-- For affine opens `V ≤ U`, the submodule `N_V` is spanned by the restrictions of `N_U`. -/
theorem sectionsKernel_eq_span {U V : (scheme R M k).affineOpens}
    (h : (V : (scheme R M k).Opens) ≤ U) :
    sectionsKernel M k V = Submodule.span Γ(scheme R M k, V)
      ((pullbackTilde R M k).presheaf.map (homOfLE h).op '' sectionsKernel M k U) :=
  classifiedSectionsKernel_eq_span _ _ h

variable (R) in
/-- The submodules `N_U` of the sections of `π^* M~` over the affine opens `U` of `G(k, M)`,
compatible with restriction: the classified kernel data of the identity. They are the sections of
the kernel of the universal quotient (`Module.Grassmannian.schemeUniversalKernel`). -/
abbrev schemeUniversalKernelData : (pullbackTilde R M k).AffineSubmoduleData :=
  classifiedKernelData (𝟙 _) (Category.id_comp _)

/-- Over an affine open `U`, the submodule of `schemeUniversalKernelData` is `N_U`. -/
theorem schemeUniversalKernelData_submodule (U : (scheme R M k).affineOpens) :
    (schemeUniversalKernelData R M k).submodule U = sectionsKernel M k U :=
  (rfl)

variable (R) in
/-- The **universal kernel** on the Grassmannian scheme `G(k, M)`: the quasi-coherent submodule of
`π^* M~` whose sections over each affine open `U` are the point `N_U` classified by `U`
(`Module.Grassmannian.range_sectionsFunctor_map_schemeUniversalKernelι`). It is the classified
kernel of the identity. -/
abbrev schemeUniversalKernel : (scheme R M k).Modules :=
  classifiedKernel (M := M) (𝟙 (scheme R M k)) (Category.id_comp _)

variable (R) in
/-- The inclusion of the universal kernel into `π^* M~`. -/
abbrev schemeUniversalKernelι : schemeUniversalKernel R M k ⟶ pullbackTilde R M k :=
  classifiedKernelι (𝟙 _) (Category.id_comp _)

/-- Over an affine open `U`, the image of the inclusion of the universal kernel is `N_U`. -/
theorem range_sectionsFunctor_map_schemeUniversalKernelι (U : (scheme R M k).affineOpens) :
    LinearMap.range ((Scheme.Modules.sectionsFunctor (U : (scheme R M k).Opens)).map
      (schemeUniversalKernelι R M k)).hom = sectionsKernel M k U :=
  range_sectionsFunctor_map_classifiedKernelι _ _ U

variable (R) in
/-- The **universal quotient** on the Grassmannian scheme `G(k, M)`: the quotient of `π^* M~` by
the universal kernel, the quotient classified by the identity of `G(k, M)`. Its sections over each
affine open `U` are `(Γ(G(k, M), U) ⊗[R] M) ⧸ N_U`
(`Module.Grassmannian.sectionsSchemeUniversalQuotientEquiv`). It is finite locally free
(`Module.Grassmannian.isFiniteLocallyFree_schemeUniversalQuotient`), of rank `k`
(`Module.Grassmannian.rankAtStalk_sectionsSchemeUniversalQuotient`). -/
abbrev schemeUniversalQuotient : (scheme R M k).Modules :=
  classifiedQuotient (M := M) (𝟙 (scheme R M k)) (Category.id_comp _)

variable (R) in
/-- The projection `π^* M~ ⟶ Q` onto the universal quotient. -/
abbrev schemeUniversalQuotientπ : pullbackTilde R M k ⟶ schemeUniversalQuotient R M k :=
  classifiedQuotientπ (𝟙 _) (Category.id_comp _)

/-- The projection onto the universal quotient kills the universal kernel. -/
theorem schemeUniversalKernelι_schemeUniversalQuotientπ :
    schemeUniversalKernelι R M k ≫ schemeUniversalQuotientπ R M k = 0 :=
  classifiedKernelι_classifiedQuotientπ _ _

/-- **The universal quotient is the cokernel of the universal kernel.** -/
def isColimitSchemeUniversalQuotient :
    IsColimit (CokernelCofork.ofπ (schemeUniversalQuotientπ R M k)
      (schemeUniversalKernelι_schemeUniversalQuotientπ M k)) :=
  isColimitClassifiedQuotient _ _

/-- A morphism out of `π^* M~` killing the universal kernel factors through the universal
quotient. -/
def schemeUniversalQuotientDesc {P : (scheme R M k).Modules} (g : pullbackTilde R M k ⟶ P)
    (hg : schemeUniversalKernelι R M k ≫ g = 0) : schemeUniversalQuotient R M k ⟶ P :=
  (schemeUniversalKernelData R M k).desc g hg

/-- The factorization through the universal quotient composes with the projection to the given
morphism. -/
@[reassoc (attr := simp)]
theorem schemeUniversalQuotientπ_schemeUniversalQuotientDesc {P : (scheme R M k).Modules}
    (g : pullbackTilde R M k ⟶ P) (hg : schemeUniversalKernelι R M k ≫ g = 0) :
    schemeUniversalQuotientπ R M k ≫ schemeUniversalQuotientDesc M k g hg = g :=
  (schemeUniversalKernelData R M k).π_desc g hg

/-- Two morphisms out of the universal quotient agree when they agree after the projection. -/
@[ext]
theorem schemeUniversalQuotient_hom_ext {P : (scheme R M k).Modules}
    {g h : schemeUniversalQuotient R M k ⟶ P}
    (e : schemeUniversalQuotientπ R M k ≫ g = schemeUniversalQuotientπ R M k ≫ h) : g = h :=
  (schemeUniversalKernelData R M k).hom_ext e

/-- **Sections of the universal quotient over an affine open.** Over an affine open `U` of
`G(k, M)`, the sections of the universal quotient are the quotient of `Γ(G(k, M), U) ⊗[R] M` by the
point `N_U` classified by `U`. -/
def sectionsSchemeUniversalQuotientEquiv (U : (scheme R M k).affineOpens) :
    Γ(schemeUniversalQuotient R M k, U) ≃ₗ[Γ(scheme R M k, U)]
      (Γ(scheme R M k, U) ⊗[R] M) ⧸
        (sectionsPoint (𝟙 _) (Category.id_comp _) U.property).toSubmodule :=
  sectionsClassifiedQuotientEquiv _ _ U

/-- Under `sectionsSchemeUniversalQuotientEquiv`, the projection `π^* M~ ⟶ Q` is the quotient map
`Γ(G(k, M), U) ⊗[R] M → (Γ(G(k, M), U) ⊗[R] M) ⧸ N_U`. -/
@[simp]
theorem sectionsSchemeUniversalQuotientEquiv_π_app (U : (scheme R M k).affineOpens)
    (x : Γ(scheme R M k, U) ⊗[R] M) :
    sectionsSchemeUniversalQuotientEquiv M k U ((schemeUniversalQuotientπ R M k).app U
        ((toSpec R M k).pullbackTildeSectionsEquiv M U.property x)) =
      Submodule.Quotient.mk x :=
  sectionsClassifiedQuotientEquiv_π_app _ _ U x

/-- **The universal quotient is finite locally free**: over every affine open `U` its sections are
the quotient of `Γ(G(k, M), U) ⊗[R] M` by a point of the Grassmannian, which is finitely generated
and projective. -/
theorem isFiniteLocallyFree_schemeUniversalQuotient :
    Scheme.Modules.isFiniteLocallyFree _ (schemeUniversalQuotient R M k) :=
  isFiniteLocallyFree_classifiedQuotient _ _

/-- **The universal quotient has rank `k`**: over every affine open `U`, its sections have rank `k`
at every prime of `Γ(G(k, M), U)`. -/
theorem rankAtStalk_sectionsSchemeUniversalQuotient (U : (scheme R M k).affineOpens)
    (p : PrimeSpectrum Γ(scheme R M k, U)) :
    Module.rankAtStalk (R := Γ(scheme R M k, U)) Γ(schemeUniversalQuotient R M k, U) p = k :=
  rankAtStalk_sectionsClassifiedQuotient _ _ U p

end Module.Grassmannian
