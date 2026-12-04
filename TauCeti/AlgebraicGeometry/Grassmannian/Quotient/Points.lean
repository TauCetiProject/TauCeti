/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.CompatiblePoints
public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Bundle
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The morphism to the Grassmannian scheme classifying a locally free quotient

Let `R` be a commutative ring, `M` an `R`-module and `k` a natural number, and let `Y` be a scheme
over `Spec R`, with structure morphism `π`. Let `q : π^* M~ ⟶ Q` be an epimorphism onto a finite
locally free `𝒪_Y`-module `Q` whose sections over every affine open have rank `k` at every
prime. This file constructs the morphism `Y ⟶ G(k, M)` over `Spec R` classifying
`q` (`Module.Grassmannian.ofQuotient`), the quotient-to-morphism direction of the universal
property of the Grassmannian scheme `G(k, M) = Module.Grassmannian.scheme R M k` over an arbitrary
scheme `Y`.

Over an affine open `U` of `Y`, `q` is surjective on sections, so under
`Γ(π^* M~, U) ≃ Γ(Y, U) ⊗[R] M` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv`) its
kernel `N_U` is a submodule of `Γ(Y, U) ⊗[R] M` with quotient `Γ(Q, U)`, finitely generated and
projective of rank `k`: a point of `G(k, Γ(Y, U) ⊗[R] M)` (`Module.Grassmannian.quotientPoint`,
built with `Module.Grassmannian.ofSurjective`).
For affine opens `V ≤ U`, the base change of `N_U` is contained in `N_V`, since `q` commutes with
restriction; two points of the same rank, one contained in the other, are equal
(`Module.Grassmannian.eq_of_le`). So the `N_U` form a compatible family of points
(`Module.Grassmannian.quotientCompatiblePoints`), which glues to a morphism
(`Module.Grassmannian.ofCompatiblePoints`).

The quotient classified by this morphism (`Module.Grassmannian.classifiedQuotient`) is `Q`: the
classified kernel has the sections `ker q` over every affine open
(`Module.Grassmannian.classifiedSectionsKernel_ofQuotient`), so `q` factors through the classified
quotient (`Module.Grassmannian.ofQuotientQuotientIso`), by a morphism that is bijective on the
sections over every affine open, hence an isomorphism. A morphism `Y ⟶ G(k, M)` over `Spec R`
whose classified kernel is `ker q` over every affine open is the classifying morphism
(`Module.Grassmannian.eq_ofQuotient`).

## Main definitions

* `Module.Grassmannian.quotientPoint q hQ hk U`: the point `N_U = ker q` of
  `G(k, Γ(Y, U) ⊗[R] M)` over an affine open `U`.
* `Module.Grassmannian.quotientCompatiblePoints q hQ hk`: these points, as a compatible family.
* `Module.Grassmannian.ofQuotient q hQ hk`: the morphism `Y ⟶ G(k, M)` classifying `q`.
* `Module.Grassmannian.ofQuotientQuotientIso q hQ hk`: the isomorphism between the quotient
  classified by `ofQuotient q hQ hk` and `Q`, compatible with the projections from `π^* M~`.

## Main results

* `Module.Grassmannian.ofQuotient_toSpec`: the classifying morphism lies over `Spec R`.
* `Module.Grassmannian.classifiedSectionsKernel_ofQuotient`: its classified kernel is `ker q`
  over every affine open; equivalently, the inclusion of the classified kernel has image `ker q`
  on sections (`Module.Grassmannian.range_sectionsFunctor_map_classifiedKernelι_ofQuotient`,
  pointwise `Module.Grassmannian.app_eq_zero_iff_exists_classifiedKernelι_ofQuotient_app`).
* `Module.Grassmannian.classifiedQuotientπ_ofQuotientQuotientIso_hom`: under the isomorphism of
  quotients, the classified projection is `q`.
* `Module.Grassmannian.eq_ofQuotient`: uniqueness of the classifying morphism.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ}
  {Y : Scheme.{u}} {π : Y ⟶ Spec R} {Q : Y.Modules}
  (q : (Scheme.Modules.pullback π).obj (tilde M) ⟶ Q)

/-- The sections of `q : π^* M~ ⟶ Q` over an affine open `U`, read on `Γ(Y, U) ⊗[R] M` through
`Γ(π^* M~, U) ≃ Γ(Y, U) ⊗[R] M`. -/
def quotientSectionsMap (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    Γ(Y, U) ⊗[R] M →ₗ[Γ(Y, U)] Γ(Q, U) :=
  letI := π.sectionsAlgebra U
  ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom ∘ₗ
    (π.pullbackTildeSectionsEquiv M U.property).toLinearMap

theorem quotientSectionsMap_apply (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    quotientSectionsMap q U x = q.app U (π.pullbackTildeSectionsEquiv M U.property x) :=
  (rfl)

/-- An epimorphism onto a quasi-coherent module is surjective on the sections over every affine
open. -/
theorem quotientSectionsMap_surjective [Q.IsQuasicoherent] [Epi q] (U : Y.affineOpens) :
    Function.Surjective (quotientSectionsMap q U) :=
  (q.app_surjective_of_epi_of_isAffineOpen U U.property).comp (LinearEquiv.surjective _)

variable (hQ : Scheme.Modules.isFiniteLocallyFree Y Q)
  (hk : ∀ (U : Y.affineOpens) (p : PrimeSpectrum Γ(Y, U)),
    Module.rankAtStalk (R := Γ(Y, U)) Γ(Q, U) p = k)

/-- The point of `G(k, Γ(Y, U) ⊗[R] M)` cut out by `q` over an affine open `U`: the kernel of
`q` on sections, whose quotient `Γ(Q, U)` is finitely generated and projective of rank `k`. -/
def quotientPoint [Epi q] (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    G(k, Γ(Y, U) ⊗[R] M; Γ(Y, U)) :=
  letI := π.sectionsAlgebra U
  haveI : Q.IsQuasicoherent := Q.isQuasicoherent_of_isFiniteLocallyFree hQ
  haveI : Module.Finite Γ(Y, U) Γ(Q, U) :=
    ((Q.isFiniteLocallyFree_iff_forall_isAffineOpen).1 hQ U U.property).1
  haveI : Module.Projective Γ(Y, U) Γ(Q, U) :=
    ((Q.isFiniteLocallyFree_iff_forall_isAffineOpen).1 hQ U U.property).2
  ofSurjective (quotientSectionsMap q U) (quotientSectionsMap_surjective q U) (hk U)

@[simp]
theorem quotientPoint_toSubmodule [Epi q] (U : Y.affineOpens) :
    (quotientPoint q hQ hk U).toSubmodule = LinearMap.ker (quotientSectionsMap q U) := by
  simp only [quotientPoint, toSubmodule_ofSurjective]

/-- **The points cut out by `q` are compatible with restriction**: for affine opens `V ≤ U`, the
point over `V` is the base change of the point over `U`. -/
theorem map_quotientPoint [Epi q] (U V : Y.affineOpens) (h : V.val ≤ U.val) :
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    map (π.resₐ h) (quotientPoint q hQ hk U) = quotientPoint q hQ hk V := by
  let := π.sectionsAlgebra U
  let := π.sectionsAlgebra V
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  simp only [quotientPoint_toSubmodule, SetLike.mem_coe, LinearMap.mem_ker,
    quotientSectionsMap_apply] at hx ⊢
  rw [π.pullbackTildeSectionsEquiv_rTensor M U.property V.property h,
    Scheme.Modules.Hom.naturality_apply, hx, map_zero]

/-- The points cut out by `q` over the affine opens of `Y`, as a compatible family. -/
def quotientCompatiblePoints [Epi q] : CompatiblePoints π M k where
  point := quotientPoint q hQ hk
  map_point := map_quotientPoint q hQ hk

/-- **The morphism to the Grassmannian scheme classifying a locally free quotient**
`q : π^* M~ ⟶ Q` of rank `k`, glued from the points cut out by `q` over the affine opens. -/
def ofQuotient [Epi q] : Y ⟶ scheme R M k :=
  ofCompatiblePoints (quotientCompatiblePoints q hQ hk)

/-- **The classifying morphism lies over `Spec R`.** -/
@[reassoc (attr := simp)]
theorem ofQuotient_toSpec [Epi q] : ofQuotient q hQ hk ≫ toSpec R M k = π :=
  ofCompatiblePoints_toSpec _

/-- Over an affine open `U`, the classifying morphism classifies the kernel of `q`. -/
@[simp]
theorem sectionsPoint_ofQuotient [Epi q] (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    sectionsPoint (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) U.property =
      quotientPoint q hQ hk U :=
  sectionsPoint_ofCompatiblePoints _ U

/-- **The classified kernel of the classifying morphism is the kernel of `q`** over every affine
open. -/
theorem classifiedSectionsKernel_ofQuotient [Epi q] (U : Y.affineOpens) :
    classifiedSectionsKernel (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) U =
      LinearMap.ker ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom := by
  let := π.sectionsAlgebra U
  have h := classifiedSectionsKernel_map_symm (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) U
  rw [sectionsPoint_ofQuotient, quotientPoint_toSubmodule, Submodule.map_symm_eq_iff] at h
  rw [← h, quotientSectionsMap]
  exact (congrArg _ (LinearMap.ker_comp _ _)).trans
    (Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _)

/-- **Uniqueness of the classifying morphism.** A morphism `f : Y ⟶ G(k, M)` over `Spec R` whose
classified kernel is the kernel of `q` over every affine open is the classifying morphism. -/
theorem eq_ofQuotient [Epi q] {f : Y ⟶ scheme R M k} (hf : f ≫ toSpec R M k = π)
    (h : ∀ U : Y.affineOpens, classifiedSectionsKernel f hf U =
      LinearMap.ker ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom) :
    f = ofQuotient q hQ hk :=
  eq_of_classifiedSectionsKernel_eq f hf (ofQuotient_toSpec q hQ hk) fun U ↦
    (h U).trans (classifiedSectionsKernel_ofQuotient q hQ hk U).symm

/-- Over an affine open `U`, the image of the inclusion of the classified kernel of the
classifying morphism is the kernel of `q`. -/
theorem range_sectionsFunctor_map_classifiedKernelι_ofQuotient [Epi q] (U : Y.affineOpens) :
    LinearMap.range ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map
      (classifiedKernelι (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk))).hom =
      LinearMap.ker ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom := by
  rw [range_sectionsFunctor_map_classifiedKernelι, classifiedSectionsKernel_ofQuotient]

/-- Over an affine open `U`, a section of `π^* M~` is killed by `q` exactly when it is a section
of the classified kernel of the classifying morphism. -/
theorem app_eq_zero_iff_exists_classifiedKernelι_ofQuotient_app [Epi q] (U : Y.affineOpens)
    (s : Γ((Scheme.Modules.pullback π).obj (tilde M), U)) :
    q.app U s = 0 ↔ ∃ c : Γ(classifiedKernel (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk), U),
      (classifiedKernelι (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk)).app U c = s := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have hmem : s ∈ LinearMap.ker ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom :=
      (LinearMap.mem_ker (f := ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom)).2
        ((Scheme.Modules.sectionsFunctor_map_hom_apply _ q _).trans hs)
    rw [← range_sectionsFunctor_map_classifiedKernelι_ofQuotient q hQ hk U] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, (Scheme.Modules.sectionsFunctor_map_hom_apply _ _ c).symm.trans hc⟩
  · rintro ⟨c, rfl⟩
    have hc : ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map
        (classifiedKernelι (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk))).hom c ∈
        LinearMap.ker ((Scheme.Modules.sectionsFunctor (U : Y.Opens)).map q).hom := by
      rw [← range_sectionsFunctor_map_classifiedKernelι_ofQuotient q hQ hk U]
      exact LinearMap.mem_range_self _ c
    rwa [LinearMap.mem_ker, Scheme.Modules.sectionsFunctor_map_hom_apply,
      Scheme.Modules.sectionsFunctor_map_hom_apply] at hc

/-- The classified kernel of the classifying morphism is killed by `q`. -/
theorem classifiedKernelι_ofQuotient_comp_eq_zero [Epi q] :
    classifiedKernelι (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) ≫ q = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_)
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVW ↦ ?_
  -- Over the affine open `V`, the sections of the classified kernel land in the kernel of `q`.
  have hzero (t : Γ(classifiedKernel (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk), V)) :
      q.app V ((classifiedKernelι (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk)).app V t) =
        0 :=
    (app_eq_zero_iff_exists_classifiedKernelι_ofQuotient_app q hQ hk ⟨V, hV⟩ _).2 ⟨t, rfl⟩
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app]
  rw [← Scheme.Modules.Hom.naturality_apply, ← Scheme.Modules.Hom.naturality_apply, hzero]
  simp

/-- The morphism from the quotient classified by `ofQuotient q hQ hk` to `Q` induced by `q`. -/
def ofQuotientQuotientHom [Epi q] :
    classifiedQuotient (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) ⟶ Q :=
  classifiedQuotientDesc _ _ q (classifiedKernelι_ofQuotient_comp_eq_zero q hQ hk)

@[reassoc (attr := simp)]
theorem classifiedQuotientπ_ofQuotientQuotientHom [Epi q] :
    classifiedQuotientπ (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) ≫
      ofQuotientQuotientHom q hQ hk = q :=
  classifiedQuotientπ_classifiedQuotientDesc _ _ _ _

instance isIso_ofQuotientQuotientHom [Epi q] : IsIso (ofQuotientQuotientHom q hQ hk) := by
  have : Q.IsQuasicoherent := Q.isQuasicoherent_of_isFiniteLocallyFree hQ
  refine Scheme.Modules.Hom.isIso_of_bijective_app _ (U := fun U : Y.affineOpens ↦ U.val)
    (fun U ↦ U.property) (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  -- `q` factors as the surjection `classifiedQuotientπ` followed by the morphism, and the kernel
  -- of `q` over `U` is the image of the classified kernel, which `classifiedQuotientπ` kills.
  have hπ := (classifiedQuotientπ (ofQuotient q hQ hk)
    (ofQuotient_toSpec q hQ hk)).app_surjective_of_epi_of_isAffineOpen U.val U.property
  have hcomp (s : Γ((Scheme.Modules.pullback π).obj (tilde M), U)) :
      (ofQuotientQuotientHom q hQ hk).app U
        ((classifiedQuotientπ (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk)).app U s) =
        q.app U s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      classifiedQuotientπ_ofQuotientQuotientHom]
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hπ a
    obtain ⟨t, rfl⟩ := hπ b
    rw [hcomp, hcomp, ← sub_eq_zero, ← map_sub] at hab
    obtain ⟨c, hc⟩ := (app_eq_zero_iff_exists_classifiedKernelι_ofQuotient_app q hQ hk U _).1 hab
    rw [← sub_eq_zero, ← map_sub, ← hc, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, classifiedKernelι_classifiedQuotientπ,
      Scheme.Modules.Hom.zero_app]
    simp
  · obtain ⟨s, hs⟩ := q.app_surjective_of_epi_of_isAffineOpen U.val U.property y
    exact ⟨_, (hcomp s).trans hs⟩

/-- **The quotient classified by `ofQuotient q hQ hk` is `Q`.** -/
def ofQuotientQuotientIso [Epi q] :
    classifiedQuotient (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) ≅ Q :=
  asIso (ofQuotientQuotientHom q hQ hk)

/-- Under the isomorphism of quotients, the classified projection is `q`. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_ofQuotientQuotientIso_hom [Epi q] :
    classifiedQuotientπ (ofQuotient q hQ hk) (ofQuotient_toSpec q hQ hk) ≫
      (ofQuotientQuotientIso q hQ hk).hom = q :=
  classifiedQuotientπ_ofQuotientQuotientHom q hQ hk

end Module.Grassmannian
