/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Quotient
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# The universal quotient of the relative Grassmannian

Let `E` be a quasi-coherent `𝒪_X`-module on a scheme `X` and `k` a natural number. A surjection
`p : E ⟶ Q` onto a finite locally free sheaf of constant rank `k` defines a section of the
relative Grassmannian `G(k, E) ⟶ X`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSection`). This file constructs the inverse:
the **quotient of `E` classified by a section** `s : X ⟶ G(k, E)`
(`AlgebraicGeometry.Scheme.Modules.grassmannianSectionQuotient`), and, by base change, the
**universal quotient** on `G(k, E)` and the quotient classified by any morphism `T ⟶ G(k, E)`.
The base `X` is arbitrary.

Over an affine open `U` of `X`, the part of `G(k, E)` over `U` is the Grassmannian scheme
`G(k, Γ(E, U))` over `Spec Γ(X, U)`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`), so the restriction of `s`
to `U` is a section of `G(k, Γ(E, U)) ⟶ Spec Γ(X, U)`, that is, a point `N_U` of
`G(k, Γ(E, U); Γ(X, U))` (`AlgebraicGeometry.Scheme.Modules.grassmannianSectionPoint`): a submodule
of `Γ(E, U)` whose quotient is finite projective of constant rank `k`. For affine opens `V ≤ U`,
the comparison `G(k, Γ(E, V)) ⟶ G(k, Γ(E, U))` is the base change along restriction of sections,
so `N_V` is spanned by the restrictions of `N_U`. These submodules are therefore the sections of a
quasi-coherent submodule of `E` (`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData`), and the
classified quotient is the quotient of `E` by it. No choice of cover or of trivialisations enters.

The two constructions are mutually inverse:
* the section defined by the classified quotient of `s` is `s`
  (`AlgebraicGeometry.Scheme.Modules.grassmannianSection_grassmannianSectionQuotientπ`);
* the quotient classified by the section of a quotient `p : E ⟶ Q` is `Q`, compatibly with the
  projections from `E` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSectionQuotientIso`).

For a morphism `g : T ⟶ X`, the relative Grassmannian of `g^* E` is the base change of `G(k, E)`
along `g` (`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackGrassmannianHom`), so morphisms
`T ⟶ G(k, E)` over `g` are the sections of `G(k, g^* E) ⟶ T`. This gives the quotient of `g^* E`
classified by a morphism `f : T ⟶ G(k, E)` over `g`
(`AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedQuotient`) and the morphism classifying a
quotient of `g^* E` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom`), again
mutually inverse. So, for each fixed `g : T ⟶ X`, morphisms `T ⟶ G(k, E)` over `g` correspond
bijectively to the finite locally free rank-`k` quotients of `g^* E`, up to isomorphism under
`g^* E` (compare EGA I, 9.7, in the quotient convention). The **universal quotient**
(`AlgebraicGeometry.Scheme.Modules.grassmannianUniversalQuotient`), with its kernel
(`AlgebraicGeometry.Scheme.Modules.grassmannianUniversalKernel`), is the quotient of `π^* E`
classified by the identity of `G(k, E)`, where `π : G(k, E) ⟶ X` is the structure morphism.

The compatibility of the correspondence with base change in `T`, which identifies the quotient
classified by `f : T ⟶ G(k, E)` with the pullback along `f` of the universal quotient and so makes
`G(k, E)` represent the functor of quotients, is proved in
`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianSectionPoint s hs U`: the point of
  `G(k, Γ(E, U); Γ(X, U))` classified by the restriction of the section `s` to an affine open `U`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianSectionKernel s hs`: the quasi-coherent submodule
  of `E` with sections `N_U`, with inclusion
  `AlgebraicGeometry.Scheme.Modules.grassmannianSectionKernelι s hs`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianSectionQuotient s hs`: the finite locally free
  quotient of `E` classified by `s`, the cokernel of that inclusion
  (`AlgebraicGeometry.Scheme.Modules.isColimitGrassmannianSectionQuotient`), with projection
  `AlgebraicGeometry.Scheme.Modules.grassmannianSectionQuotientπ s hs`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSectionQuotientIso p hk`: the isomorphism of
  the quotient classified by the section of `p` with the target of `p`.
* `AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedQuotient g f hf`: the quotient of `g^* E`
  classified by a morphism `f : T ⟶ G(k, E)` over `g`, the cokernel
  (`AlgebraicGeometry.Scheme.Hom.isColimitGrassmannianClassifiedQuotient`) of the inclusion
  `AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedKernelι g f hf` of its kernel
  `AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedKernel g f hf`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom q hk`: the morphism
  `T ⟶ G(k, E)` over `g` classifying a quotient `q` of `g^* E`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianUniversalQuotient E k`: the universal quotient
  on `G(k, E)`, with kernel `AlgebraicGeometry.Scheme.Modules.grassmannianUniversalKernel E k`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.grassmannianSectionPoint_eq_iff`: the point over `U`
  is characterised by the restriction of `s` to `U`.
* `AlgebraicGeometry.Scheme.Modules.ker_appₗ_grassmannianSectionQuotientπ`: over an affine open
  `U`, the kernel of the classified quotient is `N_U`.
* `AlgebraicGeometry.Scheme.Modules.rank_grassmannianSectionQuotient`: the classified quotient has
  constant rank `k`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianSection_grassmannianSectionQuotientπ` and
  `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSectionQuotientIso`, compatible with the
  projections by `Hom.grassmannianSectionQuotientπ_grassmannianSectionQuotientIso_hom`: the two
  constructions are mutually inverse.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSectionPoint_grassmannianSection`: over an
  affine open, the point classified by the section of a quotient `p` is the kernel of `p`.
* `AlgebraicGeometry.Scheme.Hom.ker_appₗ_grassmannianClassifiedQuotientπ`: over an affine open,
  the kernel of the quotient classified by `f`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ`
  and `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifiedQuotientIso`: for each
  `g : T ⟶ X`, morphisms `T ⟶ G(k, E)` over `g` correspond bijectively to rank-`k` quotients of
  `g^* E`; `AlgebraicGeometry.Scheme.Modules.Hom.eq_grassmannianClassifyingHom_iff`
  characterises the classifying morphism by kernels.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_comp_eq_zero`: two
  quotients have the same classifying morphism exactly when the second vanishes on the kernel of
  the first.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_exists_iso`: two
  quotients have the same classifying morphism exactly when they are isomorphic under `g^* E`.
* `AlgebraicGeometry.Scheme.Modules.Hom.eq_grassmannianClassifyingHom_iff_exists_iso`: a morphism
  classifies the quotient of a short exact sequence `0 → K → g^* E → Q → 0` exactly when its
  classified kernel is `K`, compatibly with the inclusions into `g^* E`.
* `AlgebraicGeometry.Scheme.Hom.shortExact_grassmannianClassifiedKernel` and
  `AlgebraicGeometry.Scheme.Modules.shortExact_grassmannianUniversalKernel`: the short exact
  sequences of the classified and of the universal kernel and quotient.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.le_rank_grassmannianToBase`: if `E` is finite
  locally free, its rank below a point of `G(k, E)` is at least `k`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the quotient
  convention for Grassmannians.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ}

section Section

variable (s : X ⟶ grassmannian E k) (hs : s ≫ grassmannianToBase E k = 𝟙 X)

/-- The restriction of a section `s` of `G(k, E) ⟶ X` to an affine open `U`, as a section of the
part `G(k, Γ(E, U)) ⟶ Spec Γ(X, U)` of `G(k, E)` over `U`. -/
private def grassmannianSectionChart (U : X.affineOpens) :
    Spec Γ(X, U.val) ⟶ grassmannianChart E k U :=
  (isPullback_grassmannianι_fromSpec E k U).lift (𝟙 _) (U.property.fromSpec ≫ s)
    (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])

@[reassoc (attr := simp)]
private theorem grassmannianSectionChart_grassmannianι (U : X.affineOpens) :
    grassmannianSectionChart s hs U ≫ grassmannianι E k U = U.property.fromSpec ≫ s :=
  (isPullback_grassmannianι_fromSpec E k U).lift_snd _ _ _

/-- The restriction of `s` to `U` lies over `Spec Γ(X, U)`, in the form required by the functor
of points of the Grassmannian scheme over the `Γ(X, U)`-algebra `Γ(X, U)`. -/
private theorem grassmannianSectionChart_toSpec (U : X.affineOpens) :
    grassmannianSectionChart s hs U ≫ toSpec Γ(X, U.val) Γ(E, U.val) k =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) Γ(X, U.val))) := by
  refine ((isPullback_grassmannianι_fromSpec E k U).lift_fst _ _ _).trans ?_
  simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, CommRingCat.of_carrier, Spec.map_id]

/-- The point `N_U` of `G(k, Γ(E, U); Γ(X, U))` classified by the restriction of a section `s` of
`G(k, E) ⟶ X` to an affine open `U`: a submodule of `Γ(E, U)` whose quotient is finite projective
of constant rank `k`. It is characterised by
`AlgebraicGeometry.Scheme.Modules.grassmannianSectionPoint_eq_iff`. -/
def grassmannianSectionPoint (U : X.affineOpens) : G(k, Γ(E, U.val); Γ(X, U.val)) :=
  (TensorProduct.lid Γ(X, U.val) Γ(E, U.val)).grassmannianCongr
    ((schemeHomEquiv Γ(X, U.val) Γ(E, U.val) k Γ(X, U.val)).symm
      ⟨grassmannianSectionChart s hs U, grassmannianSectionChart_toSpec s hs U⟩)

/-- The base change of `N_U` to `Γ(X, U)` itself classifies the restriction of `s` to `U`. -/
private theorem toSchemeHom_baseChange_grassmannianSectionPoint (U : X.affineOpens) :
    toSchemeHom ((grassmannianSectionPoint s hs U).baseChange Γ(X, U.val)) =
      grassmannianSectionChart s hs U := by
  have h : (grassmannianSectionPoint s hs U).baseChange Γ(X, U.val) =
      (schemeHomEquiv Γ(X, U.val) Γ(E, U.val) k Γ(X, U.val)).symm
        ⟨grassmannianSectionChart s hs U, grassmannianSectionChart_toSpec s hs U⟩ :=
    (TensorProduct.lid Γ(X, U.val) Γ(E, U.val)).grassmannianCongr.injective
      (grassmannianCongr_lid_baseChange _)
  rw [h, toSchemeHom_schemeHomEquiv_symm_apply]

/-- **The point classified by a section over an affine open.** The base change of `N_U` to
`Γ(X, U)` itself, followed by the inclusion of the part of `G(k, E)` over `U`, is the restriction
`Spec Γ(X, U) ⟶ X ⟶ G(k, E)` of `s`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_baseChange_grassmannianSectionPoint_grassmannianι (U : X.affineOpens) :
    toSchemeHom ((grassmannianSectionPoint s hs U).baseChange Γ(X, U.val)) ≫
        grassmannianι E k U =
      U.property.fromSpec ≫ s := by
  rw [toSchemeHom_baseChange_grassmannianSectionPoint, grassmannianSectionChart_grassmannianι]

/-- `N_U` is the only point whose base change to `Γ(X, U)` classifies the restriction of `s` to
`U`. -/
theorem grassmannianSectionPoint_eq_iff (U : X.affineOpens) (P : G(k, Γ(E, U.val); Γ(X, U.val))) :
    grassmannianSectionPoint s hs U = P ↔
      toSchemeHom (P.baseChange Γ(X, U.val)) ≫ grassmannianι E k U = U.property.fromSpec ≫ s := by
  refine ⟨fun h ↦ h ▸ toSchemeHom_baseChange_grassmannianSectionPoint_grassmannianι s hs U,
    fun h ↦ ?_⟩
  rw [← toSchemeHom_baseChange_grassmannianSectionPoint_grassmannianι s hs U] at h
  have h' := congrArg (TensorProduct.lid Γ(X, U.val) Γ(E, U.val)).grassmannianCongr
    (toSchemeHom_injective ((cancel_mono (grassmannianι E k U)).1 h))
  rwa [grassmannianCongr_lid_baseChange, grassmannianCongr_lid_baseChange, eq_comm] at h'

/-- For affine opens `V ≤ U`, the restriction of `s` to `V` is the restriction of its restriction
to `U`. -/
private theorem grassmannianSectionChart_grassmannianChartMap {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    grassmannianSectionChart s hs V ≫ grassmannianChartMap E k h =
      Spec.map (X.presheaf.map (homOfLE h).op) ≫ grassmannianSectionChart s hs U := by
  rw [← cancel_mono (grassmannianι E k U), Category.assoc, grassmannianChartMap_grassmannianι,
    grassmannianSectionChart_grassmannianι, Category.assoc, grassmannianSectionChart_grassmannianι,
    IsAffineOpen.map_fromSpec_assoc U.property V.property (homOfLE h).op]

/-- **The points classified by a section are compatible with restriction.** For affine opens
`V ≤ U`, the submodule `N_V` of `Γ(E, V)` is spanned by the restrictions of the elements of
`N_U`. -/
theorem toSubmodule_grassmannianSectionPoint_eq_span {U V : X.affineOpens} (h : V.val ≤ U.val) :
    (grassmannianSectionPoint s hs V).toSubmodule = Submodule.span Γ(X, V.val)
      (E.presheaf.map (homOfLE h).op '' (grassmannianSectionPoint s hs U).toSubmodule) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hE := E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl
  refine ((hE.grassmannianEquiv_self_baseChange_eq_baseChange_iff
    (grassmannianSectionPoint s hs U) (grassmannianSectionPoint s hs V)).1 ?_).trans
    (congrArg (Submodule.span _) (Set.image_congr fun x _ ↦
      E.sectionsRestrictionLinearMap_apply h _ x))
  apply toSchemeHom_injective
  rw [← IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom,
    ← map_baseChange (Algebra.ofId Γ(X, U.val) Γ(X, V.val)), toSchemeHom_map,
    toSchemeHom_baseChange_grassmannianSectionPoint,
    toSchemeHom_baseChange_grassmannianSectionPoint, ← grassmannianChartMap_eq,
    grassmannianSectionChart_grassmannianChartMap, Algebra.toRingHom_ofId,
    algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]

/-- The points `N_U` classified by a section `s`, as submodules of the sections of `E` over the
affine opens compatible with restriction. They are the sections of the kernel of the quotient
classified by `s` (`AlgebraicGeometry.Scheme.Modules.grassmannianSectionKernel`). -/
def grassmannianSectionKernelData : E.AffineSubmoduleData where
  submodule U := (grassmannianSectionPoint s hs U).toSubmodule
  submodule_eq_span h := toSubmodule_grassmannianSectionPoint_eq_span s hs h

@[simp]
theorem grassmannianSectionKernelData_submodule (U : X.affineOpens) :
    (grassmannianSectionKernelData s hs).submodule U =
      (grassmannianSectionPoint s hs U).toSubmodule :=
  (rfl)

/-- The **kernel of the quotient classified by a section** `s`: the quasi-coherent submodule of
`E` whose sections over each affine open `U` are the point `N_U` classified by the restriction of
`s` to `U`. -/
def grassmannianSectionKernel : X.Modules :=
  (grassmannianSectionKernelData s hs).sheaf

/-- The inclusion of the kernel of the quotient classified by `s` into `E`. -/
def grassmannianSectionKernelι : grassmannianSectionKernel s hs ⟶ E :=
  (grassmannianSectionKernelData s hs).ι

instance : Mono (grassmannianSectionKernelι s hs) :=
  inferInstanceAs (Mono (grassmannianSectionKernelData s hs).ι)

instance : (grassmannianSectionKernel s hs).IsQuasicoherent :=
  inferInstanceAs (grassmannianSectionKernelData s hs).sheaf.IsQuasicoherent

/-- Over an affine open `U`, the sections of the kernel of the quotient classified by `s` are
`N_U`. -/
theorem range_sectionsFunctor_map_grassmannianSectionKernelι (U : X.affineOpens) :
    LinearMap.range ((sectionsFunctor U.val).map (grassmannianSectionKernelι s hs)).hom =
      (grassmannianSectionPoint s hs U).toSubmodule :=
  (grassmannianSectionKernelData s hs).range_sectionsFunctor_map_ι U

/-- The quotient classified by a section is finite locally free: over every affine open `U` its
sections are `Γ(E, U) ⧸ N_U`, finite and projective. -/
private theorem isFiniteLocallyFree_grassmannianSectionQuotient :
    isFiniteLocallyFree X (grassmannianSectionKernelData s hs).quotient :=
  (isFiniteLocallyFree_iff_forall_isAffineOpen _).2 fun U hU ↦
    let e : Γ((grassmannianSectionKernelData s hs).quotient, U) ≃ₗ[Γ(X, U)]
        Γ(E, U) ⧸ (grassmannianSectionPoint s hs ⟨U, hU⟩).toSubmodule :=
      (grassmannianSectionKernelData s hs).sectionsQuotientEquiv ⟨U, hU⟩
    ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- The **quotient of `E` classified by a section** `s` of the relative Grassmannian
`G(k, E) ⟶ X`: the finite locally free quotient of `E` whose kernel over each affine open `U` is
the point `N_U` classified by the restriction of `s` to `U`
(`AlgebraicGeometry.Scheme.Modules.ker_appₗ_grassmannianSectionQuotientπ`). It has constant rank
`k` (`AlgebraicGeometry.Scheme.Modules.rank_grassmannianSectionQuotient`), and its section of the
Grassmannian is `s`
(`AlgebraicGeometry.Scheme.Modules.grassmannianSection_grassmannianSectionQuotientπ`). -/
def grassmannianSectionQuotient : FiniteLocallyFreeSheaf X :=
  ⟨(grassmannianSectionKernelData s hs).quotient,
    isFiniteLocallyFree_grassmannianSectionQuotient s hs⟩

/-- The projection of `E` onto the quotient classified by a section. -/
def grassmannianSectionQuotientπ : E ⟶ (grassmannianSectionQuotient s hs).obj :=
  (grassmannianSectionKernelData s hs).π

/-- The quotient classified by `s` is, as a module, the quotient of `E` by
`AlgebraicGeometry.Scheme.Modules.grassmannianSectionKernelData s hs`. -/
theorem grassmannianSectionQuotient_obj :
    (grassmannianSectionQuotient s hs).obj = (grassmannianSectionKernelData s hs).quotient :=
  (rfl)

instance : Epi (grassmannianSectionQuotientπ s hs) :=
  inferInstanceAs (Epi (grassmannianSectionKernelData s hs).π)

/-- On any open `W`, the projection onto the quotient classified by `s` kills exactly the sections
of `AlgebraicGeometry.Scheme.Modules.grassmannianSectionKernelData s hs`: this is
`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.π_app_eq_zero_iff`, since
`AlgebraicGeometry.Scheme.Modules.grassmannianSectionQuotientπ` is defined as the projection
onto the quotient by that data. The rest of the file reaches that data only through this lemma,
`AlgebraicGeometry.Scheme.Modules.grassmannianSectionQuotient_obj` and
`AlgebraicGeometry.Scheme.Modules.grassmannianSectionKernelData_submodule`. -/
private theorem grassmannianSectionQuotientπ_app_eq_zero_iff_mem (W : X.Opens) (t : Γ(E, W)) :
    (grassmannianSectionQuotientπ s hs).app W t = 0 ↔
      t ∈ (grassmannianSectionKernelData s hs).sections W :=
  (grassmannianSectionKernelData s hs).π_app_eq_zero_iff W t

@[reassoc (attr := simp)]
theorem grassmannianSectionKernelι_grassmannianSectionQuotientπ :
    grassmannianSectionKernelι s hs ≫ grassmannianSectionQuotientπ s hs = 0 :=
  (grassmannianSectionKernelData s hs).ι_π

/-- **The classified quotient is the cokernel of the classified kernel.** -/
def isColimitGrassmannianSectionQuotient :
    IsColimit (CokernelCofork.ofπ (grassmannianSectionQuotientπ s hs)
      (grassmannianSectionKernelι_grassmannianSectionQuotientπ s hs)) :=
  (grassmannianSectionKernelData s hs).isColimit

/-- Over an affine open `U`, the kernel of the projection onto the quotient classified by `s` is
the point `N_U` classified by the restriction of `s` to `U`. -/
@[simp]
theorem ker_appₗ_grassmannianSectionQuotientπ (U : X.affineOpens) :
    LinearMap.ker ((grassmannianSectionQuotientπ s hs).appₗ U) =
      (grassmannianSectionPoint s hs U).toSubmodule := by
  ext t
  rw [LinearMap.mem_ker, Hom.appₗ_apply, grassmannianSectionQuotientπ_app_eq_zero_iff_mem,
    AffineSubmoduleData.sections_eq, grassmannianSectionKernelData_submodule]

/-- **The quotient classified by a section has rank `k`.** -/
@[simp]
theorem rank_grassmannianSectionQuotient (x : X) :
    (grassmannianSectionQuotient s hs).rank x = k := by
  refine ((grassmannianSectionQuotient s hs).forall_rankAtStalk_sections_iff
    (P := (· = k))).1 (fun U p ↦ ?_) x
  rw [grassmannianSectionQuotient_obj,
    Module.rankAtStalk_eq_of_equiv ((grassmannianSectionKernelData s hs).sectionsQuotientEquiv U),
    grassmannianSectionKernelData_submodule]
  exact (grassmannianSectionPoint s hs U).rankAtStalk_eq p

/-- **The section defined by the quotient classified by `s` is `s`.** -/
@[simp]
theorem grassmannianSection_grassmannianSectionQuotientπ :
    (grassmannianSectionQuotientπ s hs).grassmannianSection
      (rank_grassmannianSectionQuotient s hs) = s := by
  refine Scheme.hom_ext_of_fromSpec fun U ↦ ?_
  rw [Hom.fromSpec_grassmannianSection]
  refine (grassmannianSectionPoint_eq_iff s hs U _).1 ?_
  ext : 1
  rw [Hom.toSubmodule_grassmannianQuotientPoint, ker_appₗ_grassmannianSectionQuotientπ]

end Section

namespace Hom

variable {Q : FiniteLocallyFreeSheaf X} (p : E ⟶ Q.obj) [Epi p] (hk : ∀ x, Q.rank x = k)

/-- **The point classified by the section of a quotient is its kernel.** Over an affine open `U`,
the point classified by the restriction of the section of `p : E ⟶ Q` is the kernel of `p` on
sections over `U`. -/
@[simp]
theorem grassmannianSectionPoint_grassmannianSection (U : X.affineOpens) :
    grassmannianSectionPoint (p.grassmannianSection hk) (p.grassmannianSection_toBase hk) U =
      p.grassmannianQuotientPoint hk U :=
  (grassmannianSectionPoint_eq_iff _ _ U _).2 (p.fromSpec_grassmannianSection hk U).symm

variable {p hk} {s : X ⟶ grassmannian E k} (hs : s ≫ grassmannianToBase E k = 𝟙 X)
  (h : p.grassmannianSection hk = s)

include h in
/-- The kernel of the quotient classified by the section of `p` is the kernel of `p`. -/
private theorem grassmannianSectionQuotientπ_app_eq_zero_iff (U : X.affineOpens)
    (t : Γ(E, U.val)) : (grassmannianSectionQuotientπ s hs).app U t = 0 ↔ p.app U t = 0 := by
  subst h
  have h := congrArg (t ∈ ·) ((ker_appₗ_grassmannianSectionQuotientπ _ _ U).trans
    (congrArg Module.Grassmannian.toSubmodule
      (grassmannianSectionPoint_grassmannianSection p hk U)))
  simpa only [LinearMap.mem_ker, appₗ_apply, toSubmodule_grassmannianQuotientPoint, eq_iff_iff]
    using h

include h in
/-- The kernel of the quotient classified by the section of `p` is killed by `p`, so `p` factors
through that quotient. -/
private theorem grassmannianSectionKernelData_ι_comp :
    (grassmannianSectionKernelData s hs).ι ≫ p = 0 := by
  refine hom_ext_of_isAffineOpen fun W hW ↦ ?_
  ext t
  have hmem := (grassmannianSectionKernelData s hs).ι_app_mem_submodule ⟨W, hW⟩ t
  rw [← (grassmannianSectionKernelData s hs).sections_eq ⟨W, hW⟩,
    ← grassmannianSectionQuotientπ_app_eq_zero_iff_mem] at hmem
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app, AddCommGrpCat.zero_apply]
  exact (grassmannianSectionQuotientπ_app_eq_zero_iff hs h ⟨W, hW⟩ _).1 hmem

/-- The morphism from the quotient classified by the section of `p` to the target of `p`. -/
private def grassmannianSectionQuotientHom : (grassmannianSectionQuotient s hs).obj ⟶ Q.obj :=
  (grassmannianSectionKernelData s hs).desc p (grassmannianSectionKernelData_ι_comp hs h)

private theorem grassmannianSectionQuotientπ_grassmannianSectionQuotientHom :
    grassmannianSectionQuotientπ s hs ≫ grassmannianSectionQuotientHom hs h = p :=
  (grassmannianSectionKernelData s hs).π_desc p _

/-- The kernel of `p` over every affine open lies in the kernel of the quotient classified by `s`,
so the factorization of `p` through that quotient is an isomorphism. -/
private theorem isIso_grassmannianSectionQuotientHom :
    IsIso (grassmannianSectionQuotientHom hs h) :=
  (grassmannianSectionKernelData s hs).isIso_desc p (grassmannianSectionKernelData_ι_comp hs h)
    (fun U : X.affineOpens ↦ U.property) (iSup_affineOpens_eq_top X) fun U t ht ↦
      ((grassmannianSectionKernelData s hs).sections_eq U).le
        ((grassmannianSectionQuotientπ_app_eq_zero_iff_mem s hs _ t).1
          ((grassmannianSectionQuotientπ_app_eq_zero_iff hs h U t).2 ht))

/-- The isomorphism from the quotient classified by a section equal to the section of `p` to the
target of `p`. -/
private def grassmannianSectionQuotientIsoOfEq : (grassmannianSectionQuotient s hs).obj ≅ Q.obj :=
  haveI := isIso_grassmannianSectionQuotientHom hs h
  asIso (grassmannianSectionQuotientHom hs h)

private theorem grassmannianSectionQuotientπ_grassmannianSectionQuotientIsoOfEq_hom :
    grassmannianSectionQuotientπ s hs ≫ (grassmannianSectionQuotientIsoOfEq hs h).hom = p :=
  grassmannianSectionQuotientπ_grassmannianSectionQuotientHom hs h

variable (p hk)

/-- **The quotient classified by the section of a quotient is that quotient.** For an
epimorphism `p : E ⟶ Q` onto a finite locally free sheaf of constant rank `k`, the quotient of `E`
classified by the section of `G(k, E)` defined by `p` is `Q`, compatibly with the projections from
`E` (`grassmannianSectionQuotientπ_grassmannianSectionQuotientIso_hom`). -/
def grassmannianSectionQuotientIso :
    (grassmannianSectionQuotient (p.grassmannianSection hk)
      (p.grassmannianSection_toBase hk)).obj ≅ Q.obj :=
  grassmannianSectionQuotientIsoOfEq (p.grassmannianSection_toBase hk) rfl

@[reassoc (attr := simp)]
theorem grassmannianSectionQuotientπ_grassmannianSectionQuotientIso_hom :
    grassmannianSectionQuotientπ (p.grassmannianSection hk) (p.grassmannianSection_toBase hk) ≫
      (p.grassmannianSectionQuotientIso hk).hom = p :=
  grassmannianSectionQuotientπ_grassmannianSectionQuotientIsoOfEq_hom _ rfl

end Hom

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

open Modules TauCeti.AlgebraicGeometry

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ} (g : T ⟶ X)

namespace Hom

variable (f : T ⟶ grassmannian E k) (hf : f ≫ grassmannianToBase E k = g)

/-- A morphism `f : T ⟶ G(k, E)` over `g : T ⟶ X`, as a section of the relative Grassmannian
`G(k, g^* E) ⟶ T`, the base change of `G(k, E)` along `g`. -/
def grassmannianPullbackSection : T ⟶ grassmannian ((Modules.pullback g).obj E) k :=
  (g.isPullback_pullbackGrassmannianHom E k).lift (𝟙 T) f (by rw [Category.id_comp, hf])

@[reassoc (attr := simp)]
theorem grassmannianPullbackSection_toBase :
    g.grassmannianPullbackSection f hf ≫ grassmannianToBase ((Modules.pullback g).obj E) k =
      𝟙 T :=
  (g.isPullback_pullbackGrassmannianHom E k).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem grassmannianPullbackSection_pullbackGrassmannianHom :
    g.grassmannianPullbackSection f hf ≫ g.pullbackGrassmannianHom E k = f :=
  (g.isPullback_pullbackGrassmannianHom E k).lift_snd _ _ _

/-- The **quotient of `g^* E` classified by a morphism** `f : T ⟶ G(k, E)` over `g : T ⟶ X`: the
quotient classified by the corresponding section of `G(k, g^* E) ⟶ T`. It is finite locally free
of constant rank `k` (`AlgebraicGeometry.Scheme.Hom.rank_grassmannianClassifiedQuotient`). -/
def grassmannianClassifiedQuotient : FiniteLocallyFreeSheaf T :=
  grassmannianSectionQuotient (g.grassmannianPullbackSection f hf)
    (g.grassmannianPullbackSection_toBase f hf)

/-- The projection of `g^* E` onto the quotient classified by `f`. -/
def grassmannianClassifiedQuotientπ :
    (Modules.pullback g).obj E ⟶ (g.grassmannianClassifiedQuotient f hf).obj :=
  grassmannianSectionQuotientπ (g.grassmannianPullbackSection f hf)
    (g.grassmannianPullbackSection_toBase f hf)

instance : Epi (g.grassmannianClassifiedQuotientπ f hf) :=
  inferInstanceAs (Epi (grassmannianSectionQuotientπ _ _))

/-- The quotient classified by a morphism to `G(k, E)` has rank `k`. -/
@[simp]
theorem rank_grassmannianClassifiedQuotient (x : T) :
    (g.grassmannianClassifiedQuotient f hf).rank x = k :=
  rank_grassmannianSectionQuotient _ _ x

/-- Over an affine open `U` of `T`, the kernel of the projection onto the quotient classified by
`f` is the point classified by the restriction to `U` of the section of `G(k, g^* E) ⟶ T`
corresponding to `f`. -/
@[simp]
theorem ker_appₗ_grassmannianClassifiedQuotientπ (U : T.affineOpens) :
    LinearMap.ker ((g.grassmannianClassifiedQuotientπ f hf).appₗ U) =
      (grassmannianSectionPoint (g.grassmannianPullbackSection f hf)
        (g.grassmannianPullbackSection_toBase f hf) U).toSubmodule :=
  ker_appₗ_grassmannianSectionQuotientπ _ _ U

/-- The **kernel of the quotient classified by a morphism** `f : T ⟶ G(k, E)` over `g : T ⟶ X`:
the quasi-coherent submodule of `g^* E` whose sections over each affine open `U` of `T` are the
kernel computed by `AlgebraicGeometry.Scheme.Hom.ker_appₗ_grassmannianClassifiedQuotientπ`. -/
def grassmannianClassifiedKernel : T.Modules :=
  grassmannianSectionKernel (g.grassmannianPullbackSection f hf)
    (g.grassmannianPullbackSection_toBase f hf)

/-- The inclusion of the kernel of the quotient classified by `f` into `g^* E`. -/
def grassmannianClassifiedKernelι :
    g.grassmannianClassifiedKernel f hf ⟶ (Modules.pullback g).obj E :=
  grassmannianSectionKernelι _ _

instance : Mono (g.grassmannianClassifiedKernelι f hf) :=
  inferInstanceAs (Mono (grassmannianSectionKernelι _ _))

instance : (g.grassmannianClassifiedKernel f hf).IsQuasicoherent :=
  inferInstanceAs (grassmannianSectionKernel (g.grassmannianPullbackSection f hf)
    (g.grassmannianPullbackSection_toBase f hf)).IsQuasicoherent

@[reassoc (attr := simp)]
theorem grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ :
    g.grassmannianClassifiedKernelι f hf ≫ g.grassmannianClassifiedQuotientπ f hf = 0 :=
  grassmannianSectionKernelι_grassmannianSectionQuotientπ _ _

/-- **The quotient classified by `f` is the cokernel of the classified kernel.** -/
def isColimitGrassmannianClassifiedQuotient :
    IsColimit (CokernelCofork.ofπ (g.grassmannianClassifiedQuotientπ f hf)
      (g.grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ f hf)) :=
  isColimitGrassmannianSectionQuotient _ _

/-- **The classified short exact sequence.** The kernel and the quotient of `g^* E` classified by a
morphism to `G(k, E)` form a short exact sequence. -/
theorem shortExact_grassmannianClassifiedKernel :
    (ShortComplex.mk (g.grassmannianClassifiedKernelι f hf) (g.grassmannianClassifiedQuotientπ f hf)
      (g.grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ f hf)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (g.isColimitGrassmannianClassifiedQuotient f hf)

end Hom

namespace Modules.Hom

variable {g} {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj E ⟶ Q.obj) [Epi q]
  (hk : ∀ x, Q.rank x = k)

/-- The **morphism classifying a quotient** `q : g^* E ⟶ Q` onto a finite locally free sheaf of
constant rank `k`, for `g : T ⟶ X`: the section of `G(k, g^* E) ⟶ T` defined by `q`, followed by
the projection `G(k, g^* E) ⟶ G(k, E)`. It lies over `g`. -/
def grassmannianClassifyingHom : T ⟶ grassmannian E k :=
  q.grassmannianSection hk ≫ g.pullbackGrassmannianHom E k

/-- The morphism classifying `q` is the section of `G(k, g^* E) ⟶ T` defined by `q`, followed by
the comparison `G(k, g^* E) ⟶ G(k, E)`. -/
theorem grassmannianClassifyingHom_def :
    q.grassmannianClassifyingHom hk = q.grassmannianSection hk ≫ g.pullbackGrassmannianHom E k := by
  rw [grassmannianClassifyingHom]

@[reassoc (attr := simp)]
theorem grassmannianClassifyingHom_toBase :
    q.grassmannianClassifyingHom hk ≫ grassmannianToBase E k = g := by
  simp [grassmannianClassifyingHom_def]

/-- The section of `G(k, g^* E) ⟶ T` corresponding to the morphism classifying `q` is the section
defined by `q`. -/
@[simp]
theorem grassmannianPullbackSection_grassmannianClassifyingHom :
    g.grassmannianPullbackSection (q.grassmannianClassifyingHom hk)
        (q.grassmannianClassifyingHom_toBase hk) =
      q.grassmannianSection hk :=
  (g.isPullback_pullbackGrassmannianHom E k).hom_ext (by simp)
    (by simp [grassmannianClassifyingHom_def])

/-- **The morphism classifying the quotient classified by `f` is `f`.** -/
@[simp]
theorem grassmannianClassifyingHom_grassmannianClassifiedQuotientπ
    (f : T ⟶ grassmannian E k) (hf : f ≫ grassmannianToBase E k = g) :
    (g.grassmannianClassifiedQuotientπ f hf).grassmannianClassifyingHom
        (g.rank_grassmannianClassifiedQuotient f hf) = f :=
  (congrArg (· ≫ g.pullbackGrassmannianHom E k)
    (grassmannianSection_grassmannianSectionQuotientπ _ _)).trans
    (g.grassmannianPullbackSection_pullbackGrassmannianHom f hf)

/-- **The quotient classified by the morphism classifying `q` is the target of `q`**, compatibly
with the projections from `g^* E`
(`grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom`). -/
def grassmannianClassifiedQuotientIso :
    (g.grassmannianClassifiedQuotient (q.grassmannianClassifyingHom hk)
      (q.grassmannianClassifyingHom_toBase hk)).obj ≅ Q.obj :=
  grassmannianSectionQuotientIsoOfEq (g.grassmannianPullbackSection_toBase _ _)
    (q.grassmannianPullbackSection_grassmannianClassifyingHom hk).symm

@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom :
    g.grassmannianClassifiedQuotientπ (q.grassmannianClassifyingHom hk)
        (q.grassmannianClassifyingHom_toBase hk) ≫
      (q.grassmannianClassifiedQuotientIso hk).hom = q :=
  grassmannianSectionQuotientπ_grassmannianSectionQuotientIsoOfEq_hom _
    (q.grassmannianPullbackSection_grassmannianClassifyingHom hk).symm

/-- **The quotient classified by a morphism classifying `q` is the target of `q`.** For
`f : T ⟶ G(k, E)` over `g` with `f = q.grassmannianClassifyingHom hk`, the quotient of `g^* E`
classified by `f` is `Q`, compatibly with the projections from `g^* E`
(`grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom`). -/
def grassmannianClassifiedQuotientIsoOfEq (f : T ⟶ grassmannian E k)
    (hf : f ≫ grassmannianToBase E k = g) (h : f = q.grassmannianClassifyingHom hk) :
    (g.grassmannianClassifiedQuotient f hf).obj ≅ Q.obj :=
  grassmannianSectionQuotientIsoOfEq (g.grassmannianPullbackSection_toBase _ _)
    (by subst h; exact (q.grassmannianPullbackSection_grassmannianClassifyingHom hk).symm)

@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom
    (f : T ⟶ grassmannian E k) (hf : f ≫ grassmannianToBase E k = g)
    (h : f = q.grassmannianClassifyingHom hk) :
    g.grassmannianClassifiedQuotientπ f hf ≫
      (q.grassmannianClassifiedQuotientIsoOfEq hk f hf h).hom = q :=
  grassmannianSectionQuotientπ_grassmannianSectionQuotientIsoOfEq_hom _ _

/-- **Uniqueness of the classifying morphism.** A morphism `f : T ⟶ G(k, E)` over `g` is the
morphism classifying `q` exactly when the quotient of `g^* E` classified by `f` has the same kernel
as `q` over every affine open of `T`. -/
theorem eq_grassmannianClassifyingHom_iff (f : T ⟶ grassmannian E k)
    (hf : f ≫ grassmannianToBase E k = g) :
    f = q.grassmannianClassifyingHom hk ↔ ∀ U : T.affineOpens,
      LinearMap.ker ((g.grassmannianClassifiedQuotientπ f hf).appₗ U) =
        LinearMap.ker (q.appₗ U) := by
  rw [← grassmannianSection_eq_iff _ (g.rank_grassmannianClassifiedQuotient f hf) q hk]
  have h : (g.grassmannianClassifiedQuotientπ f hf).grassmannianSection
      (g.rank_grassmannianClassifiedQuotient f hf) = g.grassmannianPullbackSection f hf :=
    grassmannianSection_grassmannianSectionQuotientπ _ _
  rw [h]
  constructor
  · rintro rfl
    exact q.grassmannianPullbackSection_grassmannianClassifyingHom hk
  · intro h
    rw [grassmannianClassifyingHom_def, ← h, g.grassmannianPullbackSection_pullbackGrassmannianHom]

variable {Q' : FiniteLocallyFreeSheaf T} (q' : (Modules.pullback g).obj E ⟶ Q'.obj) [Epi q']
  (hk' : ∀ x, Q'.rank x = k)

/-- If a rank-`k` quotient `q'` of `g^* E` factors through another one `q`, then `q` and `q'` have
the same classifying morphism `T ⟶ G(k, E)`. -/
theorem grassmannianClassifyingHom_eq_of_comp_eq (m : Q.obj ⟶ Q'.obj) (hm : q ≫ m = q') :
    q.grassmannianClassifyingHom hk = q'.grassmannianClassifyingHom hk' := by
  have : Epi m := epi_of_epi_fac hm
  -- `m` is an epimorphism of finite locally free sheaves of the same rank
  have := Hom.isIso_of_epi_of_rank_le m fun x ↦ ((hk x).trans (hk' x).symm).le
  subst hm
  rw [grassmannianClassifyingHom_def, grassmannianClassifyingHom_def]
  exact congrArg (· ≫ g.pullbackGrassmannianHom E k)
    (grassmannianSection_comp_iso q hk (asIso m) hk').symm

variable {q}

/-- Let `K ⟶ g^* E ⟶ Q ⟶ 0` be an exact sequence with maps `i` and `q`, where `Q` is finite locally
free of rank `k`. A quotient `q'` of `g^* E` of rank `k` has the same classifying morphism as `q`
exactly when it vanishes on `K`. -/
theorem grassmannianClassifyingHom_eq_iff_comp_eq_zero {K : T.Modules}
    {i : K ⟶ (Modules.pullback g).obj E} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).Exact) :
    q.grassmannianClassifyingHom hk = q'.grassmannianClassifyingHom hk' ↔ i ≫ q' = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    q.grassmannianClassifyingHom_eq_of_comp_eq hk q' hk' (hS.desc q' h) (hS.g_desc q' h)⟩
  have hi :
      i ≫ g.grassmannianClassifiedQuotientπ _ (q.grassmannianClassifyingHom_toBase hk) = 0 := by
    rw [← cancel_mono (q.grassmannianClassifiedQuotientIso hk).hom, Category.assoc,
      q.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom, w, zero_comp]
  rw [← q'.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom hk' _
    (q.grassmannianClassifyingHom_toBase hk) h, reassoc_of% hi, zero_comp]

/-- Rank-`k` quotients of `g^* E` classify the same morphism exactly when the targets are
isomorphic by a map that commutes with the quotient maps. -/
theorem grassmannianClassifyingHom_eq_iff_exists_iso :
    q.grassmannianClassifyingHom hk = q'.grassmannianClassifyingHom hk' ↔
      ∃ e : Q.obj ≅ Q'.obj, q ≫ e.hom = q' := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ q.grassmannianClassifyingHom_eq_of_comp_eq hk q' hk' e.hom he⟩
  let e := q.grassmannianClassifiedQuotientIso hk
  let e' := q'.grassmannianClassifiedQuotientIsoOfEq hk' _
    (q.grassmannianClassifyingHom_toBase hk) h
  refine ⟨e.symm ≪≫ e', ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  have he := q.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom hk
  rw [← Iso.eq_comp_inv] at he
  rw [← he]
  exact q'.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom hk' _ _ h

omit [Epi q] in
/-- **Morphisms to the Grassmannian are determined by their kernels.** Let
`0 → K → g^* E → Q → 0` be a short exact sequence with maps `i` and `q`, where `Q` is finite locally
free of rank `k`. A morphism `f : T ⟶ G(k, E)` over `g` is the morphism classifying `q` exactly when
the kernel classified by `f` is `K`, compatibly with the inclusions into `g^* E`. -/
theorem eq_grassmannianClassifyingHom_iff_exists_iso {K : T.Modules}
    {i : K ⟶ (Modules.pullback g).obj E} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (f : T ⟶ grassmannian E k) (hf : f ≫ grassmannianToBase E k = g) :
    letI : Epi q := hS.epi_g
    f = q.grassmannianClassifyingHom hk ↔
      ∃ e : g.grassmannianClassifiedKernel f hf ≅ K,
        e.hom ≫ i = g.grassmannianClassifiedKernelι f hf := by
  have : Epi q := hS.epi_g
  constructor
  · intro h
    have hS' := g.shortExact_grassmannianClassifiedKernel f hf
    -- the quotients are isomorphic under `g^* E`, so their kernels are isomorphic over `g^* E`
    let e : Arrow.mk (g.grassmannianClassifiedQuotientπ f hf) ≅ Arrow.mk q :=
      Arrow.isoMk (Iso.refl _) (q.grassmannianClassifiedQuotientIsoOfEq hk f hf h) (by simp)
    refine ⟨KernelFork.mapIsoOfIsLimit hS'.fIsKernel hS.fIsKernel e, ?_⟩
    rw [KernelFork.mapIsoOfIsLimit_hom]
    exact (KernelFork.mapOfIsLimit_ι _ hS.fIsKernel e.hom).trans (by simp [e])
  · rintro ⟨e, he⟩
    have hi : i ≫ g.grassmannianClassifiedQuotientπ f hf = 0 := by
      rw [← cancel_epi e.hom, reassoc_of% he,
        g.grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ, comp_zero]
    rw [(grassmannianClassifyingHom_eq_iff_comp_eq_zero hk _
      (g.rank_grassmannianClassifiedQuotient f hf) hS.exact).2 hi,
      grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]

end Modules.Hom

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The **universal quotient** on the relative Grassmannian `G(k, E)`: the finite locally free
quotient of `π^* E`, for the structure morphism `π : G(k, E) ⟶ X`, classified by the identity of
`G(k, E)`. It has constant rank `k`
(`AlgebraicGeometry.Scheme.Modules.rank_grassmannianUniversalQuotient`), and the identity of
`G(k, E)` is the morphism classifying it
(`AlgebraicGeometry.Scheme.Modules.grassmannianClassifyingHom_grassmannianUniversalQuotientπ`). -/
abbrev grassmannianUniversalQuotient : FiniteLocallyFreeSheaf (grassmannian E k) :=
  (grassmannianToBase E k).grassmannianClassifiedQuotient (𝟙 _) (Category.id_comp _)

/-- The projection of `π^* E` onto the universal quotient. -/
abbrev grassmannianUniversalQuotientπ :
    (pullback (grassmannianToBase E k)).obj E ⟶ (grassmannianUniversalQuotient E k).obj :=
  (grassmannianToBase E k).grassmannianClassifiedQuotientπ (𝟙 _) (Category.id_comp _)

/-- The **kernel of the universal quotient** on `G(k, E)`: the quasi-coherent submodule of `π^* E`
classified by the identity of `G(k, E)`, the kernel of the projection onto the universal quotient
(`AlgebraicGeometry.Scheme.Hom.isColimitGrassmannianClassifiedQuotient`). -/
abbrev grassmannianUniversalKernel : (grassmannian E k).Modules :=
  (grassmannianToBase E k).grassmannianClassifiedKernel (𝟙 _) (Category.id_comp _)

/-- The inclusion of the kernel of the universal quotient into `π^* E`. -/
abbrev grassmannianUniversalKernelι :
    grassmannianUniversalKernel E k ⟶ (pullback (grassmannianToBase E k)).obj E :=
  (grassmannianToBase E k).grassmannianClassifiedKernelι (𝟙 _) (Category.id_comp _)

/-- **The tautological exact sequence.** The kernel of the universal quotient, `π^* E` and the
universal quotient form a short exact sequence on `G(k, E)`. -/
theorem shortExact_grassmannianUniversalKernel :
    (ShortComplex.mk (grassmannianUniversalKernelι E k) (grassmannianUniversalQuotientπ E k)
      (Hom.grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ _ _ _)).ShortExact :=
  Hom.shortExact_grassmannianClassifiedKernel _ _ _

/-- The universal quotient has rank `k`. -/
theorem rank_grassmannianUniversalQuotient (x : grassmannian E k) :
    (grassmannianUniversalQuotient E k).rank x = k :=
  Hom.rank_grassmannianClassifiedQuotient _ _ _ x

/-- The identity of `G(k, E)` classifies the universal quotient. -/
theorem grassmannianClassifyingHom_grassmannianUniversalQuotientπ :
    (grassmannianUniversalQuotientπ E k).grassmannianClassifyingHom
        (rank_grassmannianUniversalQuotient E k) = 𝟙 _ :=
  Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ _ _

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

/-- At a point of the Grassmannian of rank `k` quotients of `E`, the rank of `E` is at least `k`. -/
theorem le_rank_grassmannianToBase {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) {k : ℕ}
    (y : E.obj.grassmannian k) : k ≤ E.rank (E.obj.grassmannianToBase k y) := by
  have := Hom.rank_le_of_epi (eqToHom (pullback_obj_obj (E.obj.grassmannianToBase k) E) ≫
    grassmannianUniversalQuotientπ E.obj k) y
  simpa only [rank_grassmannianUniversalQuotient, rank_pullback_apply] using this

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
