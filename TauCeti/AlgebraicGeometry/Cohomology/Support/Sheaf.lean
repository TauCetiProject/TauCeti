/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.SupportedKernel.Trivial
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.Topology.Sheaves.LocalCohomology.Basic

/-!
# The sheaf of sections with supports and the local cohomology sheaves

Let `X` be a scheme, `Z` a closed subset with open complement `U = X ∖ Z` and inclusion
`j : U ⟶ X`, and `M` a sheaf of `𝒪_X`-modules. The sections of `M` over an open `W` supported in
`Z` are those whose restriction to `W ∖ Z = W ∩ U` vanishes. They form the sub-`𝒪_X`-module
`H_Z(M)` of `M` given by the supported kernel `ker(M ⟶ j_* (M|_U))` of `M` along `j`
(`AlgebraicGeometry.Scheme.Modules.supportedKernel`). This file makes `M ↦ H_Z(M)` a functor on
`𝒪_X`-modules (`Scheme.Modules.supportedSubsheafFunctor`), with the inclusion `H_Z(M) ⟶ M`
(`Scheme.Modules.supportedSubsheafι`). Stacks (Tag 0A39) regards `H_Z(M)` as a sheaf on `Z`; here
it is kept as a subsheaf of `M` on `X`, the pushforward of that sheaf, so that it remains an
`𝒪_X`-module. Its underlying abelian sheaf is the sheaf
`CategoryTheory.Sheaf.supportedSectionsSheaf` of sections supported in `Z` of the underlying
abelian sheaf of `M` (`Scheme.Modules.toSheafSupportedSubsheafIso`), and its global sections are
the global sections of `M` supported in `Z`, `Γ(X, H_Z(M)) ≃ Γ_Z(X, M)`
(`Scheme.Modules.supportedSubsheafGlobalSectionsLinearEquiv`).

The functor `H_Z` is left exact: it is isomorphic to the kernel of the unit `𝟭 ⟶ j_* ∘ j^*`
between two functors preserving limits. Its right derived functors are the *local cohomology
sheaves* `𝓗^q_Z(M) = R^q H_Z(M)` (`Scheme.Modules.localCohomologySheaf`); by left exactness,
Mathlib's `CategoryTheory.Functor.rightDerivedZeroIsoSelf` identifies `𝓗⁰_Z(M)` with `H_Z(M)`.
These sheaves are supported in `Z`: they vanish on every open disjoint from `Z`
(`Scheme.Modules.isZero_restrict_localCohomologySheaf`), because restriction to an open is exact
and preserves injective modules, and `H_Z(M)` itself vanishes there. In particular all of them
vanish for `Z = ∅`. For `Z = X` the inclusion `H_X(M) ⟶ M` is an isomorphism, and the local
cohomology sheaves vanish in positive degrees.

## Main declarations

* `Scheme.Modules.supportedSubsheafFunctor Z`: the functor `H_Z`, which preserves finite limits.
* `Scheme.Modules.supportedSubsheafι Z`: the inclusion `H_Z(M) ⟶ M`, whose image over `W`
  consists of the sections supported in `Z`
  (`Scheme.Modules.mem_range_supportedSubsheafι_app_app_iff`).
* `Scheme.Modules.toSheafSupportedSubsheafIso` and
  `Scheme.Modules.supportedSubsheafGlobalSectionsLinearEquiv`: the comparisons with the abelian
  sheaf of supported sections and with the global sections supported in `Z`.
* `Scheme.Modules.localCohomologySheaf M Z q`: the local cohomology sheaf `𝓗^q_Z(M)`.
* `Scheme.Modules.isZero_restrict_localCohomologySheaf`: `𝓗^q_Z(M)` vanishes on opens disjoint
  from `Z`; `Scheme.Modules.isZero_localCohomologySheaf_bot` and
  `Scheme.Modules.isZero_localCohomologySheaf_top_succ` treat `Z = ∅` and `Z = X`.

## References

* [Stacks Project, Tag 0A39](https://stacks.math.columbia.edu/tag/0A39)
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}} (Z : Closeds X)

/-- The functor `H_Z` sending an `𝒪_X`-module `M` to its subsheaf of sections supported in the
closed subset `Z`: the supported kernel `ker(M ⟶ j_* (M|_{X ∖ Z}))` of `M` along the inclusion `j`
of the complement of `Z`. -/
-- Exposed so that `H_Z(M)` is, by `dsimp`, the supported kernel, whose API describes its sections.
@[expose, simps]
def supportedSubsheafFunctor : X.Modules ⥤ X.Modules where
  obj M := M.supportedKernel (Scheme.Opens.ι Z.compl)
  map {M N} φ := N.supportedKernelLift _ (M.supportedKernelι (Scheme.Opens.ι Z.compl) ≫ φ) (by
    have h := (restrictAdjunction (Scheme.Opens.ι Z.compl)).unit.naturality φ
    rw [Functor.id_map] at h
    rw [Category.assoc, h, supportedKernelι_comp_unit_assoc, zero_comp])
  map_id M := (cancel_mono (M.supportedKernelι (Scheme.Opens.ι Z.compl))).1 (by simp)
  map_comp {M N P} φ ψ :=
    (cancel_mono (P.supportedKernelι (Scheme.Opens.ι Z.compl))).1 (by simp)

/-- The inclusion `H_Z(M) ⟶ M` of the sections supported in `Z`, natural in `M`. -/
-- Exposed so that its components are, by `dsimp`, the inclusions of the supported kernels.
@[expose, simps]
def supportedSubsheafι : supportedSubsheafFunctor Z ⟶ 𝟭 X.Modules where
  app M := M.supportedKernelι (Scheme.Opens.ι Z.compl)
  naturality _ N _ := N.supportedKernelLift_ι _ _ _

/-- The restriction of the inclusion `H_Z(N) ⟶ N` to the complement of `Z` vanishes. -/
lemma restrictFunctor_map_supportedSubsheafι_app (N : X.Modules) :
    (restrictFunctor (Scheme.Opens.ι Z.compl)).map ((supportedSubsheafι Z).app N) = 0 :=
  (comp_restrictAdjunction_unit_app_eq_zero_iff (Scheme.Opens.ι Z.compl) _).1
    (N.supportedKernelι_comp_unit _)

variable {Z} in
/-- A morphism `M ⟶ N` whose restriction to the complement of `Z` vanishes factors through the
inclusion `H_Z(N) ⟶ N`: the supported kernel lift, with its hypothesis read through
`comp_restrictAdjunction_unit_app_eq_zero_iff`. -/
def supportedSubsheafLift {M N : X.Modules} (f : M ⟶ N)
    (hf : (restrictFunctor (Scheme.Opens.ι Z.compl)).map f = 0) :
    M ⟶ (supportedSubsheafFunctor Z).obj N :=
  N.supportedKernelLift _ f
    ((comp_restrictAdjunction_unit_app_eq_zero_iff (Scheme.Opens.ι Z.compl) _).2 hf)

variable {Z} in
/-- The lift through `H_Z(N) ⟶ N` recovers the original morphism. Stated with the natural
inclusion `(supportedSubsheafι Z).app N`, so that it applies next to the naturality of
`supportedSubsheafι Z`; not `simp`, as `simp` unfolds that component to the supported kernel
inclusion. -/
@[reassoc]
lemma supportedSubsheafLift_comp_supportedSubsheafι_app {M N : X.Modules} (f : M ⟶ N)
    (hf : (restrictFunctor (Scheme.Opens.ι Z.compl)).map f = 0) :
    supportedSubsheafLift f hf ≫ (supportedSubsheafι Z).app N = f :=
  N.supportedKernelLift_ι _ _ _

/-- The inclusion `H_Z(M) ⟶ M` is a monomorphism, naturally in `M`. -/
instance : Mono (supportedSubsheafι Z) :=
  have (M : X.Modules) : Mono ((supportedSubsheafι Z).app M) :=
    inferInstanceAs (Mono (M.supportedKernelι _))
  NatTrans.mono_of_mono_app _

/-- `H_Z` preserves finite limits: it is isomorphic to the kernel, in the category of endofunctors
of `𝒪_X`-modules, of the unit `𝟭 ⟶ j_* ∘ j^*` of the restriction--pushforward adjunction along the
inclusion `j` of the complement of `Z`, and both `𝟭` and `j_* ∘ j^*` preserve limits. -/
instance : PreservesFiniteLimits (supportedSubsheafFunctor Z) := by
  let η := (restrictAdjunction (Scheme.Opens.ι Z.compl)).unit
  let F := parallelPair η 0
  have : PreservesFiniteLimits F.flip := preservesFiniteLimits_of_evaluation _ fun k ↦ by
    have : PreservesFiniteLimits (F.obj k) := by
      cases k <;> dsimp [F] <;> infer_instance
    exact preservesFiniteLimits_of_natIso (flipCompEvaluation F k).symm
  have : PreservesFiniteLimits (kernel η) :=
    preservesFiniteLimits_of_natIso (limitIsoFlipCompLim F).symm
  -- Objectwise, `(kernel η).obj M` and `H_Z(M)` are both kernels of `η.app M`.
  let e (M : X.Modules) : (kernel η).obj M ≅ (supportedSubsheafFunctor Z).obj M :=
    IsLimit.conePointUniqueUpToIso
      (isLimitForkMapOfIsLimit' ((CategoryTheory.evaluation _ _).obj M) (kernel.condition η)
        (kernelIsKernel η))
      (M.isLimitSupportedKernelι _)
  have he (M : X.Modules) : (e M).hom ≫ (supportedSubsheafι Z).app M = (kernel.ι η).app M :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine preservesFiniteLimits_of_natIso (NatIso.ofComponents e fun {M N} φ ↦ ?_)
  refine (cancel_mono ((supportedSubsheafι Z).app N)).1 ?_
  rw [Category.assoc, Category.assoc, he, (supportedSubsheafι Z).naturality φ, ← Category.assoc,
    he]
  exact (kernel.ι η).naturality φ

/-- `H_Z` is additive, since it preserves finite limits. -/
instance : (supportedSubsheafFunctor Z).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {Z}

/-- A section of `M` over `W` is a section of `H_Z(M)` exactly when its restriction to `W ∖ Z`
vanishes. -/
theorem mem_range_supportedSubsheafι_app_app_iff {M : X.Modules} {W : X.Opens} {s : Γ(M, W)} :
    s ∈ Set.range (((supportedSubsheafι Z).app M).app W) ↔
      M.presheaf.map (Z.complInclusion W).op s = 0 := by
  have h : Scheme.Opens.ι Z.compl ''ᵁ (Scheme.Opens.ι Z.compl ⁻¹ᵁ W) = W ⊓ Z.compl := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  exact mem_range_supportedKernelι_app_iff_of_eq M (Scheme.Opens.ι Z.compl) h inf_le_left s

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- The underlying abelian sheaf of `H_Z(M)` is the sheaf `Γ_Z(M)` of sections of the underlying
abelian sheaf of `M` supported in `Z` (`CategoryTheory.Sheaf.supportedSectionsSheaf`), compatibly
with the inclusions into `M`. -/
def toSheafSupportedSubsheafIso (M : X.Modules) :
    (toSheaf X).obj ((supportedSubsheafFunctor Z).obj M) ≅
      ((toSheaf X).obj M).supportedSectionsSheaf Z :=
  let ψ : (toSheaf X).obj ((supportedSubsheafFunctor Z).obj M) ⟶ (toSheaf X).obj M :=
    (toSheaf X).map ((supportedSubsheafι Z).app M)
  have h (W : X.Opensᵒᵖ) (s) : ψ.hom.app W s ∈ ((toSheaf X).obj M).supportedSections Z W.unop :=
    (Sheaf.mem_supportedSections_iff _).2 (mem_range_supportedSubsheafι_app_app_iff.1 ⟨s, rfl⟩)
  -- On sections, the lift is the inclusion with its codomain restricted to supported sections.
  have hval (W : X.Opensᵒᵖ) (a) :
      ((Sheaf.supportedSectionsLift ψ h).hom.app W a).val = ψ.hom.app W a :=
    (Sheaf.supportedSectionsι_hom_app_apply _ _ _ _).symm.trans
      congr(($(Sheaf.supportedSectionsLift_ι ψ h)).hom.app W a)
  haveI : IsIso (Sheaf.supportedSectionsLift ψ h) := by
    have (W : X.Opensᵒᵖ) :
        IsIso (((sheafToPresheaf _ _).map (Sheaf.supportedSectionsLift ψ h)).app W) := by
      refine (ConcreteCategory.isIso_iff_bijective _).2
        ⟨fun a b hab ↦ Hom.app_injective_of_mono (M.supportedKernelι _) W.unop
          ((hval W a).symm.trans (congr(Subtype.val $hab).trans (hval W b))), fun ⟨t, ht⟩ ↦ ?_⟩
      obtain ⟨s, hs⟩ := mem_range_supportedSubsheafι_app_app_iff.2
        ((Sheaf.mem_supportedSections_iff _).1 ht)
      exact ⟨s, Subtype.ext ((hval W s).trans hs)⟩
    have := NatIso.isIso_of_isIso_app ((sheafToPresheaf _ _).map (Sheaf.supportedSectionsLift ψ h))
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  asIso (Sheaf.supportedSectionsLift ψ h)

open TauCeti.AlgebraicGeometry.Scheme.Modules in
@[reassoc (attr := simp)]
lemma toSheafSupportedSubsheafIso_hom_ι (M : X.Modules) :
    (toSheafSupportedSubsheafIso M).hom ≫ ((toSheaf X).obj M).supportedSectionsι Z =
      (toSheaf X).map ((supportedSubsheafι Z).app M) :=
  Sheaf.supportedSectionsLift_ι (F := (toSheaf X).obj M) (S := Z) _ _

variable (Z) in
/-- The global sections of `H_Z(M)` are the global sections of `M` supported in `Z`. -/
def supportedSubsheafGlobalSectionsLinearEquiv (M : X.Modules) :
    Γ((supportedSubsheafFunctor Z).obj M, ⊤) ≃ₗ[Γ(X, ⊤)] M.sectionsWithSupport Z :=
  (LinearEquiv.ofInjective (Hom.appₗ ((supportedSubsheafι Z).app M) ⊤)
      (by rw [Hom.coe_appₗ]; exact Hom.app_injective_of_mono (M.supportedKernelι _) ⊤)).trans
    (LinearEquiv.ofEq _ _ (by
      ext s
      rw [LinearMap.mem_range, M.mem_sectionsWithSupport_iff Z]
      simp only [Hom.appₗ_apply]
      exact mem_range_supportedSubsheafι_app_app_iff))

@[simp]
lemma coe_supportedSubsheafGlobalSectionsLinearEquiv_apply (M : X.Modules)
    (s : Γ((supportedSubsheafFunctor Z).obj M, ⊤)) :
    (M.supportedSubsheafGlobalSectionsLinearEquiv Z s : Γ(M, ⊤)) =
      ((supportedSubsheafι Z).app M).app ⊤ s :=
  Hom.appₗ_apply _ _ _

/-- For `Z = X` every section is supported in `Z`: the inclusion `H_X(M) ⟶ M` is an isomorphism,
since the complement of `Z` is empty. -/
instance : IsIso (supportedSubsheafι (⊤ : Closeds X)) := by
  have : IsEmpty (Scheme.Opens.toScheme (⊤ : Closeds X).compl) :=
    ⟨fun x ↦ by simpa [Closeds.compl] using x.property⟩
  have (M : X.Modules) : IsIso ((supportedSubsheafι (⊤ : Closeds X)).app M) :=
    inferInstanceAs (IsIso (M.supportedKernelι _))
  exact NatIso.isIso_of_isIso_app _

/-- The local cohomology sheaf `𝓗^q_Z(M) = R^q H_Z(M)` of `M` with supports in the closed subset
`Z`: the `q`-th right derived functor of the functor `H_Z` of sections supported in `Z`.
In degree zero, `Functor.rightDerivedZeroIsoSelf` identifies it with `H_Z(M)`. -/
abbrev localCohomologySheaf (M : X.Modules) (Z : Closeds X) (q : ℕ) : X.Modules :=
  ((supportedSubsheafFunctor Z).rightDerived q).obj M

/-- The local cohomology sheaves `𝓗^q_Z(M)` are supported in `Z`: their restriction to an open
disjoint from `Z` is zero. -/
theorem isZero_restrict_localCohomologySheaf (M : X.Modules) {V : X.Opens} (hV : V ≤ Z.compl)
    (q : ℕ) : IsZero ((M.localCohomologySheaf Z q).restrict V.ι) := by
  -- Restriction to `V` is exact and preserves injectives, so it commutes with `R^q H_Z`, and
  -- `H_Z` followed by restriction to `V` vanishes on every module.
  let F := supportedSubsheafFunctor Z ⋙ restrictFunctor V.ι
  refine IsZero.of_iso ?_ ((Functor.rightDerivedCompIso (supportedSubsheafFunctor Z)
    (restrictFunctor V.ι) (𝟭 _) F (Functor.leftUnitor F).symm q).app M)
  refine IsZero.of_iso ?_ ((injectiveResolution M).isoRightDerivedObj F q)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_restrict_supportedKernel _ _ (by rwa [Scheme.Opens.opensRange_ι]))

/-- The local cohomology sheaves with supports in the empty set vanish. -/
theorem isZero_localCohomologySheaf_bot (M : X.Modules) (q : ℕ) :
    IsZero (M.localCohomologySheaf ⊥ q) :=
  (isZero_iff_of_iSup_eq_top (fun _ : Unit ↦ (⊤ : X.Opens)) iSup_const _).2 fun _ ↦
    isZero_restrict_localCohomologySheaf M (fun x _ ↦ by simp [Closeds.compl]) q

/-- The local cohomology sheaves with supports in the whole space vanish in positive degrees,
since `H_X` is isomorphic to the identity functor. -/
theorem isZero_localCohomologySheaf_top_succ (M : X.Modules) (q : ℕ) :
    IsZero (M.localCohomologySheaf ⊤ (q + 1)) :=
  ((𝟭 X.Modules).isZero_rightDerived_succ M q).of_iso
    ((NatIso.rightDerived (asIso (supportedSubsheafι (⊤ : Closeds X))) (q + 1)).app M)

end

end AlgebraicGeometry.Scheme.Modules
