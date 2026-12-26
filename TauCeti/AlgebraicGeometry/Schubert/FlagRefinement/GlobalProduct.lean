/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Forget
public import TauCeti.Order.Fin.Tuple
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import TauCeti.CategoryTheory.Sites.Hypercover.Zero

/-!
# Products of intermediate flags over a retained flag

Let `q` be a list of quotient ranks and let a monotone map `e` select the retained positions.
For `d : IntermediateSteps e`, keeping the positions of `d.entries` and then those of `d.retain`
recovers the list indexed by `e`. The intermediate flags of ranks `q ∘ d.entries` thus live over
the retained flags of ranks `q ∘ e`. Positions may repeat.

For example, in a bundle of rank six, retain subbundles of ranks two and four. The intermediate
rank lists (1, 2, 4), (2, 3, 4) and (2, 4, 5) each add one missing step. In quotient ranks these
are (5, 4, 2), (4, 3, 2) and (4, 2, 1), all over (4, 2). The question is whether the complete
flag bundle is their product over this common base.

For any family of intermediate lists, `flagSchemeRefinementFan` and `flagBundleRefinementFan`
collect the projections to the intermediate flags, for a module over a ring and a quasi-coherent
sheaf over a scheme, respectively. The vertex is the original flag space with its forgetful map to
the retained flag space. The factors are `intermediateFlagScheme` and `intermediateFlagBundle`,
with projections `intermediateFlagSchemeProjection` and `intermediateFlagBundleProjection`.

* `intermediateFlagScheme_hom_toSpec` and `intermediateFlagBundle_hom_toBase` identify the
  structure map of each intermediate flag space after forgetting to the retained flags.
* `intermediateFlagScheme_hom_flagSchemeπ` and `intermediateFlagBundle_hom_flagBundleπ`
  identify the projection to the Grassmannian at a retained step with the projection at the
  corresponding intermediate position, after identifying the quotient ranks.
* `isIso_intermediateFlagBundleProjection` applies when the intermediate list already has every
  position, for instance when only one gap has missing steps and the list fills it.
* `isPullback_intermediateFlagBundle` and `flagBundleRefinementFanIsLimitEquiv` compare the
  intermediate flags and the product property on an affine open with those of the module of
  sections.
* `isIso_piLift_flagBundleRefinementFan_proj_iff` tests whether the map to the product is an
  isomorphism by checking this property over every affine open of the base. It applies whenever
  the product exists, in particular to finite families. No independence of the intermediate
  lists is assumed.

## Source

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians,
`Grassmannians.Refinement.GlobalProduct` and `Grassmannians.Refinement.ChartProduct`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

universe u v

variable {n m : ℕ} {e : Fin m → Fin n} {ι : Type v}

namespace TauCeti.AlgebraicGeometry.FlagRefinement

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (q : Fin n → ℕ)

/-- The flag scheme of the intermediate list, over the retained flag scheme. -/
abbrev intermediateFlagScheme (d : IntermediateSteps e) :
    Over (flagScheme R M (q ∘ e)).left :=
  Over.mk ((flagSchemeForget R M (q ∘ d.entries) d.retain_mono).left ≫
    eqToHom (by rw [Function.comp_assoc, d.entries_comp_retain]))

-- Simplify composites before `Over.mk_hom` expands the map into a composite with `eqToHom`.
/-- Forgetting from an intermediate flag scheme to the retained flags preserves the map to
the spectrum of the base ring. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagScheme_hom_toSpec (d : IntermediateSteps e) :
    (intermediateFlagScheme R M q d).hom ≫ (flagScheme R M (q ∘ e)).hom =
      (flagScheme R M (q ∘ d.entries)).hom := by
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  simp only [intermediateFlagScheme, Over.mk_hom, eqToHom_refl, Category.comp_id]
  -- The retained ranks (q ∘ k) ∘ r and q ∘ (k ∘ r) agree by definition of composition.
  exact Over.w (flagSchemeForget R M (q ∘ k) hr)

/-- The projection at retained position `i` after forgetting is the projection at `d.retain i`
of the intermediate flag scheme, with quotient rank identified by `d.entries_retain i`. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagScheme_hom_flagSchemeπ (d : IntermediateSteps e) (i : Fin m) :
    (intermediateFlagScheme R M q d).hom ≫ flagSchemeπ R M (q ∘ e) i =
      flagSchemeπ R M (q ∘ d.entries) (d.retain i) ≫
        eqToHom (congrArg (Module.Grassmannian.scheme R M ∘ q) (d.entries_retain i)) := by
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  -- At the composite list both transports are identities.
  simp only [intermediateFlagScheme, Over.mk_hom, eqToHom_refl, Category.comp_id]
  exact flagSchemeForget_π R M (q ∘ k) hr i

/-- Restriction to the intermediate list as a morphism over the retained flag scheme. -/
def intermediateFlagSchemeProjection (d : IntermediateSteps e) :
    Over.mk (flagSchemeForget R M q
      (d.entries_comp_retain ▸ d.entries_mono.comp d.retain_mono)).left ⟶
      intermediateFlagScheme R M q d :=
  Over.homMk (flagSchemeForget R M q d.entries_mono).left (by
    obtain ⟨l, k, r, hk, hr, rfl⟩ := d
    simp only [intermediateFlagScheme, Over.mk_hom, eqToHom_refl, Category.comp_id]
    simpa only [Over.comp_left] using congrArg Over.Hom.left (flagSchemeForget_comp R M q hk hr))

/-- The underlying morphism keeps precisely the intermediate positions in order. -/
@[simp] theorem intermediateFlagSchemeProjection_left (d : IntermediateSteps e) :
    (intermediateFlagSchemeProjection R M q d).left =
      (flagSchemeForget R M q d.entries_mono).left :=
  Over.homMk_left _ _

/-- The family of restrictions to intermediate lists over the retained flag scheme. -/
abbrev flagSchemeRefinementFan (he : Monotone e) (D : ι → IntermediateSteps e) :
    Fan (fun i ↦ intermediateFlagScheme R M q (D i)) :=
  Fan.mk (Over.mk (flagSchemeForget R M q he).left) fun i ↦
    intermediateFlagSchemeProjection R M q (D i)

end TauCeti.AlgebraicGeometry.FlagRefinement

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FlagRefinement

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (q : Fin n → ℕ)

/-- The flag bundle of the intermediate list, over the retained flag bundle. -/
abbrev intermediateFlagBundle (d : IntermediateSteps e) :
    Over (E.flagBundle (q ∘ e)) :=
  Over.mk (E.flagBundleForget (q ∘ d.entries) d.retain_mono ≫
    eqToHom (by rw [Function.comp_assoc, d.entries_comp_retain]))

/-- Forgetting from an intermediate flag bundle to the retained flags preserves its map to
the base scheme. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagBundle_hom_toBase (d : IntermediateSteps e) :
    (intermediateFlagBundle E q d).hom ≫ E.flagBundleToBase (q ∘ e) =
      E.flagBundleToBase (q ∘ d.entries) := by
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  simp only [intermediateFlagBundle, Over.mk_hom, eqToHom_refl, Category.comp_id]
  -- The retained ranks (q ∘ k) ∘ r and q ∘ (k ∘ r) agree by definition of composition.
  exact E.flagBundleForget_toBase (q ∘ k) hr

/-- The projection at retained position `i` after forgetting is the projection at `d.retain i`
of the intermediate flag bundle, with quotient rank identified by `d.entries_retain i`. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagBundle_hom_flagBundleπ (d : IntermediateSteps e) (i : Fin m) :
    (intermediateFlagBundle E q d).hom ≫ E.flagBundleπ (q ∘ e) i =
      E.flagBundleπ (q ∘ d.entries) (d.retain i) ≫
        eqToHom (congrArg (E.grassmannian ∘ q) (d.entries_retain i)) := by
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  -- At the composite list both transports are identities.
  simp only [intermediateFlagBundle, Over.mk_hom, eqToHom_refl, Category.comp_id]
  exact E.flagBundleForget_flagBundleπ (q ∘ k) hr i

/-- Restriction to the intermediate list as a morphism over the retained flag bundle. -/
def intermediateFlagBundleProjection (d : IntermediateSteps e) :
    Over.mk (E.flagBundleForget q (d.entries_comp_retain ▸ d.entries_mono.comp d.retain_mono)) ⟶
      intermediateFlagBundle E q d :=
  Over.homMk (E.flagBundleForget q d.entries_mono) (by
    obtain ⟨l, k, r, hk, hr, rfl⟩ := d
    simp only [intermediateFlagBundle, Over.mk_hom, eqToHom_refl, Category.comp_id]
    exact E.flagBundleForget_comp q hk hr)

/-- The underlying morphism of flag bundles keeps the intermediate positions in order. -/
@[simp] theorem intermediateFlagBundleProjection_left (d : IntermediateSteps e) :
    (intermediateFlagBundleProjection E q d).left = E.flagBundleForget q d.entries_mono :=
  Over.homMk_left _ _

/-- If the intermediate list has every position, possibly with repetitions, restriction to it is
an isomorphism over the retained flag bundle. -/
theorem isIso_intermediateFlagBundleProjection (d : IntermediateSteps e)
    (h : Function.Surjective d.entries) : IsIso (intermediateFlagBundleProjection E q d) := by
  have : IsIso (intermediateFlagBundleProjection E q d).left := by
    rw [intermediateFlagBundleProjection_left]
    exact isIso_flagBundleForget E q _ h
  exact Over.isIso_of_isIso_left _

variable (he : Monotone e) (D : ι → IntermediateSteps e)

/-- The family of restrictions to intermediate lists over the retained flag bundle. -/
abbrev flagBundleRefinementFan : Fan (fun i ↦ intermediateFlagBundle E q (D i)) :=
  Fan.mk (Over.mk (E.flagBundleForget q he)) fun i ↦ intermediateFlagBundleProjection E q (D i)

/-- Restriction of the intermediate forgetful morphism to the flag schemes of sections
over an affine open is Cartesian. -/
theorem isPullback_intermediateFlagBundle (d : IntermediateSteps e) (U : X.affineOpens) :
    IsPullback (E.flagBundleι (q ∘ d.entries) U)
      (intermediateFlagScheme Γ(X, U.val) Γ(E, U.val) q d).hom
      (intermediateFlagBundle E q d).hom (E.flagBundleι (q ∘ e) U) := by
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  simp only [intermediateFlagScheme, intermediateFlagBundle, Over.mk_hom, eqToHom_refl,
    Category.comp_id]
  exact (E.isPullback_flagBundleForget (q ∘ k) hr U).flip

/-- The refinement fan becomes a product over the part of the retained flag bundle above
`U` if and only if the corresponding fan of flag schemes of sections is a product. -/
def flagBundleRefinementFanIsLimitEquiv (U : X.affineOpens) :
    IsLimit (flagSchemeRefinementFan Γ(X, U.val) Γ(E, U.val) q he D) ≃
    IsLimit ((Over.pullback (E.flagBundleι (q ∘ e) U)).mapCone
      (flagBundleRefinementFan E q he D)) := by
  -- The Cartesian squares for the vertex and the factors identify the two fans.
  let F := Over.pullback (E.flagBundleι (q ∘ e) U)
  let h := (E.isPullback_flagBundleForget q he U).flip
  let t := fun i ↦ isPullback_intermediateFlagBundle E q (D i) U
  let α : Discrete.functor (fun i ↦ intermediateFlagScheme Γ(X, U.val) Γ(E, U.val) q (D i)) ≅
      Discrete.functor (fun i ↦ intermediateFlagBundle E q (D i)) ⋙ F :=
    Discrete.natIso fun i ↦ Over.isoMk (t i.as).isoPullback (t i.as).isoPullback_hom_snd
  refine IsLimit.equivOfNatIsoOfIso α _ _ (Cone.ext
    (Over.isoMk h.isoPullback h.isoPullback_hom_snd) ?_)
  rintro ⟨i⟩
  apply Over.OverMorphism.ext
  -- Pullback of the chart inclusion is a monomorphism, so compare in the original flag bundle.
  rw [← cancel_mono (pullback.fst _ _)]
  simp [α, F, flagSchemeRefinementFan, flagBundleRefinementFan]

/-- **Product criterion.** The comparison with the product of the intermediate flag bundles
over the retained flag bundle is an isomorphism if and only if the corresponding projections
exhibit a product of flag schemes for the module of sections on every affine open. -/
theorem isIso_piLift_flagBundleRefinementFan_proj_iff
    [HasProduct fun i ↦ intermediateFlagBundle E q (D i)] :
    IsIso (Pi.lift (flagBundleRefinementFan E q he D).proj) ↔
      ∀ U : X.affineOpens,
        Nonempty (IsLimit (flagSchemeRefinementFan Γ(X, U.val) Γ(E, U.val) q he D)) := by
  rw [← Fan.nonempty_isLimit_iff_isIso_piLift]
  constructor
  · rintro ⟨hc⟩ U
    exact ⟨(flagBundleRefinementFanIsLimitEquiv E q he D U).symm (isLimitOfPreserves _ hc)⟩
  intro h
  have hc := (E.flagBundleOpenCover (q ∘ e)).jointlyReflectIsomorphisms_overPullback
  refine ⟨hc.jointlyReflectsLimit fun U ↦ ?_⟩
  rw [E.flagBundleOpenCover_f (q ∘ e) U]
  exact flagBundleRefinementFanIsLimitEquiv E q he D U (h U).some

end AlgebraicGeometry.Scheme.Modules

end
