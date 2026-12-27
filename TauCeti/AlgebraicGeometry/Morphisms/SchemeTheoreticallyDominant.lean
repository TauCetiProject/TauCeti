/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.RingTheory.Localization.Annihilator
import Mathlib.RingTheory.RingHom.Injective
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Schematic density and separated targets

Morphisms over a base into a separated scheme are determined by their restriction along a
scheme-theoretically dominant morphism. Unlike the corresponding statement for topologically
dominant morphisms, this requires no reducedness hypothesis on the source. In particular, it
applies to flat models with a possibly nonreduced generic fibre.

The equalizer argument extends Mathlib's
`AlgebraicGeometry.ext_of_isDominant_of_isSeparated`, by Christian Merten and Andrew Yang:
schematic density makes the closed equalizer the entire source as a scheme, not just as a space.

The file also gives criteria for scheme-theoretic dominance. A morphism to an affine scheme is
scheme-theoretically dominant exactly when it is injective on global sections
(`AlgebraicGeometry.isSchemeTheoreticallyDominant_iff_appTop_injective`); in particular, `Spec` of
a ring homomorphism is scheme-theoretically dominant exactly when the homomorphism is injective
(`AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff`). A morphism is scheme-theoretically
dominant if its base change to each member of an open cover of the target is
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_openCover`), and a quasi-compact
scheme-theoretically dominant morphism stays so after corestriction along an open immersion
containing its image
(`AlgebraicGeometry.IsOpenImmersion.isSchemeTheoreticallyDominant_lift`). The scheme-theoretic
image of a scheme-theoretically dominant morphism is its whole target
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.isIso_imageι`). Two opens, one
scheme-theoretically dense in the other, have the same scheme-theoretic closure
(`AlgebraicGeometry.Scheme.Opens.ker_ι_eq_of_isSchemeTheoreticallyDominant`). The inclusion of a
dense open `V` of a reduced open `U` is scheme-theoretically dominant
(`AlgebraicGeometry.Opens.isSchemeTheoreticallyDominant_homOfLE`), and so is the inclusion of any
open containing the image of a scheme-theoretically dominant morphism
(`AlgebraicGeometry.Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset`).
A scheme-theoretically dominant morphism with reduced
source is dominant (`AlgebraicGeometry.IsSchemeTheoreticallyDominant.isDominant_of_isReduced`).
If `a : U ⟶ T` precomposed with
a scheme-theoretically dominant morphism factors through `b : A ⟶ T`, then the kernel of `b` lies
in that of `a` (`AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_comp_eq`).

An open `U` of a scheme is scheme-theoretically dense as soon as, at every point outside `U`, the
maximal ideal of the local ring contains a nonzerodivisor
(`AlgebraicGeometry.Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_exists_isSMulRegular`), with
no Noetherian or quasi-compactness hypothesis: restriction of functions from any open `V` to
`V ∩ U` is then injective
(`AlgebraicGeometry.Scheme.presheaf_map_injective_of_exists_isSMulRegular`). Hence two morphisms
into a separated scheme that agree on `U` are equal
(`AlgebraicGeometry.Scheme.Opens.ext_of_ι_comp_eq_of_exists_isSMulRegular`). This is the
injectivity half of Hartogs extension along a closed subset whose local rings have positive depth,
Česnavičius–Scholze, *Purity for flat cohomology*, Lemma 7.2.7 (a).

Taking the fibre product with a flat scheme preserves schematic dominance for quasi-compact
morphisms. The fibre product of two such morphisms is schematically dominant if the target of the
first and the source of the second are flat over the base
(`CategoryTheory.Over.Hom.isSchemeTheoreticallyDominant_tensorHom`).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

universe u

variable {W X Y S : Scheme.{u}}

/-- If a composite is scheme-theoretically dominant, so is its second factor. -/
theorem _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_comp
    (f : W ⟶ X) (g : X ⟶ Y) [IsSchemeTheoreticallyDominant (f ≫ g)] :
    IsSchemeTheoreticallyDominant g := by
  constructor
  exact eq_bot_iff.mpr ((Scheme.Hom.le_ker_comp f g).trans (f ≫ g).ker_eq_bot.le)

/-- A scheme-theoretically dominant morphism with reduced source is dominant. Mathlib has the
statement for a quasi-compact morphism with arbitrary source, as an instance. -/
theorem _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.isDominant_of_isReduced
    [IsReduced W] (f : W ⟶ X) [IsSchemeTheoreticallyDominant f] : IsDominant f := by
  let Z : TopologicalSpace.Closeds X := ⟨closure (Set.range f), isClosed_closure⟩
  have h : Scheme.IdealSheafData.vanishingIdeal Z = ⊥ :=
    eq_bot_iff.mpr ((Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f
      subset_closure).trans f.ker_eq_bot.le)
  have hZ : (Z : Set X) = Set.univ := by
    rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal, h, Scheme.IdealSheafData.support_bot,
      TopologicalSpace.Closeds.coe_top]
  exact ⟨dense_iff_closure_eq.mpr hZ⟩

/-- An open containing the image of a scheme-theoretically dominant morphism is scheme-theoretically
dense. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset
    {V : X.Opens} (f : W ⟶ X) [IsSchemeTheoreticallyDominant f] (h : Set.range f ⊆ V) :
    IsSchemeTheoreticallyDominant V.ι :=
  have h' : Set.range f ⊆ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  have : IsSchemeTheoreticallyDominant (IsOpenImmersion.lift V.ι f h' ≫ V.ι) := by
    rwa [IsOpenImmersion.lift_fac]
  .of_comp (IsOpenImmersion.lift V.ι f h') V.ι

/-- Precomposition with a scheme-theoretically dominant morphism does not change the kernel. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant
    (f : W ⟶ X) [IsSchemeTheoreticallyDominant f] (g : X ⟶ Y) : (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

/-- Opens `V ≤ V'` of a scheme with `V` scheme-theoretically dense in `V'` have the same
scheme-theoretic closure. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.ker_ι_eq_of_isSchemeTheoreticallyDominant
    {V V' : X.Opens} (h : V ≤ V') [IsSchemeTheoreticallyDominant (X.homOfLE h)] :
    V.ι.ker = V'.ι.ker := by
  rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant (X.homOfLE h) V'.ι, Scheme.homOfLE_ι]

/-- For a reduced open `U` and an open `V ⊆ U` dense in `U`, the inclusion of `V` into `U` is
scheme-theoretically dominant. -/
theorem _root_.AlgebraicGeometry.Opens.isSchemeTheoreticallyDominant_homOfLE {U V : X.Opens}
    [IsReduced U] (hV : (U : Set X) ⊆ closure V) (hVU : V ≤ U) :
    IsSchemeTheoreticallyDominant (X.homOfLE hVU) :=
  have := (Opens.isDominant_homOfLE_iff hVU).mpr hV
  IsSchemeTheoreticallyDominant.of_isDominant _

/-- For equal opens `U` and `V`, the inclusion of `U` into `V` is an isomorphism, hence
scheme-theoretically dominant. -/
theorem _root_.AlgebraicGeometry.Opens.isSchemeTheoreticallyDominant_homOfLE_of_eq {U V : X.Opens}
    (h : U = V) : IsSchemeTheoreticallyDominant (X.homOfLE h.le) := by
  rw [← X.isoOfEq_hom h]
  infer_instance

/-- If `a : X ⟶ T` precomposed with a scheme-theoretically dominant `i : W ⟶ X` factors as
`m ≫ b`, then `ker b ≤ ker a`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_comp_eq {T A : Scheme.{u}}
    (i : W ⟶ X) [IsSchemeTheoreticallyDominant i] (a : X ⟶ T) (m : W ⟶ A) (b : A ⟶ T)
    (h : i ≫ a = m ≫ b) : b.ker ≤ a.ker := by
  rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant i a, h]
  exact Scheme.Hom.le_ker_comp m b

/-- The scheme-theoretic image of a scheme-theoretically dominant morphism is the whole target. -/
instance _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.isIso_imageι (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] : IsIso f.imageι :=
  IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    ((Scheme.IdealSheafData.ker_subschemeι _).trans f.ker_eq_bot)

/-- Two morphisms into a separated scheme over a base agree if they agree after precomposition
with a scheme-theoretically dominant morphism. The source need not be reduced. -/
theorem ext_of_isSchemeTheoreticallyDominant
    (ι : W ⟶ X) [IsSchemeTheoreticallyDominant ι] {f g : X ⟶ Y}
    (s : Y ⟶ S) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (hι : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over S := Over.mk (f ≫ s)
  let Y' : Over S := Over.mk s
  let W' : Over S := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let ι' : W' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := inferInstanceAs (IsSeparated s)
  have hι' : ι' ≫ f' = ι' ≫ g' := by
    ext1
    simpa only [Over.comp_left, ι', f', g', Over.homMk_left] using hι
  -- `ι` factors through the closed equalizer, so the equalizer is scheme-theoretically dominant
  have : IsSchemeTheoreticallyDominant
      ((equalizer.lift ι' hι').left ≫ (equalizer.ι f' g').left) := by
    rw [← Over.comp_left, equalizer.lift_ι]
    simpa only [ι', Over.homMk_left]
  have := IsSchemeTheoreticallyDominant.of_comp (equalizer.lift ι' hι').left
    (equalizer.ι f' g').left
  have : IsIso (equalizer.ι f' g').left :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (equalizer.ι f' g').left.ker_eq_bot
  rw [← cancel_epi (equalizer.ι f' g').left]
  simpa only [Over.comp_left, f', g', Over.homMk_left] using
    congrArg Over.Hom.left (equalizer.condition f' g')

end TauCeti

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` to an affine scheme is scheme-theoretically dominant exactly when it
is injective on global sections. -/
theorem isSchemeTheoreticallyDominant_iff_appTop_injective (f : X ⟶ Y) [IsAffine Y] :
    IsSchemeTheoreticallyDominant f ↔ Function.Injective f.appTop := by
  -- an ideal sheaf on an affine scheme is trivial exactly when its ideal of global sections is
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_eq_bot_iff,
    RingHom.injective_iff_ker_eq_bot]

/-- `Spec` of a ring homomorphism `φ` is scheme-theoretically dominant exactly when `φ` is
injective. -/
@[simp]
theorem isSchemeTheoreticallyDominant_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsSchemeTheoreticallyDominant (Spec.map φ) ↔ Function.Injective φ.hom := by
  -- on global sections, `Spec.map φ` is `φ`, up to the isomorphisms `Scheme.ΓSpecIso`
  rw [isSchemeTheoreticallyDominant_iff_appTop_injective,
    RingHom.injective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine φ)]

/-- A morphism `f : X ⟶ Y` is scheme-theoretically dominant if its base change to each member of
an open cover of `Y` is scheme-theoretically dominant. -/
theorem IsSchemeTheoreticallyDominant.of_openCover {f : X ⟶ Y} (𝒰 : Y.OpenCover)
    (h : ∀ i, IsSchemeTheoreticallyDominant (𝒰.pullbackHom f i)) :
    IsSchemeTheoreticallyDominant f := by
  -- the kernels of the members of an open cover of `Y` have trivial intersection, so it suffices
  -- that each of them contains the kernel of `f`
  rw [isSchemeTheoreticallyDominant_iff, eq_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 Y)]
  refine (Scheme.Hom.le_ker_iff_of_openCover (𝟙 Y) _ 𝒰).2 fun i ↦ ?_
  -- the base change of `f` to a member of the cover has trivial kernel, so following it by the
  -- member gives a morphism with the kernel of the member, and this morphism factors through `f`
  rw [Category.comp_id, ← Scheme.IdealSheafData.map_bot (𝒰.f i), ← (h i).ker_eq_bot,
    Scheme.IdealSheafData.map_ker, 𝒰.pullbackHom_map]
  exact Scheme.Hom.le_ker_comp _ _

/-- A quasi-compact scheme-theoretically dominant morphism stays scheme-theoretically dominant
after corestriction along an open immersion containing its image. -/
instance IsOpenImmersion.isSchemeTheoreticallyDominant_lift {W V Z : Scheme.{u}} (v : V ⟶ Z)
    [IsOpenImmersion v] (u : W ⟶ Z) [IsSchemeTheoreticallyDominant u] [QuasiCompact u]
    (H : Set.range u ⊆ Set.range v) :
    IsSchemeTheoreticallyDominant (IsOpenImmersion.lift v u H) :=
  IsSchemeTheoreticallyDominant.of_isPullback (IsOpenImmersion.isPullback_lift_id u v H).flip

open IsLocalRing in
/-- The affine case of `Scheme.presheaf_map_injective_of_exists_isSMulRegular`. -/
private theorem IsAffineOpen.presheaf_map_injective_of_exists_isSMulRegular {V W : X.Opens}
    (hV : IsAffineOpen V) (hWV : W ≤ V)
    (h : ∀ x ∈ V, x ∉ W →
      ∃ m ∈ maximalIdeal (X.presheaf.stalk x), IsSMulRegular (X.presheaf.stalk x) m) :
    Function.Injective (X.presheaf.map (homOfLE hWV).op) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra hs0
  -- a minimal prime `p` over the annihilator `I` of `s` is a point `x` of `V` at which `s` has
  -- nonzero germ
  set I : Ideal Γ(X, V) := (Ideal.span {s}).annihilator
  have hI : I ≠ ⊤ := by
    rwa [Ne, Submodule.annihilator_eq_top_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hI
  have hpp := hp.1.1
  obtain ⟨x, hx⟩ : ∃ x : V, hV.primeIdealOf x = ⟨p, hpp⟩ := hV.isoSpec.hom.surjective _
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p := by
    have := hV.isLocalization_stalk x
    rwa [hx] at this
  have hgerm : algebraMap Γ(X, V) (X.presheaf.stalk (x : X)) s ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff (M := p.primeCompl)
      (S := X.presheaf.stalk (x : X)) s).mp h0
    exact t.property (hp.1.2 ((Submodule.mem_annihilator_span_singleton s (t : Γ(X, V))).mpr ht))
  -- the point lies outside `W`, since the germ of `s` vanishes on `W`
  have hxW : (x : X) ∉ W := fun hxW ↦ hgerm <| by
    rw [TopCat.Presheaf.stalk_open_algebraMap, ← X.presheaf.germ_res_apply (homOfLE hWV) _ hxW,
      hs, map_zero]
  obtain ⟨m, hm, hreg⟩ := h x x.property hxW
  -- `I` generates an ideal of the stalk whose radical is the maximal ideal, and it kills the
  -- germ of `s`; so a power of the nonzerodivisor `m` kills the germ, which forces it to vanish
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p,
    ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ p I hp] at hm
  obtain ⟨n, hn⟩ := hm
  have hle := (IsLocalization.map_annihilator_span_singleton p.primeCompl
    (X.presheaf.stalk (x : X)) s).le
  exact hgerm (IsSMulRegular.right_eq_zero_of_smul (hreg.pow n)
    ((Submodule.mem_annihilator_span_singleton _ _).mp (hle hn)))

open IsLocalRing in
/-- Restriction of functions from an open `V` to an open `W ⊆ V` is injective if at every point
of `V` outside `W` the maximal ideal of the local ring contains a nonzerodivisor. No Noetherian
hypothesis is needed; for a Noetherian local ring the condition says that its depth is
positive. -/
theorem Scheme.presheaf_map_injective_of_exists_isSMulRegular {V W : X.Opens} (hWV : W ≤ V)
    (h : ∀ x ∈ V, x ∉ W →
      ∃ m ∈ maximalIdeal (X.presheaf.stalk x), IsSMulRegular (X.presheaf.stalk x) m) :
    Function.Injective (X.presheaf.map (homOfLE hWV).op) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  -- a section is zero if it vanishes on each affine open `V'` of a basis covering `V`
  refine X.IsSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'V : V' ≤ V⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  refine ⟨V', hV'V, hxV', ?_⟩
  rw [map_zero]
  refine hV'.presheaf_map_injective_of_exists_isSMulRegular (inf_le_left : V' ⊓ W ≤ V')
    (fun z hz hzW ↦ h z (hV'V hz) fun hz' ↦ hzW ⟨hz, hz'⟩) ?_
  -- both restriction paths from `V` to `V' ⊓ W` are the same map
  simpa only [map_zero, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    using congr(X.presheaf.map (homOfLE (inf_le_right : V' ⊓ W ≤ W)).op $hs)

open IsLocalRing in
/-- **The complement of a closed subset of positive regular depth is scheme-theoretically
dense.** If at every point outside an open `U` of a scheme the maximal ideal of the local ring
contains a nonzerodivisor, the inclusion of `U` is scheme-theoretically dominant. No Noetherian
hypothesis is needed, and `U` need not be quasi-compact. -/
theorem Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_exists_isSMulRegular (U : X.Opens)
    (h : ∀ x ∉ U,
      ∃ m ∈ maximalIdeal (X.presheaf.stalk x), IsSMulRegular (X.presheaf.stalk x) m) :
    IsSchemeTheoreticallyDominant U.ι := by
  rw [isSchemeTheoreticallyDominant_iff]
  ext V : 2
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, ← le_bot_iff]
  -- on each affine open `V`, the inclusion of `U` restricts functions from `V` to `V ⊓ U`
  refine (U.ι.ideal_ker_le V).trans ?_
  exact ((RingHom.injective_iff_ker_eq_bot _).mp
    (Scheme.presheaf_map_injective_of_exists_isSMulRegular (U.ι.image_preimage_le V)
      fun x hxV hx ↦ h x fun hxU ↦ hx <| by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        exact ⟨hxU, hxV⟩)).le

open IsLocalRing in
/-- **Hartogs injectivity for separated targets.** Two morphisms from a scheme `X` to a scheme
separated over a base, which agree over the base, agree as soon as they agree on an open `U`
such that at every point outside `U` the maximal ideal of the local ring contains a
nonzerodivisor. In particular, taking the base to be `X`, an `X`-section of a separated
`X`-scheme is determined by its restriction to `U`. -/
theorem Scheme.Opens.ext_of_ι_comp_eq_of_exists_isSMulRegular {S : Scheme.{u}} (U : X.Opens)
    (h : ∀ x ∉ U,
      ∃ m ∈ maximalIdeal (X.presheaf.stalk x), IsSMulRegular (X.presheaf.stalk x) m)
    {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s] (hfg : f ≫ s = g ≫ s)
    (hU : U.ι ≫ f = U.ι ≫ g) : f = g :=
  have := U.isSchemeTheoreticallyDominant_ι_of_exists_isSMulRegular h
  TauCeti.ext_of_isSchemeTheoreticallyDominant U.ι s hfg hU

end AlgebraicGeometry

namespace CategoryTheory.Over.Hom

open MonoidalCategory

universe u

/-- Taking the fibre product on the right with a flat scheme preserves schematic dominance of a
quasi-compact morphism over the base. -/
theorem isSchemeTheoreticallyDominant_whiskerRight {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (Z : Over S) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [Flat Z.hom] : IsSchemeTheoreticallyDominant (f ▷ Z).left :=
  IsSchemeTheoreticallyDominant.of_isPullback (Over.isPullback_whiskerRight f Z)

/-- Taking the fibre product on the left with a flat scheme preserves schematic dominance of a
quasi-compact morphism over the base. -/
theorem isSchemeTheoreticallyDominant_whiskerLeft {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (Z : Over S) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [Flat Z.hom] : IsSchemeTheoreticallyDominant (Z ◁ f).left :=
  IsSchemeTheoreticallyDominant.of_isPullback (Over.isPullback_whiskerLeft Z f)

/-- The fibre product of two quasi-compact scheme-theoretically dominant morphisms is
scheme-theoretically dominant if the target of the first and the source of the second are flat
over the base. -/
theorem isSchemeTheoreticallyDominant_tensorHom {S : Scheme.{u}} {X Y X' Y' : Over S}
    (f : X ⟶ Y) (g : X' ⟶ Y') [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [IsSchemeTheoreticallyDominant g.left] [QuasiCompact g.left] [Flat X'.hom] [Flat Y.hom] :
    IsSchemeTheoreticallyDominant (f ⊗ₘ g).left := by
  have := f.isSchemeTheoreticallyDominant_whiskerRight X'
  have := g.isSchemeTheoreticallyDominant_whiskerLeft Y
  rw [tensorHom_def, Over.comp_left]
  infer_instance

end CategoryTheory.Over.Hom
