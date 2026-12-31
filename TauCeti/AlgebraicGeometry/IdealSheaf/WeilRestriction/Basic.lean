/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.RingTheory.FittingIdeal.Content
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange

/-!
# Weil restriction of a closed subscheme along an affine morphism

Let `g : Y ⟶ S` be affine. Suppose that, on each affine open `U` of `S`, the ring of sections
`Γ(Y, g⁻¹ U)` is projective over `Γ(S, U)`. For a closed subscheme `Z = V(I) ⊆ Y`, the locus
on which the base change of `Y` lies in `Z` is a closed subscheme of `S`. Its ideal sheaf is
`I.weilRestriction g`.

For an arbitrary morphism, the same ideal defines the scheme-theoretic closure of the functor.
The closure after base change lies in the pullback of the original closure. This inclusion can
be strict: for the empty closed subscheme of the fiber at two in `Spec ℤ`, the generic point
forces the closure to be all of `Spec ℤ`, while the closure over the fiber itself is empty.

Projective sections alone do not ensure representability. Remove the closed point from the
spectrum of the regular local ring `R = k[x,y]_(x,y)`. The restriction on sections is an isomorphism
on every affine open. Only the whole base contains the closed point, where Hartogs' lemma
applies ([Stacks, Tag 0BCS](https://stacks.math.columbia.edu/tag/0BCS)).
Every thickening defined by a power of the maximal ideal misses the punctured spectrum, so
a closed subscheme representing the empty-fiber condition would have ideal in every such power.
Their intersection is zero, yet the identity of the base has nonempty pullback.

For affine `g` with projective sections, the ideal over `U` is the content of `I(g⁻¹ U)`. Its
generators are `φ(x)` for all `Γ(S, U)`-linear functionals `φ` on `Γ(Y, g⁻¹ U)` and all sections
`x` of the ideal.
The construction allows arbitrary projective rank. A finite locally free morphism satisfies
the hypothesis by `AlgebraicGeometry.Scheme.Hom.projective_app`. In this case the construction
gives the incidence and subgroup loci of Katz and Mazur.

## Main definitions

* `weilRestriction` is the infimum of the kernels of all base maps whose pullback family
  factors through the given closed subscheme.
* `IsWeilRestriction` is the universal property of an ideal representing these base maps.

## Main results

* `isWeilRestriction_weilRestriction` proves representability for affine morphisms whose
  sections over affine opens are projective modules.
* `weilRestriction_ideal` computes the representing ideal on an affine open as the content
  of the given ideal of sections.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsWeilRestriction.comap` transports a representing
  closed subscheme through any base change, using only its universal property.
* `AlgebraicGeometry.Scheme.IdealSheafData.weilRestriction_le_ker_iff` gives the universal
  factorization property after arbitrary base change.
* `AlgebraicGeometry.Scheme.IdealSheafData.weilRestriction_comap_le_ker_iff` applies it to a
  family mapping to another scheme.
* `AlgebraicGeometry.Scheme.IdealSheafData.weilRestriction_comap` identifies the inverse image
  ideal with the Weil restriction along the base-changed morphism for every base change.

## References

* S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §7.6, for Weil restriction.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, §1.6, where closed conditions on finite locally free families cut out the scheme of
  `A`-structures.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

variable {Y S : Scheme.{u}} (g : Y ⟶ S)

namespace Scheme.IdealSheafData

/-- The ideal of the scheme-theoretic closure of the Weil restriction of `V(I)`. It is the
intersection of the kernels of the maps `t : T ⟶ S` for which `T ×_S Y ⟶ Y` factors through
`V(I)`. When this condition is represented by a closed subscheme, this is its defining ideal. -/
noncomputable def weilRestriction (I : Y.IdealSheafData) : S.IdealSheafData :=
  sInf {J | ∃ (T : Scheme.{u}) (t : T ⟶ S), I ≤ (pullback.snd t g).ker ∧ t.ker = J}

/-- The restriction ideal is the intersection of kernels of all admissible test maps. -/
theorem weilRestriction_def (I : Y.IdealSheafData) :
    I.weilRestriction g =
      sInf {J | ∃ (T : Scheme.{u}) (t : T ⟶ S), I ≤ (pullback.snd t g).ker ∧ t.ker = J} := by
  rfl

/-- An admissible test map kills the restriction ideal. -/
theorem weilRestriction_le_ker_of_le (I : Y.IdealSheafData) {T : Scheme.{u}} (t : T ⟶ S)
    (ht : I ≤ (pullback.snd t g).ker) : I.weilRestriction g ≤ t.ker := by
  rw [weilRestriction_def]
  exact sInf_le ⟨T, t, ht, rfl⟩

/-- An ideal lies in the restriction ideal exactly when every admissible test map kills it. -/
theorem le_weilRestriction_iff (K : S.IdealSheafData) (I : Y.IdealSheafData) :
    K ≤ I.weilRestriction g ↔
      ∀ (T : Scheme.{u}) (t : T ⟶ S), I ≤ (pullback.snd t g).ker → K ≤ t.ker := by
  refine ⟨fun h _ t ht ↦ h.trans (weilRestriction_le_ker_of_le g I t ht), fun h ↦ ?_⟩
  rw [weilRestriction_def]
  apply le_sInf
  rintro _ ⟨T, t, ht, rfl⟩
  exact h T t ht

/-- After any base change, the closure of the restricted functor lies in the inverse image
of the original closure. -/
theorem comap_weilRestriction_le (I : Y.IdealSheafData) {T : Scheme.{u}} (t : T ⟶ S) :
    (I.weilRestriction g).comap t ≤
      (I.comap (pullback.snd t g)).weilRestriction (pullback.fst t g) := by
  apply (le_weilRestriction_iff _ _ _).mpr
  intro U s hs
  rw [← le_map_iff_comap_le, map_ker] at hs ⊢
  apply weilRestriction_le_ker_of_le
  rwa [← pullbackRightPullbackFstIso_hom_snd, Scheme.Hom.ker_comp_of_isIso] at hs

/-- The closed subscheme defined by `J` represents the Weil restriction of `V(I)` along `g`
when a morphism factors through `V(J)` precisely if its base change factors through `V(I)`. -/
structure IsWeilRestriction (J : S.IdealSheafData) (g : Y ⟶ S) (I : Y.IdealSheafData) : Prop where
  /-- A test map factors through the base ideal exactly when its pullback kills `I`. -/
  le_ker_iff {T : Scheme.{u}} (t : T ⟶ S) : J ≤ t.ker ↔ I ≤ (pullback.snd t g).ker

variable {g} in
/-- Any ideal representing the Weil restriction is its defining ideal. This criterion also
applies when representability is known by base change. -/
theorem IsWeilRestriction.weilRestriction_eq {I : Y.IdealSheafData} {J : S.IdealSheafData}
    (h : J.IsWeilRestriction g I) :
    I.weilRestriction g = J := by
  apply le_antisymm
  · refine le_trans ?_ (ker_subschemeι J).le
    exact weilRestriction_le_ker_of_le g I _ ((h.le_ker_iff _).mp (ker_subschemeι J).ge)
  · exact (le_weilRestriction_iff g J I).mpr fun _ t ↦ (h.le_ker_iff t).mpr

variable {g} in
/-- The factorization test of a represented Weil restriction may use any pullback square. -/
theorem IsWeilRestriction.le_ker_iff_of_isPullback {I : Y.IdealSheafData} {J : S.IdealSheafData}
    (h : J.IsWeilRestriction g I) {S' Y' : Scheme.{u}} {f : S' ⟶ S} {g' : Y' ⟶ S'} {gY : Y' ⟶ Y}
    (H : IsPullback g' gY f g) : J ≤ f.ker ↔ I ≤ gY.ker := by
  rw [h.le_ker_iff, ← H.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]

variable {g} in
/-- A Weil restriction represented after base change by `f` tests a map `t` by pulling
back the original family along `t ≫ f`. This does not require representability along `g`. -/
theorem IsWeilRestriction.le_ker_iff_comp {I : Y.IdealSheafData} {V : Scheme.{u}} {f : V ⟶ S}
    {J : V.IdealSheafData} (h : J.IsWeilRestriction (pullback.fst f g)
      (I.comap (pullback.snd f g))) {T : Scheme.{u}} (t : T ⟶ V) :
    J ≤ t.ker ↔ I ≤ (pullback.snd (t ≫ f) g).ker := by
  rw [h.le_ker_iff, ← le_map_iff_comap_le, map_ker, ← pullbackRightPullbackFstIso_hom_snd,
    Scheme.Hom.ker_comp_of_isIso]

variable {g} in
/-- A represented Weil restriction tests a family's factorization in any pullback square. -/
theorem IsWeilRestriction.comap_le_ker_iff_of_isPullback {X : Scheme.{u}}
    {I : X.IdealSheafData} {J : S.IdealSheafData} {k : Y ⟶ X}
    (h : J.IsWeilRestriction g (I.comap k)) {S' Y' X' : Scheme.{u}}
    {f : S' ⟶ S} {g' : Y' ⟶ S'} {gY : Y' ⟶ Y} (H : IsPullback g' gY f g)
    {k' : Y' ⟶ X'} {gX : X' ⟶ X} (w : k' ≫ gX = gY ≫ k) :
    J ≤ f.ker ↔ I.comap gX ≤ k'.ker := by
  rw [h.le_ker_iff_of_isPullback H, ← le_map_iff_comap_le, map_ker, ← w,
    ← map_ker, le_map_iff_comap_le]

variable {g} in
/-- The family above the representing closed subscheme lies in the prescribed closed locus. -/
theorem IsWeilRestriction.le_ker_pullback_snd_subschemeι {I : Y.IdealSheafData}
    {J : S.IdealSheafData} (h : J.IsWeilRestriction g I) :
    I ≤ (pullback.snd J.subschemeι g).ker :=
  (h.le_ker_iff _).mp (ker_subschemeι _).ge

variable {g} in
/-- A represented Weil restriction stays represented in any pullback square. -/
theorem IsWeilRestriction.comap_of_isPullback {I : Y.IdealSheafData} {J : S.IdealSheafData}
    (h : J.IsWeilRestriction g I) {S' Y' : Scheme.{u}} {f : S' ⟶ S} {g' : Y' ⟶ S'} {gY : Y' ⟶ Y}
    (H : IsPullback g' gY f g) : (J.comap f).IsWeilRestriction g' (I.comap gY) := by
  constructor
  intro T t
  rw [← le_map_iff_comap_le, map_ker, h.le_ker_iff_of_isPullback
    (((IsPullback.of_hasPullback t g').flip.paste_horiz H.flip).flip),
    ← le_map_iff_comap_le, map_ker]

variable {g} in
/-- A closed subscheme representing the Weil restriction stays so after any base change. -/
theorem IsWeilRestriction.comap {I : Y.IdealSheafData} {J : S.IdealSheafData}
    (h : J.IsWeilRestriction g I) {T : Scheme.{u}} (t : T ⟶ S) :
    (J.comap t).IsWeilRestriction (pullback.fst t g) (I.comap (pullback.snd t g)) :=
  h.comap_of_isPullback (IsPullback.of_hasPullback t g)

/-- The Weil restriction is monotone in its defining ideal. -/
theorem weilRestriction_mono : Monotone (weilRestriction g) := by
  intro I J h
  apply sInf_le_sInf
  rintro _ ⟨T, t, ht, rfl⟩
  exact ⟨T, t, h.trans ht, rfl⟩

/-- The Weil restriction of `Y` itself is `S`. -/
@[simp] theorem weilRestriction_bot : (⊥ : Y.IdealSheafData).weilRestriction g = ⊥ :=
  IsWeilRestriction.weilRestriction_eq ⟨fun _ ↦ by simp⟩

variable [IsAffineHom g] (hg : ∀ U : S.affineOpens,
  letI := (g.app U).hom.toAlgebra
  Module.Projective Γ(S, U) Γ(Y, g ⁻¹ᵁ U))

/-- The Weil restriction of the closed subscheme defined by `I` along an affine morphism
whose modules of sections on affine opens of the base are projective. Its ideal on an affine
open `U` is the ideal of coefficients of `I(g⁻¹ U)` in `Γ(S, U)`. -/
private noncomputable def coefficientIdealSheaf (I : Y.IdealSheafData) : S.IdealSheafData where
  ideal U := letI := (g.app U).hom.toAlgebra
    ((I.ideal ⟨g ⁻¹ᵁ U, U.property.preimage g⟩).restrictScalars Γ(S, U)).minorsIdeal 1
  map_ideal_basicOpen U f := by
    have hle : g ⁻¹ᵁ S.basicOpen f ≤ g ⁻¹ᵁ U.val := g.preimage_mono (S.basicOpen_le f)
    -- `Γ(Y, g⁻¹ D(f))` is the pushout of `Γ(S, D(f))` and `Γ(Y, g⁻¹ U)` over `Γ(S, U)`
    have hpush := g.isPushout_app_restrict U.property (S.affineBasicOpen f).property
      (S.basicOpen_le f)
    algebraize [(g.app U).hom, (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom,
      (g.app (S.basicOpen f)).hom, (Y.presheaf.map (homOfLE hle).op).hom,
      (Y.presheaf.map (homOfLE hle).op).hom.comp (g.app U).hom]
    have : IsScalarTower Γ(S, U) Γ(S, S.basicOpen f) Γ(Y, g ⁻¹ᵁ S.basicOpen f) :=
      .of_algebraMap_eq' congr($(g.naturality (homOfLE (S.basicOpen_le f)).op).hom).symm
    have : Algebra.IsPushout Γ(S, U) Γ(S, S.basicOpen f) Γ(Y, g ⁻¹ᵁ U)
        Γ(Y, g ⁻¹ᵁ S.basicOpen f) :=
      CommRingCat.isPushout_iff_isPushout.mp hpush
    have := hg U
    have key := Ideal.minorsIdeal_one_restrictScalars_map (A := Γ(S, U))
      (A' := Γ(S, S.basicOpen f)) (B' := Γ(Y, g ⁻¹ᵁ S.basicOpen f))
      (I.ideal ⟨g ⁻¹ᵁ U, U.property.preimage g⟩)
    simp only [RingHom.algebraMap_toAlgebra] at key
    have hI := I.map_ideal (U := ⟨g ⁻¹ᵁ S.basicOpen f, (S.affineBasicOpen f).property.preimage g⟩)
      (V := ⟨g ⁻¹ᵁ U, U.property.preimage g⟩) hle
    dsimp only at hI
    -- `rw [hI] at key` fails to find the coerced affine opens; transport along `hI` instead
    exact key.symm.trans
      (congrArg (fun J ↦ (Submodule.restrictScalars Γ(S, S.basicOpen f) J).minorsIdeal 1) hI)

/-- On affine opens of the base, the Weil restriction is defined by the content
(the ideal of `1 × 1` minors) of the inverse-image ideal. -/
private theorem coefficientIdealSheaf_ideal (I : Y.IdealSheafData) (U : S.affineOpens) :
    (coefficientIdealSheaf g hg I).ideal U = letI := (g.app U).hom.toAlgebra
      ((I.ideal ⟨g ⁻¹ᵁ U, U.property.preimage g⟩).restrictScalars Γ(S, U)).minorsIdeal 1 :=
  (rfl)

variable {g} in
/-- For affine opens `V ⊆ T` and `U ⊆ S` with `t(V) ⊆ U`, the coefficients of `I(g⁻¹ U)`
vanish on `V` exactly when the base-changed ideal vanishes on the corresponding pullback open. -/
private theorem coefficientIdealSheaf_ideal_le_ker_iff (I : Y.IdealSheafData) {T : Scheme.{u}}
    (t : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens) (hV : V.val ≤ t ⁻¹ᵁ U) :
    (coefficientIdealSheaf g hg I).ideal U ≤ RingHom.ker (t.appLE U V hV).hom ↔
      I.ideal ⟨g ⁻¹ᵁ U, U.property.preimage g⟩ ≤ RingHom.ker ((pullback.snd t g).appLE (g ⁻¹ᵁ U)
        (pullback.snd t g ⁻¹ᵁ g ⁻¹ᵁ U ⊓ pullback.fst t g ⁻¹ᵁ V) inf_le_left).hom := by
  set P := pullback.snd t g ⁻¹ᵁ g ⁻¹ᵁ U ⊓ pullback.fst t g ⁻¹ᵁ V
  -- the sections of `T ×_S Y` over `P` are the pushout of `Γ(T, V)` and `Γ(Y, g⁻¹ U)`
  have hpush : IsPushout (g.app U) (t.appLE U V hV)
      ((pullback.snd t g).appLE (g ⁻¹ᵁ U) P inf_le_left)
      ((pullback.fst t g).appLE V P inf_le_right) := by
    have := isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback t g).flip hV le_rfl
      rfl U.property V.property (U.property.preimage g)
    rwa [isIso_pushoutSection_iff, Scheme.Hom.appLE_eq_app] at this
  algebraize [(g.app U).hom, (t.appLE U V hV).hom,
    ((pullback.snd t g).appLE (g ⁻¹ᵁ U) P inf_le_left).hom,
    ((pullback.fst t g).appLE V P inf_le_right).hom,
    ((pullback.fst t g).appLE V P inf_le_right).hom.comp (t.appLE U V hV).hom]
  have : IsScalarTower Γ(S, U) Γ(Y, g ⁻¹ᵁ U) Γ(pullback t g, P) :=
    .of_algebraMap_eq' congr($(hpush.w).hom).symm
  have h : Algebra.IsPushout Γ(S, U) Γ(T, V) Γ(Y, g ⁻¹ᵁ U) Γ(pullback t g, P) :=
    ((CommRingCat.isPushout_iff_isPushout).1 hpush).symm
  have := hg U
  rw [coefficientIdealSheaf_ideal, ← RingHom.algebraMap_toAlgebra (t.appLE U V hV).hom,
    IsBaseChange.minorsIdeal_one_le_ker_iff h.out]
  simp [IsMemLE.le_iff_mem_imp_mem, RingHom.algebraMap_toAlgebra]
  -- the two sides agree after unfolding `P`
  rfl

/-- A morphism `t : T ⟶ S` whose kernel contains the Weil restriction of `I` kills `I` after base
change along `g`. -/
private theorem le_ker_snd_of_coefficientIdealSheaf_le_ker (I : Y.IdealSheafData) {T : Scheme.{u}}
    (t : T ⟶ S) (h : coefficientIdealSheaf g hg I ≤ t.ker) : I ≤ (pullback.snd t g).ker := by
  refine I.le_ker_of_forall_exists _ fun p ↦ ?_
  -- near `p`, choose affine opens `US ⊆ S` and `UT ⊆ t⁻¹ US`
  obtain ⟨US, hUS, hpUS, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := g (pullback.snd t g p)) (U := ⊤) (TopologicalSpace.Opens.mem_top _)
  have htp : t (pullback.fst t g p) = g (pullback.snd t g p) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨UT, hUT, hpUT, hUTle⟩ := exists_isAffineOpen_mem_and_subset
    (x := pullback.fst t g p) (U := t ⁻¹ᵁ US) (t.mem_preimage.2 (htp ▸ hpUS))
  have hUTle' : UT ≤ t ⁻¹ᵁ US := SetLike.coe_subset_coe.1 hUTle
  -- over `UT`, the content of `I(g⁻¹ US)` vanishes, so `I(g⁻¹ US)` vanishes on `T ×_S Y`
  exact ⟨⟨g ⁻¹ᵁ US, hUS.preimage g⟩, _, inf_le_left,
    TopologicalSpace.Opens.mem_inf.2 ⟨(pullback.snd t g).mem_preimage.2 (g.mem_preimage.2 hpUS),
      (pullback.fst t g).mem_preimage.2 hpUT⟩,
    (coefficientIdealSheaf_ideal_le_ker_iff hg I t ⟨US, hUS⟩ ⟨UT, hUT⟩ hUTle').1
      ((coefficientIdealSheaf g hg I).ideal_le_ker_appLE h ⟨US, hUS⟩ hUTle')⟩

/-- The converse: if `I` vanishes after base change along `g`, the Weil restriction of `I`
vanishes on `T`. -/
private theorem coefficientIdealSheaf_le_ker_of_le_ker_snd (I : Y.IdealSheafData) {T : Scheme.{u}}
    (t : T ⟶ S) (h : I ≤ (pullback.snd t g).ker) : coefficientIdealSheaf g hg I ≤ t.ker :=
  (coefficientIdealSheaf g hg I).le_ker_iff t |>.2 fun U UT hUTle _ ha ↦
    (coefficientIdealSheaf_ideal_le_ker_iff hg I t U UT hUTle).2
      (I.ideal_le_ker_appLE h ⟨g ⁻¹ᵁ U, U.property.preimage g⟩ inf_le_left) ha

private theorem isWeilRestriction_coefficientIdealSheaf (I : Y.IdealSheafData) :
    (coefficientIdealSheaf g hg I).IsWeilRestriction g I := by
  constructor
  intro T t
  exact ⟨le_ker_snd_of_coefficientIdealSheaf_le_ker g hg I t,
    coefficientIdealSheaf_le_ker_of_le_ker_snd g hg I t⟩

include hg

/-- For an affine morphism with projective sections over every affine open of the base, the
restriction ideal on each such open is generated by the coefficients of the inverse-image ideal. -/
theorem weilRestriction_ideal (I : Y.IdealSheafData) (U : S.affineOpens) :
    (I.weilRestriction g).ideal U = letI := (g.app U).hom.toAlgebra
      ((I.ideal ⟨g ⁻¹ᵁ U, U.property.preimage g⟩).restrictScalars Γ(S, U)).minorsIdeal 1 := by
  rw [(isWeilRestriction_coefficientIdealSheaf g hg I).weilRestriction_eq,
    coefficientIdealSheaf_ideal]

/-- For an affine morphism with projective sections over every affine open of the base, the
restriction ideal represents the Weil restriction of the closed subscheme `V(I)`. -/
theorem isWeilRestriction_weilRestriction (I : Y.IdealSheafData) :
    (I.weilRestriction g).IsWeilRestriction g I := by
  rw [(isWeilRestriction_coefficientIdealSheaf g hg I).weilRestriction_eq]
  exact isWeilRestriction_coefficientIdealSheaf g hg I

/-- A map `T ⟶ S` factors through the Weil restriction of `V(I)` exactly when
`T ×_S Y ⟶ Y` factors through `V(I)`. -/
theorem weilRestriction_le_ker_iff (I : Y.IdealSheafData) {T : Scheme.{u}} (t : T ⟶ S) :
    I.weilRestriction g ≤ t.ker ↔ I ≤ (pullback.snd t g).ker :=
  (isWeilRestriction_weilRestriction g hg I).le_ker_iff t

variable {g} in
/-- The factorization criterion for the Weil restriction holds for any pullback square. -/
theorem weilRestriction_le_ker_iff_of_isPullback (I : Y.IdealSheafData)
    {S' Y' : Scheme.{u}} {f : S' ⟶ S} {g' : Y' ⟶ S'} {gY : Y' ⟶ Y}
    (h : IsPullback g' gY f g) :
    I.weilRestriction g ≤ f.ker ↔ I ≤ gY.ker :=
  (isWeilRestriction_weilRestriction g hg I).le_ker_iff_of_isPullback h

variable {g} in
/-- For a family `k : Y ⟶ X`, the Weil restriction of `V(J.comap k)` cuts out the locus
where the base-changed family factors through the base change of `V(J)`. -/
theorem weilRestriction_comap_le_ker_iff {X : Scheme.{u}} (J : X.IdealSheafData)
    (k : Y ⟶ X) {S' Y' X' : Scheme.{u}} {f : S' ⟶ S} {g' : Y' ⟶ S'} {gY : Y' ⟶ Y}
    (h : IsPullback g' gY f g) {k' : Y' ⟶ X'} {gX : X' ⟶ X} (w : k' ≫ gX = gY ≫ k) :
    (J.comap k).weilRestriction g ≤ f.ker ↔ J.comap gX ≤ k'.ker :=
  (isWeilRestriction_weilRestriction g hg _).comap_le_ker_iff_of_isPullback h w

/-- Over the closed subscheme of `I.weilRestriction g`, the base change of `Y` lies in the closed
subscheme `V(I)`: the universal family of the Weil restriction. -/
theorem le_ker_pullback_snd_subschemeι_weilRestriction (I : Y.IdealSheafData) :
    I ≤ (pullback.snd (I.weilRestriction g).subschemeι g).ker :=
  (isWeilRestriction_weilRestriction g hg I).le_ker_pullback_snd_subschemeι

/-- Weil restriction of a closed subscheme commutes with arbitrary base change. Projectivity
of sections is needed only for the original morphism `g`. -/
theorem weilRestriction_comap (I : Y.IdealSheafData) {T : Scheme.{u}} (t : T ⟶ S) :
    (I.comap (pullback.snd t g)).weilRestriction (pullback.fst t g) =
      (I.weilRestriction g).comap t :=
  ((isWeilRestriction_weilRestriction g hg I).comap t).weilRestriction_eq

end Scheme.IdealSheafData

end AlgebraicGeometry
