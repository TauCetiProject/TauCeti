/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# Local rings on the spectrum of a stalk

The canonical map `Spec 𝒪_{X,x} ⟶ X` identifies local rings at corresponding points.
Consequently the height of a prime of `𝒪_{X,x}` is the local dimension at its image in `X`, and
so the codimension of that image (`Scheme.coheight_fromSpecStalk`).
Together with `Scheme.range_fromSpecStalk`, this identifies the primes of height `c` of a stalk
with the generizations of codimension `c` of its point (`Scheme.bijOn_fromSpecStalk`). The case
`c = 1` is needed to pass between local algebra and pointwise ramification conditions. Since its
stalk maps are isomorphisms, the canonical map is flat (`Scheme.flat_fromSpecStalk`), so the base
change of a reduced scheme along it is reduced (`Scheme.isReduced_pullback_fromSpecStalk`). A point
of `X` with values in a local ring whose closed point specialises to `x` factors through
`Spec 𝒪_{X,x}` (`Scheme.SpecMap_stalkSpecializes_stalkClosedPointTo_fromSpecStalk`). It also
factors through every open immersion whose image contains the image of its closed point
(`Scheme.range_subset_range_of_closedPoint_mem`), hence through one of any two open immersions which
cover `X` (`Scheme.exists_comp_eq_or_exists_comp_eq_of_opensRange_sup_eq_top`).

The local-ring comparison uses Mathlib's
`isIso_specMap_stalkMap_localization` on an affine neighbourhood.

Pulling sections back along `Spec 𝒪_{Y,y} ⟶ Y` takes germs at `y`
(`Scheme.Hom.fromSpecStalk_comp_appLE`). Hence if a morphism `f` is constant on the generizations
of `y`, the germ at `y` of the pullback of a section vanishing at `f y` is nilpotent
(`Scheme.Hom.isNilpotent_germ_app`).

For an affine chart `Spec B ⟶ Z` over `Spec 𝒪_{Y,y}`, the stalk algebra map through `Z`
agrees with the base map into `B` followed by localization at the chart point
(`Scheme.Hom.algebraMap_stalkAlgebraOfApplyEq_comp_apply_eq_toStalk_algebraMap`).

Base change to the spectrum of a stalk leaves any scheme mapping into the generizations of
that point isomorphic to the original scheme. This uses the localization comparison in
`QPainleve/AlgebraicGeometry/Scheme/Stalk.lean` of
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
A morphism closed on underlying spaces is an isomorphism if its base change to the spectrum of every
stalk of its target is an isomorphism.

If the set of generizations of `x` is open, `Spec 𝒪_{X,x} ⟶ X` is an open immersion
(`Scheme.isOpenImmersion_fromSpecStalk`). In particular a scheme with the discrete topology is the
disjoint union of the spectra of its local rings
(`Scheme.nonempty_isColimit_cofanMk_fromSpecStalk`). These have Krull dimension zero, as do the
local rings of every scheme all of whose points are closed (`Scheme.krullDimLE_zero_stalk`).

When `X` is irreducible, the spectrum `Spec 𝒪_{X,x}` of every stalk is irreducible
(`AlgebraicGeometry.Scheme.irreducibleSpace_spec_stalk`), and `Spec 𝒪_{X,x} ⟶ X` is dominant
(`AlgebraicGeometry.Scheme.isDominant_fromSpecStalk`) and induces an isomorphism on generic
stalks (`AlgebraicGeometry.Scheme.isIso_functionFieldMap_fromSpecStalk`).

In a cartesian square `IsPullback g p q (S.fromSpecStalk s)`, the morphism `g` identifies the
points over the closed point of `Spec 𝒪_{S,s}` with the points over `s`
(`CategoryTheory.IsPullback.apply_apply_eq_of_fromSpecStalk`,
`CategoryTheory.IsPullback.exists_apply_eq_of_fromSpecStalk`), and when `s` is closed, closed
points among them with closed points
(`CategoryTheory.IsPullback.isClosed_singleton_apply_iff_of_fromSpecStalk`).
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The spectrum of a stalk has the same local rings as the ambient scheme at corresponding
points. No Noetherianity hypothesis is needed. -/
instance isIso_stalkMap_fromSpecStalk (X : Scheme.{u}) (x : X)
    (q : Spec (X.presheaf.stalk x)) : IsIso ((X.fromSpecStalk x).stalkMap q) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  let p := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let e := IsLocalization.algEquiv p.primeCompl (Localization p.primeCompl)
    (X.presheaf.stalk x)
  have hg : X.presheaf.germ U x hxU =
      CommRingCat.ofHom (algebraMap Γ(X, U) (Localization p.primeCompl)) ≫
        e.toRingEquiv.toCommRingCatIso.hom := by
    ext r
    exact (e.commutes r).symm
  have heq : X.fromSpecStalk x = Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec :=
    (hU.fromSpecStalk_eq_fromSpecStalk hxU).symm
  rw [heq, hg, Spec.map_comp, Scheme.Hom.stalkMap_comp]
  have hloc : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, U) (Localization p.primeCompl)))).stalkMap
        (Spec.map e.toRingEquiv.toCommRingCatIso.hom q)) :=
    isIso_specMap_stalkMap_localization _ _ _
  rw [Scheme.Hom.stalkMap_comp]
  apply IsIso.comp_isIso'
  · -- The composition step unfolds stalk-map wrappers; instance search needs the
    -- scheme-level form to recognize the open immersion `hU.fromSpec`.
    exact inferInstanceAs (IsIso (hU.fromSpec.stalkMap _))
  · exact IsIso.comp_isIso' hloc inferInstance

/-- The height of a prime in a stalk equals the local dimension of its image in the scheme. -/
theorem height_eq_ringKrullDim_fromSpecStalk (X : Scheme.{u}) (x : X)
    (q : Spec (X.presheaf.stalk x)) :
    (q.asIdeal.height : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk (X.fromSpecStalk x q)) := by
  rw [idealHeight_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso ((X.fromSpecStalk x).stalkMap q)).commRingCatIsoToRingEquiv).symm

/-- If the generizations of `x` form an open set, then `Spec 𝒪_{X,x} ⟶ X` is an open immersion,
with image that set (`Scheme.range_fromSpecStalk`). -/
theorem isOpenImmersion_fromSpecStalk {X : Scheme.{u}} {x : X} (hx : IsOpen {y | y ⤳ x}) :
    IsOpenImmersion (X.fromSpecStalk x) :=
  .of_isIso_stalkMap _ ⟨(X.fromSpecStalk x).isEmbedding, by rwa [range_fromSpecStalk]⟩

/-- A scheme with the discrete topology is the disjoint union of the spectra of its local rings. -/
theorem nonempty_isColimit_cofanMk_fromSpecStalk (X : Scheme.{u}) [DiscreteTopology X] :
    Nonempty (IsColimit (Cofan.mk X X.fromSpecStalk)) := by
  have (x : X) : IsOpenImmersion (X.fromSpecStalk x) :=
    isOpenImmersion_fromSpecStalk (isOpen_discrete _)
  have hr (x : X) : ((X.fromSpecStalk x).opensRange : Set X) = {x} := by
    simp [range_fromSpecStalk]
  refine nonempty_isColimit_cofanMk_of _ (eq_top_iff.2 fun x _ ↦ ?_) fun x y hxy ↦ ?_
  · exact Opens.mem_iSup.2 ⟨x, by simp [← SetLike.mem_coe, hr]⟩
  · simpa [Function.onFun, ← Opens.coe_disjoint, hr] using hxy

/-- The local rings of a scheme all of whose points are closed, for instance of a scheme with the
discrete topology, have Krull dimension zero. -/
instance krullDimLE_zero_stalk (X : Scheme.{u}) [T1Space X] (x : X) :
    Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
  krullDimLE_of_coheight_le
    (Order.coheight_eq_zero.2 fun _ hy ↦ (le_iff_specializes.1 hy).eq.le).le

/-- The codimension in `X` of the image of a point of `Spec 𝒪_{X,x}` is the height of the
corresponding prime. -/
theorem coheight_fromSpecStalk (X : Scheme.{u}) (x : X) (q : Spec (X.presheaf.stalk x)) :
    Order.coheight (X.fromSpecStalk x q) = q.asIdeal.height := by
  have h := X.height_eq_ringKrullDim_fromSpecStalk x q
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h.symm

/-- The primes of height `c` of `𝒪_{X,x}` are the points of codimension `c` of `X` specializing
to `x`. -/
theorem bijOn_fromSpecStalk (X : Scheme.{u}) (x : X) (c : ℕ∞) :
    Set.BijOn (X.fromSpecStalk x) {q | q.asIdeal.height = c}
      {y | Order.coheight y = c ∧ y ⤳ x} := by
  refine ⟨fun q hq ↦ ⟨(X.coheight_fromSpecStalk x q).trans hq, range_fromSpecStalk.subset ⟨q, rfl⟩⟩,
    (X.fromSpecStalk x).isEmbedding.injective.injOn, fun y ⟨hy, hyx⟩ ↦ ?_⟩
  obtain ⟨q, rfl⟩ := range_fromSpecStalk.superset hyx
  exact ⟨q, (X.coheight_fromSpecStalk x q).symm.trans hy, rfl⟩

/-- The canonical morphism from the spectrum of a stalk is flat. -/
instance flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) :=
  Flat.of_stalkMap _ fun q ↦
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso ((X.fromSpecStalk x).stalkMap q))

/-- The base change of a reduced scheme to the spectrum of a stalk of the base is reduced. -/
theorem isReduced_pullback_fromSpecStalk {A S : Scheme.{u}} [IsReduced A] (z : A ⟶ S) (s : S) :
    IsReduced (pullback z (S.fromSpecStalk s)) :=
  (pullback.fst z (S.fromSpecStalk s)).isReduced_of_flat_of_surjectiveOnStalks

/-- A point `f` of `S` with values in a local ring whose closed point specialises to `x` factors
through the spectrum of the stalk at `x`. -/
theorem SpecMap_stalkSpecializes_stalkClosedPointTo_fromSpecStalk {S : Scheme.{u}}
    {R : CommRingCat.{u}} [IsLocalRing R] (f : Spec R ⟶ S) {x : S}
    (h : f (IsLocalRing.closedPoint R) ⤳ x) :
    Spec.map (S.presheaf.stalkSpecializes h ≫ stalkClosedPointTo f) ≫ S.fromSpecStalk x = f := by
  rw [Spec.map_comp, Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk,
    Spec_stalkClosedPointTo_fromSpecStalk]

/-- A point `f` of `S` with values in a local ring lands in the image of an open immersion `i` as
soon as its closed point does, so that `f` factors through `i` by `IsOpenImmersion.lift`. -/
theorem range_subset_range_of_closedPoint_mem {S U : Scheme.{u}} {R : CommRingCat.{u}}
    [IsLocalRing R] (f : Spec R ⟶ S) (i : U ⟶ S) [IsOpenImmersion i]
    (h : f (IsLocalRing.closedPoint R) ∈ Set.range i) : Set.range f ⊆ Set.range i := by
  rw [← i.coe_opensRange] at h ⊢
  rintro _ ⟨s, rfl⟩
  exact f.mem_preimage.mp ((preimage_eq_top_of_closedPoint_mem f h).ge trivial)

/-- If two open immersions `i` and `j` cover `S`, then every point `f` of `S` with values in a local
ring, for instance in a field, factors through `i` or through `j`. -/
theorem exists_comp_eq_or_exists_comp_eq_of_opensRange_sup_eq_top {S U V : Scheme.{u}}
    {R : CommRingCat.{u}} [IsLocalRing R] (f : Spec R ⟶ S) (i : U ⟶ S) (j : V ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : i.opensRange ⊔ j.opensRange = ⊤) :
    (∃ f' : Spec R ⟶ U, f' ≫ i = f) ∨ ∃ f' : Spec R ⟶ V, f' ≫ j = f := by
  have hf : f (IsLocalRing.closedPoint R) ∈ i.opensRange ⊔ j.opensRange := h ▸ Opens.mem_top _
  exact hf.imp
    (fun hi ↦ ⟨IsOpenImmersion.lift i f (range_subset_range_of_closedPoint_mem f i hi),
      IsOpenImmersion.lift_fac _ _ _⟩)
    fun hj ↦ ⟨IsOpenImmersion.lift j f (range_subset_range_of_closedPoint_mem f j hj),
      IsOpenImmersion.lift_fac _ _ _⟩

/-- If the image of `f` consists of generizations of `y`, its base change to `Spec 𝒪_{Y,y}`
projects isomorphically to the source of `f`. The condition only concerns the image of `f`,
so it applies to nonreduced schemes supported over `y` as well. -/
theorem _root_.CategoryTheory.IsPullback.isIso_fst_of_fromSpecStalk
    {P X Y : Scheme.{u}} {y : Y} {f : X ⟶ Y} {a : P ⟶ X}
    {b : P ⟶ Spec (Y.presheaf.stalk y)} (h : IsPullback a b f (Y.fromSpecStalk y))
    (hf : ∀ x : X, f x ⤳ y) : IsIso a := by
  have : IsPreimmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have hsurj : Function.Surjective (Limits.pullback.fst f (Y.fromSpecStalk y)) := by
    rw [← Set.range_eq_univ, Pullback.range_fst, range_fromSpecStalk]
    exact Set.eq_univ_of_forall hf
  have : Surjective a := ⟨by
    rw [← h.isoPullback_hom_fst]
    exact hsurj.comp h.isoPullback.hom.surjective⟩
  have ha : IsHomeomorph a.base :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨a.isEmbedding, a.surjective⟩
  have : QuasiCompact a := ⟨fun U _ hU ↦ ha.homeomorph.isCompact_preimage.mpr hU⟩
  exact Flat.isIso_of_surjective_of_mono a

/-- A morphism closed on underlying spaces is an isomorphism if its base change to the spectrum of
each stalk of its target is an isomorphism. -/
theorem Hom.isIso_of_isIso_pullback_fromSpecStalk {X Y : Scheme.{u}} (p : X ⟶ Y)
    (hp : IsClosedMap p)
    (h : ∀ y : Y, IsIso (pullback.snd p (Y.fromSpecStalk y))) : IsIso p := by
  have lift (x : X) (y : Y) (he : p x = y) :
      ∃ z, pullback.fst p (Y.fromSpecStalk y) z = x ∧
        pullback.snd p (Y.fromSpecStalk y) z = IsLocalRing.closedPoint _ :=
    Pullback.exists_preimage_pullback x _ (he.trans fromSpecStalk_closedPoint.symm)
  have hsurj : Function.Surjective p := by
    intro y
    have := h y
    have hy : IsLocalRing.closedPoint _ ∈ Set.range (pullback.snd p (Y.fromSpecStalk y)) :=
      (pullback.snd p (Y.fromSpecStalk y)).surjective _
    rw [Pullback.range_snd] at hy
    simpa only [fromSpecStalk_closedPoint, Set.mem_range] using
      (Set.mem_preimage (f := Y.fromSpecStalk y) (s := Set.range p)).mp hy
  refine (isIso_iff_isIso_stalkMap p).mpr ⟨(TopCat.isIso_iff_isHomeomorph _).mpr
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨p.continuous, hp, ?_, hsurj⟩), fun x ↦ ?_⟩
  · intro x x' he
    obtain ⟨z, hz, hz'⟩ := lift x (p x') he
    obtain ⟨w, hw, hw'⟩ := lift x' (p x') rfl
    have := h (p x')
    have hzw := (pullback.snd p (Y.fromSpecStalk (p x'))).injective
      (hz'.trans hw'.symm)
    exact hz.symm.trans ((congrArg _ hzw).trans hw)
  · obtain ⟨z, hz, -⟩ := lift x (p x) rfl
    let a := pullback.fst p (Y.fromSpecStalk (p x))
    let b := pullback.snd p (Y.fromSpecStalk (p x))
    have : IsIso b := h _
    have := a.isIso_stalkMap_of_flat_of_surjectiveOnStalks z
    have hc : IsIso ((a ≫ p).stalkMap z) := by
      rw [show a ≫ p = b ≫ Y.fromSpecStalk (p x) from pullback.condition, Hom.stalkMap_comp]
      have hb : IsIso (b.stalkMap z) := (isIso_iff_isIso_stalkMap b).mp inferInstance |>.2 z
      have hg := isIso_stalkMap_fromSpecStalk Y (p x) (b z)
      exact IsIso.comp_isIso' hg hb
    rw [Hom.stalkMap_comp] at hc
    -- The point `a z` is the action of the underlying map `a.base` on `z`.
    have : IsIso (p.stalkMap (a z) ≫ a.stalkMap z) := hc
    have hi := IsIso.of_isIso_comp_right (p.stalkMap (a z)) (a.stalkMap z)
    exact hz ▸ hi

/-- On an irreducible scheme, the spectrum of every stalk is irreducible: every nonempty open of
`Spec 𝒪_{X,x}` is pulled back from an open of `X`, which contains the generic point of `X`, and
the generic point lies in the image of `Spec 𝒪_{X,x}`. -/
instance irreducibleSpace_spec_stalk (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    IrreducibleSpace (Spec (X.presheaf.stalk x)) := by
  refine @IrreducibleSpace.mk _ _ ⟨fun u v hu hv ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩ ⟨IsLocalRing.closedPoint _⟩
  let f := X.fromSpecStalk x
  obtain ⟨U, hU, rfl⟩ := f.isEmbedding.isInducing.isOpen_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := f.isEmbedding.isInducing.isOpen_iff.mp hv
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff hU).mpr ⟨f a, ha⟩
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff hV).mpr ⟨f b, hb⟩
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range f := by
    rw [range_fromSpecStalk]
    exact genericPoint_specializes x
  exact ⟨z, by simp [hz, hηU, hηV]⟩

/-- On an irreducible scheme, the canonical morphism `Spec 𝒪_{X,x} ⟶ X` from the spectrum of any
stalk is dominant, as its image contains the generic point. -/
instance isDominant_fromSpecStalk (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    IsDominant (X.fromSpecStalk x) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure X)).mono
    (Set.singleton_subset_iff.mpr (by rw [range_fromSpecStalk]; exact genericPoint_specializes x))⟩

/-- On an irreducible scheme, the spectrum of the stalk at a point maps dominantly
to every open neighbourhood of that point. -/
instance Opens.isDominant_fromSpecStalkOfMem {X : Scheme.{u}} [IrreducibleSpace X]
    (U : X.Opens) (x : X) (hx : x ∈ U) : IsDominant (U.fromSpecStalkOfMem x hx) := by
  have : IsDominant (U.fromSpecStalkOfMem x hx ≫ U.ι) := by
    rw [Opens.fromSpecStalkOfMem_ι]
    infer_instance
  exact IsDominant.of_comp_of_isOpenImmersion _ U.ι

/-- On an irreducible scheme, the canonical morphism `Spec 𝒪_{X,x} ⟶ X` induces an isomorphism
on generic stalks (function fields when `X` is integral). -/
instance isIso_functionFieldMap_fromSpecStalk (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    IsIso (X.fromSpecStalk x).functionFieldMap :=
  Hom.isIso_functionFieldMap (X.fromSpecStalk x)

namespace Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The pullback of a section `s` along `Spec 𝒪_{Y,y} ⟶ Y ⟶ X` is the image of the germ at `y`
of the pullback of `s` under `Γ(Spec 𝒪_{Y,y}, ⊤) ≅ 𝒪_{Y,y}`. -/
theorem fromSpecStalk_comp_appLE {y : Y} {U : X.Opens} (hy : y ∈ f ⁻¹ᵁ U)
    (e : ⊤ ≤ (Y.fromSpecStalk y ≫ f) ⁻¹ᵁ U) :
    (Y.fromSpecStalk y ≫ f).appLE U ⊤ e =
      f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) y hy ≫ (Scheme.ΓSpecIso _).inv := by
  rw [comp_appLE]
  simp only [Hom.appLE, fromSpecStalk_app hy, Category.assoc, ← Functor.map_comp]
  -- The two restrictions compose to an endomorphism of an open of `Spec 𝒪_{Y,y}`; as the opens
  -- form a poset, it is the identity.
  rw [Subsingleton.elim (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id]

/-- If `f` maps every generization of `y` to `f y`, then for a section `s` near `f y` whose basic
open misses `f y`, the germ at `y` of the pullback of `s` is nilpotent. -/
theorem isNilpotent_germ_app {y : Y} (hgen : ∀ y', y' ⤳ y → f y' = f y) {U : X.Opens}
    (hy : y ∈ f ⁻¹ᵁ U) {s : Γ(X, U)} (hs : f y ∉ X.basicOpen s) :
    IsNilpotent (Y.presheaf.germ (f ⁻¹ᵁ U) y hy (f.app U s)) := by
  -- The composite `Spec 𝒪_{Y,y} ⟶ Y ⟶ X` maps every point to `f y`.
  have hg (z : Spec (Y.presheaf.stalk y)) : (Y.fromSpecStalk y ≫ f) z = f y := by
    rw [Scheme.Hom.comp_apply]
    refine hgen _ ?_
    have := Set.mem_range_self (f := Y.fromSpecStalk y) z
    rwa [range_fromSpecStalk] at this
  have e := top_le_preimage _ hg (f.mem_preimage.mp hy)
  -- Hence the pullback of `s` to `Spec 𝒪_{Y,y}` has empty basic open.
  have h0 := basicOpen_appLE_eq_bot _ hg e hs
  rw [fromSpecStalk_comp_appLE f hy, CommRingCat.comp_apply, CommRingCat.comp_apply,
    basicOpen_eq_of_affine] at h0
  exact (PrimeSpectrum.basicOpen_eq_bot_iff _).mp h0

open IsLocalRing IsLocalRing.PrimeSpectrum in
/-- On an affine chart `Spec B ⟶ Z` over `Spec 𝒪_{Y,y}`, the algebra map from `𝒪_{Y,y}`
through the stalk of `Z` to the stalk at `𝔭` agrees with `𝒪_{Y,y} → B → B_𝔭`. -/
theorem algebraMap_stalkAlgebraOfApplyEq_comp_apply_eq_toStalk_algebraMap {B : Type u} [CommRing B]
    {Z : Scheme.{u}} {y : Y} [Algebra (Y.presheaf.stalk y) B]
    (b : Z ⟶ Y) (c : Spec (.of B) ⟶ Z)
    (hc : c ≫ b = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) B)) ≫
      Y.fromSpecStalk y)
    {𝔭 : Ideal B} [𝔭.IsPrime] {η : Z} (hcη : c ⟨𝔭, inferInstance⟩ = η) (hby : b η = y)
    (x : Y.presheaf.stalk y) :
    letI := c.stalkAlgebraOfApplyEq hcη
    letI := b.stalkAlgebraOfApplyEq hby
    algebraMap (Z.presheaf.stalk η) ((Spec (.of B)).presheaf.stalk ⟨𝔭, inferInstance⟩)
      (algebraMap (Y.presheaf.stalk y) (Z.presheaf.stalk η) x) =
      (StructureSheaf.toStalk (CommRingCat.of B) ⟨𝔭, inferInstance⟩).hom
        (algebraMap (Y.presheaf.stalk y) B x) := by
  let R := Y.presheaf.stalk y; let fB : R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  have hpt : Spec.map fB ⟨𝔭, inferInstance⟩ = closedPoint R := by
    apply (Y.fromSpecStalk y).isEmbedding.injective
    calc
      _ = (Spec.map fB ≫ Y.fromSpecStalk y) ⟨𝔭, inferInstance⟩ :=
        (Scheme.Hom.comp_apply _ _ _).symm
      _ = (c ≫ b) ⟨𝔭, inferInstance⟩ :=
        congrArg (fun f : Spec (.of B) ⟶ Y ↦ f ⟨𝔭, inferInstance⟩) hc.symm
      _ = b (c ⟨𝔭, inferInstance⟩) := Scheme.Hom.comp_apply _ _ _
      _ = _ := by rw [hcη, hby, Y.fromSpecStalk_closedPoint]
  have hres : (Y.presheaf.stalkCongr (.of_eq Y.fromSpecStalk_closedPoint.symm)).hom ≫
      (Y.fromSpecStalk y).stalkMap (closedPoint R) = (stalkClosedPointIso R).inv :=
    (cancel_mono (stalkClosedPointIso R).hom).mp <| by
      rw [Category.assoc, Iso.inv_hom_id, ← Scheme.stalkClosedPointTo,
        Scheme.stalkClosedPointTo_fromSpecStalk y]
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkCongr_hom]
      exact (TopCat.Presheaf.stalkSpecializes_comp Y.presheaf _ _).trans
        (TopCat.Presheaf.stalkSpecializes_refl Y.presheaf y)
  have hst := Scheme.Hom.stalkMap_comp_congr c b (Spec.map fB) (Y.fromSpecStalk y) hc hcη hpt hby
    Y.fromSpecStalk_closedPoint
  have hlin : ((Y.presheaf.stalkCongr (.of_eq hby.symm)).hom ≫ b.stalkMap η) ≫
      ((Z.presheaf.stalkCongr (.of_eq hcη.symm)).hom ≫ c.stalkMap ⟨𝔭, inferInstance⟩) =
      fB ≫ StructureSheaf.toStalk (CommRingCat.of B) ⟨𝔭, inferInstance⟩ := by
    rw [Category.assoc, hst, ← Category.assoc, hres, stalkClosedPointIso_inv]
    exact TauCeti.AlgebraicGeometry.StructureSheaf.stalkMap_toStalk_of_eq fB
      ⟨𝔭, inferInstance⟩ hpt.symm
  simp only [TopCat.Presheaf.stalkCongr_hom] at hlin
  rw [c.algebraMap_stalkAlgebraOfApplyEq hcη, b.algebraMap_stalkAlgebraOfApplyEq hby]
  exact (CommRingCat.comp_apply _ _ x).symm.trans <|
    (congrArg (fun k : R ⟶ _ ↦ k x) hlin).trans (CommRingCat.comp_apply fB _ x)

end Hom

end AlgebraicGeometry.Scheme

namespace CategoryTheory.IsPullback

open AlgebraicGeometry IsLocalRing

variable {S Y Y' : Scheme.{u}} {s : S} {g : Y ⟶ Y'} {p : Y ⟶ Spec (S.presheaf.stalk s)}
  {q : Y' ⟶ S}

/-- In a cartesian square over `Spec 𝒪_{S,s} ⟶ S`, a point over the closed point of
`Spec 𝒪_{S,s}` maps to a point over `s`. -/
theorem apply_apply_eq_of_fromSpecStalk (h : IsPullback g p q (S.fromSpecStalk s)) {y : Y}
    (hy : p y = closedPoint (S.presheaf.stalk s)) : q (g y) = s := by
  rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply, hy, Scheme.fromSpecStalk_closedPoint]

/-- In a cartesian square over `Spec 𝒪_{S,s} ⟶ S`, every point over `s` comes from a point over
the closed point of `Spec 𝒪_{S,s}`. -/
theorem exists_apply_eq_of_fromSpecStalk (h : IsPullback g p q (S.fromSpecStalk s)) {y' : Y'}
    (hy' : q y' = s) : ∃ y : Y, g y = y' ∧ p y = closedPoint (S.presheaf.stalk s) := by
  have hy'r : y' ∈ Set.range (pullback.fst q (S.fromSpecStalk s)) := by
    rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecStalk]
    exact specializes_of_eq hy'
  obtain ⟨z, rfl⟩ := hy'r
  have hgz : g (h.isoPullback.inv z) = pullback.fst q (S.fromSpecStalk s) z := by
    rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]
  refine ⟨h.isoPullback.inv z, hgz, (S.fromSpecStalk s).isEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply, hgz, hy',
    Scheme.fromSpecStalk_closedPoint]

/-- In a cartesian square over `Spec 𝒪_{S,s} ⟶ S`, a point `y` is closed if its image `g y` is:
`g` is injective, being the base change of an embedding. -/
theorem isClosed_singleton_of_isClosed_singleton_apply_of_fromSpecStalk
    (h : IsPullback g p q (S.fromSpecStalk s)) {y : Y} (hgy : IsClosed ({g y} : Set Y')) :
    IsClosed ({y} : Set Y) := by
  have : IsPreimmersion g := MorphismProperty.of_isPullback h.flip inferInstance
  have := hgy.preimage g.continuous
  rwa [← Set.image_singleton, g.isEmbedding.injective.preimage_image] at this

/-- In a cartesian square over `Spec 𝒪_{S,s} ⟶ S` with `s` closed, a point `y` over the closed
point of `Spec 𝒪_{S,s}` is closed exactly when its image `g y` is. -/
theorem isClosed_singleton_apply_iff_of_fromSpecStalk (hs : IsClosed ({s} : Set S))
    (h : IsPullback g p q (S.fromSpecStalk s)) {y : Y}
    (hy : p y = closedPoint (S.presheaf.stalk s)) :
    IsClosed ({g y} : Set Y') ↔ IsClosed ({y} : Set Y) := by
  have : IsPreimmersion g := MorphismProperty.of_isPullback h.flip inferInstance
  refine ⟨h.isClosed_singleton_of_isClosed_singleton_apply_of_fromSpecStalk,
    fun hyc ↦ isClosed_of_closure_subset fun z hz ↦ ?_⟩
  -- A specialization `z` of `g y` lies over a specialization of the closed point `s`, so over `s`.
  have hgz : g y ⤳ z := specializes_iff_mem_closure.mpr hz
  have hqz : q z = s := by
    have : s ⤳ q z := h.apply_apply_eq_of_fromSpecStalk hy ▸ hgz.map q.continuous
    simpa [hs.closure_eq] using specializes_iff_mem_closure.mp this
  -- So `z = g w`, and `y ⤳ w` since `g` is an embedding; as `y` is closed, `w = y`.
  obtain ⟨w, rfl, -⟩ := h.exists_apply_eq_of_fromSpecStalk hqz
  have hyw : y ⤳ w := g.isEmbedding.isInducing.specializes_iff.mp hgz
  have : w ∈ closure ({y} : Set Y) := specializes_iff_mem_closure.mp hyw
  rw [hyc.closure_eq, Set.mem_singleton_iff] at this
  rw [this, Set.mem_singleton_iff]

end CategoryTheory.IsPullback
