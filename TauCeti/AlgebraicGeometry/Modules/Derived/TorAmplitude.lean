/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Tor
public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
import TauCeti.Topology.Sets.OpenCover

/-!
# Tor amplitude on a scheme is local

Let `X` be a scheme. An object `K` of `D(𝒪_X)` has Tor amplitude in `[a, b]` when `K ⊗ᴸ N` has
cohomology in degrees `[a, b]` for every `𝒪_X`-module `N`, quasi-coherent or not
(`DerivedCategory.torAmplitude`). This file shows that Tor amplitude in a fixed interval passes to
open subschemes and may be tested on an open cover. Both follow from the isomorphism
`(K ⊗ᴸ N)|_U ≅ K|_U ⊗ᴸ N|_U`, since every `𝒪_U`-module is the restriction of its direct image.

If the interval is allowed to depend on the point, one obtains the objects of *locally finite Tor
amplitude*. They form a triangulated subcategory of `D(𝒪_X)`, stable under direct summands. On a
quasi-compact scheme they are the objects of finite Tor amplitude.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.locallyFiniteTorAmplitude`: the objects of locally finite Tor
  amplitude.

## Main results

* `AlgebraicGeometry.Scheme.Modules.torAmplitude_iff_exists_flat`: Tor amplitude in `[a, b]` means
  being represented by a complex of flat `𝒪_X`-modules concentrated in degrees `[a, b]`.
* `AlgebraicGeometry.Scheme.Modules.torAmplitude_derivedRestrict` and
  `AlgebraicGeometry.Scheme.Modules.torAmplitude_iff_of_isOpenCover`: Tor amplitude in `[a, b]`
  passes to open subschemes and is local.
* `AlgebraicGeometry.Scheme.Modules.locallyFiniteTorAmplitude_iff_of_isOpenCover`: so is locally
  finite Tor amplitude.
* `AlgebraicGeometry.Scheme.Modules.locallyFiniteTorAmplitude_eq_finiteTorAmplitude`: on a
  quasi-compact scheme, locally finite Tor amplitude is finite Tor amplitude.

## References

* The Stacks Project, Cohomology,
  [Definition 20.48.1](https://stacks.math.columbia.edu/tag/08CG) and
  [Lemma 20.48.3](https://stacks.math.columbia.edu/tag/08CI).
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.11 and 3.1.2.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w w' w'' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [dX : HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} Y.Modules] {a b : ℤ}

/-- **Tor amplitude and flat representatives.** An object of `D(𝒪_X)` has Tor amplitude in `[a, b]`
if and only if it is represented by a complex of flat `𝒪_X`-modules concentrated in degrees `[a, b]`
(Stacks, Lemma 20.48.3, Tag 08CI). -/
theorem torAmplitude_iff_exists_flat {K : DerivedCategory X.Modules} :
    torAmplitude X.Modules a b K ↔ ∃ L : CochainComplex X.Modules ℤ,
      L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
        (∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (L.X i))) ∧
          Nonempty (Q.obj L ≅ K) :=
  -- `X.Modules` is by definition the category of sheaves of modules over `X.sheaf`, so this is the
  -- result for ringed sites.
  @TauCeti.SheafOfModules.torAmplitude_iff_exists_flat _ _ _ _ _ _ X.sheaf dX a b K

/-- For an open immersion `j : Y ⟶ X`, an object `K` of `D(𝒪_X)` and an `𝒪_X`-module `N`, the
cohomology of `K|_Y ⊗ᴸ N|_Y` is the restriction of the cohomology of `K ⊗ᴸ N`. -/
private noncomputable def homologyDerivedTensorRestrictIso (j : Y ⟶ X) [IsOpenImmersion j]
    (K : DerivedCategory X.Modules) (N : X.Modules) (n : ℤ) :
    (homologyFunctor _ n).obj (((TauCeti.derivedTensor Y.Modules).obj
        (j.derivedRestrict.obj K)).obj ((singleFunctor _ 0).obj (N.restrict j))) ≅
      ((homologyFunctor _ n).obj (((TauCeti.derivedTensor X.Modules).obj K).obj
        ((singleFunctor _ 0).obj N))).restrict j :=
  (homologyFunctor _ n).mapIso (((TauCeti.derivedTensor _).obj _).mapIso
      (((restrictFunctor j).mapDerivedCategorySingleFunctor 0).app N).symm ≪≫
    (j.derivedRestrictTensorIso.app K).app _) ≪≫
      ((restrictFunctor j).mapDerivedCategoryCompHomologyFunctorIso n).app _

/-- **Tor amplitude restricts to opens.** If an object of `D(𝒪_X)` has Tor amplitude in `[a, b]`,
then so has its restriction along an open immersion. -/
theorem torAmplitude_derivedRestrict (j : Y ⟶ X) [IsOpenImmersion j]
    {K : DerivedCategory X.Modules} (hK : torAmplitude X.Modules a b K) :
    torAmplitude Y.Modules a b (j.derivedRestrict.obj K) := by
  refine torAmplitude_iff.2 fun N n hn ↦ ?_
  -- `N` is the restriction of its direct image `j_* N`.
  exact ((restrictFunctor j).map_isZero (torAmplitude_iff.1 hK _ n hn)).of_iso
    ((homologyFunctor _ n).mapIso (((TauCeti.derivedTensor _).obj _).mapIso
      ((singleFunctor _ 0).mapIso ((asIso (restrictAdjunction j).counit).app N).symm)) ≪≫
        homologyDerivedTensorRestrictIso j K ((pushforward j).obj N) n)

/-- **Tor amplitude in `[a, b]` is local**: for an open cover `U` of `X`, an object of `D(𝒪_X)` has
Tor amplitude in `[a, b]` exactly when its restriction to every `U i` has. -/
theorem torAmplitude_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules]
    (K : DerivedCategory X.Modules) :
    torAmplitude X.Modules a b K ↔
      ∀ i, torAmplitude (U i).toScheme.Modules a b ((U i).ι.derivedRestrict.obj K) := by
  refine ⟨fun h i ↦ torAmplitude_derivedRestrict _ h, fun h ↦ torAmplitude_iff.2 fun N n hn ↦
    (isZero_iff_of_iSup_eq_top U hU.iSup_eq_top _).2 fun i ↦
      (torAmplitude_iff.1 (h i) _ n hn).of_iso
        (homologyDerivedTensorRestrictIso (U i).ι K N n).symm⟩

/-- Tor amplitude on an open `V` passes to an open `W` contained in it, for any models of the
derived categories involved. -/
private theorem torAmplitude_restrict_restrict {V W : Scheme.{u}}
    [HasDerivedCategory.{w'} V.Modules] [HasDerivedCategory.{w''} W.Modules] (g : V ⟶ X)
    [IsOpenImmersion g] (φ : W ⟶ V) [IsOpenImmersion φ] (k : W ⟶ X) [IsOpenImmersion k]
    (hk : φ ≫ g = k) {K : DerivedCategory X.Modules}
    (hK : torAmplitude V.Modules a b (g.derivedRestrict.obj K)) :
    torAmplitude W.Modules a b (k.derivedRestrict.obj K) :=
  (torAmplitude W.Modules a b).prop_of_iso ((Scheme.Hom.derivedRestrictComp φ g k hk).app K)
    (torAmplitude_derivedRestrict φ hK)

/-- Finite Tor amplitude restricts to opens. -/
theorem finiteTorAmplitude_derivedRestrict (j : Y ⟶ X) [IsOpenImmersion j]
    {K : DerivedCategory X.Modules} (hK : finiteTorAmplitude X.Modules K) :
    finiteTorAmplitude Y.Modules (j.derivedRestrict.obj K) :=
  let ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 hK
  finiteTorAmplitude_iff.2 ⟨a, b, torAmplitude_derivedRestrict j h⟩

section LocallyFinite

/-- An object `K` of `D(𝒪_X)` has **locally finite Tor amplitude** (or locally finite Tor
dimension) if every point of `X` has an open neighbourhood `U` such that `K|_U` has Tor amplitude in
some interval `[a, b]`, which may depend on `U` (Stacks, Definition 20.48.1, Tag 08CG). Here
`D(𝒪_U)` is Mathlib's standard model `HasDerivedCategory.standard`. -/
def locallyFiniteTorAmplitude (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    ObjectProperty (DerivedCategory X.Modules) :=
  fun K ↦ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    letI := HasDerivedCategory.standard U.toScheme.Modules
    finiteTorAmplitude U.toScheme.Modules (U.ι.derivedRestrict.obj K)

/-- Unfolding of `locallyFiniteTorAmplitude`. -/
theorem locallyFiniteTorAmplitude_iff (K : DerivedCategory X.Modules) :
    locallyFiniteTorAmplitude X K ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      finiteTorAmplitude U.toScheme.Modules (U.ι.derivedRestrict.obj K) :=
  Iff.rfl

/-- Locally finite Tor amplitude may be tested on open immersions into `X`. -/
theorem locallyFiniteTorAmplitude_iff_exists_isOpenImmersion (K : DerivedCategory X.Modules) :
    locallyFiniteTorAmplitude X K ↔ ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X)
      (_ : IsOpenImmersion j), x ∈ j.opensRange ∧
        letI := HasDerivedCategory.standard V.Modules
        finiteTorAmplitude V.Modules (j.derivedRestrict.obj K) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, hU⟩ := h x
    exact ⟨U, U.ι, inferInstance, by rwa [Scheme.Opens.opensRange_ι], hU⟩
  · obtain ⟨V, j, _, hx, hV⟩ := h x
    let := HasDerivedCategory.standard V.Modules
    let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
    obtain ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 hV
    exact ⟨j.opensRange, hx, finiteTorAmplitude_iff.2 ⟨a, b, torAmplitude_restrict_restrict j
      j.isoOpensRange.inv _ j.isoOpensRange_inv_comp h⟩⟩

/-- An object of finite Tor amplitude has locally finite Tor amplitude. -/
theorem finiteTorAmplitude_le_locallyFiniteTorAmplitude :
    finiteTorAmplitude X.Modules ≤ locallyFiniteTorAmplitude X := fun _ hK _ ↦
  let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
  ⟨⊤, trivial, finiteTorAmplitude_derivedRestrict _ hK⟩

/-- Locally finite Tor amplitude is preserved by restriction along an open immersion. -/
theorem locallyFiniteTorAmplitude_derivedRestrict (f : Y ⟶ X) [IsOpenImmersion f]
    {K : DerivedCategory X.Modules} (hK : locallyFiniteTorAmplitude X K) :
    locallyFiniteTorAmplitude Y (f.derivedRestrict.obj K) := by
  intro y
  obtain ⟨U, hy, hU⟩ := hK (f y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  obtain ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 hU
  -- Both restrictions of `K` to `f ⁻¹ᵁ U` factor through `U`, along `f ∣_ U`.
  exact ⟨f ⁻¹ᵁ U, hy, finiteTorAmplitude_iff.2 ⟨a, b, (torAmplitude _ a b).prop_of_iso
    ((Scheme.Hom.derivedRestrictComp (f ⁻¹ᵁ U).ι f _ rfl).app K).symm
      (torAmplitude_restrict_restrict U.ι (f ∣_ U) _ (morphismRestrict_ι f U) h)⟩⟩

/-- Locally finite Tor amplitude is local: for an open cover `U` of `X`, an object of `D(𝒪_X)` has
locally finite Tor amplitude exactly when its restriction to every `U i` has. -/
theorem locallyFiniteTorAmplitude_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules]
    (K : DerivedCategory X.Modules) :
    locallyFiniteTorAmplitude X K ↔
      ∀ i, locallyFiniteTorAmplitude (U i) ((U i).ι.derivedRestrict.obj K) := by
  refine ⟨fun h i ↦ locallyFiniteTorAmplitude_derivedRestrict _ h,
    fun h ↦ (locallyFiniteTorAmplitude_iff_exists_isOpenImmersion K).2 fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU.exists_mem x
  obtain ⟨V, hV, h⟩ := h i ⟨x, hi⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  exact ⟨V, V.ι ≫ (U i).ι, inferInstance, ⟨⟨⟨x, hi⟩, hV⟩, rfl⟩,
    (finiteTorAmplitude _).prop_of_iso
      ((Scheme.Hom.derivedRestrictComp V.ι (U i).ι _ rfl).app K) h⟩

/-- **On a quasi-compact scheme, locally finite Tor amplitude is finite Tor amplitude** (compare
TT90, 3.1.2): finitely many of the local intervals are contained in a common one. -/
theorem locallyFiniteTorAmplitude_eq_finiteTorAmplitude [CompactSpace X] :
    locallyFiniteTorAmplitude X = finiteTorAmplitude X.Modules := by
  refine le_antisymm (fun K hK ↦ ?_) finiteTorAmplitude_le_locallyFiniteTorAmplitude
  choose U hxU hK using hK
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  choose a b h using fun x ↦ finiteTorAmplitude_iff.1 (hK x)
  obtain ⟨t, ht⟩ := (TopologicalSpace.IsOpenCover.of_forall_exists_mem fun x ↦
    ⟨x, hxU x⟩ : TopologicalSpace.IsOpenCover U).exists_finite_of_compactSpace
  obtain ⟨a', ha⟩ := (t.finite_toSet.image a).bddBelow
  obtain ⟨b', hb⟩ := (t.finite_toSet.image b).bddAbove
  exact finiteTorAmplitude_iff.2 ⟨a', b', (torAmplitude_iff_of_isOpenCover ht K).2 fun x ↦
    torAmplitude_mono (ha (Set.mem_image_of_mem _ x.property))
      (hb (Set.mem_image_of_mem _ x.property)) _ (h x)⟩

/-- Locally finite Tor amplitude passes to direct summands in `D(𝒪_X)`. -/
instance isStableUnderRetracts_locallyFiniteTorAmplitude :
    (locallyFiniteTorAmplitude X).IsStableUnderRetracts where
  of_retract r h x := by
    obtain ⟨U, hx, h⟩ := h x
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact ⟨U, hx, (finiteTorAmplitude _).prop_of_retract (r.map U.ι.derivedRestrict) h⟩

/-- **The objects of locally finite Tor amplitude form a triangulated subcategory** of `D(𝒪_X)`. -/
instance isTriangulated_locallyFiniteTorAmplitude (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] : (locallyFiniteTorAmplitude X).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, finiteTorAmplitude_le_locallyFiniteTorAmplitude _
    ((finiteTorAmplitude _).prop_of_isZero (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun K hK x ↦ by
    obtain ⟨U, hx, h⟩ := hK x
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact ⟨U, hx, (finiteTorAmplitude _).prop_of_iso
      ((U.ι.derivedRestrict.commShiftIso n).app K).symm ((finiteTorAmplitude _).le_shift n _ h)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ x ↦ by
    obtain ⟨U₁, hx₁, h₁⟩ := h₁ x
    obtain ⟨U₃, hx₃, h₃⟩ := h₃ x
    let U := U₁ ⊓ U₃
    let := HasDerivedCategory.standard U₁.toScheme.Modules
    let := HasDerivedCategory.standard U₃.toScheme.Modules
    let := HasDerivedCategory.standard U.toScheme.Modules
    obtain ⟨a₁, b₁, h₁⟩ := finiteTorAmplitude_iff.1 h₁
    obtain ⟨a₃, b₃, h₃⟩ := finiteTorAmplitude_iff.1 h₃
    exact ⟨U, ⟨hx₁, hx₃⟩, (finiteTorAmplitude _).ext_of_isTriangulatedClosed₂ _
      (U.ι.derivedRestrict.map_distinguished T hT)
      (finiteTorAmplitude_iff.2 ⟨a₁, b₁, torAmplitude_restrict_restrict U₁.ι
        (X.homOfLE inf_le_left) U.ι (X.homOfLE_ι _) h₁⟩)
      (finiteTorAmplitude_iff.2 ⟨a₃, b₃, torAmplitude_restrict_restrict U₃.ι
        (X.homOfLE inf_le_right) U.ι (X.homOfLE_ι _) h₃⟩)⟩

end LocallyFinite

end AlgebraicGeometry.Scheme.Modules
