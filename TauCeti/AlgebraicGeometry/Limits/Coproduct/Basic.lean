/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.ContinuousMap.Sigma
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The summands of a coproduct of schemes

For a family of schemes `X : σ → Scheme` indexed by a type that is small relative to the universe
of the schemes, Mathlib constructs the coproduct `∐ X`, whose coprojections
`Sigma.ι X i : X i ⟶ ∐ X` are open immersions that cover `∐ X` (`AlgebraicGeometry.sigmaOpenCover`)
and are disjoint (`AlgebraicGeometry.sigmaι_eq_iff`). This file records the point-set consequences
used to work one summand at a time:

* `TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective`: every point of `∐ X` lies in some summand;
* `TauCeti.AlgebraicGeometry.sigmaι_apply_mem_range_sigmaι_iff`: the point `Sigma.ι X i x` lies in
  the summand `X j` only for `j = i`;
* `TauCeti.AlgebraicGeometry.isClopen_range_sigmaι`: each summand is open and closed, so each
  coprojection is a closed immersion (`TauCeti.AlgebraicGeometry.isClosedImmersion_sigmaι`), and
  so are the inclusions of the two summands of a binary coproduct
  (`TauCeti.AlgebraicGeometry.isClosedImmersion_coprodInl`,
  `TauCeti.AlgebraicGeometry.isClosedImmersion_coprodInr`);
* `TauCeti.AlgebraicGeometry.exists_basicOpen_eq_opensRange_sigmaι`: each summand is the basic open
  of a global function;
* `TauCeti.AlgebraicGeometry.sigmaIndex`: the locally constant summand index of a point, whose
  fibres are the summands (`TauCeti.AlgebraicGeometry.sigmaIndex_fiber`);
* `TauCeti.AlgebraicGeometry.exists_range_subset_range_sigmaι`: a morphism from a connected scheme
  to `∐ X` lands in a single summand;
* `TauCeti.AlgebraicGeometry.connectedComponentsSigmaEquiv`: if the summands are connected, they
  are the connected components of `∐ X`;
* `TauCeti.AlgebraicGeometry.locallyFinite_range_sigmaι`: the summands form a locally finite
  family;
* `AlgebraicGeometry.isClosedImmersion_sigmaDesc`: a locally finite disjoint family of closed
  immersions gives a closed immersion from the coproduct;
* `TauCeti.AlgebraicGeometry.isLocallyNoetherian_sigma`: a coproduct of locally Noetherian schemes
  is locally Noetherian;
* `TauCeti.AlgebraicGeometry.comp_SpecMap_fst_eq_comp_SpecMap_snd_iff`: the two components of
  `Spec (R × S) = Spec R ⊔ Spec S` are disjoint, so two morphisms through them agree only on the
  empty scheme;
* `AlgebraicGeometry.nonempty_isColimit_cofanMk_of_isPullback`: coproduct decompositions of schemes,
  with an arbitrary small index type, are stable under base change.
-/

public section

open CategoryTheory Limits Topology _root_.AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry

variable {σ : Type v} (X : σ → Scheme.{u}) [Small.{u} σ]

/-- Every point of a coproduct of schemes lies in some summand: the coprojections are jointly
surjective, since they form the open cover `AlgebraicGeometry.sigmaOpenCover X`. -/
theorem sigmaι_jointly_surjective (x : ↑(∐ X)) : ∃ i y, Sigma.ι X i y = x :=
  -- `(sigmaOpenCover X).X i` and `(sigmaOpenCover X).f i` are `X i` and `Sigma.ι X i` by
  -- definition (`sigmaOpenCover_X`, `sigmaOpenCover_f`), so the statement of `Cover.exists_eq`
  -- is this one up to unfolding `Cover.copy`.
  (sigmaOpenCover X).exists_eq x

variable {X} in
/-- The image of a point of the summand `X i` lies in the summand `X j` exactly when `j = i`: the
summands of a coproduct are pairwise disjoint. -/
theorem sigmaι_apply_mem_range_sigmaι_iff {i j : σ} (x : X i) :
    Sigma.ι X i x ∈ Set.range (Sigma.ι X j) ↔ i = j := by
  refine ⟨fun ⟨y, hy⟩ ↦ (Sigma.mk.inj_iff.mp ((sigmaι_eq_iff X j i y x).mp hy)).left.symm, ?_⟩
  rintro rfl
  exact ⟨x, rfl⟩

/-- Each summand of a coproduct of schemes is open and closed: its complement is the union of the
other summands. -/
theorem isClopen_range_sigmaι (i : σ) : IsClopen (Set.range (Sigma.ι X i)) := by
  have h : (Set.range (Sigma.ι X i))ᶜ = ⋃ (j : σ) (_ : j ≠ i), Set.range (Sigma.ι X j) := by
    ext x
    obtain ⟨j, y, rfl⟩ := sigmaι_jointly_surjective X x
    simp only [Set.mem_compl_iff, sigmaι_apply_mem_range_sigmaι_iff, Set.mem_iUnion,
      exists_prop, exists_eq_right']
  refine ⟨isOpen_compl_iff.mp ?_, (Sigma.ι X i).isOpenEmbedding.isOpen_range⟩
  rw [h]
  exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (Sigma.ι X j).isOpenEmbedding.isOpen_range

/-- **Each summand of a coproduct of schemes is a basic open**: it is the nonvanishing locus of some
global function on the coproduct. -/
theorem exists_basicOpen_eq_opensRange_sigmaι (i : σ) :
    ∃ g : Γ(∐ X, ⊤), (∐ X).basicOpen g = (Sigma.ι X i).opensRange :=
  have ⟨g, _, hg⟩ := (∐ X).exists_basicOpen_eq_of_isCompl (V := (Sigma.ι X i).opensRange)
    (W := ⟨(Set.range (Sigma.ι X i))ᶜ, (isClopen_range_sigmaι X i).compl.isOpen⟩)
    (IsCompl.of_eq (TopologicalSpace.Opens.ext (Set.inter_compl_self _))
      (TopologicalSpace.Opens.ext (Set.union_compl_self _)))
  ⟨g, hg⟩

/-- The summand chosen for a point of a summand is that summand. -/
private theorem choose_sigmaι_jointly_surjective (i : σ) (x : X i) :
    (sigmaι_jointly_surjective X (Sigma.ι X i x)).choose = i := by
  obtain ⟨y, hy⟩ := (sigmaι_jointly_surjective X (Sigma.ι X i x)).choose_spec
  exact congrArg Sigma.fst ((sigmaι_eq_iff X _ _ _ _).mp hy)

/-- The fibres of the chosen summand index are the summands. -/
private theorem preimage_choose_sigmaι_jointly_surjective (i : σ) :
    (fun x ↦ (sigmaι_jointly_surjective X x).choose) ⁻¹' {i} = Set.range (Sigma.ι X i) := by
  ext x
  obtain ⟨j, y, rfl⟩ := sigmaι_jointly_surjective X x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, choose_sigmaι_jointly_surjective,
    sigmaι_apply_mem_range_sigmaι_iff]

/-- The index of the summand containing a point of a coproduct of schemes, as a locally constant
function: its fibres are the clopen summands. -/
noncomputable def sigmaIndex : LocallyConstant ↑(∐ X) σ where
  toFun x := (sigmaι_jointly_surjective X x).choose
  isLocallyConstant := IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦
    (preimage_choose_sigmaι_jointly_surjective X i).symm ▸ (isClopen_range_sigmaι X i).isOpen

/-- A point of the summand `X i` has summand index `i`. -/
@[simp]
theorem sigmaIndex_ι (i : σ) (x : X i) : sigmaIndex X (Sigma.ι X i x) = i :=
  choose_sigmaι_jointly_surjective X i x

/-- The fibre of the summand index over `i` is the summand `X i`. -/
@[simp]
theorem sigmaIndex_fiber (i : σ) : sigmaIndex X ⁻¹' {i} = Set.range (Sigma.ι X i) :=
  preimage_choose_sigmaι_jointly_surjective X i

/-- The coprojections of a coproduct of schemes are closed immersions: they are open immersions
with closed range. -/
instance isClosedImmersion_sigmaι (i : σ) : IsClosedImmersion (Sigma.ι X i) :=
  .of_isPreimmersion _ (isClopen_range_sigmaι X i).isClosed

/-- The inclusion of the first summand of a binary coproduct of schemes is a closed immersion. -/
instance isClosedImmersion_coprodInl (Y Z : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : Y ⟶ Y ⨿ Z) := by
  rw [← ι_left_coprodIsoSigma_inv]
  infer_instance

/-- The inclusion of the second summand of a binary coproduct of schemes is a closed immersion. -/
instance isClosedImmersion_coprodInr (Y Z : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Z ⟶ Y ⨿ Z) := by
  rw [← ι_right_coprodIsoSigma_inv]
  infer_instance

/-- The summands of a coproduct of schemes form a locally finite family: the summand containing a
point is a neighbourhood of it meeting no other summand. -/
theorem locallyFinite_range_sigmaι : LocallyFinite fun i ↦ Set.range (Sigma.ι X i) := by
  intro x
  obtain ⟨i, y, rfl⟩ := sigmaι_jointly_surjective X x
  refine ⟨_, (isClopen_range_sigmaι X i).isOpen.mem_nhds ⟨y, rfl⟩,
    (Set.finite_singleton i).subset fun j ⟨_, ⟨z, rfl⟩, hz⟩ ↦ ?_⟩
  exact Set.mem_singleton_iff.mpr ((sigmaι_apply_mem_range_sigmaι_iff z).mp hz)

/-- A morphism from a connected scheme to a coproduct of schemes lands in a single summand: the
preimages of the summands are open and closed. -/
theorem exists_range_subset_range_sigmaι {W : Scheme.{u}} [ConnectedSpace W] (f : W ⟶ ∐ X) :
    ∃ i, Set.range f ⊆ Set.range (Sigma.ι X i) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  obtain ⟨i, y, hy⟩ := sigmaι_jointly_surjective X (f w)
  have huniv := ((isClopen_range_sigmaι X i).preimage f.continuous).eq_univ ⟨w, y, hy⟩
  exact ⟨i, Set.range_subset_iff.mpr (Set.eq_univ_iff_forall.mp huniv)⟩

/-- The connected components of a coproduct of connected schemes are its summands. -/
noncomputable def connectedComponentsSigmaEquiv [∀ i, ConnectedSpace (X i)] :
    ConnectedComponents ↑(∐ X) ≃ σ :=
  ConnectedComponents.equivOfIsClopenOfIsConnected (isClopen_range_sigmaι X)
    (fun i j hij ↦ TopologicalSpace.Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι X i j hij))
    (Set.iUnion_eq_univ_iff.mpr (sigmaι_jointly_surjective X))
    fun i ↦ isConnected_range (Sigma.ι X i).continuous

/-- The connected component of a point of the summand `X i` corresponds to `i`. -/
@[simp]
theorem connectedComponentsSigmaEquiv_mk_ι [∀ i, ConnectedSpace (X i)] (i : σ) (x : X i) :
    connectedComponentsSigmaEquiv X (.mk (Sigma.ι X i x)) = i :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ _ ⟨x, rfl⟩

/-- A coproduct of locally Noetherian schemes is locally Noetherian: the summands form an open
cover of it. -/
instance isLocallyNoetherian_sigma [hX : ∀ i, IsLocallyNoetherian (X i)] :
    IsLocallyNoetherian (∐ X) :=
  (isLocallyNoetherian_iff_openCover (sigmaOpenCover X)).mpr hX

/-- The two components `Spec R ⟶ Spec (R × S)` and `Spec S ⟶ Spec (R × S)` of
`Spec (R × S) = Spec R ⊔ Spec S` are disjoint: morphisms `g : P ⟶ Spec R` and `h : P ⟶ Spec S`
have equal composites with them exactly when `P` is empty. -/
theorem comp_SpecMap_fst_eq_comp_SpecMap_snd_iff {R S : Type u} [CommRing R] [CommRing S]
    {P : Scheme.{u}} (g : P ⟶ Spec (.of R)) (h : P ⟶ Spec (.of S)) :
    g ≫ Spec.map (CommRingCat.ofHom (RingHom.fst R S)) =
        h ≫ Spec.map (CommRingCat.ofHom (RingHom.snd R S)) ↔ IsEmpty P := by
  -- Through `coprodSpec : Spec R ⨿ Spec S ≅ Spec (R × S)`, this is the disjointness of the
  -- coproduct summands.
  rw [← coprodSpec_inl, ← coprodSpec_inr, ← Category.assoc, ← Category.assoc, cancel_mono]
  exact ⟨fun e => Scheme.isEmpty_of_commSq ⟨e⟩ (isCompl_range_inl_inr _ _).disjoint,
    fun _ => isInitialOfIsEmpty.hom_ext _ _⟩

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

open scoped Function

/-- If the images of a family of closed immersions in a common target are pairwise disjoint
and locally finite, the induced map from the coproduct is a closed immersion. No reducedness
assumption is needed. -/
theorem isClosedImmersion_sigmaDesc {ι : Type v} [Small.{u} ι]
    {X : ι → Scheme.{u}} {Y : Scheme.{u}} (f : ∀ i, X i ⟶ Y)
    [∀ i, IsClosedImmersion (f i)]
    (hf : Pairwise (Disjoint on (Set.range <| f ·)))
    (hlf : LocallyFinite fun i ↦ Set.range (f i)) :
    IsClosedImmersion (Sigma.desc f) := by
  -- Use `ContinuousMap.isClosedEmbedding_sigma` and stalk locality, as in the open-immersion
  -- analogue `AlgebraicGeometry.isOpenImmersion_sigmaDesc`.
  classical
  let e := equivShrink.{u} ι
  let X' := X ∘ e.symm
  let f' : ∀ i, X' i ⟶ Y := fun i ↦ f (e.symm i)
  have : SurjectiveOnStalks (Sigma.desc f') :=
    IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have htop : IsClosedEmbedding (Sigma.desc f' ∘ sigmaMk X') := by
    have h := ContinuousMap.isClosedEmbedding_sigma
      (f := fun i ↦ ⟨f' i, (f' i).continuous⟩)
      (fun i ↦ (f' i).isClosedEmbedding)
      (fun i j hij ↦ hf (fun h ↦ hij (e.symm.injective h)))
      (hlf.comp_injective e.symm.injective)
    convert h using 1
    funext ⟨i, x⟩
    simp [← Scheme.Hom.comp_apply]
  have : IsClosedImmersion (Sigma.desc f') := ⟨by
    convert htop.comp (sigmaMk X').symm.isClosedEmbedding using 1
    funext x
    simp⟩
  convert IsClosedImmersion.comp (Sigma.reindex e.symm X).inv (Sigma.desc f') using 1
  apply Sigma.hom_ext
  intro i
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  simp [f']

/-- **Coproducts of schemes are stable under base change.** If `Z` is the disjoint union of the
schemes `X i` through `f i : X i ⟶ Z`, then for every morphism `g : T ⟶ Z` the scheme `T` is the
disjoint union of the fibre products `P i` of `T` and `X i` over `Z`. The index type may be
infinite. -/
theorem nonempty_isColimit_cofanMk_of_isPullback {ι : Type v} [Small.{u} ι] {X P : ι → Scheme.{u}}
    {Z T : Scheme.{u}} {f : ∀ i, X i ⟶ Z} [IsIso (Sigma.desc f)] {g : T ⟶ Z} {p : ∀ i, P i ⟶ T}
    {q : ∀ i, P i ⟶ X i} (h : ∀ i, IsPullback (p i) (q i) g (f i)) :
    Nonempty (IsColimit (Cofan.mk T p)) := by
  have hf (i : ι) : f i = Sigma.ι X i ≫ Sigma.desc f := (Sigma.ι_comp_desc f i).symm
  have hfi (i : ι) : IsOpenImmersion (f i) := by rw [hf]; infer_instance
  have hpi (i : ι) : IsOpenImmersion (p i) := MorphismProperty.of_isPullback (h i).flip (hfi i)
  -- The summands of `T` are the preimages of the summands of `Z`, which partition `Z`.
  have hr (i : ι) := Scheme.preimage_opensRange_of_isPullback (h i).flip
  refine nonempty_isColimit_cofanMk_of p (eq_top_iff.mpr fun z _ ↦ ?_) fun i j hij ↦ ?_
  · obtain ⟨y, hy⟩ := (Sigma.desc f).surjective (g z)
    obtain ⟨i, x, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective X y
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨i, hr i ▸ ⟨x, by rw [hf, Scheme.Hom.comp_apply, hy]⟩⟩
  · simp only [Function.onFun, ← hr, ← TopologicalSpace.Opens.coe_disjoint]
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs⟩ ⟨t, ht⟩
    rw [hf, Scheme.Hom.comp_apply] at hs ht
    exact hij (congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp
      ((Sigma.desc f).isOpenEmbedding.injective (hs.trans ht.symm))))

end AlgebraicGeometry
