/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# The determinant of an extension of vector bundles of locally constant rank

Let `0 → E → F → G → 0` be a short exact sequence of finite locally free sheaves on a scheme `X`.
Their ranks are only locally constant, with `rank F = rank E + rank G`, and the determinant
`det E` is the invertible sheaf `⋀^{rank E} E` (`FiniteLocallyFreeSheaf.det`). This file constructs
the isomorphism

`det E ⊗ det G ≅ det F`

of invertible sheaves (`FiniteLocallyFreeSheaf.detShortExactIso`), and deduces that the class of
`det F` in the Picard group is the product of the classes of `det E` and `det G`
(`LineBundleClass.mk_det_of_shortExact`).

Over an open `U` on which `E` and `G` have constant ranks `a` and `b`, the restricted sequence is
a short exact sequence of vector bundles of constant ranks, and the isomorphism there
(`FiniteLocallyFreeSheaf.restrictDetShortExactIso`) is, through the identifications of the
restricted determinants with top exterior powers, the constant-rank determinant of the extension
`FiniteLocallyFreeSheaf.determinantShortExactIso`, which wedges sections of `E` with lifts of
sections of `G`, the subsheaf first. The loci `{rank E = a} ∩ {rank G = b}` form a cover
of `X` by pairwise disjoint opens, along which these isomorphisms glue
(`Scheme.Modules.isoOfClopenCover`); the glued isomorphism restricts to them
(`FiniteLocallyFreeSheaf.pullback_map_detShortExactIso_hom`).

The isomorphism is natural for isomorphisms of short exact sequences
(`FiniteLocallyFreeSheaf.detShortExactIso_naturality`). A morphism of invertible sheaves is
determined by its restrictions to the loci `{rank E = a} ∩ {rank G = b}`, and on each of them
naturality is that of the constant-rank determinant `determinantShortExactIso_naturality`, read
through the restricted identifications `pullbackDetIsoDeterminant`, which are natural
(`pullbackDetIsoDeterminant_naturality`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictDetShortExactIso`: over an open where
  `E` and `G` have constant ranks, the determinant of the restricted extension;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.detShortExactIso`: the isomorphism
  `det E ⊗ det G ≅ det F` of invertible sheaves;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.detShortExactIso_naturality`: it is natural for
  isomorphisms of short exact sequences;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_shortExact`: the class of `det F` in the
  Picard group is the product of the classes of `det E` and `det G`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_toFiniteLocallyFree`: a line bundle `L`, viewed
  as a finite locally free sheaf, has determinant class `[L]`.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)
* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
* [The Stacks Project, Tag 0FJC](https://stacks.math.columbia.edu/tag/0FJC)
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open scoped Function

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
  {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}

/-- **The determinant of an extension over an open of constant ranks.** Over an open `U` on which
`E` and `G` have constant ranks `a` and `b`, the isomorphism `det E ⊗ det G ≅ det F` of the
restrictions to `U`: the constant-rank determinant `determinantShortExactIso` of the restricted
extension `0 → E|_U → F|_U → G|_U → 0`, read through the comparisons `pullbackDetIso` and
`detIsoDeterminant` of the restricted determinants with the top exterior powers `⋀ᵃ (E|_U)`,
`⋀ᵇ (G|_U)` and `⋀ᵃ⁺ᵇ (F|_U)`. The constant-rank isomorphism wedges sections of `E|_U` with lifts
of sections of `G|_U`, the subsheaf first. -/
def restrictDetShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) (U : X.Opens)
    {a b : ℕ} (ha : ∀ x ∈ U, E.rank x = a) (hb : ∀ x ∈ U, G.rank x = b) :
    (InvertibleSheaf.pullback U.ι).obj (InvertibleSheaf.tensorProduct (det E) (det G)) ≅
      (InvertibleSheaf.pullback U.ι).obj (det F) :=
  InvertibleSheaf.pullbackTensorProductIso U.ι (det E) (det G) ≪≫
    InvertibleSheaf.tensorProductCongrLeft
      (pullbackDetIsoDeterminant U.ι E fun x ↦ ha _ x.property) ≪≫
    InvertibleSheaf.tensorProductCongrRight
      (pullbackDetIsoDeterminant U.ι G fun x ↦ hb _ x.property) ≪≫
    determinantShortExactIso (E := pullbackFixedRank U.ι E fun x ↦ ha _ x.property)
      (G := pullbackFixedRank U.ι G fun x ↦ hb _ x.property)
      (F := pullbackFixedRank U.ι F fun x ↦ (rank_apply_of_shortExact h _).trans
        (congrArg₂ (· + ·) (ha _ x.property) (hb _ x.property)))
      (h.map_of_exact (Scheme.Modules.pullback U.ι)) ≪≫
    (pullbackDetIsoDeterminant U.ι F _).symm

/-- The forward map of `restrictDetShortExactIso`: the restricted tensor product is compared with
`⋀ᵃ (E|_U) ⊗ ⋀ᵇ (G|_U)` through `pullbackTensorProductIso` and `pullbackDetIsoDeterminant`, then
mapped by the constant-rank determinant `determinantShortExactIso` of the restricted extension to
`⋀ᵃ⁺ᵇ (F|_U)`, which `pullbackDetIsoDeterminant` identifies with the restriction of `det F`. -/
theorem restrictDetShortExactIso_hom (h : (ShortComplex.mk f g hz).ShortExact) (U : X.Opens)
    {a b : ℕ} (ha : ∀ x ∈ U, E.rank x = a) (hb : ∀ x ∈ U, G.rank x = b) :
    (restrictDetShortExactIso h U ha hb).hom =
      (InvertibleSheaf.pullbackTensorProductIso U.ι (det E) (det G)).hom ≫
        (InvertibleSheaf.tensorProductCongrLeft
          (pullbackDetIsoDeterminant U.ι E fun x ↦ ha _ x.property)).hom ≫
        (InvertibleSheaf.tensorProductCongrRight
          (pullbackDetIsoDeterminant U.ι G fun x ↦ hb _ x.property)).hom ≫
        (determinantShortExactIso (E := pullbackFixedRank U.ι E fun x ↦ ha _ x.property)
          (G := pullbackFixedRank U.ι G fun x ↦ hb _ x.property)
          (F := pullbackFixedRank U.ι F fun x ↦ (rank_apply_of_shortExact h _).trans
            (congrArg₂ (· + ·) (ha _ x.property) (hb _ x.property)))
          (h.map_of_exact (Scheme.Modules.pullback U.ι))).hom ≫
        (pullbackDetIsoDeterminant U.ι F _).inv :=
  (rfl)

/- Membership in the open set `(E.rankLocus n).toOpens` is membership in the clopen set
`E.rankLocus n` by definition (`Clopens.toOpens` keeps the carrier), so `mem_rankLocus` applies
to it directly, as `LocallyConstant.mem_fiberClopens` does in
`LocallyConstant.iSup_toOpens_fiberClopens`. -/

/-- The open set where `E` has rank `a` and `G` has rank `b`. -/
private abbrev rankPairLocus (E G : FiniteLocallyFreeSheaf X) (p : ULift.{u} (ℕ × ℕ)) :
    X.Opens :=
  (E.rankLocus p.down.1).toOpens ⊓ (G.rankLocus p.down.2).toOpens

private lemma iSup_rankPairLocus (E G : FiniteLocallyFreeSheaf X) :
    ⨆ p, rankPairLocus E G p = ⊤ :=
  (Equiv.ulift.surjective.iSup_comp _).trans (iSup_toOpens_rankLocus_inf_toOpens_rankLocus E G)

private lemma pairwise_disjoint_rankPairLocus (E G : FiniteLocallyFreeSheaf X) :
    Pairwise (Disjoint on rankPairLocus E G) := by
  intro p q hpq
  refine disjoint_iff_inf_le.2 fun x ⟨hp, hq⟩ ↦ hpq (ULift.ext (Prod.ext ?_ ?_))
  · exact (mem_rankLocus.1 hp.1).symm.trans (mem_rankLocus.1 hq.1)
  · exact (mem_rankLocus.1 hp.2).symm.trans (mem_rankLocus.1 hq.2)

/-- The determinant of the extension, pulled back to the locus where `E` and `G` have ranks
`p = (a, b)`, as an isomorphism of pulled-back `𝒪_X`-modules. -/
private def pullbackRankPairLocusIso (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (Scheme.Modules.pullback (rankPairLocus E G p).ι).obj
        (InvertibleSheaf.tensorProduct (det E) (det G)).obj ≅
      (Scheme.Modules.pullback (rankPairLocus E G p).ι).obj (det F).obj :=
  (SheafOfModules.isInvertible _).ι.mapIso
    (restrictDetShortExactIso h (rankPairLocus E G p)
      (fun _ hx ↦ mem_rankLocus.1 hx.1) fun _ hx ↦ mem_rankLocus.1 hx.2)

/-- The forward map of `pullbackRankPairLocusIso` is `restrictDetShortExactIso` on underlying
modules. -/
private lemma pullbackRankPairLocusIso_hom (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (pullbackRankPairLocusIso h p).hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj _ _).symm ≫
        (restrictDetShortExactIso h (rankPairLocus E G p)
          (fun _ hx ↦ mem_rankLocus.1 hx.1)
          fun _ hx ↦ mem_rankLocus.1 hx.2).hom.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj _ _) :=
  -- Both `eqToHom`s are identities: the underlying module of a pulled-back line bundle is the
  -- pulled-back module.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The determinant of the extension, restricted to the locus where `E` and `G` have ranks
`p = (a, b)`, as an isomorphism of restricted `𝒪_X`-modules. -/
private def restrictRankPairLocusIso (h : (ShortComplex.mk f g hz).ShortExact)
    (p : ULift.{u} (ℕ × ℕ)) :
    (restrictFunctor (rankPairLocus E G p).ι).obj
        (InvertibleSheaf.tensorProduct (det E) (det G)).obj ≅
      (restrictFunctor (rankPairLocus E G p).ι).obj (det F).obj :=
  (restrictFunctorIsoPullback (rankPairLocus E G p).ι).app _ ≪≫ pullbackRankPairLocusIso h p ≪≫
    ((restrictFunctorIsoPullback (rankPairLocus E G p).ι).app _).symm

/-- **The determinant of an extension of vector bundles.** For a short exact sequence
`0 → E → F → G → 0` of finite locally free sheaves, of locally constant ranks, the isomorphism
`det E ⊗ det G ≅ det F` of invertible sheaves. On the locus where `E` and `G` have ranks `a` and
`b` it is `restrictDetShortExactIso` (`pullback_map_detShortExactIso_hom`), the constant-rank
determinant of the restricted extension, which wedges sections of `E` with lifts of sections of
`G`, the subsheaf first. -/
def detShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) :
    InvertibleSheaf.tensorProduct (det E) (det G) ≅ det F :=
  ObjectProperty.isoMk _ <| Scheme.Modules.isoOfClopenCover (rankPairLocus E G)
    (iSup_rankPairLocus E G) (pairwise_disjoint_rankPairLocus E G) (restrictRankPairLocusIso h)

/-- **Characterization of `detShortExactIso`.** Over the locus `{rank E = a} ∩ {rank G = b}`, the
determinant of the extension is the constant-rank determinant `restrictDetShortExactIso` of the
restricted extension. Since these loci cover `X` (`iSup_toOpens_rankLocus_inf_toOpens_rankLocus`),
this determines `detShortExactIso`. -/
theorem pullback_map_detShortExactIso_hom (h : (ShortComplex.mk f g hz).ShortExact) (a b : ℕ) :
    (InvertibleSheaf.pullback
        (Scheme.Opens.ι ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens))).map
        (detShortExactIso h).hom =
      (restrictDetShortExactIso h ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens)
        (fun _ hx ↦ mem_rankLocus.1 hx.1) fun _ hx ↦ mem_rankLocus.1 hx.2).hom := by
  ext1
  have hglue := Scheme.Modules.restrictFunctor_map_isoOfClopenCover_hom (rankPairLocus E G)
    (iSup_rankPairLocus E G) (pairwise_disjoint_rankPairLocus E G) (restrictRankPairLocusIso h)
    ⟨(a, b)⟩
  -- Pullback along the inclusion is restriction, under which the glued isomorphism is the
  -- prescribed local one.
  rw [InvertibleSheaf.pullback_map, ← NatIso.naturality_1 (restrictFunctorIsoPullback _),
    detShortExactIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, hglue]
  simp [restrictRankPairLocusIso, pullbackRankPairLocusIso_hom]

/-- The characterization `pullback_map_detShortExactIso_hom`, over any open equal to the locus
`{rank E = a} ∩ {rank G = b}`. -/
private lemma pullback_map_detShortExactIso_hom_of_eq (h : (ShortComplex.mk f g hz).ShortExact)
    {U : X.Opens} {a b : ℕ} (hU : U = (E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens)
    (ha : ∀ x ∈ U, E.rank x = a) (hb : ∀ x ∈ U, G.rank x = b) :
    (InvertibleSheaf.pullback U.ι).map (detShortExactIso h).hom =
      (restrictDetShortExactIso h U ha hb).hom := by
  subst hU
  exact pullback_map_detShortExactIso_hom h a b

/-- Morphisms of invertible sheaves agreeing after pullback to each locus
`{rank E = a} ∩ {rank G = b}` are equal, since these loci form a cover of `X` by pairwise disjoint
opens. -/
private lemma hom_ext_of_pullback_rankPairLocus (E G : FiniteLocallyFreeSheaf X)
    {L M : InvertibleSheaf X} {φ ψ : L ⟶ M}
    (h : ∀ a b : ℕ,
      (InvertibleSheaf.pullback
          (Scheme.Opens.ι ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens))).map φ =
        (InvertibleSheaf.pullback
          (Scheme.Opens.ι ((E.rankLocus a).toOpens ⊓ (G.rankLocus b).toOpens))).map ψ) :
    φ = ψ := by
  apply ObjectProperty.hom_ext
  apply (Scheme.Modules.clopenCoverHomEquiv (rankPairLocus E G) (iSup_rankPairLocus E G)
    (pairwise_disjoint_rankPairLocus E G) _ _).injective
  funext p
  have hp := congrArg (·.hom) (h p.down.1 p.down.2)
  simp only [InvertibleSheaf.pullback_map, cancel_epi, cancel_mono] at hp
  rw [Scheme.Modules.clopenCoverHomEquiv_apply, Scheme.Modules.clopenCoverHomEquiv_apply,
    ← NatIso.naturality_2 (restrictFunctorIsoPullback _),
    ← NatIso.naturality_2 (restrictFunctorIsoPullback _ ) ψ.hom, hp]

/-- The pullback of an isomorphism of finite locally free sheaves to a locus of constant rank, as an
isomorphism of the fixed-rank pullbacks. -/
private def pullbackFixedRankIso {Y : Scheme.{u}} (i : Y ⟶ X) {E F : FiniteLocallyFreeSheaf X}
    (e : E ≅ F) {r : ℕ} (hE : ∀ x, E.rank (i x) = r) (hF : ∀ x, F.rank (i x) = r) :
    pullbackFixedRank i E hE ≅ pullbackFixedRank i F hF :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((Scheme.Modules.pullback i).mapIso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e)))

/-- `pullbackDetIsoDeterminant_naturality` for an isomorphism, as an equality of isomorphisms. -/
private lemma pullback_mapIso_detCongr_trans_pullbackDetIsoDeterminant {Y : Scheme.{u}}
    (i : Y ⟶ X) {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) {r : ℕ}
    (hE : ∀ x, E.rank (i x) = r) (hF : ∀ x, F.rank (i x) = r) :
    (InvertibleSheaf.pullback i).mapIso (detCongr e) ≪≫ pullbackDetIsoDeterminant i F hF =
      pullbackDetIsoDeterminant i E hE ≪≫
        (determinant Y r).mapIso (pullbackFixedRankIso i e hE hF) :=
  Iso.ext <| by
    have h := pullbackDetIsoDeterminant_naturality i e.hom
      (rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e)) hE hF
    rw [← detCongr_hom_eq_detMap] at h
    -- `pullbackFixedRankIso i e hE hF` is by definition the pullback of `e`.
    exact h

section Naturality

variable {E₁ F₁ G₁ E₂ F₂ G₂ : FiniteLocallyFreeSheaf X}
  {f₁ : E₁.obj ⟶ F₁.obj} {g₁ : F₁.obj ⟶ G₁.obj} {hz₁ : f₁ ≫ g₁ = 0}
  {f₂ : E₂.obj ⟶ F₂.obj} {g₂ : F₂.obj ⟶ G₂.obj} {hz₂ : f₂ ≫ g₂ = 0}

/-- Over an open of constant ranks, the restricted determinants of extensions are natural for
isomorphisms of short exact sequences. -/
private theorem restrictDetShortExactIso_naturality (h₁ : (ShortComplex.mk f₁ g₁ hz₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ hz₂).ShortExact) (eE : E₁ ≅ E₂) (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂)
    (h₁₂ : eE.hom.hom ≫ f₂ = f₁ ≫ eF.hom.hom) (h₂₃ : eF.hom.hom ≫ g₂ = g₁ ≫ eG.hom.hom)
    (U : X.Opens) {a b : ℕ} (ha₁ : ∀ x ∈ U, E₁.rank x = a) (hb₁ : ∀ x ∈ U, G₁.rank x = b)
    (ha₂ : ∀ x ∈ U, E₂.rank x = a) (hb₂ : ∀ x ∈ U, G₂.rank x = b) :
    (InvertibleSheaf.pullback U.ι).map
        ((InvertibleSheaf.tensorProductCongrLeft (detCongr eE)).hom ≫
          (InvertibleSheaf.tensorProductCongrRight (detCongr eG)).hom) ≫
        (restrictDetShortExactIso h₂ U ha₂ hb₂).hom =
      (restrictDetShortExactIso h₁ U ha₁ hb₁).hom ≫
        (InvertibleSheaf.pullback U.ι).map (detCongr eF).hom := by
  have hF₁ : ∀ x : U, F₁.rank (U.ι x) = a + b := fun x ↦ (rank_apply_of_shortExact h₁ _).trans
    (congrArg₂ (· + ·) (ha₁ _ x.property) (hb₁ _ x.property))
  have hF₂ : ∀ x : U, F₂.rank (U.ι x) = a + b := fun x ↦ (rank_apply_of_shortExact h₂ _).trans
    (congrArg₂ (· + ·) (ha₂ _ x.property) (hb₂ _ x.property))
  -- The isomorphisms of determinants restrict to the top exterior powers of the restrictions,
  -- where the constant-rank naturality applies.
  have sF := congrArg Iso.hom
    (pullback_mapIso_detCongr_trans_pullbackDetIsoDeterminant U.ι eF hF₁ hF₂)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at sF
  have sF' : (determinant U (a + b)).map (pullbackFixedRankIso U.ι eF hF₁ hF₂).hom ≫
      (pullbackDetIsoDeterminant U.ι F₂ hF₂).inv =
      (pullbackDetIsoDeterminant U.ι F₁ hF₁).inv ≫
        (InvertibleSheaf.pullback U.ι).map (detCongr eF).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, sF, Iso.inv_hom_id_assoc]
  have s₂ := determinantShortExactIso_naturality (h₁.map_of_exact (Scheme.Modules.pullback U.ι))
    (h₂.map_of_exact (Scheme.Modules.pullback U.ι))
    (pullbackFixedRankIso U.ι eE (fun x ↦ ha₁ _ x.property) (fun x ↦ ha₂ _ x.property))
    (pullbackFixedRankIso U.ι eF hF₁ hF₂)
    (pullbackFixedRankIso U.ι eG (fun x ↦ hb₁ _ x.property) (fun x ↦ hb₂ _ x.property))
    (((Scheme.Modules.pullback U.ι).map_comp _ _).symm.trans
      ((congrArg _ h₁₂).trans ((Scheme.Modules.pullback U.ι).map_comp _ _)))
    (((Scheme.Modules.pullback U.ι).map_comp _ _).symm.trans
      ((congrArg _ h₂₃).trans ((Scheme.Modules.pullback U.ι).map_comp _ _)))
  -- Transports through the two tensor factors commute with each other and compose.
  have hcomm {L L' K K' : InvertibleSheaf U} (e : L ≅ L') (e' : K ≅ K') :
      (InvertibleSheaf.tensorProductCongrRight e').hom ≫
          (InvertibleSheaf.tensorProductCongrLeft e).hom =
        (InvertibleSheaf.tensorProductCongrLeft e).hom ≫
          (InvertibleSheaf.tensorProductCongrRight e').hom := by
    simpa using (congrArg Iso.hom
      (InvertibleSheaf.tensorProductCongrLeft_trans_tensorProductCongrRight e e')).symm
  have hL {L L' L'' K : InvertibleSheaf U} (e : L ≅ L') (e' : L' ≅ L'') :
      (InvertibleSheaf.tensorProductCongrLeft (K := K) e).hom ≫
          (InvertibleSheaf.tensorProductCongrLeft e').hom =
        (InvertibleSheaf.tensorProductCongrLeft (e ≪≫ e')).hom := by
    simp
  have hR {L K K' K'' : InvertibleSheaf U} (e : K ≅ K') (e' : K' ≅ K'') :
      (InvertibleSheaf.tensorProductCongrRight (L := L) e).hom ≫
          (InvertibleSheaf.tensorProductCongrRight e').hom =
        (InvertibleSheaf.tensorProductCongrRight (e ≪≫ e')).hom := by
    simp
  rw [restrictDetShortExactIso_hom, restrictDetShortExactIso_hom, Functor.map_comp,
    Category.assoc, InvertibleSheaf.pullbackTensorProductIso_hom_naturality_right_assoc,
    InvertibleSheaf.pullbackTensorProductIso_hom_naturality_left_assoc, reassoc_of% hcomm,
    reassoc_of% hL, reassoc_of% hR,
    pullback_mapIso_detCongr_trans_pullbackDetIsoDeterminant U.ι eE (fun x ↦ ha₁ _ x.property),
    pullback_mapIso_detCongr_trans_pullbackDetIsoDeterminant U.ι eG (fun x ↦ hb₁ _ x.property),
    ← hL, ← hR]
  simp only [Category.assoc]
  rw [← reassoc_of% hcomm, reassoc_of% s₂, sF']

/-- **Naturality of the determinant of an extension of vector bundles.** Isomorphisms
`E₁ ≅ E₂`, `F₁ ≅ F₂` and `G₁ ≅ G₂` of finite locally free sheaves, of locally constant ranks, that
form an isomorphism from the short exact sequence `0 → E₁ → F₁ → G₁ → 0` to the short exact
sequence `0 → E₂ → F₂ → G₂ → 0` intertwine the isomorphisms `det E₁ ⊗ det G₁ ≅ det F₁` and
`det E₂ ⊗ det G₂ ≅ det F₂` of `detShortExactIso`. -/
@[reassoc]
theorem detShortExactIso_naturality (h₁ : (ShortComplex.mk f₁ g₁ hz₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ hz₂).ShortExact) (eE : E₁ ≅ E₂) (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂)
    (h₁₂ : eE.hom.hom ≫ f₂ = f₁ ≫ eF.hom.hom) (h₂₃ : eF.hom.hom ≫ g₂ = g₁ ≫ eG.hom.hom) :
    (InvertibleSheaf.tensorProductCongrLeft (detCongr eE)).hom ≫
        (InvertibleSheaf.tensorProductCongrRight (detCongr eG)).hom ≫ (detShortExactIso h₂).hom =
      (detShortExactIso h₁).hom ≫ (detCongr eF).hom := by
  have hE := rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso eE)
  have hG := rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso eG)
  -- Both sides are compared on the loci where `E₁` and `G₁`, hence also `E₂` and `G₂`, have
  -- constant ranks.
  refine hom_ext_of_pullback_rankPairLocus E₁ G₁ fun a b ↦ ?_
  have hEa : E₁.rankLocus a = E₂.rankLocus a := by
    ext x
    simp only [SetLike.mem_coe, mem_rankLocus, hE]
  have hGb : G₁.rankLocus b = G₂.rankLocus b := by
    ext x
    simp only [SetLike.mem_coe, mem_rankLocus, hG]
  rw [← Category.assoc, Functor.map_comp, Functor.map_comp _ (detShortExactIso h₁).hom,
    pullback_map_detShortExactIso_hom h₁,
    pullback_map_detShortExactIso_hom_of_eq h₂
      (U := (E₁.rankLocus a).toOpens ⊓ (G₁.rankLocus b).toOpens) (by rw [hEa, hGb])
      (fun x hx ↦ (congrArg (· x) hE).symm.trans (mem_rankLocus.1 hx.1))
      (fun x hx ↦ (congrArg (· x) hG).symm.trans (mem_rankLocus.1 hx.2))]
  exact restrictDetShortExactIso_naturality h₁ h₂ eE eF eG h₁₂ h₂₃ _ _ _ _ _

end Naturality

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
  {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}

/-- **The determinant is multiplicative on extensions.** For a short exact sequence
`0 → E → F → G → 0` of finite locally free sheaves, of locally constant ranks, the class of
`det F` in the Picard group is the product of the classes of `det E` and `det G`. -/
theorem mk_det_of_shortExact (h : (ShortComplex.mk f g hz).ShortExact) :
    mk (det F) = mk (det E) * mk (det G) := by
  rw [← mk_tensorProduct, mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (detShortExactIso h).symm⟩

/-- **The determinant of a line bundle.** The determinant of a line bundle `L`, viewed as a
finite locally free sheaf, has the class of `L` in the Picard group. -/
@[simp]
theorem mk_det_toFiniteLocallyFree (L : InvertibleSheaf X) :
    mk (det ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) = mk L :=
  mk_eq_mk_iff.mpr
    ⟨(SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.detToFiniteLocallyFreeIso L)⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
