/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.Neron.BaseChange
public import TauCeti.AlgebraicGeometry.Neron.Localization
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.AbelianScheme.SpreadingOut
import TauCeti.AlgebraicGeometry.Fibers.GenericExtension
import TauCeti.AlgebraicGeometry.Limits.SpreadOut.Stalk
import TauCeti.AlgebraicGeometry.Neron.AbelianScheme
import TauCeti.AlgebraicGeometry.Neron.Gluing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Global Néron models from local ones over a Dedekind scheme

Let `S` be an integral Noetherian scheme of dimension at most one, for instance a connected
Dedekind scheme, with function field `K`, and let `A` be a scheme over `K`. If `A` has a Néron model
over a nonempty open `U` of `S` and a Néron model over the local ring at each of the finitely many
points outside `U`, then these glue to a Néron model over `S`. All Néron models here are of finite
type. The restriction of the glued model to `U` and its localizations at the points outside `U` are
the given models, up to the unique isomorphisms compatible with the markings.

To glue, the model over `Spec 𝒪_{S,s}` is spread out to a smooth separated `S`-scheme `Y` of finite
type. The marking of the model over `U` spreads out to a morphism from that model to `Y` over a
nonempty open `W ⊆ U`. Hence `Y` has the Néron mapping property over the open set `W ∪ {s}`: a
generic morphism extends near the points over `s` by the mapping property over `Spec 𝒪_{S,s}`, and
near the points over `W` through the model over `U`. Finitely many such open sets and `U` cover `S`,
and Néron models over the members of a finite open cover glue
(`TauCeti.AlgebraicGeometry.Neron.NeronModel.nonempty_iff_of_iSup_eq_top`).

An abelian scheme over `U`, with `S` normal, is a Néron model over `U`. Since an abelian variety
over `K` extends to an abelian scheme over some nonempty open, it has a Néron model over `S` as soon
as it has one over each local ring of `S`.

## Main results

* `TauCeti.AlgebraicGeometry.Neron.NeronModel.nonempty_iff_opens_and_stalk`: `A` has a Néron model
  over `S` exactly when it has one over `U` and over the local rings at the points outside `U`.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.exists_restrict_iso_localize_iso`: the glued model
  restricts to the given ones.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.nonempty_localize_iso_of_mem`: at a point of `U` the
  localization of a Néron model over `S` is the base change of the model over `U`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.neronModelOpens`: an abelian scheme over `U` as a Néron
  model over `U` of its fibre over the generic point of `S`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.exists_neronModel`: the gluing of an abelian scheme over
  `U` and Néron models over the local rings outside `U`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.nonempty_neronModel_iff_forall_stalk`: an abelian
  variety over the function field has a Néron model over `S` exactly when it has one over each local
  ring of `S`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Lemma 5, and §1.4, Proposition 1 and Theorem 3.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace Neron.NeronModel

variable {S : Scheme.{u}} [IsIntegral S] {A : Over (Spec S.functionField)}

/-- Let `M` be a Néron model of `A` over an open `U` of `S`, and let `ψ` be a morphism over `S` from
the part of `M` over an open `W ⊆ S` to an `S`-scheme `Y` with generic fibre `A`, compatible with
the markings `M.genericι` and `γ`. Let `f : Z ⟶ S` be smooth and `z` a point of `Z` over `W ⊓ U`.
Every morphism `v` over `S` from the generic fibre of `Z` to `Y` extends to an open neighbourhood of
`z`: extend it to a morphism into `M` and compose with `ψ`. -/
private theorem exists_opens_hom_of_hom {U W : S.Opens} {hU : genericPoint S ∈ U}
    (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) {Y : Scheme.{u}} {q : Y ⟶ S}
    {γ : A.left ⟶ Y} (sq : IsPullback γ A.hom q (S.fromSpecStalk (genericPoint S)))
    (ψ : ((M.model.hom ≫ U.ι) ⁻¹ᵁ W).toScheme ⟶ Y)
    (hψ : ψ ≫ q = ((M.model.hom ≫ U.ι) ⁻¹ᵁ W).ι ≫ M.model.hom ≫ U.ι)
    (hγ : ∀ {T : Scheme.{u}} (b : T ⟶ (M.model.hom ≫ U.ι) ⁻¹ᵁ W) (c : T ⟶ A.left),
      c ≫ M.genericι = b ≫ ((M.model.hom ≫ U.ι) ⁻¹ᵁ W).ι → b ≫ ψ = c ≫ γ)
    {Z : Scheme.{u}} (f : Z ⟶ S) [Smooth f]
    (v : pullback f (S.fromSpecStalk (genericPoint S)) ⟶ Y)
    (hv : v ≫ q = pullback.fst _ _ ≫ f) {z : Z} (hz : f z ∈ W ⊓ U) :
    ∃ (V : Z.Opens) (e : V.toScheme ⟶ Y), z ∈ V ∧ e ≫ q = V.ι ≫ f ∧
      ∀ {T : Scheme.{u}} (b : T ⟶ V) (c : T ⟶ pullback f (S.fromSpecStalk (genericPoint S))),
        c ≫ pullback.fst _ _ = b ≫ V.ι → b ≫ e = c ≫ v := by
  -- `v` as a morphism to `A`.
  let l : pullback f (S.fromSpecStalk (genericPoint S)) ⟶ A.left :=
    sq.lift v (pullback.snd _ _) (hv.trans pullback.condition)
  have hl₁ : l ≫ γ = v := sq.lift_fst _ _ _
  have hl₂ : l ≫ A.hom = pullback.snd _ _ := sq.lift_snd _ _ _
  -- Extend it to the part of `Z` over `U`.
  let r : pullback (f ∣_ U) (U.fromSpecStalkOfMem (genericPoint S) hU) ⟶
      pullback f (S.fromSpecStalk (genericPoint S)) :=
    pullback.lift (pullback.fst _ _ ≫ (f ⁻¹ᵁ U).ι) (pullback.snd _ _) (by
      rw [Category.assoc, ← morphismRestrict_ι, pullback.condition_assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι])
  obtain ⟨g, ⟨hg, hgr⟩, -⟩ := mappingProperty_iff_existsUnique_hom.1 M.mappingProperty (f ∣_ U)
    inferInstance (r ≫ l ≫ M.genericι) (by
      rw [Category.assoc, Category.assoc, M.genericι_comp_hom, reassoc_of% hl₂,
        pullback.lift_snd_assoc, pullback.condition])
  -- Restrict to the part over `W ⊓ U`, which maps to the source of `ψ`.
  let V : Z.Opens := f ⁻¹ᵁ (W ⊓ U)
  let i : V.toScheme ⟶ f ⁻¹ᵁ U := Z.homOfLE (f.preimage_mono inf_le_right)
  have hi : i ≫ (f ⁻¹ᵁ U).ι = V.ι := Z.homOfLE_ι _
  have hig : i ≫ g ≫ M.model.hom ≫ U.ι = V.ι ≫ f := by
    rw [reassoc_of% hg, morphismRestrict_ι, reassoc_of% hi]
  let k : V.toScheme ⟶ (M.model.hom ≫ U.ι) ⁻¹ᵁ W :=
    IsOpenImmersion.lift ((M.model.hom ≫ U.ι) ⁻¹ᵁ W).ι (i ≫ g) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (i ≫ g ≫ M.model.hom ≫ U.ι) x ∈ W
      rw [hig]
      exact x.property.1)
  have hk : k ≫ ((M.model.hom ≫ U.ι) ⁻¹ᵁ W).ι = i ≫ g := IsOpenImmersion.lift_fac _ _ _
  refine ⟨V, k ≫ ψ, hz, by rw [Category.assoc, hψ, reassoc_of% hk, hig], fun {T} b c hbc ↦ ?_⟩
  let d : T ⟶ pullback (f ∣_ U) (U.fromSpecStalkOfMem (genericPoint S) hU) :=
    pullback.lift (b ≫ i) (c ≫ pullback.snd _ _) (by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Category.assoc, reassoc_of% hi,
        ← reassoc_of% hbc, pullback.condition, Category.assoc, Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι])
  have hdr : d ≫ r = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, hi, hbc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← Category.assoc, hγ (b ≫ k) (c ≫ l) ?_, Category.assoc, hl₁]
  rw [Category.assoc, Category.assoc, hk, ← hdr, Category.assoc, ← hgr, pullback.lift_fst_assoc,
    Category.assoc]

/-- At a point `s` of an open `U`, the localization of a Néron model over `S` is the base change of
any Néron model `M` over `U` with the same generic fibre. In particular, where `M` is an abelian
scheme over `U`, so is the localization at each point of `U`. -/
theorem nonempty_localize_iso_of_mem [IsLocallyNoetherian S]
    (L : NeronModel (S.fromSpecStalk (genericPoint S)) A) {U : S.Opens} {hU : genericPoint S ∈ U}
    (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) {s : S} (hs : s ∈ U) :
    Nonempty ((L.localize s).model ≅
      (Over.pullback (U.fromSpecStalkOfMem s hs)).obj M.model) := by
  obtain ⟨e, -⟩ := existsUnique_iso (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)) M
  exact ⟨(Over.pullbackCompIsoOfEq (U.fromSpecStalkOfMem_ι s hs)).symm.app L.model ≪≫
    (Over.pullback _).mapIso e⟩

variable [IsNoetherian S]

/-- Adding a point to a nonempty open set of an integral Noetherian scheme of dimension at most one
gives an open set, since the complement is a finite set of closed points. -/
private theorem isOpen_insert_of_genericPoint_mem (hS : topologicalKrullDim S ≤ 1) {W : S.Opens}
    (hW : genericPoint S ∈ W) (s : S) : IsOpen (insert s (W : Set S)) := by
  have hfin := Scheme.finite_of_isClosed_of_genericPoint_notMem hS W.isOpen.isClosed_compl
    fun h ↦ h hW
  have h : (insert s (W : Set S))ᶜ = ⋃ t ∈ (insert s (W : Set S))ᶜ, {t} :=
    (Set.biUnion_of_singleton _).symm
  rw [← isClosed_compl_iff, h]
  exact (hfin.subset (Set.compl_subset_compl.2 (Set.subset_insert _ _))).isClosed_biUnion
    fun t ht ↦ Scheme.isClosed_singleton_of_ne_genericPoint hS fun h ↦ ht (.inr (h ▸ hW))

/-- **Spreading out a local Néron model.** Let `S` be an integral Noetherian scheme of dimension at
most one, `M` a Néron model of `A` over a nonempty open `U`, and `N` a Néron model of `A` over the
local ring at a point `s`. Then `A` has a Néron model over an open neighbourhood of `s`. -/
private theorem exists_opens_nonempty_of_stalk (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    {hU : genericPoint S ∈ U} (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) {s : S}
    (N : NeronModel (genericToStalk s) A) :
    ∃ (V : S.Opens) (hV : genericPoint S ∈ V), s ∈ V ∧
      Nonempty (NeronModel (V.fromSpecStalkOfMem (genericPoint S) hV) A) := by
  -- Spread `N` out to an `S`-scheme `Y`.
  obtain ⟨Y, q, a, _, _, _, sqa⟩ := exists_smooth_isPullback_fromSpecStalk s N.model.hom
  have sq : IsPullback (N.genericι ≫ a) A.hom q (S.fromSpecStalk (genericPoint S)) := by
    rw [← genericToStalk_fromSpecStalk s]
    exact N.isPullback_genericι.paste_horiz sqa
  -- The marking of `M` spreads out to a morphism `ψ` to `Y` over an open `W`.
  have sqM : IsPullback M.genericι A.hom (M.model.hom ≫ U.ι)
      (S.fromSpecStalk (genericPoint S)) := by
    have := M.isPullback_genericι.paste_vert (.of_id_snd_comp_mono _ U.ι)
    rwa [Category.comp_id, Scheme.Opens.fromSpecStalkOfMem_ι] at this
  obtain ⟨W, ψ, hW, hψ, hψγ⟩ := (M.model.hom ≫ U.ι).exists_opens_hom_of_pullback_fromSpecStalk q
    (genericPoint S) (sqM.isoPullback.inv ≫ N.genericι ≫ a) (by
      rw [Category.assoc, sq.w, sqM.isoPullback_inv_snd_assoc, pullback.condition])
  -- `Y` has the mapping property over the open set `(W ⊓ U) ∪ {s}`.
  let V : S.Opens := ⟨_, isOpen_insert_of_genericPoint_mem hS (W := W ⊓ U) ⟨hW, hU⟩ s⟩
  have hV : genericPoint S ∈ V := .inr ⟨hW, hU⟩
  have hsV : s ∈ V := .inl rfl
  have : LocallyOfFinitePresentation (Over.mk q).hom :=
    inferInstanceAs (LocallyOfFinitePresentation q)
  have hsN : NeronMappingProperty (genericToStalk s)
      ((Over.pullback (S.fromSpecStalk s)).obj (Over.mk q)) :=
    N.mappingProperty.of_iso (Over.isoMk sqa.isoPullback sqa.isoPullback_hom_snd)
  have hVX : NeronMappingProperty (V.fromSpecStalkOfMem (genericPoint S) hV)
      ((Over.pullback V.ι).obj (Over.mk q)) := by
    refine (mappingProperty_pullback_iff_existsUnique_hom
      (V.fromSpecStalkOfMem_ι (genericPoint S) hV)).2 fun Z f hf v hv ↦ ?_
    have : Smooth f := hf
    obtain ⟨g, hg, hgv⟩ := exists_pullback_fst_comp_eq_of_forall_exists_opens (f ≫ V.ι) q v
        fun z ↦ by
      by_cases hz : (f ≫ V.ι) z = s
      · exact NeronMappingProperty.exists_opens_hom_of_stalk hsN (f ≫ V.ι) v hv hz
      · refine exists_opens_hom_of_hom M sq ψ hψ (fun {T} b c hbc ↦ ?_) (f ≫ V.ι) v hv ?_
        · rw [hψγ b (c ≫ sqM.isoPullback.hom) (by
            rw [Category.assoc, sqM.isoPullback_hom_fst, hbc]), Category.assoc,
            Iso.hom_inv_id_assoc]
        · exact (f z).property.resolve_left hz
    exact ⟨g, ⟨hg, hgv⟩, fun h ⟨hh, hhv⟩ ↦
      ext_of_pullback_fst_comp_eq (f ≫ V.ι) q hh hg (hhv.trans hgv.symm)⟩
  have sqV : IsPullback (pullback.lift (N.genericι ≫ a)
      (A.hom ≫ V.fromSpecStalkOfMem (genericPoint S) hV) (by
        rw [sq.w, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι])) A.hom
      (pullback.snd q V.ι) (V.fromSpecStalkOfMem (genericPoint S) hV) := by
    refine .of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback q V.ι)
    rw [pullback.lift_fst, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact sq
  exact ⟨V, hV, hsV, ⟨.ofIsPullback sqV hVX⟩⟩

/-- **Gluing Néron models over a Dedekind base.** Let `S` be an integral Noetherian scheme of
dimension at most one, for instance a connected Dedekind scheme, `U` a nonempty open of `S` and `A`
a scheme over the function field. Then `A` has a Néron model over `S` exactly when it has a Néron
model over `U` and a Néron model over the local ring at each of the finitely many points outside `U`
(Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4, Proposition 1). -/
theorem nonempty_iff_opens_and_stalk (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    (hU : genericPoint S ∈ U) :
    Nonempty (NeronModel (S.fromSpecStalk (genericPoint S)) A) ↔
      Nonempty (NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) ∧
        ∀ s ∉ U, Nonempty (NeronModel (genericToStalk s) A) := by
  refine ⟨fun ⟨M⟩ ↦ ⟨⟨M.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)⟩, fun s _ ↦ ⟨M.localize s⟩⟩,
    fun ⟨⟨M⟩, hN⟩ ↦ ?_⟩
  choose V hV hsV hVM using fun s : ((U : Set S)ᶜ : Set S) ↦
    exists_opens_nonempty_of_stalk hS M (hN s s.property).some
  have : Finite ((U : Set S)ᶜ : Set S) :=
    Scheme.finite_of_isClosed_of_genericPoint_notMem hS U.isOpen.isClosed_compl fun h ↦ h hU
  let V' : Option ((U : Set S)ᶜ : Set S) → S.Opens := fun i ↦ i.elim U V
  have hV' (i) : genericPoint S ∈ V' i := by
    cases i
    exacts [hU, hV _]
  refine (nonempty_iff_of_iSup_eq_top (U := V')
    (jU := fun i ↦ (V' i).fromSpecStalkOfMem (genericPoint S) (hV' i)) ?_
    fun i ↦ (V' i).fromSpecStalkOfMem_ι _ (hV' i)).2 ?_
  · refine top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ?_
    by_cases hx : x ∈ U
    exacts [⟨none, hx⟩, ⟨some ⟨x, hx⟩, hsV _⟩]
  · rintro (_ | s)
    exacts [⟨M⟩, hVM s]

/-- **Gluing Néron models over a Dedekind base, with prescribed restrictions.** Let `S` be an
integral Noetherian scheme of dimension at most one, `M` a Néron model of `A` over a nonempty open
`U`, and `N s` a Néron model of `A` over the local ring at each point `s ∉ U`. There is a Néron
model `L` of `A` over `S` whose restriction to `U` is `M` and whose localization at each `s ∉ U` is
`N s`, by unique isomorphisms compatible with the markings. -/
theorem exists_restrict_iso_localize_iso (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    {hU : genericPoint S ∈ U} (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A)
    (N : ∀ s ∉ U, NeronModel (genericToStalk s) A) :
    ∃ L : NeronModel (S.fromSpecStalk (genericPoint S)) A,
      (∃! e : (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)).model ≅ M.model,
        (Over.pullback (U.fromSpecStalkOfMem (genericPoint S) hU)).map e.hom ≫ M.genericIso.hom =
          (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)).genericIso.hom) ∧
      ∀ s hs, ∃! e : (L.localize s).model ≅ (N s hs).model,
        (Over.pullback (genericToStalk s)).map e.hom ≫ (N s hs).genericIso.hom =
          (L.localize s).genericIso.hom := by
  obtain ⟨L⟩ := (nonempty_iff_opens_and_stalk hS hU).2 ⟨⟨M⟩, fun s hs ↦ ⟨N s hs⟩⟩
  exact ⟨L, existsUnique_iso _ _, fun s hs ↦ existsUnique_iso _ _⟩

end Neron.NeronModel

namespace AbelianScheme

variable {S : Scheme.{u}} [IsIntegral S] [IsNormalScheme S] {A : Over (Spec S.functionField)}

/-- An abelian scheme over a nonempty open `U` of a connected Dedekind scheme `S` has the Néron
mapping property relative to the generic point of `S`, regarded as a point of `U`. -/
theorem neronMappingProperty_fromSpecStalkOfMem [IsLocallyNoetherian S]
    (hS : topologicalKrullDim S ≤ 1) {U : S.Opens} (hU : genericPoint S ∈ U) (B : AbelianScheme U) :
    Neron.NeronMappingProperty (U.fromSpecStalkOfMem (genericPoint S) hU) B.toOver := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have hgen : genericPoint U = ⟨genericPoint S, hU⟩ :=
    Subtype.ext (genericPoint_eq_of_isOpenImmersion U.ι)
  have hdim : topologicalKrullDim U ≤ 1 :=
    U.ι.isEmbedding.isInducing.topologicalKrullDim_le.trans hS
  have H := Neron.NeronMappingProperty.of_isProper_of_grpObj hdim B.toOver
  rw [hgen] at H
  -- `U.fromSpecStalkOfMem` is the generic point of `U`, up to the isomorphism `t` of local schemes.
  let x : U.toScheme := ⟨genericPoint S, hU⟩
  let t : Spec (U.toScheme.presheaf.stalk x) ⟶ Spec (S.presheaf.stalk (genericPoint S)) :=
    Spec.map (U.ι.stalkMap x)
  -- Instance search does not find this for `f = U.ι` directly.
  have key {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    IsIso (Spec.map (f.stalkMap x)) := inferInstance
  have : IsIso t := key U.ι x
  have ht : t ≫ U.fromSpecStalkOfMem (genericPoint S) hU = U.toScheme.fromSpecStalk x := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact Scheme.SpecMap_stalkMap_fromSpecStalk U.ι
  have sq : IsPullback (U.fromSpecStalkOfMem (genericPoint S) hU) (inv t) (𝟙 _)
      (U.toScheme.fromSpecStalk x) :=
    .of_vert_isIso ⟨by rw [Category.comp_id, IsIso.eq_inv_comp, ht]⟩
  exact (H.pullback sq).of_iso ((Over.pullbackId).app B.toOver)

/-- An abelian scheme over a nonempty open `U` of a connected Dedekind scheme `S`, whose fibre over
the generic point of `S` is identified with `A`, as a Néron model of `A` over `U`. The body is
exposed so that `(B.neronModelOpens hS e).model` is definitionally `B.toOver`. -/
@[expose, simps]
def neronModelOpens [IsLocallyNoetherian S] (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    {hU : genericPoint S ∈ U} (B : AbelianScheme U)
    (e : (B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU)).toOver ≅ A) :
    Neron.NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A where
  model := B.toOver
  genericIso := e
  smooth := inferInstance
  isSeparated := inferInstance
  quasiCompact := inferInstance
  mappingProperty := B.neronMappingProperty_fromSpecStalkOfMem hS hU

/-- **Global Néron models from an abelian scheme and local Néron models.** Let `S` be a connected
Dedekind scheme, expressed as an integral, Noetherian and normal scheme of dimension at most one.
Let `B` be an abelian scheme over a nonempty open `U` with fibre `A` over the generic point of `S`,
and `N s` a Néron model of `A` over the local ring at each point `s ∉ U`. There is a Néron model `L`
of `A` over `S` whose restriction to `U` is `B` and whose localization at each `s ∉ U` is `N s`, by
unique isomorphisms compatible with the markings
(Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4, Theorem 3). -/
theorem exists_neronModel [IsNoetherian S] (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    {hU : genericPoint S ∈ U} (B : AbelianScheme U)
    (e : (B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU)).toOver ≅ A)
    (N : ∀ s ∉ U, Neron.NeronModel (genericToStalk s) A) :
    ∃ L : Neron.NeronModel (S.fromSpecStalk (genericPoint S)) A,
      (∃! i : (Over.pullback U.ι).obj L.model ≅ B.toOver,
        (Over.pullback (U.fromSpecStalkOfMem (genericPoint S) hU)).map i.hom ≫ e.hom =
          (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)).genericIso.hom) ∧
      ∀ s hs, ∃! i : (Over.pullback (S.fromSpecStalk s)).obj L.model ≅ (N s hs).model,
        (Over.pullback (genericToStalk s)).map i.hom ≫ (N s hs).genericIso.hom =
          (L.localize s).genericIso.hom :=
  Neron.NeronModel.exists_restrict_iso_localize_iso hS (B.neronModelOpens hS e) N

end AbelianScheme

/-- **The existence of Néron models is local for the local rings of a Dedekind base.** An abelian
variety `A` over the function field of a connected Dedekind scheme `S` has a Néron model over `S`
exactly when it has a Néron model over every local ring of `S`. By spreading out, `A` extends to an
abelian scheme over a nonempty open of `S`, so only finitely many of the local models are not
abelian schemes. -/
theorem AbelianVariety.nonempty_neronModel_iff_forall_stalk {S : Scheme.{u}} [IsIntegral S]
    [IsNoetherian S] [IsNormalScheme S] (hS : topologicalKrullDim S ≤ 1)
    (A : AbelianVariety S.functionField) :
    Nonempty (Neron.NeronModel (S.fromSpecStalk (genericPoint S)) A.toOver) ↔
      ∀ s : S, Nonempty (Neron.NeronModel (genericToStalk s) A.toOver) := by
  refine ⟨fun ⟨M⟩ s ↦ ⟨M.localize s⟩, fun H ↦ ?_⟩
  obtain ⟨U, hU, B, ⟨e⟩⟩ := A.exists_abelianScheme_opens
  exact (Neron.NeronModel.nonempty_iff_opens_and_stalk hS hU).2
    ⟨⟨B.neronModelOpens hS (AbelianScheme.toOverFunctor.mapIso e)⟩, fun s _ ↦ H s⟩

end TauCeti.AlgebraicGeometry
