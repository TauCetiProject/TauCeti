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
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Fibers.GenericExtension
import TauCeti.AlgebraicGeometry.Limits.SpreadOut.Stalk
import TauCeti.AlgebraicGeometry.Neron.AbelianScheme
import TauCeti.AlgebraicGeometry.Neron.Gluing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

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
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.existsUnique_localize_iso_of_mem`: at a point of `U`
  the localization of a Néron model over `S` is the base change of the model over `U`, by a unique
  isomorphism compatible with the markings.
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
      rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
        Category.assoc, hig, Scheme.Hom.comp_apply]
      exact x.property.1)
  have hk : k ≫ ((M.model.hom ≫ U.ι) ⁻¹ᵁ W).ι = i ≫ g := IsOpenImmersion.lift_fac _ _ _
  refine ⟨V, k ≫ ψ, hz, by rw [Category.assoc, hψ, reassoc_of% hk, hig], fun {T} b c hbc ↦ ?_⟩
  have h : (b ≫ i) ≫ g = c ≫ l ≫ M.genericι :=
    pullback.comp_eq_comp_of_comp_fst_eq (U.fromSpecStalkOfMem_ι _ hU) (morphismRestrict_ι f U).symm
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hgr (by rw [hbc, Category.assoc, hi])
  rw [← Category.assoc, hγ (b ≫ k) (c ≫ l) ?_, Category.assoc, hl₁]
  rw [Category.assoc, Category.assoc, hk, ← h, Category.assoc]

/-- At a point `s` of an open `U`, the localization of a Néron model over `S` is the base change of
any Néron model `M` over `U` with the same generic fibre, by a unique isomorphism compatible with
the markings. In particular, where `M` is an abelian scheme over `U`, so is the localization at each
point of `U`. -/
theorem existsUnique_localize_iso_of_mem [QuasiSeparatedSpace S]
    (L : NeronModel (S.fromSpecStalk (genericPoint S)) A) {U : S.Opens} {hU : genericPoint S ∈ U}
    (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) {s : S} (hs : s ∈ U) :
    ∃! e : (L.localize s).model ≅ (Over.pullback (U.fromSpecStalkOfMem s hs)).obj M.model,
      (L.localize s).genericι ≫ e.hom.left ≫
        pullback.fst M.model.hom (U.fromSpecStalkOfMem s hs) = M.genericι := by
  -- The base change of `M`, marked by `M.genericι`, is a Néron model over `Spec 𝒪_{S,s}`.
  obtain ⟨e₀, -⟩ := existsUnique_iso (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)) M
  have hM : NeronMappingProperty (S.specFunctionFieldToSpecStalk s)
      ((Over.pullback (U.fromSpecStalkOfMem s hs)).obj M.model) :=
    (L.localize s).mappingProperty.of_iso <|
      (Over.pullbackCompIsoOfEq (U.fromSpecStalkOfMem_ι s hs)).symm.app L.model ≪≫
        (Over.pullback _).mapIso e₀
  have sq : IsPullback M.genericι A.hom M.model.hom
      (S.specFunctionFieldToSpecStalk s ≫ U.fromSpecStalkOfMem s hs) := by
    rw [Scheme.Opens.SpecMap_stalkSpecializes_fromSpecStalkOfMem]
    exact M.isPullback_genericι
  have sq' := sq.of_right' (.of_hasPullback M.model.hom (U.fromSpecStalkOfMem s hs))
  obtain ⟨e, he, huniq⟩ := (L.localize s).existsUnique_iso_genericι (.ofIsPullback sq' hM)
  rw [Model.ofIsPullback_genericι] at he
  refine ⟨e, ?_, fun e' he' ↦ huniq e' ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) he).trans (IsPullback.lift_fst _ _ _ _))
  · rw [Model.ofIsPullback_genericι]
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (he'.trans (IsPullback.lift_fst _ _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg _ (Over.w e'.hom)).trans
        ((L.localize s).genericι_comp_hom.trans (IsPullback.lift_snd _ _ _ _).symm))

variable [IsNoetherian S]

/-- **Spreading out a local Néron model.** Let `S` be an integral Noetherian scheme of dimension at
most one, `M` a Néron model of `A` over a nonempty open `U`, and `N` a Néron model of `A` over the
local ring at a point `s`. Then `A` has a Néron model over an open neighbourhood of `s`. -/
private theorem exists_opens_nonempty_of_stalk (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    {hU : genericPoint S ∈ U} (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) {s : S}
    (N : NeronModel (S.specFunctionFieldToSpecStalk s) A) :
    ∃ (V : S.Opens) (hV : genericPoint S ∈ V), s ∈ V ∧
      Nonempty (NeronModel (V.fromSpecStalkOfMem (genericPoint S) hV) A) := by
  -- Spread `N` out to an `S`-scheme `Y`.
  obtain ⟨Y, q, a, _, _, _, sqa⟩ := exists_smooth_isPullback_fromSpecStalk s N.model.hom
  have sq : IsPullback (N.genericι ≫ a) A.hom q (S.fromSpecStalk (genericPoint S)) := by
    rw [← S.specFunctionFieldToSpecStalk_fromSpecStalk s]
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
  let V : S.Opens := ⟨_, Scheme.isOpen_insert_of_genericPoint_mem hS (W := W ⊓ U) ⟨hW, hU⟩ s⟩
  have hV : genericPoint S ∈ V := .inr ⟨hW, hU⟩
  have hsV : s ∈ V := .inl rfl
  have : LocallyOfFinitePresentation (Over.mk q).hom :=
    inferInstanceAs (LocallyOfFinitePresentation q)
  have hsN : NeronMappingProperty (S.specFunctionFieldToSpecStalk s)
      ((Over.pullback (S.fromSpecStalk s)).obj (Over.mk q)) :=
    N.mappingProperty.of_iso (Over.isoMk sqa.isoPullback sqa.isoPullback_hom_snd)
  have hVX : NeronMappingProperty (V.fromSpecStalkOfMem (genericPoint S) hV)
      ((Over.pullback V.ι).obj (Over.mk q)) := by
    refine (mappingProperty_pullback_iff_existsUnique_hom
      (V.fromSpecStalkOfMem_ι (genericPoint S) hV)).2 fun Z f hf v hv ↦ ?_
    have : Smooth f := hf
    refine existsUnique_pullback_fst_comp_eq_of_forall_exists_opens (f ≫ V.ι) q v fun z ↦ ?_
    by_cases hz : (f ≫ V.ι) z = s
    · exact NeronMappingProperty.exists_opens_hom_of_stalk hsN (f ≫ V.ι) v hv hz
    · refine exists_opens_hom_of_hom M sq ψ hψ (fun {T} b c hbc ↦ ?_) (f ≫ V.ι) v hv ?_
      · rw [hψγ b (c ≫ sqM.isoPullback.hom) (by
          rw [Category.assoc, sqM.isoPullback_hom_fst, hbc]), Category.assoc,
          Iso.hom_inv_id_assoc]
      · exact (f z).property.resolve_left hz
  rw [← V.fromSpecStalkOfMem_ι (genericPoint S) hV] at sq
  exact ⟨V, hV, hsV, ⟨.ofIsPullback (sq.of_right' (.of_hasPullback q V.ι)) hVX⟩⟩

/-- **Gluing Néron models over a Dedekind base.** Let `S` be an integral Noetherian scheme of
dimension at most one, for instance a connected Dedekind scheme, `U` a nonempty open of `S` and `A`
a scheme over the function field. Then `A` has a Néron model over `S` exactly when it has a Néron
model over `U` and a Néron model over the local ring at each of the finitely many points outside `U`
(Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4, Proposition 1). -/
theorem nonempty_iff_opens_and_stalk (hS : topologicalKrullDim S ≤ 1) {U : S.Opens}
    (hU : genericPoint S ∈ U) :
    Nonempty (NeronModel (S.fromSpecStalk (genericPoint S)) A) ↔
      Nonempty (NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) ∧
        ∀ s ∉ U, Nonempty (NeronModel (S.specFunctionFieldToSpecStalk s) A) := by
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
    (N : ∀ s ∉ U, NeronModel (S.specFunctionFieldToSpecStalk s) A) :
    ∃ L : NeronModel (S.fromSpecStalk (genericPoint S)) A,
      (∃! e : (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)).model ≅ M.model,
        (Over.pullback (U.fromSpecStalkOfMem (genericPoint S) hU)).map e.hom ≫ M.genericIso.hom =
          (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)).genericIso.hom) ∧
      ∀ s hs, ∃! e : (L.localize s).model ≅ (N s hs).model,
        (Over.pullback (S.specFunctionFieldToSpecStalk s)).map e.hom ≫ (N s hs).genericIso.hom =
          (L.localize s).genericIso.hom := by
  obtain ⟨L⟩ := (nonempty_iff_opens_and_stalk hS hU).2 ⟨⟨M⟩, fun s hs ↦ ⟨N s hs⟩⟩
  exact ⟨L, existsUnique_iso _ _, fun s hs ↦ existsUnique_iso _ _⟩

end Neron.NeronModel

namespace AbelianScheme

variable {S : Scheme.{u}} [IsIntegral S] [IsNormalScheme S] {A : Over (Spec S.functionField)}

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
    (N : ∀ s ∉ U, Neron.NeronModel (S.specFunctionFieldToSpecStalk s) A) :
    ∃ L : Neron.NeronModel (S.fromSpecStalk (genericPoint S)) A,
      (∃! i : (Over.pullback U.ι).obj L.model ≅ B.toOver,
        (Over.pullback (U.fromSpecStalkOfMem (genericPoint S) hU)).map i.hom ≫ e.hom =
          (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)).genericIso.hom) ∧
      ∀ s hs, ∃! i : (Over.pullback (S.fromSpecStalk s)).obj L.model ≅ (N s hs).model,
        (Over.pullback (S.specFunctionFieldToSpecStalk s)).map i.hom ≫ (N s hs).genericIso.hom =
          (L.localize s).genericIso.hom :=
  Neron.NeronModel.exists_restrict_iso_localize_iso hS (B.neronModelOpens hS e) N

end AbelianScheme

/-- **The existence of Néron models is local for the local rings of a Dedekind base.** An abelian
variety `A` over the function field of a connected Dedekind scheme `S` has a Néron model over `S`
exactly when it has a Néron model over every local ring of `S`. -/
theorem AbelianVariety.nonempty_neronModel_iff_forall_stalk {S : Scheme.{u}} [IsIntegral S]
    [IsNoetherian S] [IsNormalScheme S] (hS : topologicalKrullDim S ≤ 1)
    (A : AbelianVariety S.functionField) :
    Nonempty (Neron.NeronModel (S.fromSpecStalk (genericPoint S)) A.toOver) ↔
      ∀ s : S, Nonempty (Neron.NeronModel (S.specFunctionFieldToSpecStalk s) A.toOver) := by
  refine ⟨fun ⟨M⟩ s ↦ ⟨M.localize s⟩, fun H ↦ ?_⟩
  obtain ⟨U, hU, B, ⟨e⟩⟩ := A.exists_abelianScheme_opens
  exact (Neron.NeronModel.nonempty_iff_opens_and_stalk hS hU).2
    ⟨⟨B.neronModelOpens hS (AbelianScheme.toOverFunctor.mapIso e)⟩, fun s _ ↦ H s⟩

end TauCeti.AlgebraicGeometry
