/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.Pushout
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Neron.OpenCover

/-!
# Gluing Néron models over an open cover of the base

Let `j : η ⟶ S` be a morphism of schemes and `A` an object of `Over η`. In the arithmetic
application `S` is a connected Dedekind scheme and `j` is the inclusion of its generic point,
which factors through every nonempty open subscheme of `S`. Suppose `S` is covered by two open
subschemes `ιV : SV ⟶ S` and `ιW : SW ⟶ S` through which `j` factors, as `jV ≫ ιV = j` and
`jW ≫ ιW = j`, and that `A` has Néron models `MV` relative to `jV` and `MW` relative to `jW`.
Their restrictions to the overlap `SV ×_S SW` are Néron models of `A` relative to the same
morphism, so they are related by a unique isomorphism compatible with the markings. Gluing `MV`
and `MW` along it gives a Néron model of `A` relative to `j` (`NeronModel.glue`): smoothness,
separatedness and quasi-compactness are local on the target, and so is the Néron mapping property.

By induction this glues Néron models over any finite open cover of `S` through whose members `j`
factors. Conversely a Néron model restricts to each member of the cover, so the existence of a
Néron model is local on the base for such covers (`NeronModel.nonempty_iff_of_iSup_eq_top`).
Over a connected Dedekind scheme this assembles a global Néron model from Néron models over a
dense open subscheme and over neighbourhoods of the finitely many remaining closed points.
The cover is finite because the glued model is built by iterating the two-chart gluing; the
properties of the glued model, quasi-compactness included, are local on the target.

## Main results

* `TauCeti.AlgebraicGeometry.Neron.NeronModel.glue`: the Néron model glued from Néron models over
  two open subschemes covering the base, with total space described by
  `TauCeti.AlgebraicGeometry.Neron.NeronModel.isPullback_inl_glueHom`,
  `TauCeti.AlgebraicGeometry.Neron.NeronModel.isPullback_inr_glueHom` and marking by
  `TauCeti.AlgebraicGeometry.Neron.NeronModel.glue_genericι`.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.nonempty_of_isEmpty`: over an empty base every
  object has a Néron model.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.nonempty_iff_of_iSup_eq_top`: for a finite open
  cover of the base through whose members `j` factors, a Néron model exists exactly when one
  exists over each member.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 2, and §1.4, Proposition 1.
* The Stacks Project, Section 26.14, *Gluing schemes* (Tag 01JA).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe u

namespace NeronModel

variable {η S : Scheme.{u}} {j : η ⟶ S} {A : Over η}

section Glue

variable {SV SW : Scheme.{u}} {ιV : SV ⟶ S} {ιW : SW ⟶ S} [IsOpenImmersion ιV]
  [IsOpenImmersion ιW] {jV : η ⟶ SV} {jW : η ⟶ SW}

/-- The isomorphism over the overlap `SV ×_S SW` between the restrictions of `MV` and `MW`: the
unique isomorphism compatible with the markings. -/
private def overlapIso (MV : NeronModel jV A) (MW : NeronModel jW A) (hVW : jV ≫ ιV = jW ≫ ιW) :
    (Over.pullback (pullback.fst ιV ιW)).obj MV.model ≅
      (Over.pullback (pullback.snd ιV ιW)).obj MW.model :=
  (MV.restrict _ _ (pullback.lift_fst jV jW hVW)).extendIso
    (MW.restrict _ _ (pullback.lift_snd jV jW hVW)) (Iso.refl A)

/-- The open immersion of the restriction of `MV` to the overlap `SV ×_S SW` into the total space
of `MW`, through the unique isomorphism of the restrictions of `MV` and `MW` to the overlap
compatible with the markings. -/
def overlapι (MV : NeronModel jV A) (MW : NeronModel jW A) (hVW : jV ≫ ιV = jW ≫ ιW) :
    pullback MV.model.hom (pullback.fst ιV ιW) ⟶ MW.model.left :=
  (overlapIso MV MW hVW).hom.left ≫ pullback.fst MW.model.hom (pullback.snd ιV ιW)

/-- The restriction of `MV` to the overlap is the restriction of `MW`, through `overlapι`. -/
theorem isPullback_overlapι (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hVW : jV ≫ ιV = jW ≫ ιW) :
    IsPullback (overlapι MV MW hVW) (pullback.snd MV.model.hom (pullback.fst ιV ιW))
      MW.model.hom (pullback.snd ιV ιW) :=
  Scheme.isPullback_hom_left_comp_pullback_fst (overlapIso MV MW hVW)

instance (MV : NeronModel jV A) (MW : NeronModel jW A) (hVW : jV ≫ ιV = jW ≫ ιW) :
    IsOpenImmersion (overlapι MV MW hVW) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_overlapι MV MW hVW).flip
    inferInstance

private theorem overlapι_comp (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hVW : jV ≫ ιV = jW ≫ ιW) :
    pullback.fst MV.model.hom (pullback.fst ιV ιW) ≫ MV.model.hom ≫ ιV =
      overlapι MV MW hVW ≫ MW.model.hom ≫ ιW := by
  rw [pullback.condition_assoc, pullback.condition, ← (isPullback_overlapι MV MW hVW).w_assoc]

/-- The structure morphism to `S` of the scheme glued from `MV` and `MW`: the pushout of their
total spaces along the restriction of `MV` to the overlap `SV ×_S SW`, embedded into `MV` by the
projection and into `MW` by `overlapι`. -/
def glueHom (MV : NeronModel jV A) (MW : NeronModel jW A) (hVW : jV ≫ ιV = jW ≫ ιW) :
    pushout (pullback.fst MV.model.hom (pullback.fst ιV ιW)) (overlapι MV MW hVW) ⟶ S :=
  pushout.desc (MV.model.hom ≫ ιV) (MW.model.hom ≫ ιW) (overlapι_comp MV MW hVW)

/-- Over `SV`, the glued scheme is the total space of `MV`. -/
theorem isPullback_inl_glueHom (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hVW : jV ≫ ιV = jW ≫ ιW) :
    IsPullback (pushout.inl _ _) MV.model.hom (glueHom MV MW hVW) ιV :=
  (Scheme.isPullback_pushout_desc_comp_inl (IsPullback.of_hasPullback ιV ιW)
    (IsPullback.of_hasPullback _ _).toCommSq (isPullback_overlapι MV MW hVW) _).flip

/-- Over `SW`, the glued scheme is the total space of `MW`. -/
theorem isPullback_inr_glueHom (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hVW : jV ≫ ιV = jW ≫ ιW) :
    IsPullback (pushout.inr _ _) MW.model.hom (glueHom MV MW hVW) ιW :=
  (Scheme.isPullback_pushout_desc_comp_inr (IsPullback.of_hasPullback ιV ιW)
    (IsPullback.of_hasPullback _ _) (isPullback_overlapι MV MW hVW).toCommSq _).flip

/-- The marking of `MV` exhibits `A` as the base change of the glued scheme along `j`. -/
theorem isPullback_genericι_glueHom (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hV : jV ≫ ιV = j) (hW : jW ≫ ιW = j) :
    IsPullback (MV.genericι ≫ pushout.inl _ _) A.hom (glueHom MV MW (hV.trans hW.symm)) j := by
  subst hV
  exact MV.isPullback_genericι.paste_horiz (isPullback_inl_glueHom MV MW _)

/-- A property of morphisms local on the target holds for the glued structure morphism when it
holds for the structure morphisms of `MV` and `MW`. -/
theorem glueHom_of_isZariskiLocalAtTarget {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P] (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hVW : jV ≫ ιV = jW ≫ ιW) (hcover : ιV.opensRange ⊔ ιW.opensRange = ⊤)
    (hMV : P MV.model.hom) (hMW : P MW.model.hom) : P (glueHom MV MW hVW) :=
  (IsZariskiLocalAtTarget.pushout_desc_comp_iff (IsPullback.of_hasPullback ιV ιW)
    (IsPullback.of_hasPullback _ _) (isPullback_overlapι MV MW hVW) _ hcover).2 ⟨hMV, hMW⟩

/-- The glued scheme has the Néron mapping property relative to `j`: by locality on the base it
suffices to check it over `SV` and over `SW`, where the glued scheme is `MV` and `MW`. -/
theorem neronMappingProperty_glueHom (MV : NeronModel jV A) (MW : NeronModel jW A)
    (hV : jV ≫ ιV = j) (hW : jW ≫ ιW = j) (hcover : ιV.opensRange ⊔ ιW.opensRange = ⊤) :
    NeronMappingProperty j (Over.mk (glueHom MV MW (hV.trans hW.symm))) := by
  -- The open cover of `S` by `SV` (index `true`) and `SW` (index `false`).
  let 𝒰 : S.OpenCover := Scheme.Cover.mkOfCovers Bool (fun b ↦ cond b SV SW)
    (fun b ↦ match b with | true => ιV | false => ιW) (fun x ↦ by
      have hx : x ∈ ιV.opensRange ⊔ ιW.opensRange := hcover ▸ trivial
      rcases hx with hx | hx
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩)
    (by rintro (_ | _) <;> assumption)
  refine (neronMappingProperty_iff_of_openCover (𝒰 := 𝒰) (η' := fun _ ↦ η) (g' := fun _ ↦ 𝟙 η)
    (j' := fun b ↦ match b with | true => jV | false => jW) ?_).2 ?_
  · rintro (_ | _)
    · exact (IsPullback.of_vert_isIso_mono ⟨by simp [hW]⟩ : IsPullback jW (𝟙 η) ιW j)
    · exact (IsPullback.of_vert_isIso_mono ⟨by simp [hV]⟩ : IsPullback jV (𝟙 η) ιV j)
  · rintro (_ | _)
    · exact MW.mappingProperty.of_iso <| Over.isoMk
        (isPullback_inr_glueHom MV MW (hV.trans hW.symm)).isoPullback
        (IsPullback.isoPullback_hom_snd _)
    · exact MV.mappingProperty.of_iso <| Over.isoMk
        (isPullback_inl_glueHom MV MW (hV.trans hW.symm)).isoPullback
        (IsPullback.isoPullback_hom_snd _)

/-- The Néron model of `A` relative to `j` glued from Néron models `MV` relative to `jV` and `MW`
relative to `jW` over two open subschemes `ιV : SV ⟶ S` and `ιW : SW ⟶ S` covering `S`, where
`jV ≫ ιV = j` and `jW ≫ ιW = j`. The total space is the pushout of the total spaces of `MV` and
`MW` along their restrictions to `SV ×_S SW`, identified by the unique isomorphism compatible with
the markings; its marking is that of `MV` (Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4,
Proposition 1). The body is exposed so that `(glue MV MW hV hW hcover).model` is definitionally
`Over.mk (glueHom MV MW _)`. -/
@[expose]
def glue (MV : NeronModel jV A) (MW : NeronModel jW A) (hV : jV ≫ ιV = j) (hW : jW ≫ ιW = j)
    (hcover : ιV.opensRange ⊔ ιW.opensRange = ⊤) : NeronModel j A where
  model := Over.mk (glueHom MV MW (hV.trans hW.symm))
  genericIso := Over.isoMk (isPullback_genericι_glueHom MV MW hV hW).isoPullback.symm
    (IsPullback.isoPullback_inv_snd _)
  smooth :=
    have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
    glueHom_of_isZariskiLocalAtTarget (P := @Smooth) MV MW _ hcover MV.smooth MW.smooth
  isSeparated := glueHom_of_isZariskiLocalAtTarget (P := @IsSeparated) MV MW _ hcover
    MV.isSeparated MW.isSeparated
  quasiCompact := glueHom_of_isZariskiLocalAtTarget (P := @QuasiCompact) MV MW _ hcover
    MV.quasiCompact MW.quasiCompact
  mappingProperty := neronMappingProperty_glueHom MV MW hV hW hcover

@[simp]
theorem glue_model (MV : NeronModel jV A) (MW : NeronModel jW A) (hV : jV ≫ ιV = j)
    (hW : jW ≫ ιW = j) (hcover : ιV.opensRange ⊔ ιW.opensRange = ⊤) :
    (glue MV MW hV hW hcover).model = Over.mk (glueHom MV MW (hV.trans hW.symm)) :=
  (rfl)

/-- The marked fibre map of the glued Néron model is that of `MV`, followed by the inclusion of
the total space of `MV` into the glued scheme. -/
@[simp]
theorem glue_genericι (MV : NeronModel jV A) (MW : NeronModel jW A) (hV : jV ≫ ιV = j)
    (hW : jW ≫ ιW = j) (hcover : ιV.opensRange ⊔ ιW.opensRange = ⊤) :
    (glue MV MW hV hW hcover).genericι = MV.genericι ≫ pushout.inl _ _ :=
  ((glue MV MW hV hW hcover).genericIso_inv_left_fst).symm.trans
    (isPullback_genericι_glueHom MV MW hV hW).isoPullback_hom_fst

end Glue

/-- Over an empty base every object `A` has a Néron model: `j` is then an isomorphism of empty
schemes, and `A` itself, regarded as an `S`-scheme, is its own Néron model. -/
theorem nonempty_of_isEmpty [IsEmpty S] : Nonempty (NeronModel j A) :=
  ⟨{ model := (Over.map j).obj A
     genericIso := (asIso ((Over.mapPullbackAdj j).unit.app A)).symm
     smooth := by dsimp; infer_instance
     isSeparated := by dsimp; infer_instance
     quasiCompact := by dsimp; infer_instance
     mappingProperty := .of_isIso _ }⟩

/-- If `T ≤ V ⊔ W` for opens `V, W ≤ T`, the inclusions of `V` and `W` into `T` cover `T`. -/
private theorem opensRange_homOfLE_sup_eq_top {X : Scheme.{u}} {T V W : X.Opens} (hV : V ≤ T)
    (hW : W ≤ T) (h : T ≤ V ⊔ W) :
    (X.homOfLE hV).opensRange ⊔ (X.homOfLE hW).opensRange = ⊤ := by
  ext x
  simpa [Scheme.opensRange_homOfLE] using (h x.property : T.ι x ∈ V ⊔ W)

/-- Néron models over the members `U i` of a family of opens glue, by induction, to a Néron model
over the union of any finite subfamily. -/
private theorem nonempty_of_finset {ι : Type*} {U : ι → S.Opens} {jU : ∀ i, η ⟶ U i}
    (hj : ∀ i, jU i ≫ (U i).ι = j) (hM : ∀ i, Nonempty (NeronModel (jU i) A)) (s : Finset ι)
    (jT : η ⟶ (⨆ i ∈ s, U i).toScheme) (hjT : jT ≫ (⨆ i ∈ s, U i).ι = j) :
    Nonempty (NeronModel jT A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (⨆ i ∈ (∅ : Finset ι), U i).toScheme := ⟨fun x ↦ by simpa using x.property⟩
    exact nonempty_of_isEmpty
  | insert a s _ ih =>
    obtain ⟨MU⟩ := hM a
    rcases s.eq_empty_or_nonempty with hs | ⟨i₀, hi₀⟩
    · exact ⟨MU.restrict (S.homOfLE (by simp [hs])) jT (by simp [← cancel_mono (U a).ι, hj, hjT])⟩
    obtain ⟨MV⟩ := ih (jU i₀ ≫ S.homOfLE (le_biSup U hi₀)) (by simp [hj])
    -- Glue the model over `⨆ i ∈ s, U i` and the model over `U a` inside their union.
    have hsT : ⨆ i ∈ s, U i ≤ ⨆ i ∈ insert a s, U i := biSup_mono fun _ ↦ Finset.mem_insert_of_mem
    have haT : U a ≤ ⨆ i ∈ insert a s, U i := le_biSup U (Finset.mem_insert_self a s)
    exact ⟨MV.glue MU (ιV := S.homOfLE hsT) (ιW := S.homOfLE haT)
      (by simp [← cancel_mono (⨆ i ∈ insert a s, U i).ι, hj, hjT])
      (by simp [← cancel_mono (⨆ i ∈ insert a s, U i).ι, hj, hjT])
      (opensRange_homOfLE_sup_eq_top hsT haT (by rw [Finset.iSup_insert, sup_comm]))⟩

/-- **Existence of Néron models is local on the base.** Let `U` be a finite family of opens
covering `S` through each of which `j` factors, as `jU i ≫ (U i).ι = j`; over a connected Dedekind
scheme with `j` the inclusion of the generic point, any finite cover by nonempty opens. Then `A`
has a Néron model relative to `j` exactly when it has one relative to each `jU i`: a Néron model
restricts to each `U i`, and Néron models over the `U i` glue (Bosch–Lütkebohmert–Raynaud,
*Néron Models*, §1.4, Proposition 1). Finiteness of the cover is only used by the proof, which
glues one member at a time. -/
theorem nonempty_iff_of_iSup_eq_top {ι : Type*} [Finite ι] {U : ι → S.Opens}
    (hU : ⨆ i, U i = ⊤) {jU : ∀ i, η ⟶ U i} (hj : ∀ i, jU i ≫ (U i).ι = j) :
    Nonempty (NeronModel j A) ↔ ∀ i, Nonempty (NeronModel (jU i) A) := by
  refine ⟨fun ⟨M⟩ i ↦ ⟨M.restrict (U i).ι (jU i) (hj i)⟩, fun hM ↦ ?_⟩
  have : Fintype ι := Fintype.ofFinite ι
  have : IsIso (⨆ i ∈ Finset.univ, U i).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simpa using hU)
  obtain ⟨M⟩ := nonempty_of_finset hj hM Finset.univ (j ≫ inv (⨆ i ∈ Finset.univ, U i).ι)
    (by simp)
  exact ⟨M.restrict (inv (⨆ i ∈ Finset.univ, U i).ι) j rfl⟩

end NeronModel

end TauCeti.AlgebraicGeometry.Neron
