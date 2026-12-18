/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.OpensDiagram
public import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
public import TauCeti.AlgebraicGeometry.AffineScheme.QuasiAffineChart
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Gluing.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal

/-!
# Absolute Noetherian approximation

Every quasi-compact quasi-separated scheme `X` is the limit of a cofiltered diagram, with affine
transition maps, of Noetherian schemes of finite presentation over `ℤ`
(`AlgebraicGeometry.Scheme.exists_isLimit_noetherian`). This generalizes the affine case
`AlgebraicGeometry.Scheme.exists_isLimit_noetherian_of_isAffine`.

The proof first shows that `X` admits an affine morphism to a Noetherian scheme of finite type
over `ℤ` (`AlgebraicGeometry.Scheme.exists_isAffineHom_isNoetherian`), by induction on the number
of affine opens covering `X`. A scheme affine over a Noetherian scheme of finite type over `ℤ` is
such a limit by `AlgebraicGeometry.Scheme.Hom.exists_isLimit_noetherian_of_isAffineHom`.

For the inductive step, let `X` be
glued from `V` and an affine `U` along a quasi-compact open `W`, with `V` affine over a Noetherian
scheme of finite type over `ℤ`. Writing `V` as a limit of finite-type stages, `W` is the inverse
image of a quasi-affine open `O` of some stage `V'`, and finitely many basic opens of `U` covering
`W` come from functions on `O`. Then `O` is an open of `Spec A` for a ring `A` of finite type over
`ℤ` through which `U` maps
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_isOpenImmersion_of_isQuasiAffine`), and gluing
`V'` and `Spec A` along `O` gives a Noetherian scheme of finite type over `ℤ` to which `X` maps by
an affine morphism.

## Main results

* `AlgebraicGeometry.Scheme.exists_isAffineHom_isNoetherian`: a quasi-compact quasi-separated
  scheme is affine over a Noetherian scheme of finite type over `ℤ`.
* `AlgebraicGeometry.Scheme.exists_isLimit_noetherian`: **absolute Noetherian approximation**.

## References

* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived
  categories*, Appendix C.
* The Stacks Project, Lemma 32.5.3 (Tag 07RN) and Proposition 32.5.4 (Tag 01ZA).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `V` be affine over a Noetherian scheme of finite type over `ℤ`, `W ⊆ V` a quasi-affine
open and `s` a finite family of functions on `W` whose basic opens cover `W`. Then `V` maps by an
affine morphism to a Noetherian scheme `V'` of finite type over `ℤ` such that `W` is the inverse
image of a quasi-affine open `O ⊆ V'` and the `s l` are pullbacks of functions on `O` whose basic
opens cover `O`. -/
private theorem exists_isPullback_opens_of_isQuasiAffine {W V V₀ : Scheme.{u}} (iV : W ⟶ V)
    [IsOpenImmersion iV] [W.IsQuasiAffine] (g : V ⟶ V₀) [IsAffineHom g] [IsNoetherian V₀]
    [LocallyOfFiniteType (terminal.from V₀)]
    {κ : Type*} [Finite κ] (s : κ → Γ(W, ⊤)) (hs : ⨆ l, W.basicOpen (s l) = ⊤) :
    ∃ (V' : Scheme.{u}) (h : V ⟶ V') (O : V'.Opens) (q : W ⟶ O) (c : κ → Γ(O, ⊤)),
      IsAffineHom h ∧ IsNoetherian V' ∧ LocallyOfFiniteType (terminal.from V') ∧
      O.toScheme.IsQuasiAffine ∧ IsPullback q iV O.ι h ∧ (∀ l, q.appTop (c l) = s l) ∧
      ⨆ l, O.toScheme.basicOpen (c l) = ⊤ := by
  -- Write `V` as the limit of Noetherian schemes `D i` of finite type over `ℤ`.
  obtain ⟨I, _, _, D, π, ⟨hc⟩, htrans, hstage⟩ := g.exists_isLimit_noetherian_of_isAffineHom
  have : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f) := fun f ↦ htrans f
  have (i : I) : IsNoetherian (D.obj i) := (hstage i).1
  have (i : I) : LocallyOfFinitePresentation (terminal.from (D.obj i)) := (hstage i).2
  let c : Cone D := Cone.mk V π
  -- The open `W` comes from a quasi-compact open `W₀` of some `D i`, which becomes quasi-affine
  -- in some later `D j`.
  obtain ⟨i, W₀, hW₀c, hW₀⟩ :=
    exists_preimage_eq D c hc iV.opensRange (isCompact_range iV.continuous)
  have : CompactSpace (c.π.app i ⁻¹ᵁ W₀) :=
    isCompact_iff_compactSpace.mp (hW₀ ▸ isCompact_range iV.continuous)
  have : (c.π.app i ⁻¹ᵁ W₀).toScheme.IsQuasiAffine :=
    Scheme.IsQuasiAffine.of_isImmersion (V.isoOfEq hW₀ ≪≫ iV.isoOpensRange.symm).hom
  obtain ⟨j, f, hj⟩ := hc.exists_isQuasiAffine_map_preimage hW₀c this
  let W₁ : (D.obj j).Opens := D.map f ⁻¹ᵁ W₀
  have hW₁ : c.π.app j ⁻¹ᵁ W₁ = iV.opensRange := by
    rw [← hW₀, ← Scheme.Hom.comp_preimage, c.w]
  have hW₁c : IsCompact (W₁ : Set (D.obj j)) :=
    QuasiCompact.isCompact_preimage (f := D.map f) _ W₀.isOpen hW₀c
  -- Transport the functions `s l` to the inverse image of `W₁` in `V`, and descend them.
  let ψ : (c.π.app j ⁻¹ᵁ W₁).toScheme ≅ W := V.isoOfEq hW₁ ≪≫ iV.isoOpensRange.symm
  have hs' : ⨆ l, (c.π.app j ⁻¹ᵁ W₁).toScheme.basicOpen (ψ.hom.appTop (s l)) = ⊤ := by
    simp only [← Scheme.preimage_basicOpen_top, ← Scheme.Hom.preimage_iSup, hs,
      Scheme.Hom.preimage_top]
  obtain ⟨k, t, ht, hcov⟩ :=
    hc.exists_forall_appTop_resLE_eq_and_iSup_basicOpen_eq_top hW₁c _ hs'
  -- The member `D k` with the inverse image `O` of `W₁` is the required stage.
  let O : (D.obj k.left).Opens := D.map k.hom ⁻¹ᵁ W₁
  let q : W ⟶ O := ψ.inv ≫ TauCeti.AlgebraicGeometry.opensConeResLE k W₁
  have hq (l : κ) : q.appTop (t l) = s l := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  have : IsAffineHom (D.map k.hom ∣_ W₁) := IsZariskiLocalAtTarget.restrict (htrans k.hom) W₁
  refine ⟨D.obj k.left, π.app k.left, O, q, t, isAffineHom_π_app D c hc _, inferInstance,
    inferInstance, .of_isAffineHom (D.map k.hom ∣_ W₁), ?_, hq, hcov⟩
  refine IsOpenImmersion.isPullback q iV O.ι (π.app k.left) ?_ ?_
  · simp [q, ψ, O, c, Scheme.Hom.resLE_comp_ι]
  · rw [Scheme.Opens.opensRange_ι, ← hW₁, ← Scheme.Hom.comp_preimage]
    exact congrArg (· ⁻¹ᵁ W₁) (c.w k.hom)

/-- A quasi-compact open `W` of an affine scheme `U` is covered by finitely many basic opens
`D(b) ⊆ W` of `U`. -/
private theorem exists_finset_iSup_basicOpen_eq_top {W U : Scheme.{u}} (ι : W ⟶ U)
    [IsOpenImmersion ι] [IsAffine U] [CompactSpace W] :
    ∃ t : Finset {b : Γ(U, ⊤) // U.basicOpen b ≤ ι.opensRange},
      ⨆ b : t, W.basicOpen (ι.appTop b.val.val) = ⊤ := by
  classical
  have hcov (w : W) : ∃ b : {b : Γ(U, ⊤) // U.basicOpen b ≤ ι.opensRange},
      w ∈ (W.basicOpen (ι.appTop b.val) : Set W) := by
    obtain ⟨_, ⟨b, rfl⟩, hwb, hb⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (isBasis_basicOpen U)) (show ι w ∈ ι.opensRange from ⟨w, rfl⟩)
    exact ⟨⟨b, hb⟩, by rwa [← Scheme.preimage_basicOpen_top]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun b ↦ (W.basicOpen _).isOpen)
    fun w _ ↦ Set.mem_iUnion.mpr (hcov w)
  refine ⟨t, eq_top_iff.mpr fun w _ ↦ ?_⟩
  obtain ⟨b, hb, hwb⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ w))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨b, hb⟩, hwb⟩

/-- **Adding an affine open.** Let `V` and an affine scheme `U` be glued along a quasi-compact
open `W`. If `V` is affine over a Noetherian scheme of finite type over `ℤ`, then so is the glued
scheme. This is the inductive step of absolute Noetherian approximation; once that is proved,
the hypothesis on `V` can be weakened to quasi-compactness and quasi-separatedness.
Stacks, Lemma 32.5.3 (07RN). -/
private theorem exists_isAffineHom_pushout_isNoetherian {W V U V₀ : Scheme.{u}} (iV : W ⟶ V)
    (iU : W ⟶ U) [IsOpenImmersion iV] [IsOpenImmersion iU] [IsAffine U] [CompactSpace W]
    (g : V ⟶ V₀) [IsAffineHom g] [IsNoetherian V₀] [LocallyOfFiniteType (terminal.from V₀)] :
    ∃ (T : Scheme.{u}) (f : pushout iV iU ⟶ T), IsAffineHom f ∧ IsNoetherian T ∧
      LocallyOfFiniteType (terminal.from T) := by
  have : W.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion iU
  -- Cover `W` by basic opens `D(b)` of `U`, then make `W` the inverse image of a quasi-affine
  -- open `O` of a finite-type stage `V'` of `V`, carrying the functions `b`.
  obtain ⟨t, ht⟩ := exists_finset_iSup_basicOpen_eq_top iU
  obtain ⟨V', h, O, q, c, _, _, _, _, hq, hqc, hc⟩ :=
    exists_isPullback_opens_of_isQuasiAffine iV g (fun b : t ↦ iU.appTop b.val.val) ht
  have : LocallyOfFiniteType (terminal.from O.toScheme) := by
    rw [terminal.hom_ext (terminal.from O.toScheme) (O.ι ≫ terminal.from V')]
    infer_instance
  -- Attach an affine chart `Spec A ⊇ O` compatible with `U`, and glue it to `V'` along `O`.
  obtain ⟨A, e, φ, _, _, hφ⟩ := iU.exists_isPullback_isOpenImmersion_of_isQuasiAffine q
    (fun b : t ↦ b.val.val) c (fun b ↦ (hqc b).symm) (fun b ↦ b.val.property) hc
  have hT : LocallyOfFiniteType (terminal.from (pushout O.ι e)) := by
    rw [terminal.hom_ext (terminal.from _)
      (pushout.desc (terminal.from V') (terminal.from (Spec A)) (terminal.hom_ext _ _))]
    exact LocallyOfFiniteType.pushout_desc O.ι e _ _ _
  have : IsLocallyNoetherian (pushout O.ι e) :=
    LocallyOfFiniteType.isLocallyNoetherian (terminal.from _)
  let m := pushout.map iV iU O.ι e h φ q hq.w hφ.w.symm
  -- Over the two charts `V'` and `Spec A`, the glued map is `h` and `φ`, both affine.
  have hx := Scheme.isPullback_pushout_map_inl_of_isPullback O.ι e iV iU h φ q hq.w hφ.w.symm
    hφ.flip
  have hy := Scheme.isPullback_pushout_map_inr_of_isPullback O.ι e iV iU h φ q hq.w hφ.w.symm hq
  refine ⟨pushout O.ι e, m, IsZariskiLocalAtTarget.of_openCover (Scheme.pushoutOpenCover O.ι e)
    fun i ↦ ?_, ⟨⟩, hT⟩
  -- `pullbackHom` is `pullback.snd` along a chart, and the charts of `pushoutOpenCover` are
  -- `pushout.inl` and `pushout.inr`, by definition.
  cases i
  · change IsAffineHom (pullback.snd m (pushout.inl O.ι e))
    rw [← hx.flip.isoPullback_inv_snd]
    infer_instance
  · change IsAffineHom (pullback.snd m (pushout.inr O.ι e))
    rw [← hy.flip.isoPullback_inv_snd]
    infer_instance

/-- A quasi-compact quasi-separated scheme admits an affine morphism to a Noetherian scheme of
finite type over `ℤ`. Compare Stacks, Lemma 32.5.3 (07RN), and Thomason–Trobaugh, Theorem C.9. -/
theorem Scheme.exists_isAffineHom_isNoetherian (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ (X₀ : Scheme.{u}) (f : X ⟶ X₀), IsAffineHom f ∧ IsNoetherian X₀ ∧
      LocallyOfFiniteType (terminal.from X₀) := by
  -- Every quasi-compact open of `X` admits such a morphism; add one affine open at a time.
  let P (S : X.Opens) : Prop := ∃ (X₀ : Scheme.{u}) (f : S.toScheme ⟶ X₀),
    IsAffineHom f ∧ IsNoetherian X₀ ∧ LocallyOfFiniteType (terminal.from X₀)
  suffices H : P ⊤ by
    obtain ⟨X₀, f, _, _, _⟩ := H
    exact ⟨X₀, X.topIso.inv ≫ f, inferInstance, inferInstance, inferInstance⟩
  refine compact_open_induction_on ⊤ isCompact_univ ?_ fun S hS U H ↦ ?_
  · have : IsEmpty (⊥ : X.Opens).toScheme := ⟨fun x ↦ x.property⟩
    have : LocallyOfFiniteType (terminal.from (⊤_ Scheme.{u})) := by
      rw [terminal.hom_ext (terminal.from _) (𝟙 _)]
      infer_instance
    exact ⟨⊤_ Scheme.{u}, terminal.from _, inferInstance, ⟨⟩, inferInstance⟩
  · obtain ⟨V₀, g, _, _, _⟩ := H
    have : CompactSpace (S ⊓ U.val : X.Opens) := isCompact_iff_compactSpace.mp
      (hS.inter_of_isOpen U.property.isCompact S.isOpen U.val.isOpen)
    have : IsAffine (U.val : X.Opens) := U.property
    obtain ⟨T, f, _, _, _⟩ := exists_isAffineHom_pushout_isNoetherian
      (X.homOfLE (inf_le_left : S ⊓ U.val ≤ S)) (X.homOfLE (inf_le_right : S ⊓ U.val ≤ U.val)) g
    let e := IsOpenImmersion.isoOfRangeEq (Scheme.pushoutOpensDesc S U.val) (S ⊔ U.val).ι
      (congrArg SetLike.coe ((Scheme.opensRange_pushoutOpensDesc S U.val).trans
        (Scheme.Opens.opensRange_ι _).symm))
    exact ⟨T, e.inv ≫ f, inferInstance, inferInstance, inferInstance⟩

/-- **Absolute Noetherian approximation.** Every quasi-compact quasi-separated scheme `X` is the
limit of a cofiltered diagram, with affine transition maps, of Noetherian schemes of finite
presentation over `ℤ`. Stacks, Proposition 32.5.4 (01ZA). -/
@[stacks 01ZA]
theorem Scheme.exists_isLimit_noetherian (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ Scheme.{u})
      (π : (Functor.const I).obj X ⟶ D), Nonempty (IsLimit (Cone.mk X π)) ∧
      (∀ ⦃i j : I⦄ (f : i ⟶ j), IsAffineHom (D.map f)) ∧
      ∀ i, IsNoetherian (D.obj i) ∧ LocallyOfFinitePresentation (terminal.from (D.obj i)) := by
  obtain ⟨X₀, f, _, _, _⟩ := X.exists_isAffineHom_isNoetherian
  exact f.exists_isLimit_noetherian_of_isAffineHom

end AlgebraicGeometry
