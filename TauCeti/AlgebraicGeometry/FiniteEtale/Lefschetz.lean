/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Henselian
public import TauCeti.AlgebraicGeometry.FiniteEtale.PuncturedSpectrum
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Etale.HartogsLifting
import TauCeti.RingTheory.QuotSMulTop

/-!
# Extending finite étale covers from a henselian section

Let `A → A'` be a homomorphism of local rings such that the closed point is the only point of
`Spec A'` over the closed point of `Spec A`, so that the punctured spectrum `U'` of `A'` maps to
the punctured spectrum `U` of `A`. Restricting a finite étale scheme over `Spec A` to `U` and then
pulling back to `U'` agrees with pulling back to `Spec A'` and then restricting to `U'`
(`TauCeti.IsLocalRing.restrictPuncturedCompPullbackIso`).

Suppose every finite étale scheme over `Spec A'` comes from `Spec A`, and pullback of finite étale
covers from `U` to `U'` is fully faithful. Then a finite étale cover `V` of `U` extends across the
closed point of `Spec A` as soon as its pullback to `U'` extends across the closed point of
`Spec A'`. Indeed, if `Y'` over `Spec A'` extends the pullback of `V`, choose `Y` over `Spec A`
whose pullback is `Y'`; the restriction of `Y` to `U` and `V` have isomorphic pullbacks to `U'`,
so they are isomorphic.

The main case is the quotient `A' = A ⧸ I` by an ideal for which `(A, I)` is a henselian pair,
where every finite étale scheme over `Spec (A ⧸ I)` lifts
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_quotient`). For `I = (f)` this is the reduction, in
the proof of the local Lefschetz extension theorem (Stacks, Lemma 58.20.7 (0BLM)), of the
extension of a cover `V` whose restriction to the hypersurface section extends, to the full
faithfulness of restriction to the punctured spectrum of `A ⧸ (f)` (Stacks, Lemma 58.19.7 (0BLJ),
for depth at least three). The same argument shows that purity (`TauCeti.IsLocalRing.PurityHolds`)
passes from `A ⧸ I` to `A` under the full faithfulness hypothesis; for a henselian pair `(A, (f))`
this is the shape of the inductive step in the proof of purity for regular local rings (Stacks,
Lemma 58.21.3 (0BMA)).

The general statements, for any such `A → A'`, are
`TauCeti.IsLocalRing.extends_iff_extends_pullback` and
`TauCeti.IsLocalRing.purityHolds_of_purityHolds_of_fullyFaithful`, and the restriction to the
punctured spectrum of `A ⧸ I` is `TauCeti.IsLocalRing.restrictPuncturedQuotient`; this file
specialises them to henselian pairs.

For a Noetherian local ring `A` complete along a nonzerodivisor `f`, the theorem
`TauCeti.IsLocalRing.extends_of_extends_quotient_of_isAdicComplete` also proves extension from
`A ⧸ (f)` when the quotient has depth at least two. It lifts an extension over the hypersurface
by henselianity, then lifts the comparison morphism using algebraic Hartogs and
`TauCeti.Algebra.existsUnique_lift_of_isAdicComplete_span_singleton`. Restriction to the
punctured hypersurface reflects isomorphisms, so the comparison is an isomorphism.

## Main results

* `TauCeti.IsLocalRing.extends_iff_extends_quotient`: for a henselian pair `(A, I)` such that
  restriction from `U` to the punctured spectrum of `A ⧸ I` is fully faithful, a finite étale
  cover of `U` extends to `Spec A` if and only if its restriction to the punctured spectrum of
  `A ⧸ I` extends to `Spec (A ⧸ I)`.
* `TauCeti.IsLocalRing.restrictPuncturedQuotient_map_surjective_of_isAdicComplete`: over a
  Noetherian local ring, a specified morphism from the restriction of an extending cover lifts
  from a punctured hypersurface.
* `TauCeti.IsLocalRing.extends_of_extends_quotient_of_isAdicComplete`: over a Noetherian local
  ring complete along a regular element, a cover extends if its restriction to the hypersurface
  extends and the quotient has depth at least two.
* `TauCeti.IsLocalRing.purityHolds_of_purityHolds_quotient`: for a henselian pair `(A, I)` such
  that restriction from `U` to the punctured spectrum of `A ⧸ I` is fully faithful, purity for
  `A ⧸ I` implies purity for `A`.

## References

* [The Stacks Project, Lemma 58.20.7](https://stacks.math.columbia.edu/tag/0BLM), the local
  Lefschetz extension theorem.
* [The Stacks Project, Lemma 58.19.7](https://stacks.math.columbia.edu/tag/0BLJ), full
  faithfulness of restriction to the punctured spectrum of a hypersurface section.
* [The Stacks Project, Lemma 15.13.2](https://stacks.math.columbia.edu/tag/09ZL), finite étale
  algebras over a henselian pair.
* T. Dupuy, T. Tucker and Z. Wang,
  [HypersurfaceLiftingComplete.lean](https://github.com/tdupu/pcfawd-formalization/blob/d28f90d/library/Pcf/Stacks/Purity/HypersurfaceLiftingComplete.lean)
  (Apache-2.0), for the argument by lifting a morphism out of a cover which extends.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits IsLocalRing RingTheory.Sequence

universe u

namespace TauCeti.IsLocalRing

section Quotient

variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A) [IsLocalRing (A ⧸ I)]
  [HenselianRing A I]

/-- `TauCeti.FiniteEtaleScheme.essSurj_pullback_quotient`, stated for `algebraMap A (A ⧸ I)`,
which is `Ideal.Quotient.mk I`. -/
local instance : (FiniteEtaleScheme.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))).EssSurj := by
  rw [Ideal.Quotient.algebraMap_eq]
  infer_instance

variable [(restrictPuncturedQuotient I).Full] [(restrictPuncturedQuotient I).Faithful]

/-- **Extension from a henselian section.** Let `(A, I)` be a henselian pair with `A` local, and
suppose restriction of finite étale covers from the punctured spectrum of `A` to that of `A ⧸ I`
is fully faithful. Then a finite étale cover of the punctured spectrum of `A` extends across the
closed point if and only if its restriction to the punctured spectrum of `A ⧸ I` extends across
the closed point of `Spec (A ⧸ I)`. For `I = (f)`, full faithfulness is Stacks, Lemma 58.19.7
(0BLJ), and the statement is then Stacks, Lemma 58.20.7 (0BLM) for henselian pairs. -/
theorem extends_iff_extends_quotient (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    (∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V)) ↔
      ∃ Y₀ : FiniteEtaleScheme (Spec (.of (A ⧸ I))),
        Nonempty ((restrictPunctured (A ⧸ I)).obj Y₀ ≅
          (restrictPuncturedQuotient I).obj V) :=
  extends_iff_extends_pullback _ V

/-- **Purity from a henselian section.** Let `(A, I)` be a henselian pair with `A` local, and
suppose restriction of finite étale covers from the punctured spectrum of `A` to that of `A ⧸ I`
is fully faithful. If purity holds for `A ⧸ I`, then purity holds for `A`. -/
theorem purityHolds_of_purityHolds_quotient (hI : PurityHolds (A ⧸ I)) : PurityHolds A :=
  purityHolds_of_purityHolds_of_fullyFaithful _ hI

end Quotient

section CompleteHypersurface

variable {A B C : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

private lemma overPullback_map_surjective_puncturedHypersurface
    [Module.Finite A B] [Module.Flat A B]
    {f : A} [IsAdicComplete (Ideal.span {f}) A] [IsLocalRing (A ⧸ Ideal.span {f})]
    (hreg : IsSMulRegular A f)
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f})))
    [Etale (pullback.snd (Spec.algebraMap A C) (puncturedSpectrum A).ι)] :
    let I := Ideal.span {f}
    let Y := (algSpec (.of A)).obj (.op (CommAlgCat.of A B))
    let Z := (algSpec (.of A)).obj (.op (CommAlgCat.of A C))
    let F := Over.pullback (Spec.algebraMap A (A ⧸ I)) ⋙ Over.pullback (puncturedSpectrum (A ⧸ I)).ι
    ∀ α : F.obj Y ⟶ F.obj Z, ∃ g : Y ⟶ Z, F.map g = α := by
  let I : Ideal A := Ideal.span {f}
  let A₀ := A ⧸ I
  -- A regular pair on the hypersurface both recovers sections and lifts the ring map.
  obtain ⟨rs, hlen, hmem, hab⟩ := _root_.IsLocalRing.exists_isWeaklyRegular_of_le_depth
    (ModuleCat.of A₀ A₀) (n := 2) hdepth₀
  obtain ⟨a₀, b₀, rfl⟩ := List.length_eq_two.mp hlen
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a₀
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b₀
  have hm : IsLocalHom (algebraMap A A₀) := .of_surjective _ Ideal.Quotient.mk_surjective
  have ha₀ := hmem (Ideal.Quotient.mk I a) (by simp)
  have hb₀ := hmem (Ideal.Quotient.mk I b) (by simp)
  have hmem₀ {x : A} (hx : Ideal.Quotient.mk I x ∈ maximalIdeal A₀) : x ∈ maximalIdeal A := by
    rw [← maximalIdeal_comap (f := algebraMap A A₀)]
    exact hx
  have hr : IsWeaklyRegular A [f, a, b] := by
    rw [isWeaklyRegular_cons_iff]
    exact ⟨hreg, ((QuotSMulTop.equivQuotSpanSingleton f).isWeaklyRegular_congr _).mpr
      ((isWeaklyRegular_map_algebraMap_iff A₀ A₀ _).mp hab)⟩
  let J := I.map (algebraMap A B)
  have : Module.Flat A₀ (B ⧸ J) := Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  have hΓ := TauCeti.AlgebraicGeometry.isIso_appTop_pullback_fst_ι_of_isWeaklyRegular
    (B ⧸ J) (puncturedSpectrum A₀) hab
    (by simpa [Spec.algebraMap, Algebra.algebraMap_self] using
      basicOpen_le_preimage_puncturedSpectrum A₀ (B := A₀) ha₀)
    (by simpa [Spec.algebraMap, Algebra.algebraMap_self] using
      basicOpen_le_preimage_puncturedSpectrum A₀ (B := A₀) hb₀)
  have : Etale ((Spec.algebraMap A C) ∣_ puncturedSpectrum A) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @Etale
      (pullbackRestrictIsoRestrict (Spec.algebraMap A C) (puncturedSpectrum A)).hom _).mp
    rw [pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  have : Algebra.Etale A (Localization.Away (algebraMap A C a)) :=
    TauCeti.AlgebraicGeometry.etale_localizationAway_of_etale_restrict _ _
      (basicOpen_le_preimage_puncturedSpectrum A (hmem₀ ha₀))
  have : Algebra.Etale A (Localization.Away (algebraMap A C b)) :=
    TauCeti.AlgebraicGeometry.etale_localizationAway_of_etale_restrict _ _
      (basicOpen_le_preimage_puncturedSpectrum A (hmem₀ hb₀))
  have : IsAdicComplete I B := IsAdicComplete.of_finite I B
  exact I.overPullback_map_surjective_quotient (puncturedSpectrum A₀).ι hΓ fun g₀ ↦
    (TauCeti.Algebra.existsUnique_lift_of_isAdicComplete_span_singleton
      (by simpa using hr.of_flat (S := B)) g₀).exists

private lemma exists_lift_restrictPuncturedQuotient_spec {f : A}
    [IsAdicComplete (Ideal.span {f}) A] [IsLocalRing (A ⧸ Ideal.span {f})]
    (hreg : IsSMulRegular A f) (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f})))
    (B : (CommAlgCat.FiniteEtale.{u} (CommRingCat.of A))ᵒᵖ)
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (α : (restrictPuncturedQuotient (Ideal.span {f})).obj
      ((restrictPunctured A).obj ((FiniteEtaleScheme.spec (.of A)).obj B)) ⟶
      (restrictPuncturedQuotient (Ideal.span {f})).obj V) :
    ∃ g : (restrictPunctured A).obj ((FiniteEtaleScheme.spec (.of A)).obj B) ⟶ V,
      (restrictPuncturedQuotient (Ideal.span {f})).map g = α := by
  let I : Ideal A := Ideal.span {f}
  let A₀ := A ⧸ I
  let j := (puncturedSpectrum A).ι
  let j₀ := (puncturedSpectrum A₀).ι
  let q := Spec.algebraMap A A₀
  have hq : ((maximalIdeal A).map (algebraMap A A₀)).radical = maximalIdeal A₀ :=
    radical_map_maximalIdeal_of_surjective (Ideal.Quotient.algebraMap_eq I ▸
      Ideal.Quotient.mk_surjective)
  let r := q.resLE (puncturedSpectrum A) (puncturedSpectrum A₀) (preimage_puncturedSpectrum hq).ge
  let Y := (FiniteEtaleScheme.spec (.of A)).obj B
  let W := (algSpec (.of A)).obj (.op (CommAlgCat.of A B.unop.obj))
  let eY : W ≅ Y.obj := eqToIso (FiniteEtaleScheme.spec_obj_obj (.of A) B).symm
  let C := Γ(V.obj.left, ⊤)
  let : Algebra A C := ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ j).appTop).hom.toAlgebra
  let Z := (algSpec (.of A)).obj (.op (CommAlgCat.of A C))
  let H := (isPullback_puncturedSpectrum_toSpecΓ A hdepth V.obj.hom).flip
  let eC : (Over.pullback j).obj Z ≅ V.obj := Over.isoMk H.isoPullback.symm H.isoPullback_inv_snd
  have : Etale (pullback.snd (Spec.algebraMap A C) j) := by
    have : IsIso eC.hom.left := inferInstanceAs (IsIso ((Over.forget _).map eC.hom))
    have : Etale eC.hom.left := inferInstance
    have h : eC.hom.left ≫ V.obj.hom = pullback.snd (Spec.algebraMap A C) j := Over.w eC.hom
    rw [← h]
    exact Etale.etale_comp eC.hom.left V.obj.hom
  have hcomm : r ≫ j = j₀ ≫ q := Scheme.Hom.resLE_comp_ι _ _
  let β : Over.pullback j ⋙ Over.pullback r ≅ Over.pullback q ⋙ Over.pullback j₀ :=
    (Over.pullbackComp r j).symm ≪≫ eqToIso (congrArg (fun k ↦ Over.pullback k) hcomm) ≪≫
      Over.pullbackComp j₀ q
  let α' := β.inv.app W ≫ (Over.pullback j ⋙ Over.pullback r).map eY.hom ≫ α.hom ≫
    (Over.pullback r).map eC.inv ≫ β.hom.app Z
  obtain ⟨g, hg⟩ := overPullback_map_surjective_puncturedHypersurface hreg hdepth₀ α'
  let gV : (restrictPunctured A).obj Y ⟶ V :=
    ObjectProperty.homMk ((Over.pullback j).map (eY.inv ≫ g) ≫ eC.hom)
  have hg' : (Over.pullback r).map ((Over.pullback j).map g) =
      (Over.pullback j ⋙ Over.pullback r).map eY.hom ≫ α.hom ≫
        (Over.pullback r).map eC.inv := by
    apply (cancel_mono (β.hom.app Z)).mp
    rw [← Functor.comp_map, β.hom.naturality (X := W) (Y := Z), hg]
    simp only [α', ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    simp only [Category.assoc]; rfl
  have hgv : (Over.pullback r).map
      ((Over.pullback j).map (eY.inv ≫ g) ≫ eC.hom) = α.hom := by
    rw [(Over.pullback r).map_comp, (Over.pullback j).map_comp,
      (Over.pullback r).map_comp, hg']
    simp only [Functor.comp_map, ← Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((Over.pullback r).mapIso eC).eq_comp_inv.mp rfl
  refine ⟨gV, ObjectProperty.hom_ext _ ?_⟩
  rw [FiniteEtaleScheme.pullback_map_hom]
  exact hgv

private lemma two_le_depth_of_quotient_span_singleton {f : A} (hreg : IsSMulRegular A f)
    [IsLocalRing (A ⧸ Ideal.span {f})]
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f}))) :
    2 ≤ depth (ModuleCat.of A A) := by
  have hI : Ideal.span {f} ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp
    (inferInstance : Nontrivial (A ⧸ Ideal.span {f}))
  have hf : f ∈ maximalIdeal A := le_maximalIdeal hI (Ideal.mem_span_singleton_self f)
  have k := depth_quotSMulTop_succ_eq_depth hreg hf
  rw [depth_eq_of_linearEquiv (QuotSMulTop.equivQuotSpanSingleton f),
    depth_eq_depth_of_surjective (R := A)
      (Ideal.Quotient.mk_surjective (I := Ideal.span {f}))] at k
  exact hdepth₀.trans (le_self_add.trans_eq k)

/-- A specified morphism on a punctured hypersurface lifts from an extending finite étale
cover to any finite étale cover of the punctured spectrum, when the Noetherian local ring is
complete along a regular defining element and the quotient has depth at least two. The lift
restricts to the specified morphism. -/
theorem restrictPuncturedQuotient_map_surjective_of_isAdicComplete {f : A}
    (hreg : IsSMulRegular A f) [IsAdicComplete (Ideal.span {f}) A]
    [IsLocalRing (A ⧸ Ideal.span {f})]
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f})))
    (Y : FiniteEtaleScheme (Spec (.of A)))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    Function.Surjective (fun g : (restrictPunctured A).obj Y ⟶ V ↦
      (restrictPuncturedQuotient (Ideal.span {f})).map g) := by
  intro α
  have : (FiniteEtaleScheme.spec (.of A)).EssSurj := by
    rw [← FiniteEtaleScheme.finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
    infer_instance
  obtain ⟨B, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtaleScheme.spec (.of A)) Y
  let e' := (restrictPunctured A).mapIso e
  let F := restrictPuncturedQuotient (Ideal.span {f})
  obtain ⟨g, hg⟩ := exists_lift_restrictPuncturedQuotient_spec hreg
    (two_le_depth_of_quotient_span_singleton hreg hdepth₀) hdepth₀ B V (F.map e'.hom ≫ α)
  refine ⟨e'.inv ≫ g, ?_⟩
  dsimp only
  rw [Functor.map_comp, hg, ← Category.assoc, ← Functor.map_comp,
    e'.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma nonempty_iso_restrictPunctured_of_iso_quotient {f : A}
    [IsAdicComplete (Ideal.span {f}) A] [IsLocalRing (A ⧸ Ideal.span {f})]
    (hreg : IsSMulRegular A f)
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f})))
    (Y : FiniteEtaleScheme (Spec (.of A)))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (e : (restrictPuncturedQuotient (Ideal.span {f})).obj ((restrictPunctured A).obj Y) ≅
      (restrictPuncturedQuotient (Ideal.span {f})).obj V) :
    Nonempty ((restrictPunctured A).obj Y ≅ V) := by
  obtain ⟨g, hg⟩ :=
    restrictPuncturedQuotient_map_surjective_of_isAdicComplete hreg hdepth₀ Y V e.hom
  dsimp only at hg
  have : IsIso ((restrictPuncturedQuotient (Ideal.span {f})).map g) := by
    rw [hg]
    infer_instance
  have hq : ((maximalIdeal A).map (algebraMap A (A ⧸ Ideal.span {f}))).radical =
      maximalIdeal (A ⧸ Ideal.span {f}) := radical_map_maximalIdeal_of_surjective
    (Ideal.Quotient.algebraMap_eq (Ideal.span {f}) ▸ Ideal.Quotient.mk_surjective)
  have : (restrictPuncturedQuotient (Ideal.span {f})).ReflectsIsomorphisms :=
    pullbackPunctured_reflectsIsomorphisms hq
      (two_le_depth_of_quotient_span_singleton hreg hdepth₀)
      (dense_compl_singleton_closedPoint_iff.mp
        (dense_compl_singleton_closedPoint_of_one_le_depth (one_le_two.trans hdepth₀)))
  have : IsIso g := isIso_of_reflects_iso g (restrictPuncturedQuotient (Ideal.span {f}))
  exact ⟨asIso g⟩

/-- A finite étale cover of the punctured spectrum of a Noetherian local ring extends if its
restriction to a hypersurface section extends, when the defining element is regular, the ring
is complete along it, and the quotient has depth at least two. -/
@[stacks 0BLM "for a complete local ring along a nonzerodivisor"]
theorem extends_of_extends_quotient_of_isAdicComplete {f : A} (hreg : IsSMulRegular A f)
    [IsAdicComplete (Ideal.span {f}) A]
    [IsLocalRing (A ⧸ Ideal.span {f})]
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f})))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (hV : ∃ Y₀ : FiniteEtaleScheme (Spec (.of (A ⧸ Ideal.span {f}))),
      Nonempty ((restrictPunctured (A ⧸ Ideal.span {f})).obj Y₀ ≅
        (restrictPuncturedQuotient (Ideal.span {f})).obj V)) :
    ∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V) := by
  let I : Ideal A := Ideal.span {f}
  let A₀ := A ⧸ I
  let q := Spec.algebraMap A A₀
  have hq : ((maximalIdeal A).map (algebraMap A A₀)).radical = maximalIdeal A₀ :=
    radical_map_maximalIdeal_of_surjective (Ideal.Quotient.algebraMap_eq I ▸
      Ideal.Quotient.mk_surjective)
  obtain ⟨Y₀, ⟨e₀⟩⟩ := hV
  have : HenselianRing A I := IsAdicComplete.henselianRing A I
  have : (FiniteEtaleScheme.pullback q).EssSurj := by
    dsimp only [q, Spec.algebraMap]
    rw [Ideal.Quotient.algebraMap_eq]
    infer_instance
  obtain ⟨Y, ⟨eB⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtaleScheme.pullback q) Y₀
  let e := ((restrictPuncturedCompPullbackIso hq).app Y) ≪≫
    (restrictPunctured A₀).mapIso eB ≪≫ e₀
  exact ⟨Y, nonempty_iso_restrictPunctured_of_iso_quotient hreg hdepth₀ Y V e⟩

end CompleteHypersurface

end TauCeti.IsLocalRing
