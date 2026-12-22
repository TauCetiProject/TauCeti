/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.OpenImmersion

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Hilbert.Affine.Representability
import TauCeti.AlgebraicGeometry.Hilbert.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Representability of Hilbert functors by affine charts

Suppose every set of at most `d` points in a fibre of a separated morphism admits an
affine neighborhood in the source. The affine Hilbert schemes then give open charts
covering the degree-`d` Hilbert functor.

## References

* The Stacks Project, Properties of the Hilbert functor (Tag 0B94).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V)

variable [IsSeparated f] {d : ℕ} {Y : Over V.toScheme}
  (e : (hilbertFunctor (f.resLE V U h) d).RepresentableBy Y)

private def chartSection : (hilbertFunctor f d).obj (op ((Over.map V.ι).obj Y)) :=
  (openChartι f h d).app (op Y) (e.homEquiv (𝟙 Y))

private lemma map_chartSection {W : Over V.toScheme} (b : W ⟶ Y) :
    (hilbertFunctor f d).map ((Over.map V.ι).map b).op (chartSection f h e) =
      (openChartι f h d).app (op W) (e.homEquiv b) := by
  rw [chartSection, e.homEquiv_eq b]
  exact (NatTrans.naturality_apply (openChartι f h d) b.op _).symm

private lemma map_liftToOpenIso_hom_chartSection {W : Over S}
    (hW : Set.range W.hom ⊆ (V : Set S)) (b : W ⟶ (Over.map V.ι).obj Y) :
    (hilbertFunctor f d).map (W.liftToOpenIso hW).hom.op
        ((hilbertFunctor f d).map b.op (chartSection f h e)) =
      (openChartι f h d).app (op (W.liftToOpen hW)) (e.homEquiv (Over.liftToOpenHom hW b)) := by
  simpa only [Over.map_liftToOpenHom, op_comp, Functor.map_comp_apply] using
    map_chartSection f h e (Over.liftToOpenHom hW b)

private lemma chartSection_injective {W : Over S} (a b : W ⟶ (Over.map V.ι).obj Y)
    (hab : (hilbertFunctor f d).map a.op (chartSection f h e) =
      (hilbertFunctor f d).map b.op (chartSection f h e)) : a = b := by
  let P := hilbertFunctor f d
  have hW := Over.range_hom_subset_of_hom_map_open a
  let ε := W.liftToOpenIso hW
  have he := congrArg (P.map ε.hom.op) hab
  rw [map_liftToOpenIso_hom_chartSection f h e hW a,
    map_liftToOpenIso_hom_chartSection f h e hW b] at he
  have hEq := e.homEquiv.injective (openChartι_app_injective f h d _ he)
  rw [← cancel_epi ε.hom, ← Over.map_liftToOpenHom hW a, ← Over.map_liftToOpenHom hW b, hEq]

private lemma exists_map_chartSection_eq_iff_of_base {W : Over S}
    (x : (hilbertFunctor f d).obj (op W)) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (∃ b : W ⟶ (Over.map V.ι).obj Y,
      x = (hilbertFunctor f d).map b.op (chartSection f h e)) ↔
      (x.val.support : Set _) ⊆ pullback.snd W.hom f ⁻¹' (U : Set X) := by
  let P := hilbertFunctor f d
  let ε := W.liftToOpenIso hW
  have hRange : Set.range ε.hom.left ⊆ chartLocus f V U W x ↔
      (x.val.support : Set _) ⊆ pullback.snd W.hom f ⁻¹' (U : Set X) := by
    have hr : Set.range ε.hom.left = Set.range (𝟙 W : W ⟶ W).left := by
      rw [Set.range_eq_univ.mpr (Scheme.Hom.surjective ε.hom.left),
        Set.range_eq_univ.mpr (Scheme.Hom.surjective (𝟙 W : W ⟶ W).left)]
    rw [hr, range_subset_chartLocus_iff, op_id, Functor.map_id_apply, and_iff_right hW]
  have key : P.map ε.hom.op x ∈
      Set.range ((openChartι f h d).app (op (W.liftToOpen hW))) ↔
        (x.val.support : Set _) ⊆ pullback.snd W.hom f ⁻¹' (U : Set X) := by
    rw [mem_range_openChartι_app_iff, ← hRange, range_subset_chartLocus_iff]
    have hb := Over.range_hom_subset_of_hom_map_open (Y := W.liftToOpen hW) (𝟙 _)
    exact (and_iff_right hb).symm
  rw [← key]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨e.homEquiv (Over.liftToOpenHom hW b), ?_⟩
    simpa only [← hb] using (map_liftToOpenIso_hom_chartSection f h e hW b).symm
  · rintro ⟨J, hJ⟩
    refine ⟨ε.inv ≫ (Over.map V.ι).map (e.homEquiv.symm J), ?_⟩
    have hTransport : P.map ε.inv.op (P.map ε.hom.op x) = x := by
      simp [← Functor.map_comp_apply, ← op_comp]
    simpa only [op_comp, Functor.map_comp_apply, map_chartSection, Equiv.apply_symm_apply, hJ]
      using hTransport.symm

private lemma exists_map_chartSection_eq_iff {T W : Over S}
    (x : (hilbertFunctor f d).obj (op T)) (a : W ⟶ T) :
    (∃ b : W ⟶ (Over.map V.ι).obj Y,
      (hilbertFunctor f d).map a.op x = (hilbertFunctor f d).map b.op (chartSection f h e)) ↔
      Set.range a.left ⊆ chartLocus f V U T x := by
  rw [range_subset_chartLocus_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hW := Over.range_hom_subset_of_hom_map_open b
    exact ⟨hW, (exists_map_chartSection_eq_iff_of_base f h e _ hW).mp ⟨b, hb⟩⟩
  · exact fun ⟨hW, hU⟩ ↦ (exists_map_chartSection_eq_iff_of_base f h e _ hW).mpr hU

private structure AffineChart where
  baseOpen : S.affineOpens
  sourceOpen : X.affineOpens
  le_preimage : sourceOpen.val ≤ f ⁻¹ᵁ baseOpen.val

omit [IsSeparated f] in
private lemma exists_affineChart_mem
    (neighborhoods : ∀ (s : S) (A : Set X), A.Finite → A ⊆ f ⁻¹' {s} → A.ncard ≤ d →
      ∃ U : X.affineOpens, A ⊆ U.val)
    (T : Over S) (x : (hilbertFunctor f d).obj (op T)) (t : T.left) :
    ∃ i : AffineChart f, t ∈ chartLocus f i.baseOpen.val i.sourceOpen.val T x := by
  have hDegree := (mem_hilbertSubfunctor_obj_iff _ _).mp x.property
  have := isFinite_hilbertFunctor_subschemeι_comp f d x
  have := hDegree.flat
  let p := x.val.subschemeι ≫ pullback.fst T.hom f
  let q := x.val.subschemeι ≫ pullback.snd T.hom f
  let A : Set X := q '' (p ⁻¹' {t})
  have hA : A.Finite := (p.finite_preimage_singleton t).image q
  have hCard : A.ncard ≤ d :=
    (Set.ncard_image_le (p.finite_preimage_singleton t)).trans
      ((p.ncard_preimage_singleton_le_finrank t).trans_eq (hDegree.finrank t))
  have hFiber : A ⊆ f ⁻¹' {T.hom t} := by
    rintro _ ⟨z, hz, rfl⟩
    have hq : q ≫ f = p ≫ T.hom := by simp only [q, p, Category.assoc, ← pullback.condition]
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, hq,
      Scheme.Hom.comp_apply, (Set.mem_singleton_iff.mp hz : p z = t)]
  obtain ⟨U₀, hU₀⟩ := neighborhoods (T.hom t) A hA hFiber hCard
  obtain ⟨V, hV, htV, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (Opens.mem_top (T.hom t))
  obtain ⟨r, hr, hrV⟩ := U₀.property.exists_basicOpen_superset_le
    (W := U₀.val ⊓ f ⁻¹ᵁ V) hA hU₀
    (fun z hz ↦ ⟨hU₀ hz, by
      have hzt : f z = T.hom t := hFiber hz
      exact (Scheme.Hom.mem_preimage f).mpr (hzt.symm ▸ htV)⟩)
  let i : AffineChart f := ⟨⟨V, hV⟩, ⟨X.basicOpen r, U₀.property.basicOpen r⟩,
    hrV.trans inf_le_right⟩
  refine ⟨i, (mem_chartLocus f i.baseOpen.val i.sourceOpen.val T x t).mpr
    ⟨htV, fun z hz hzt ↦ hr ?_⟩⟩
  have hz' : z ∈ Set.range x.val.subschemeι := x.val.range_subschemeι.symm ▸ hz
  obtain ⟨w, rfl⟩ := hz'
  exact ⟨w, hzt, rfl⟩

/-- The degree-`d` Hilbert functor of a separated morphism is representable if every
set of at most `d` points within a fibre is contained in an affine open of the source. -/
theorem isRepresentable_hilbertFunctor_of_forall_subset_affineOpens (d : ℕ)
    (neighborhoods : ∀ (s : S) (A : Set X), A.Finite → A ⊆ f ⁻¹' {s} → A.ncard ≤ d →
      ∃ U : X.affineOpens, A ⊆ U.val) : (hilbertFunctor f d).IsRepresentable := by
  have hrep (i : AffineChart f) := (isRepresentable_hilbertFunctor_of_isAffine
    (f.resLE i.baseOpen.val i.sourceOpen.val i.le_preimage) d).has_representation
  choose Y hY using hrep
  let e (i : AffineChart f) := (hY i).some
  let Y' (i : AffineChart f) : Over S := (Over.map i.baseOpen.val.ι).obj (Y i)
  refine Scheme.LocalRepresentability.isRepresentable_of_isSheaf_over (hilbertFunctor f d)
    (isSheaf_zariskiTopology_hilbertFunctor f d) Y' (fun i ↦ chartSection f i.le_preimage (e i))
    (fun i {_} ↦ chartSection_injective f i.le_preimage (e i))
    (fun i T x ↦ ⟨chartLocus f i.baseOpen.val i.sourceOpen.val T x, fun _ a ↦
      exists_map_chartSection_eq_iff f i.le_preimage (e i) x a⟩) ?_
  intro T x t
  obtain ⟨i, hti⟩ := exists_affineChart_mem f neighborhoods T x t
  let O := chartLocus f i.baseOpen.val i.sourceOpen.val T x
  let a : Over.mk (O.ι ≫ T.hom) ⟶ T := Over.homMk O.ι rfl
  have hRange : Set.range a.left = (O : Set T.left) := Scheme.Opens.range_ι O
  obtain ⟨b, hb⟩ := (exists_map_chartSection_eq_iff f i.le_preimage (e i) x a).mpr hRange.le
  exact ⟨i, _, a, b, hRange.symm ▸ hti, hb⟩

end TauCeti.AlgebraicGeometry.Hilbert
