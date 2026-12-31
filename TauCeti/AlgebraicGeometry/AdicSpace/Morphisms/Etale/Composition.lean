/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.Comparison
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.FiniteEtale
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.FiniteEtale
import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.RingTheory.Huber.Pair.Finite.Basic

/-!
# Composition of étale morphisms of analytic adic spaces

This file proves that étale morphisms of analytic adic spaces
(`TauCeti.AdicSpace.IsEtaleLocalDescription`) over a locally stably sheafy space are stable under
composition. The class is defined by local factorizations "finite étale after open immersion,
followed by an open immersion", so the content is that "finite étale after rational after finite
étale" is locally of this form again. No reduction to the noetherian case is used: at a point of the
composite, the completed residue field is, up to closure, a finite separable extension of the one
below. Its generator defines a finite étale algebra over an affinoid neighbourhood in the base, and
this algebra and the composite have a common open subspace containing the point.

## Main results

* `TauCeti.AdicSpace.IsEtaleLocalDescription.comp`: étale morphisms compose.
* `TauCeti.AdicSpace.IsFiniteEtale.isEtaleLocalDescription_comp`: the composite of two finite étale
  morphisms is étale.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Lemma 8.2.17.
* TauCetiRoadmap, AdicEtaleGeometry, A1.5, *etale-composition*.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

/-- The image of `A` generates a dense subfield of the completed residue field at a point of
`Spa(A, A⁺)`. -/
private theorem dense_closure_range_residueFieldCompletionHom {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (S : Pair A) (x : spa S.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion] :
    Dense (Subfield.closure (Set.range (residueFieldCompletionHom S x).toRingHom) :
      Set (residueFieldValuation x.val).Completion) := by
  refine (dense_setOf_mul_residueFieldCompletionMap_eq x.val).mono ?_
  rintro k ⟨a, s, hs, h⟩
  rw [residueFieldCompletionHom_toRingHom, SetLike.mem_coe, eq_div_of_mul_eq hs.ne_zero h]
  exact div_mem (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨s, rfl⟩)

section Affinoid

variable {A B C : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
  [CompleteSpace B] [T2Space B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T2Space C] {S : Pair A} {T : Pair B} {U : Pair C}

/-- **Finite étale over an open part of finite étale is étale.** Let `f : (A, A⁺) → (B, B⁺)` be
finite étale with `A` stably sheafy, let `c` be an affinoid neighbourhood in `Spa(B, B⁺)`, and let
`g` be a finite étale morphism out of the coordinate pair of `c`. Then the composite
`Spa(C, C⁺) ⟶ c ⟶ Spa(B, B⁺) ⟶ Spa(A, A⁺)` is étale. -/
private theorem isEtaleLocalDescription_comapOfPair (hS : IsSheafyForEveryPresentation S.plus)
    (hA : IsStablySheafyRing.{u, u} A) (hT : IsSheafyForEveryPresentation T.plus)
    (hU : IsSheafyForEveryPresentation U.plus) {f : S.Hom T} (hf : f.IsFiniteEtale)
    {L₀ : Type u} [Field L₀] [TopologicalSpace L₀] [IsTopologicalDivisionRing L₀] [IsHuberRing L₀]
    {V₀ : Pair L₀} {ε₀ : T.Hom V₀} (c : PointedChart hT ε₀) {g : c.pair.Hom U}
    (hg : g.IsFiniteEtale) :
    IsEtaleLocalDescription (comapOfPair hS hU (g.comp (c.hom.comp f))) := by
  have : IsTateRing B := .of_continuous f.continuous_toRingHom
  have := c.isTateRing
  have : IsTateRing C := .of_continuous g.continuous_toRingHom
  refine (isEtaleLocalDescription_iff _).mpr ⟨.ofPair S hS, .ofPair U hU, fun x ↦ ?_⟩
  -- Work with points valued in the completed residue field at `x`.
  let y := ofPairHomeomorph U hU x
  have hy := (mem_spa_iff _ _).mp y.property
  have : IsTateRing (residueFieldValuation y.val).Completion :=
    (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion hy.1
  let ε := residueFieldCompletionHom U y
  have hε := dense_closure_range_residueFieldCompletionHom U y
  have hp := specializes_residueFieldCompletionPoint y.val
  let η := (ε.comp g).comp (c.hom.comp f)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  -- The residue field of `y` is, up to closure, separable over that of its image in `Spa(A, A⁺)`.
  have h₁ : (Subfield.closure (Set.range (ε.comp g).toRingHom)).HasDenseSeparableGenerator := by
    rw [Pair.Hom.toRingHom_comp]
    refine .of_finite_etale hg.finite hg.etale _ <|
      Subfield.hasDenseSeparableGenerator_of_topologicalClosure_eq_top ?_
    exact SetLike.coe_injective hε.closure_eq
  have h₂ : (Subfield.closure
      (Set.range ((ε.comp g).comp c.hom).toRingHom)).HasDenseSeparableGenerator := by
    refine h₁.of_le_topologicalClosure (Subfield.closure_le.mpr (c.range_subset _))
      (hϖ.map ((ε.comp g).comp c.hom).continuous_toRingHom) (Subfield.subset_closure ⟨ϖ, rfl⟩)
      (Subfield.closure_mono ?_)
    rintro _ ⟨b, rfl⟩
    exact ⟨c.hom.toRingHom b, by simp only [Pair.Hom.toRingHom_comp, RingHom.comp_apply]⟩
  have h₃ : (Subfield.closure (Set.range η.toRingHom)).HasDenseSeparableGenerator := by
    have := h₂.of_finite_etale hf.finite hf.etale
    rwa [← Pair.Hom.toRingHom_comp, Pair.Hom.comp_assoc] at this
  -- Compare with a finite étale algebra over a neighbourhood which has the same residue field.
  obtain ⟨d, D, _, _, _, _, _, _, _, W, hW, k, ζ, hk, hζ, hζd⟩ :=
    PointedChart.exists_isFiniteEtale_dense_point hS hA η h₃
  have := d.isTateRing
  have hζη : ζ.comp (k.comp d.hom) = η := by
    rw [← Pair.Hom.comp_assoc, hζ, d.point_comp_hom]
  obtain ⟨E, u₁, u₂, hu₁, hu₂, hx, hu⟩ := HasUniqueLocalLifts.exists_isOpenImmersion
    (hS := hS) hU hW (ε₁ := ε) (ε₂ := ζ) (f₂ := k.comp d.hom)
    ((HasUniqueLocalLifts.of_isFiniteEtale hg _).comp
      ((HasUniqueLocalLifts.of_pointedChart (c.repoint (ε.comp g)) hp).comp
        (HasUniqueLocalLifts.of_isFiniteEtale hf _)))
    ((HasUniqueLocalLifts.of_isFiniteEtale hk _).comp (HasUniqueLocalLifts.of_pointedChart d hp))
    hε hζd ((Pair.Hom.comp_assoc ε g _).symm.trans hζη.symm) hp
  refine ⟨E, _, _, u₁, comapOfPair hS d.isSheafy d.hom, u₂, comapOfPair d.isSheafy hW k, hu₁, ?_,
    d.isOpenImmersion, hu₂, isFiniteEtale_comapOfPair _ _ k hk, ?_⟩
  · rwa [residueFieldCompletionHom_spaComap_point, Homeomorph.symm_apply_apply] at hx
  · rw [hu, comapOfPair_comp hS d.isSheafy hW]

end Affinoid

variable {X Y Z : AdicSpace.{u}}

/-- The open subspace of the target in an affinoid factorization of `f` around `y` contains
`f y`. -/
private theorem IsEtaleLocalDescription.AffinoidFactorization.mem_range_i {f : Y ⟶ X} {y : Y.obj}
    (F : AffinoidFactorization f y) : f.hom.base y ∈ Set.range F.i.hom.base := by
  obtain ⟨q, hq⟩ := F.mem
  have h := congrArg (fun t : F.U ⟶ X ↦ t.hom.base q) F.fac
  simp only [comp_hom_base_apply, hq] at h
  exact ⟨_, h.symm⟩

/-- **Changing the base of an affinoid factorization of an étale morphism.** Let `F` be a local
factorization of `f : Y ⟶ X` around `y` through a finite étale morphism of affinoids, and let
`k` be an open immersion from a stably sheafy affinoid `Spa(R, R⁺)` into the target of `F`, whose
image contains `f y`. Then `f` also factors, around `y`, through a finite étale morphism of
affinoids with target `Spa(R, R⁺)`. -/
private theorem IsEtaleLocalDescription.AffinoidFactorization.exists_of_isStablySheafyRing
    {f : Y ⟶ X} {y : Y.obj} (F : AffinoidFactorization f y) {R : Type u} [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R] [CompleteSpace R]
    [T2Space R] (hR : IsStablySheafyRing.{u, u} R) {S : Pair R}
    (hS : IsSheafyForEveryPresentation S.plus) (k : ofPair S hS ⟶ X)
    [PreAdicSpace.IsOpenImmersion k.hom] (hk : Set.range k.hom.base ⊆ Set.range F.i.hom.base)
    (hy : f.hom.base y ∈ Set.range k.hom.base) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (T : Pair E) (hT : IsSheafyForEveryPresentation T.plus) (φ : S.Hom T) (N : AdicSpace.{u})
      (m : N ⟶ Y) (n : N ⟶ ofPair T hT), φ.IsFiniteEtale ∧ PreAdicSpace.IsOpenImmersion m.hom ∧
        PreAdicSpace.IsOpenImmersion n.hom ∧ y ∈ Set.range m.hom.base ∧
          m ≫ f = n ≫ comapOfPair hS hT φ ≫ k := by
  let l := liftOfIsOpenImmersion F.i k hk
  have hl : l ≫ F.i = k := liftOfIsOpenImmersion_fac _ _ _
  have := F.data.isTateRingTarget
  obtain ⟨E, _, _, _, _, _, _, _, T, hT, φ, a, hφ, ha⟩ :=
    exists_isFiniteEtale_isPullback_comapOfPair F.data.isSheafyTarget F.data.isSheafySource hS hR
      F.data.isFiniteEtale (ofPairHomEquiv F.data.isSheafyTarget hS l)
  rw [comapOfPair_ofPairHomEquiv] at ha
  have : PreAdicSpace.IsOpenImmersion a.hom := isOpenImmersion_fst_of_isPullback ha
  refine ⟨E, _, _, ‹_›, _, _, ‹_›, ‹_›, T, hT, φ, pullback a F.j, pullback.snd a F.j ≫ F.u,
    pullback.fst a F.j, hφ, inferInstanceAs (PreAdicSpace.IsOpenImmersion (_ ≫ _)), inferInstance,
    ?_, ?_⟩
  · obtain ⟨q, hqy⟩ := F.mem
    obtain ⟨r, hr⟩ := hy
    have hq : F.j.hom.base q ∈ Set.range a.hom.base := by
      rw [range_fst_of_isPullback ha]
      refine ⟨r, F.isOpenImmersion_i.base_open.injective ?_⟩
      have h := congrArg (fun t : F.U ⟶ X ↦ t.hom.base q) F.fac
      simp only [comp_hom_base_apply] at h
      rw [← comp_hom_base_apply l, hl, hr]
      exact (congrArg (fun a ↦ f.hom.base a) hqy).symm.trans h
    obtain ⟨q', hq'⟩ : q ∈ Set.range (pullback.snd a F.j).hom.base := by
      rw [range_pullback_snd_of_isOpenImmersion_left]
      exact hq
    exact ⟨q', by rw [comp_hom_base_apply, hq', hqy]⟩
  · rw [Category.assoc, F.fac, ← pullback.condition_assoc, ← hl, ← Category.assoc a, ha.w]
    simp only [Category.assoc]

/-- **Small affinoid neighbourhoods in an open subspace of an affinoid.** Let `n` be an open
immersion from `N` into `Spa(B, B⁺)`, and let `q` be a point of `N` with image `x`. Every
neighbourhood of `q` contains the image of an affinoid neighbourhood of the point of `Spa(B, B⁺)`
valued in the completed residue field at `x`. -/
private theorem exists_pointedChart_lift {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] {T : Pair B}
    {hT : IsSheafyForEveryPresentation T.plus} (x : spa T.plus)
    [IsHuberRing (residueFieldValuation x.val).Completion] {N : AdicSpace.{u}} (n : N ⟶ ofPair T hT)
    [hn : PreAdicSpace.IsOpenImmersion n.hom] {q : N.obj}
    (hq : n.hom.base q = (ofPairHomeomorph T hT).symm x) {O : Opens N.obj} (hqO : q ∈ O) :
    ∃ (c : PointedChart hT (residueFieldCompletionHom T x)) (t : ofPair c.pair c.isSheafy ⟶ N),
      t ≫ n = comapOfPair hT c.isSheafy c.hom ∧ Set.range t.hom.base ⊆ O ∧
        q ∈ Set.range t.hom.base := by
  have hx : (ofPairHomeomorph T hT).symm ((residueFieldCompletionHom T x).spaComap
      (residueFieldCompletionPoint x.val)) = n.hom.base q := by
    rw [residueFieldCompletionHom_spaComap_point, hq]
  obtain ⟨c, hc⟩ := PointedChart.exists_range_subset hT (residueFieldCompletionHom T x)
    (specializes_residueFieldCompletionPoint x.val)
    (O := ⟨n.hom.base '' O, hn.base_open.isOpenMap _ O.isOpen⟩) (hx ▸ ⟨q, hqO, rfl⟩)
  let t := liftOfIsOpenImmersion n (comapOfPair hT c.isSheafy c.hom)
    (hc.trans (Set.image_subset_range _ _))
  have ht : t ≫ n = comapOfPair hT c.isSheafy c.hom := liftOfIsOpenImmersion_fac _ _ _
  refine ⟨c, t, ht, ?_, (ofPairHomeomorph _ c.isSheafy).symm
    (c.point.spaComap (residueFieldCompletionPoint x.val)), hn.base_open.injective ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨q', hq', h⟩ := hc ⟨s, rfl⟩
    rw [← ht, comp_hom_base_apply] at h
    exact hn.base_open.injective h ▸ hq'
  · rw [← comp_hom_base_apply, ht, comapOfPair_base_ofPairHomeomorph_symm, ← hx]
    congr 1
    exact (congrFun (Pair.Hom.spaComap_comp c.point c.hom) _).symm.trans
      (congrArg (fun e : T.Hom (residueFieldCompletionPair x.val) ↦
        e.spaComap (residueFieldCompletionPoint x.val)) c.point_comp_hom)

/-- **Étale morphisms are stable under composition**: if `f : Y ⟶ X` and `g : Z ⟶ Y` are étale
morphisms of analytic adic spaces and `X` is locally stably sheafy, then `g ≫ f` is étale. -/
theorem IsEtaleLocalDescription.comp {f : Y ⟶ X} {g : Z ⟶ Y} (hg : IsEtaleLocalDescription g)
    (hf : IsEtaleLocalDescription f) (hX : X.IsLocallyStablySheafy) :
    IsEtaleLocalDescription (g ≫ f) := by
  suffices ∀ z : Z.obj, ∃ (N : AdicSpace.{u}) (m : N ⟶ Z), PreAdicSpace.IsOpenImmersion m.hom ∧
      z ∈ Set.range m.hom.base ∧ IsEtaleLocalDescription (m ≫ g ≫ f) by
    choose N m hm hz h using this
    exact .of_jointly_surjective hf.isAnalytic_target m (fun z ↦ ⟨z, hz z⟩) h
  intro z
  obtain ⟨F⟩ := hf.exists_affinoid_factorization (g.hom.base z)
  obtain ⟨G⟩ := hg.exists_affinoid_factorization z
  -- Factor `f` around `g z` through a finite étale morphism to a stably sheafy affinoid.
  obtain ⟨R, _, _, _, _, _, _, _, hR, S, hS, k, hk, hyk, hkF⟩ := hX.exists_ofPair_isOpenImmersion
    (y := f.hom.base (g.hom.base z))
    (U := ⟨_, F.isOpenImmersion_i.base_open.isOpen_range⟩) F.mem_range_i
  obtain ⟨B, _, _, _, _, _, _, _, T, hT, φ, N, m, n, hφ, hm, hn, ⟨q, hq⟩, hmn⟩ :=
    F.exists_of_isStablySheafyRing hR hS k hkF hyk
  have : IsTateRing R := .of_continuous
    (ofPairHomEquiv F.data.isSheafyTarget hS (liftOfIsOpenImmersion F.i k hkF)).continuous_toRingHom
  have : IsTateRing B := .of_continuous φ.continuous_toRingHom
  -- Choose an affinoid neighbourhood `c` of the image of `g z` in `Spa(B, B⁺)` over which `g`
  -- factors through a finite étale morphism.
  let x := ofPairHomeomorph T hT (n.hom.base q)
  have : IsTateRing (residueFieldValuation x.val).Completion :=
    (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
  obtain ⟨c, t, ht, htO, q', hq'⟩ := exists_pointedChart_lift x n
    ((ofPairHomeomorph T hT).symm_apply_apply _).symm
    (O := ⟨_, G.isOpenImmersion_i.base_open.isOpen_range.preimage m.hom.base.hom.continuous⟩)
    (Set.mem_preimage.mpr (by rw [hq]; exact G.mem_range_i))
  have htn : PreAdicSpace.IsOpenImmersion (t ≫ n).hom := ht ▸ c.isOpenImmersion
  have := isOpenImmersion_of_comp t n
  have htm : PreAdicSpace.IsOpenImmersion (t ≫ m).hom :=
    inferInstanceAs (PreAdicSpace.IsOpenImmersion (_ ≫ _))
  obtain ⟨C, _, _, _, _, _, _, _, U, hU, ψ, M, m', n', hψ, hm', hn', hzM, hM⟩ :=
    G.exists_of_isStablySheafyRing
      (c.isStablySheafyRing (hR.of_isTopologicallyFiniteType
        hφ.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom))
      c.isSheafy (t ≫ m) (by
        rintro _ ⟨s, rfl⟩
        rw [comp_hom_base_apply]
        exact htO ⟨s, rfl⟩) ⟨q', by rw [comp_hom_base_apply, hq', hq]⟩
  refine ⟨M, m', hm', hzM, ?_⟩
  have hfac : m' ≫ g ≫ f = n' ≫ comapOfPair hS hU (ψ.comp (c.hom.comp φ)) ≫ k := by
    rw [← Category.assoc, hM, comapOfPair_comp hS c.isSheafy hU, comapOfPair_comp hS hT c.isSheafy,
      ← ht]
    simp only [Category.assoc, hmn]
  rw [hfac]
  exact ((isEtaleLocalDescription_comapOfPair hS hR hT hU hφ c hψ).comp_isOpenImmersion k
    hf.isAnalytic_target).isOpenImmersion_comp n'

/-- The composite of two finite étale morphisms of adic spaces is étale when the target is locally
stably sheafy. -/
theorem IsFiniteEtale.isEtaleLocalDescription_comp {f : Y ⟶ X} {g : Z ⟶ Y} (hg : IsFiniteEtale g)
    (hf : IsFiniteEtale f) (hX : X.IsLocallyStablySheafy) : IsEtaleLocalDescription (g ≫ f) :=
  (IsEtaleLocalDescription.of_isFiniteEtale hg).comp (.of_isFiniteEtale hf) hX

end TauCeti.AdicSpace
