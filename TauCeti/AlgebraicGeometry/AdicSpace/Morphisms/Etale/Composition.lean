/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
import Mathlib.Topology.Algebra.IntermediateField
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.Comparison
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.FiniteEtale
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.ResidueField
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Etale
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.RingTheory.Huber.Henselian.DenseSeparable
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

* `TauCeti.AdicSpace.IsEtaleLocalDescription.comp`: étale morphisms over a locally stably sheafy
  space compose.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Lemma 8.2.17.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

section Affinoid

variable {A B C : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
  [CompleteSpace B] [T2Space B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T2Space C] {S : Pair A} {T : Pair B} {U : Pair C}

/-- **Finite étale over an open part of finite étale is étale.** Let `f : (A, A⁺) → (B, B⁺)` be a
finite étale morphism of complete Hausdorff sheafy pairs with `A` a stably sheafy Tate ring, let `c`
be an affinoid neighbourhood in `Spa(B, B⁺)`, and let `g` be a finite étale morphism from the
coordinate pair of `c` to a complete Hausdorff sheafy pair `(C, C⁺)`. Then the composite
`Spa(C, C⁺) ⟶ c ⟶ Spa(B, B⁺) ⟶ Spa(A, A⁺)` is étale. -/
private theorem isEtaleLocalDescription_comapOfPair (hS : IsSheafyForEveryPresentation S.plus)
    (hA : IsStablySheafyRing.{u, u} A) (hT : IsSheafyForEveryPresentation T.plus)
    (hU : IsSheafyForEveryPresentation U.plus) {f : S.Hom T} (hf : f.IsFiniteEtale)
    {L₀ : Type u} [Field L₀] [TopologicalSpace L₀] [IsTopologicalDivisionRing L₀] [IsHuberRing L₀]
    {V₀ : Pair L₀} {ε₀ : T.Hom V₀} (c : PointedChart hT ε₀) {g : c.pair.Hom U}
    (hg : g.IsFiniteEtale) :
    IsEtaleLocalDescription (comapOfPair hS hU (g.comp (c.hom.comp f))) := by
  have : IsTateRing B := .of_continuous f.continuous_toRingHom
  have : IsTateRing C := .of_continuous g.continuous_toRingHom
  refine (isEtaleLocalDescription_iff _).mpr ⟨.ofPair S hS, .ofPair U hU, fun x ↦ ?_⟩
  -- Work with points valued in the completed residue field at `x`.
  let y := ofPairHomeomorph U hU x
  have hy := (mem_spa_iff _ _).mp y.property
  have : IsTateRing (residueFieldValuation y.val).Completion :=
    (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion hy.1
  let ε := residueFieldCompletionHom U y
  have hε := dense_subfieldClosure_range_residueFieldCompletionHom U y
  have hp := specializes_residueFieldCompletionPoint y.val
  let η := (ε.comp g).comp (c.hom.comp f)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  -- The residue field of `y` is, up to closure, separable over that of its image in `Spa(A, A⁺)`.
  have h₁ : (Subfield.closure (Set.range (ε.comp g).toRingHom)).HasDenseSeparableGenerator := by
    rw [Pair.Hom.toRingHom_comp]
    refine .of_finite_formallyUnramified hg.finite hg.etale.formallyUnramified _ <|
      Subfield.hasDenseSeparableGenerator_of_topologicalClosure_eq_top ?_
    exact Subfield.dense_iff_topologicalClosure_eq_top.mp hε
  have h₂ : (Subfield.closure
      (Set.range ((ε.comp g).comp c.hom).toRingHom)).HasDenseSeparableGenerator := by
    refine h₁.of_le_topologicalClosure (Subfield.closure_le.mpr (c.range_subset _))
      (hϖ.map ((ε.comp g).comp c.hom).continuous_toRingHom) (Subfield.subset_closure ⟨ϖ, rfl⟩)
  have h₃ : (Subfield.closure (Set.range η.toRingHom)).HasDenseSeparableGenerator := by
    have := h₂.of_finite_formallyUnramified hf.finite hf.etale.formallyUnramified
    rwa [← Pair.Hom.toRingHom_comp, Pair.Hom.comp_assoc] at this
  -- Compare with a finite étale algebra over a neighbourhood which has the same residue field.
  obtain ⟨d, D, _, _, _, _, _, _, _, W, hW, k, ζ, hk, hζ, hζd⟩ :=
    PointedChart.exists_isFiniteEtale_dense_subfieldClosure_range hS hA η h₃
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
  obtain ⟨c, t, ht, htO, q', hq'⟩ := PointedChart.exists_lift_of_isOpenImmersion x n
    ((ofPairHomeomorph T hT).symm_apply_apply _).symm
    (O := ⟨_, G.isOpenImmersion_i.base_open.isOpen_range.preimage m.hom.base.hom.continuous⟩)
    (Set.mem_preimage.mpr (by rw [hq]; exact G.mem_range_i))
  have htn : PreAdicSpace.IsOpenImmersion (t ≫ n).hom := ht ▸ c.isOpenImmersion
  have := isOpenImmersion_of_comp t n
  have htm : PreAdicSpace.IsOpenImmersion (t ≫ m).hom := inferInstance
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

end TauCeti.AdicSpace
