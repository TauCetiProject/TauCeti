/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.Lift
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion
import TauCeti.RingTheory.Huber.StandardEtale.FiniteEtale

/-!
# Local comparison of étale algebras with the same field-valued point

Two étale algebras over `(A, A⁺)` with the same completed residue field at a point are isomorphic
near that point. This file proves this for all morphisms to complete Hausdorff sheafy Huber pairs
which satisfy the lifting property of étale algebras for points with values in a complete Hausdorff
field `L`: a point lifts to a morphism on an affinoid neighbourhood, and the lift is unique on a
smaller one (`TauCeti.AdicSpace.HasUniqueLocalLifts`). Here the images of both rings in `L` generate
dense subfields, and `Spa(L, L⁺)` has a point to which all others specialize, as for the completed
residue field at an analytic point. The property holds for finite étale morphisms over a complete
Hausdorff Tate ring. It also holds for affinoid open subspaces over a complete Hausdorff ring when
`Spa(L, L⁺)` has a point to which all others specialize. It is stable under composition, so it holds
for the composites "finite étale after rational after finite étale" that occur in composing étale
morphisms.

## Main definitions and results

* `TauCeti.AdicSpace.HasUniqueLocalLifts`: the lifting property.
* `TauCeti.AdicSpace.HasUniqueLocalLifts.comp`, `of_pointedChart` and `of_isFiniteEtale`: its
  stability under composition and the two basic cases.
* `TauCeti.AdicSpace.HasUniqueLocalLifts.exists_isOpenImmersion`: two such algebras with a common
  point, at which the images of both generate dense subfields, have a common open subspace
  containing it.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Lemma 8.2.17.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

section Definition

variable {A B C L : Type u}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {S : Pair A} {T : Pair B} {U : Pair C}
  [Field L] [TopologicalSpace L] [IsTopologicalDivisionRing L] [IsHuberRing L] {V : Pair L}

/-- A morphism `f : (A, A⁺) → (B, B⁺)` *has unique local lifts of `(L, L⁺)`-valued points* if the
following hold for every `(L, L⁺)`-valued point `ε` of a sheafy pair `(R, R⁺)`.

* Existence: if the image of `R` under `ε` generates a dense subfield of `L`, then for every
  morphism `(A, A⁺) → (R, R⁺)`, every point of `(B, B⁺)` over `ε` extends to an
  `(A, A⁺)`-morphism from `(B, B⁺)` to an affinoid neighbourhood of `ε`.
* Uniqueness: for every `ε`, whether or not this image is dense, any two morphisms
  `(B, B⁺) → (R, R⁺)` which agree on `(A, A⁺)` and at `ε` agree on an affinoid neighbourhood of
  `ε`. -/
structure HasUniqueLocalLifts (V : Pair L) (f : S.Hom T) : Prop where
  /-- If the image of `R` under `ε` generates a dense subfield of `L`, then points of `(B, B⁺)` over
  `ε` extend to an affinoid neighbourhood of `ε`. -/
  exists_hom : ∀ {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsHuberRing R] {W : Pair R}
    (hW : IsSheafyForEveryPresentation W.plus) {ε : W.Hom V},
    Dense (Subfield.closure (Set.range ε.toRingHom) : Set L) → ∀ (z : S.Hom W) (χ : T.Hom V),
    χ.comp f = ε.comp z → ∃ (c : PointedChart hW ε) (α : T.Hom c.pair),
      α.comp f = c.hom.comp z ∧ c.point.comp α = χ
  /-- Morphisms over `(A, A⁺)` which agree at `ε` agree on an affinoid neighbourhood of `ε`. -/
  exists_comp_eq : ∀ {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsHuberRing R] {W : Pair R}
    (hW : IsSheafyForEveryPresentation W.plus) {ε : W.Hom V}
    {α β : T.Hom W}, α.comp f = β.comp f → ε.comp α = ε.comp β →
      ∃ c : PointedChart hW ε, c.hom.comp α = c.hom.comp β

/-- Having unique local lifts of points is stable under composition. -/
theorem HasUniqueLocalLifts.comp {f : S.Hom T} {g : T.Hom U} (hg : HasUniqueLocalLifts V g)
    (hf : HasUniqueLocalLifts V f) : HasUniqueLocalLifts V (g.comp f) where
  exists_hom hW ε hε z χ h := by
    obtain ⟨c, α, hα, hαχ⟩ := hf.exists_hom hW hε z (χ.comp g) (by rw [Pair.Hom.comp_assoc, h])
    obtain ⟨d, β, hβ, hβχ⟩ :=
      hg.exists_hom c.isSheafy (c.dense_subfieldClosure_range_point hε) α χ hαχ.symm
    exact ⟨c.trans d, β, by rw [← Pair.Hom.comp_assoc, hβ, Pair.Hom.comp_assoc, hα,
      Pair.Hom.comp_assoc], hβχ⟩
  exists_comp_eq hW ε α β h hε := by
    obtain ⟨c, hc⟩ := hf.exists_comp_eq hW (ε := ε) (α := α.comp g) (β := β.comp g)
      (by simpa only [Pair.Hom.comp_assoc] using h) (by simp only [← Pair.Hom.comp_assoc, hε])
    obtain ⟨d, hd⟩ := hg.exists_comp_eq c.isSheafy (ε := c.point) (α := c.hom.comp α)
      (β := c.hom.comp β) (by simpa only [Pair.Hom.comp_assoc] using hc)
      (by simpa only [← Pair.Hom.comp_assoc, c.point_comp_hom] using hε)
    exact ⟨c.trans d, by simpa only [Pair.Hom.comp_assoc] using hd⟩

end Definition

namespace HasUniqueLocalLifts

variable {L : Type u} [Field L] [UniformSpace L] [IsUniformAddGroup L]
  [IsTopologicalDivisionRing L] [IsHuberRing L] [CompleteSpace L] [T2Space L] {V : Pair L}

/-- If `A` and `L` are complete and Hausdorff and every point of `Spa(L, L⁺)` specializes to `p`,
then the structure morphism of an affinoid neighbourhood of an `(L, L⁺)`-valued point of a sheafy
pair `(A, A⁺)` has unique local lifts of `(L, L⁺)`-valued points. -/
theorem of_pointedChart {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A] {S : Pair A}
    {hS : IsSheafyForEveryPresentation S.plus} {ε₀ : S.Hom V} (c : PointedChart hS ε₀)
    {p : spa V.plus} (hp : ∀ w, w ⤳ p) :
    HasUniqueLocalLifts V c.hom where
  exists_hom hW ε _ z χ h := by
    obtain ⟨d, hd⟩ := PointedChart.exists_range_subset hW ε hp
      (O := (Opens.map (comapOfPair hS hW z).hom.base).obj
        ⟨_, c.isOpenImmersion.base_open.isOpen_range⟩) <| by
        refine ⟨(ofPairHomeomorph _ c.isSheafy).symm (χ.spaComap p), ?_⟩
        rw [comapOfPair_base_ofPairHomeomorph_symm, comapOfPair_base_ofPairHomeomorph_symm]
        have h' := congrArg (fun e : S.Hom V ↦ e.spaComap p) h
        simp only [Pair.Hom.spaComap_comp, Function.comp_apply] at h'
        rw [h']
    obtain ⟨α, hα⟩ := c.exists_comp_hom_eq d.isSheafy (d.hom.comp z) <| by
      rintro _ ⟨x, rfl⟩
      rw [comapOfPair_comp hS hW d.isSheafy, comp_hom_base_apply]
      exact hd ⟨x, rfl⟩
    exact ⟨d, α, hα, c.hom_ext (by
      rw [Pair.Hom.comp_assoc, hα, ← Pair.Hom.comp_assoc, d.point_comp_hom, h])⟩
  exists_comp_eq hW ε α β h _ := by
    obtain ⟨d⟩ := PointedChart.nonempty hW ε hp
    exact ⟨d, c.hom_ext (by rw [Pair.Hom.comp_assoc, h, Pair.Hom.comp_assoc])⟩

section Etale

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] {S : Pair A}
  {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {T : Pair B}

/-- The structure morphism of a standard étale algebra over a complete Hausdorff Tate pair has
unique local lifts of points with values in a complete Hausdorff field. -/
theorem of_standardEtalePresentation {ϖ : A} [Algebra A B] (P : StandardEtalePresentation S ϖ T)
    (V : Pair L) : HasUniqueLocalLifts V P.toBasePairHom where
  exists_hom hW _ hε z χ h := PointedChart.exists_hom_point_comp_eq P hW hε z χ h
  exists_comp_eq hW _ _ _ h hε := PointedChart.exists_hom_comp_eq P hW h hε

/-- A finite étale morphism of Huber pairs over a complete Hausdorff Tate ring has unique local
lifts of points with values in a complete Hausdorff field. -/
theorem of_isFiniteEtale {f : S.Hom T} (hf : f.IsFiniteEtale) (V : Pair L) :
    HasUniqueLocalLifts V f := by
  obtain ⟨_, hfA⟩ : ∃ _ : Algebra A B, f.toRingHom = algebraMap A B :=
    ⟨f.toRingHom.toAlgebra, (RingHom.algebraMap_toAlgebra _).symm⟩
  obtain ⟨_, _, _, rfl⟩ := (Pair.Hom.isFiniteEtale_iff_exists_eq_finiteAlgebra hfA).mp hf
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨P⟩ := StandardEtalePresentation.nonempty_of_finite_etale S hϖ B
  have : P.toBasePairHom = f := Pair.Hom.ext (P.toBasePairHom_toRingHom.trans hfA.symm)
  exact this ▸ of_standardEtalePresentation P V

end Etale

omit [IsUniformAddGroup L] [CompleteSpace L] [T2Space L] in
/-- **Local retractions.** Let `(B, B⁺)` and `(C, C⁺)` have unique local lifts over `(A, A⁺)`, let
`α : (B, B⁺) → (C, C⁺)` be a morphism over `(A, A⁺)`, and let `ε₂` be a point of `(C, C⁺)` which
restricts along `α` to a point `ε₁` of `(B, B⁺)` at which the image of `B` generates a dense
subfield. Then `ε₂` extends to a morphism `β` from `(C, C⁺)` to an affinoid neighbourhood of `ε₁`
such that `β ∘ α` is the structure morphism of this neighbourhood. -/
private theorem exists_local_retraction {A B C : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    {S : Pair A} {T : Pair B} {U : Pair C} (hT : IsSheafyForEveryPresentation T.plus)
    {f₁ : S.Hom T} {f₂ : S.Hom U} (h₁ : HasUniqueLocalLifts V f₁) (h₂ : HasUniqueLocalLifts V f₂)
    {ε₁ : T.Hom V} {ε₂ : U.Hom V}
    (hε₁ : Dense (Subfield.closure (Set.range ε₁.toRingHom) : Set L)) {α : T.Hom U}
    (hα : α.comp f₁ = f₂) (hαε : ε₂.comp α = ε₁) :
    ∃ (d : PointedChart hT ε₁) (β : U.Hom d.pair), d.point.comp β = ε₂ ∧ β.comp α = d.hom := by
  obtain ⟨d, β, hβ, hβε⟩ := h₂.exists_hom hT hε₁ f₁ ε₂ (by
    rw [← hα, ← Pair.Hom.comp_assoc, hαε])
  obtain ⟨e, he⟩ := h₁.exists_comp_eq d.isSheafy (ε := d.point) (α := β.comp α) (β := d.hom)
    (by rw [Pair.Hom.comp_assoc, hα, hβ])
    (by rw [← Pair.Hom.comp_assoc, hβε, hαε, d.point_comp_hom])
  exact ⟨d.trans e, e.hom.comp β, by rw [← Pair.Hom.comp_assoc, e.point_comp_hom, hβε],
    by rw [Pair.Hom.comp_assoc, he]⟩

/-- **Two algebras with unique local lifts of points are locally isomorphic at a common point.** Let
`(A, A⁺)`, `(B, B⁺)` and `(C, C⁺)` be sheafy Huber pairs, with `B` and `C` complete and Hausdorff,
and let `L` be a complete Hausdorff field. Let `f₁ : (A, A⁺) → (B, B⁺)` and `f₂ : (A, A⁺) → (C, C⁺)`
have unique local lifts of `(L, L⁺)`-valued points, let `ε₁` and `ε₂` be points of `(B, B⁺)` and
`(C, C⁺)` over the same point of `(A, A⁺)`, and suppose that the images of `B` and of `C` generate
dense subfields of `L` and that every point of `Spa(L, L⁺)` specializes to `p`. Then an adic space
over `Spa(A, A⁺)` is an open subspace of both `Spa(B, B⁺)` and `Spa(C, C⁺)`, and as a subspace of
`Spa(B, B⁺)` it contains the image of `p` under `ε₁`. -/
theorem exists_isOpenImmersion {A B C : Type u}
    [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
    [CompleteSpace B] [T2Space B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
    [CompleteSpace C] [T2Space C] {S : Pair A} {T : Pair B} {U : Pair C}
    {hS : IsSheafyForEveryPresentation S.plus}
    (hT : IsSheafyForEveryPresentation T.plus) (hU : IsSheafyForEveryPresentation U.plus)
    {f₁ : S.Hom T} {f₂ : S.Hom U} (h₁ : HasUniqueLocalLifts V f₁) (h₂ : HasUniqueLocalLifts V f₂)
    {ε₁ : T.Hom V} {ε₂ : U.Hom V}
    (hε₁ : Dense (Subfield.closure (Set.range ε₁.toRingHom) : Set L))
    (hε₂ : Dense (Subfield.closure (Set.range ε₂.toRingHom) : Set L))
    (h : ε₁.comp f₁ = ε₂.comp f₂) {p : spa V.plus} (hp : ∀ w, w ⤳ p) :
    ∃ (E : AdicSpace.{u}) (u₁ : E ⟶ ofPair T hT) (u₂ : E ⟶ ofPair U hU),
      PreAdicSpace.IsOpenImmersion u₁.hom ∧ PreAdicSpace.IsOpenImmersion u₂.hom ∧
        (ofPairHomeomorph T hT).symm (ε₁.spaComap p) ∈ Set.range u₁.hom.base ∧
          u₁ ≫ comapOfPair hS hT f₁ = u₂ ≫ comapOfPair hS hU f₂ := by
  -- A morphism `α` from `B` to a neighbourhood `c` of `ε₂`.
  obtain ⟨c, α, hα, hαε⟩ := h₁.exists_hom hU hε₂ f₂ ε₁ h
  have hc := (of_pointedChart c hp).comp h₂
  -- A morphism `β` from `c` to a neighbourhood `d` of `ε₁`, with `β ∘ α` the structure morphism.
  obtain ⟨d, β, hβε, hβα⟩ := exists_local_retraction hT h₁ hc hε₁ hα hαε
  have hβ : β.comp (c.hom.comp f₂) = d.hom.comp f₁ := by rw [← hα, ← Pair.Hom.comp_assoc, hβα]
  -- A morphism `γ` from `d` to a smaller neighbourhood `e` of `ε₂`, inverse to `β`.
  obtain ⟨e, γ, hγε, hγβ⟩ := exists_local_retraction c.isSheafy hc ((of_pointedChart d hp).comp h₁)
    (c.dense_subfieldClosure_range_point hε₂) hβ hβε
  -- `Spa(γ)` is a section of `Spa(β)` over `e`.
  let i := comapOfPair c.isSheafy e.isSheafy e.hom
  let b := comapOfPair c.isSheafy d.isSheafy β
  let g := comapOfPair d.isSheafy e.isSheafy γ
  let w := comapOfPair hT d.isSheafy d.hom
  have hgb : g ≫ b = i := by rw [← comapOfPair_comp, hγβ]
  have hw : b ≫ comapOfPair hT c.isSheafy α = w := by rw [← comapOfPair_comp, hβα]
  have hgw : g ≫ w = i ≫ comapOfPair hT c.isSheafy α := by rw [← hw, ← hgb, Category.assoc]
  have hi : PreAdicSpace.IsOpenImmersion i.hom := e.isOpenImmersion
  have hwi : PreAdicSpace.IsOpenImmersion w.hom := d.isOpenImmersion
  have hci := c.isOpenImmersion
  have : Mono b := mono_of_mono_fac hw
  have : PreAdicSpace.IsOpenImmersion (g ≫ b).hom := hgb ▸ hi
  have hgi : PreAdicSpace.IsOpenImmersion g.hom := isOpenImmersion_of_comp_of_mono g b
  refine ⟨_, g ≫ w, i ≫ comapOfPair hU c.isSheafy c.hom, inferInstance, inferInstance,
    ⟨(ofPairHomeomorph _ e.isSheafy).symm (e.point.spaComap p), ?_⟩, ?_⟩
  · have hε : e.point.comp (γ.comp d.hom) = ε₁ := by
      rw [← Pair.Hom.comp_assoc, hγε, d.point_comp_hom]
    have hp' := congrArg (fun e : T.Hom V ↦ e.spaComap p) hε
    simp only [Pair.Hom.spaComap_comp e.point, Function.comp_apply] at hp'
    rw [← comapOfPair_comp, comapOfPair_base_ofPairHomeomorph_symm, hp']
  · rw [hgw, Category.assoc, Category.assoc, ← comapOfPair_comp hS hT c.isSheafy, hα,
      comapOfPair_comp hS hU c.isSheafy]

end HasUniqueLocalLifts

end TauCeti.AdicSpace
