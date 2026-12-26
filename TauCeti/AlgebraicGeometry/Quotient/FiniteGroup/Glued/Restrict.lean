/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import TauCeti.AlgebraicGeometry.Descent.Morphism

/-!
# Restriction of the quotient by a finite group to open subschemes

Let a finite group `G` act on a scheme `X` which is covered by invariant affine opens, with quotient
`q : X ⟶ X/G` (`TauCeti.InvariantQuotient.projection`). This file shows that `q` is a categorical
quotient locally on `X/G`: over every open subscheme `O` of `X/G`, the restriction `q⁻¹(O) ⟶ O` is
again a categorical quotient by `G`
(`TauCeti.InvariantQuotient.existsUnique_comp_eq_of_isPullback_projection`).

The charts `Spec Γ(X, U)ᴳ` of `X/G`, for `U` an invariant affine open of `X`, form a basis of the
topology of `X/G` (`TauCeti.InvariantQuotient.isBasis_opensRange_chartι`), and over a chart the
projection is the affine invariant quotient, whose universal property is known.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.InvariantQuotient

variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- The charts of the quotient, attached to the invariant affine opens of `X`, form a basis of its
topology. -/
theorem isBasis_opensRange_chartι (hσ : HasInvariantAffineCover σ) :
    Opens.IsBasis (Set.range fun U : InvariantAffineOpens σ ↦ (chartι σ U).opensRange) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_
  obtain ⟨x, rfl⟩ := (projection σ hσ).surjective y
  obtain ⟨U, hU⟩ := hasInvariantAffineCover_iff.mp hσ x
  have hW : (projection σ hσ ⁻¹ᵁ W).IsInvariant σ := Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
    rw [← Scheme.Hom.comp_preimage, asIso_hom_projection]
  obtain ⟨r, hxr, hr⟩ := exists_basicOpen_le U hW hU hy
  have h : projection σ hσ ⁻¹ᵁ (chartι σ (U.basicOpen r)).opensRange =
      X.basicOpen (r : Γ(X, U.val)) :=
    (projection_preimage_opensRange_chartι hσ _).trans (U.coe_basicOpen r)
  refine ⟨_, ⟨U.basicOpen r, rfl⟩, h.ge hxr, fun z hz ↦ ?_⟩
  obtain ⟨x', rfl⟩ := (projection σ hσ).surjective z
  exact hr (h.le hz)

/-- **The quotient by a finite group is a categorical quotient over every open subscheme.** Let
`q : X' ⟶ O` be the base change of the projection `X ⟶ X/G` along an open immersion `i : O ⟶ X/G`,
and let `σ' g : X' ⟶ X'` lift the action of `g` on `X`. Then every morphism `h : X' ⟶ Z` invariant
under all `σ' g` factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isPullback_projection (hσ : HasInvariantAffineCover σ)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ} [IsOpenImmersion i]
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h) : ∃! φ : O ⟶ Z, q ≫ φ = h := by
  let K := {U : InvariantAffineOpens σ // (chartι σ U).opensRange ≤ i.opensRange}
  let l (k : K) : (chartDiagram σ).obj k.val ⟶ O :=
    IsOpenImmersion.lift i (chartι σ k.val) k.property
  have hl (k : K) : l k ≫ i = chartι σ k.val := IsOpenImmersion.lift_fac _ _ _
  have (k : K) : IsOpenImmersion (l k) :=
    have : IsOpenImmersion (l k ≫ i) := by rw [hl]; infer_instance
    IsOpenImmersion.of_comp _ i
  refine q.existsUnique_comp_eq_of_isBasis h l (Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_)
    fun k ↦ ?_
  · obtain ⟨_, ⟨U, rfl⟩, ⟨z, hz⟩, hU⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_opensRange_chartι hσ)
      (show i y ∈ i ''ᵁ W from ⟨y, hy, rfl⟩)
    have hK : (chartι σ U).opensRange ≤ i.opensRange := hU.trans (i.image_le_opensRange W)
    refine ⟨_, ⟨⟨U, hK⟩, rfl⟩, ⟨z, i.isOpenEmbedding.injective ?_⟩, ?_⟩
    · rw [← Scheme.Hom.comp_apply, hl, hz]
    · rintro _ ⟨z, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hU ⟨z, rfl⟩
      have hw' : w = l ⟨U, hK⟩ z := i.isOpenEmbedding.injective
        (hwz.trans (by rw [← hl ⟨U, hK⟩, Scheme.Hom.comp_apply]))
      rwa [← hw']
  · let := Scheme.sectionsMulSemiringAction σ k.val.property.2
    let π := AffineInvariantQuotient.projection Γ(X, k.val.val) G
    let c := k.val.property.1.fromSpec
    -- the chart of `X` over `k`, as the base change of `q` along `l k`
    have hc : IsPullback π c (chartι σ k.val) (projection σ hσ) :=
      isPullback_projection_fromSpec hσ k.val
    let c' : Spec Γ(X, k.val.val) ⟶ X' := hp.lift c (π ≫ l k) (by rw [Category.assoc, hl, hc.w])
    have hc'p : c' ≫ p = c := hp.lift_fst _ _ _
    have hc'q : c' ≫ q = π ≫ l k := hp.lift_snd _ _ _
    have hsq : IsPullback c' π q (l k) :=
      .of_right (by rw [hc'p, hl]; exact hc.flip) hc'q hp
    have key (φ : (chartDiagram σ).obj k.val ⟶ Z) :
        pullback.snd q (l k) ≫ φ = pullback.fst q (l k) ≫ h ↔ π ≫ φ = c' ≫ h := by
      rw [← cancel_epi hsq.isoPullback.hom, hsq.isoPullback_hom_snd_assoc,
        hsq.isoPullback_hom_fst_assoc]
    simp only [key]
    refine AffineInvariantQuotient.existsUnique_desc_of_finite (G := G) (c' ≫ h) fun g ↦ ?_
    have : AffineInvariantQuotient.specComap Γ(X, k.val.val) G g ≫ c' = c' ≫ σ' g⁻¹ := by
      have hi : σ' g⁻¹ ≫ q = q := by
        rw [← cancel_mono i, Category.assoc, ← hp.w, reassoc_of% hσ', asIso_hom_projection]
      refine hp.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hc'p, hσ', reassoc_of% hc'p, specComap_fromSpec]
      · rw [Category.assoc, Category.assoc, hi, hc'q,
          AffineInvariantQuotient.specComap_projection_assoc]
    rw [reassoc_of% this, hh]

end TauCeti.InvariantQuotient
