/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.Descent.Morphism
import TauCeti.RingTheory.Invariant.BaseChange

/-!
# Base change of the quotient by a finite group

Let a finite group `G` act on a scheme `X` which is covered by invariant affine opens, with quotient
`q : X ⟶ X/G` (`TauCeti.InvariantQuotient.projection`). The formation of `X/G` commutes with base
change along a morphism `i : O ⟶ X/G` which is flat, and along every `i` such that the order of `G`
is invertible on `O`: in both cases the base change `X ×_{X/G} O ⟶ O` is again a categorical
quotient by `G` (`TauCeti.InvariantQuotient.existsUnique_comp_eq_of_isPullback_projection`). In
particular `q` is a categorical quotient over every open subscheme of `X/G`.

The charts `Spec Γ(X, U)ᴳ` of `X/G`, for `U` an invariant affine open of `X`, form a basis of the
topology of `X/G` (`TauCeti.InvariantQuotient.isBasis_opensRange_chartι`). Over an affine open
`Spec S` of `O` which maps to such a chart, with `A = Γ(X, U)`, the base change is
`Spec (S ⊗ A) ⟶ Spec S`. Here `S` is the ring of invariants of `S ⊗ A`, because invariants commute
with flat base change, and with every base change to a ring in which the order of `G` is invertible
(`TauCeti.RingTheory.Invariant.BaseChange`). The universal property of the affine invariant quotient
therefore applies.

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

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

open TensorProduct in
/-- The affine case: the base change of `Spec A ⟶ Spec Aᴳ` to `Spec S` is the quotient of
`Spec (S ⊗ A)` by `G` when `S` is flat over `Aᴳ` or the order of `G` is invertible in `S`. -/
private theorem existsUnique_specAlgebraMap_tensorProduct_comp_eq {A : Type u} [CommRing A]
    [MulSemiringAction G A] {S : Type u} [CommRing S] [Algebra (FixedPoints.subring A G) S]
    (hS : Module.Flat (FixedPoints.subring A G) S ∨ IsUnit (Nat.card G : S)) {Z : Scheme.{u}}
    (f : Spec (.of (S ⊗[FixedPoints.subring A G] A)) ⟶ Z)
    (hf : ∀ g : G, AffineInvariantQuotient.specComap (S ⊗[FixedPoints.subring A G] A) G g ≫ f = f) :
    ∃! φ : Spec (.of S) ⟶ Z, Spec.algebraMap S (S ⊗[FixedPoints.subring A G] A) ≫ φ = f := by
  have : Algebra.IsInvariant S (S ⊗[FixedPoints.subring A G] A) G := by
    obtain _ | hS := hS
    · exact TauCeti.Algebra.IsInvariant.baseChange ..
    · exact TauCeti.Algebra.IsInvariant.baseChange_of_isUnit_card _ _ _ _ hS
  have : FaithfulSMul S (S ⊗[FixedPoints.subring A G] A) := by
    obtain _ | hS := hS
    · exact (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (Algebra.TensorProduct.includeLeft_injective (S := S) Subtype.val_injective)
    · exact TauCeti.Algebra.IsInvariant.faithfulSMul_baseChange_of_isUnit_card G _ _ _ hS
  exact AffineInvariantQuotient.existsUnique_specAlgebraMap_comp_eq (G := G) S f hf

omit [Finite G] in
open TensorProduct in
/-- The map `Spec (S ⊗ A) ⟶ Spec A` is equivariant. -/
private theorem specComap_comp_specMap_includeRight {A : Type u} [CommRing A]
    [MulSemiringAction G A] {S : Type u} [CommRing S] [Algebra (FixedPoints.subring A G) S]
    (g : G) :
    AffineInvariantQuotient.specComap (S ⊗[FixedPoints.subring A G] A) G g ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : A →ₐ[FixedPoints.subring A G] S ⊗ A).toRingHom) =
      Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : A →ₐ[FixedPoints.subring A G] S ⊗ A).toRingHom) ≫
        AffineInvariantQuotient.specComap A G g := by
  rw [AffineInvariantQuotient.specComap_def, AffineInvariantQuotient.specComap_def,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
    Algebra.TensorProduct.rightMulSemiringAction_smul_tmul g (1 : S) a))

/-- The case of an affine scheme `Spec S` over `O` which maps to the chart `Spec Γ(X, U)ᴳ`. -/
private theorem existsUnique_pullback_snd_comp_eq (hσ : HasInvariantAffineCover σ)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom) (hσ'q : ∀ g, σ' g ≫ q = q)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h) (U : InvariantAffineOpens σ) {S : CommRingCat.{u}}
    (l : Spec S ⟶ O) (j : Spec S ⟶ (chartDiagram σ).obj U) (hj : j ≫ chartι σ U = l ≫ i)
    (hS : Flat j ∨ IsUnit (Nat.card G : S)) :
    ∃! φ : Spec S ⟶ Z, pullback.snd q l ≫ φ = pullback.fst q l ≫ h := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let A := Γ(X, U.val)
  let R := FixedPoints.subring A G
  let c := U.property.1.fromSpec
  obtain ⟨ψ, rfl⟩ : ∃ ψ : CommRingCat.of R ⟶ S, Spec.map ψ = j := Spec.map_surjective j
  let : Algebra R S := ψ.hom.toAlgebra
  let r := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R S A).toRingHom)
  let π := Spec.algebraMap S (TensorProduct R S A)
  -- the base change of `Spec A ⟶ Spec R` to `Spec S`
  have hr : IsPullback r π (AffineInvariantQuotient.projection A G) (Spec.map ψ) := by
    rw [AffineInvariantQuotient.projection_def]
    exact (CommRingCat.isPushout_tensorProduct R S A).op.map Scheme.Spec
  have hrc : IsPullback (r ≫ c) π (projection σ hσ) (l ≫ i) :=
    hj ▸ hr.paste_horiz (isPullback_projection_fromSpec hσ U).flip
  let c' : Spec (.of (TensorProduct R S A)) ⟶ X' := hp.lift (r ≫ c) (π ≫ l)
    (by rw [hrc.w, Category.assoc])
  have hc'p : c' ≫ p = r ≫ c := hp.lift_fst _ _ _
  have hc'q : c' ≫ q = π ≫ l := hp.lift_snd _ _ _
  have hsq : IsPullback c' π q l := .of_right (by rwa [hc'p]) hc'q hp
  have key (φ : Spec S ⟶ Z) :
      pullback.snd q l ≫ φ = pullback.fst q l ≫ h ↔ π ≫ φ = c' ≫ h := by
    rw [← cancel_epi hsq.isoPullback.hom, hsq.isoPullback_hom_snd_assoc,
      hsq.isoPullback_hom_fst_assoc]
  simp only [key]
  refine existsUnique_specAlgebraMap_tensorProduct_comp_eq (A := A)
    (hS.imp_left fun hψ ↦ RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hψ)) (c' ≫ h)
    fun g ↦ ?_
  have : AffineInvariantQuotient.specComap (TensorProduct R S A) G g ≫ c' = c' ≫ σ' g⁻¹ := by
    refine hp.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hc'p, hσ', reassoc_of% hc'p,
        ← specComap_fromSpec U.property.1 U.property.2,
        reassoc_of% specComap_comp_specMap_includeRight]
    · rw [Category.assoc, Category.assoc, hσ'q, hc'q,
        AffineInvariantQuotient.specComap_specAlgebraMap_assoc]
  rw [reassoc_of% this, hh]

/-- **Base change of the quotient by a finite group.** Let `q : X' ⟶ O` be the base change of the
projection `X ⟶ X/G` along `i : O ⟶ X/G`, and let `σ' g : X' ⟶ X'` be the morphism over `O` which
lifts the action of `g` on `X`. Suppose that `i` is flat, for instance an open immersion, or that
the order of `G` is invertible on `O`. Then `q` is again a categorical quotient: every morphism
`h : X' ⟶ Z` invariant under all `σ' g` factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isPullback_projection (hσ : HasInvariantAffineCover σ)
    {X' O Z : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ O} {i : O ⟶ quotient σ}
    (hi : Flat i ∨ Scheme.IsInvertibleOn (Nat.card G) O)
    (hp : IsPullback p q (projection σ hσ) i)
    {σ' : G → (X' ⟶ X')} (hσ' : ∀ g, σ' g ≫ p = p ≫ (σ g).asIso.hom) (hσ'q : ∀ g, σ' g ≫ q = q)
    (h : X' ⟶ Z) (hh : ∀ g, σ' g ≫ h = h) : ∃! φ : O ⟶ Z, q ≫ φ = h := by
  let K := {k : InvariantAffineOpens σ × O.affineOpens //
    k.2.val ≤ i ⁻¹ᵁ (chartι σ k.1).opensRange}
  have (k : K) : IsOpenImmersion k.val.2.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec k.val.2.property
  refine q.existsUnique_comp_eq_of_isBasis h (fun k : K ↦ k.val.2.property.fromSpec)
    (Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_) fun ⟨⟨U, W⟩, hUW⟩ ↦ ?_
  · obtain ⟨x, hx⟩ := (projection σ hσ).surjective (i y)
    obtain ⟨U, hU⟩ := hasInvariantAffineCover_iff.mp hσ x
    have hy' : y ∈ i ⁻¹ᵁ (chartι σ U).opensRange := by
      rw [Scheme.Hom.mem_preimage, ← hx, ← Scheme.Hom.mem_preimage,
        projection_preimage_opensRange_chartι]
      exact hU
    obtain ⟨W', hW', hyW', hle⟩ :=
      Opens.isBasis_iff_nbhd.mp O.isBasis_affineOpens (show y ∈ W ⊓ _ from ⟨hy, hy'⟩)
    exact ⟨_, ⟨⟨(U, ⟨W', hW'⟩), hle.trans inf_le_right⟩, rfl⟩,
      (IsAffineOpen.opensRange_fromSpec hW').ge hyW',
      (IsAffineOpen.opensRange_fromSpec hW').trans_le (hle.trans inf_le_left)⟩
  · let j : Spec Γ(O, W.val) ⟶ (chartDiagram σ).obj U :=
      IsOpenImmersion.lift (chartι σ U) (W.property.fromSpec ≫ i) (by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, W.property.range_fromSpec]
        exact Set.image_subset_iff.mpr hUW)
    have hj : j ≫ chartι σ U = W.property.fromSpec ≫ i := IsOpenImmersion.lift_fac _ _ _
    refine existsUnique_pullback_snd_comp_eq hσ hp hσ' hσ'q h hh U _ j hj (hi.imp
      (fun (_ : Flat i) ↦ ?_) fun hi ↦ hi.isUnit _ _ W.val)
    have : MorphismProperty.HasOfPostcompProperty @Flat (.monomorphisms Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
    have := IsAffineOpen.isOpenImmersion_fromSpec W.property
    exact MorphismProperty.of_postcomp @Flat j (chartι σ U) (W' := .monomorphisms _)
      (inferInstanceAs (Mono (chartι σ U)))
      (by rw [hj]; infer_instance)

end TauCeti.InvariantQuotient
