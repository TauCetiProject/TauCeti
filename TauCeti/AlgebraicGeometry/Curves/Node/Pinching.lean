/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Ordinary
import TauCeti.Algebra.Algebra.Hom.Interpolation
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.RingTheory.Node.Pinching

/-!
# The node of a pinched scheme

Let `A` be an algebra over a field `F` with two augmentations, that is two `F`-rational points of
`Spec A`, each contained in a principal open subset of `Spec A` which is standard smooth of relative
dimension one over `F`. The equalizer `B` of the two augmentations is the ring of the pinched
scheme, obtained from `Spec A` by identifying the two points. Near the pinched point `Spec B` is a
curve, and that point is an ordinary node or a smooth point. The two points may coincide; then
`B = A`. Away from the two principal open subsets nothing is assumed about `Spec A`.

This passes to a scheme `X` over `F` that is étale locally the pinched scheme: if an `F`-algebra `C`
is étale over `B` and over the ring of an affine open `V` of `X`, the image in `X` of every point of
`Spec C` over the pinched point is an ordinary node or a smooth point. The case `C = Γ(X, V)` is
that of an étale map `V ⟶ Spec B`, and the case `C = B` that of an étale map `Spec B ⟶ V`.

For a geometric pushout of schemes that pinches two rational points of a curve to one, the ring `B`
is met as the corner of a pullback square of rings of sections
(`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPullback_app`), and the same statement holds for
it.

## Main results

* `TauCeti.AlgebraicGeometry.isOrdinaryNodeOrSmoothAt_equalizer`: the case of `Spec B`.
* `TauCeti.AlgebraicGeometry.isOrdinaryNodeOrSmoothAt_of_etale_equalizer`: the case of `X`.
* `TauCeti.AlgebraicGeometry.isOrdinaryNodeOrSmoothAt_of_etale_isPullback`: the case of `X`, with
  `B` given as the corner of a pullback square of algebras.

## References

* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), 161–199, §1 and Proposition 2.1 (p. 174), for the node on the
  curve obtained by identifying two disjoint smooth sections.
* [Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46): nodes.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {F : Type u} [Field F] {A S₁ S₂ : Type u} [CommRing A] [CommRing S₁] [CommRing S₂]
  [Algebra F A] [Algebra F S₁] [Algebra F S₂] [Algebra A S₁] [Algebra A S₂] [IsScalarTower F A S₁]
  [IsScalarTower F A S₂] [Algebra.IsStandardSmoothOfRelativeDimension 1 F S₁]
  [Algebra.IsStandardSmoothOfRelativeDimension 1 F S₂]

/-- **Two rational points pinched together, each with a smooth neighbourhood of dimension one,
give an ordinary node or a smooth point.** Let `A` be an algebra over a field `F` whose
localizations `S₁`, `S₂` away from `g₁`, `g₂` are standard smooth of relative dimension one over
`F` and carry augmentations `ε₁ : S₁ →ₐ[F] F`, `ε₂ : S₂ →ₐ[F] F`, and let `B` be the equalizer of
the two induced augmentations of `A`. Then the image of `Spec F` in `Spec B` under the common
restriction of the augmentations is an ordinary node or a smooth point of `Spec B`. -/
theorem isOrdinaryNodeOrSmoothAt_equalizer (ε₁ : S₁ →ₐ[F] F) (ε₂ : S₂ →ₐ[F] F) (g₁ g₂ : A)
    [IsLocalization.Away g₁ S₁] [IsLocalization.Away g₂ S₂] (y : Spec (.of F)) :
    IsOrdinaryNodeOrSmoothAt
      (Spec.algebraMap F (AlgHom.equalizer (ε₁.comp (IsScalarTower.toAlgHom F A S₁))
        (ε₂.comp (IsScalarTower.toAlgHom F A S₂))))
      (Spec.map (CommRingCat.ofHom ((ε₁.comp (IsScalarTower.toAlgHom F A S₁)).comp
        (AlgHom.equalizer _ _).val).toRingHom) y) := by
  by_cases h : ε₁.comp (IsScalarTower.toAlgHom F A S₁) = ε₂.comp (IsScalarTower.toAlgHom F A S₂)
  · -- The equalizer `B` is `A`, and `Spec S₁` is a smooth neighbourhood of the point.
    have h' := AlgHom.equalizer_eq_top.mpr h
    generalize AlgHom.equalizer (ε₁.comp (IsScalarTower.toAlgHom F A S₁))
      (ε₂.comp (IsScalarTower.toAlgHom F A S₂)) = B at h' ⊢
    have : Algebra.Etale B A := RingHom.etale_algebraMap.mp <| .of_bijective <| by
      have he : ⇑(algebraMap B A) = (Subalgebra.equivOfEq B ⊤ h').trans Subalgebra.topEquiv :=
        funext fun _ ↦ by simp
      rw [he]
      exact AlgEquiv.bijective _
    have : Algebra.Etale A S₁ := Algebra.Etale.of_isLocalizationAway g₁
    have : Algebra.Etale B S₁ := .comp B A S₁
    have hS := isOrdinaryNodeOrSmoothAt_specAlgebraMap (F := F)
      (Spec.map (CommRingCat.ofHom (ε₁ : S₁ →+* F)) y)
    rw [← Spec.algebraMap_comp_algebraMap F B S₁] at hS
    have hB : (ε₁ : S₁ →+* F).comp (algebraMap B S₁) =
        ((ε₁.comp (IsScalarTower.toAlgHom F A S₁)).comp B.val).toRingHom :=
      RingHom.ext fun _ ↦ by simp [Subalgebra.algebraMap_def]
    simpa only [Spec.algebraMap, ← Scheme.Hom.comp_apply, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hB] using hS.of_comp
  · obtain ⟨f, hf₁, hf₂⟩ := AlgHom.exists_apply_eq_one_and_apply_eq_zero_of_ne _ h
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hf₁ hf₂
    obtain ⟨W, _, _, φ, ψ, χ, hφ, hψ, hχ, -, -⟩ :=
      AlgHom.exists_etale_equalizer_etale_nodeAlgebra ε₁ ε₂ g₁ g₂ hf₁ hf₂
    -- The point is the image of the `F`-point `χ` of the chart `Spec W`.
    refine (isOrdinaryNodeOrSmoothAt_def _ _).mpr ⟨Spec (.of W),
      Spec.map (CommRingCat.ofHom (φ : _ →+* W)), Spec.map (CommRingCat.ofHom (ψ : _ →+* W)),
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hφ,
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hψ,
      ⟨Spec.map (CommRingCat.ofHom (χ : W →+* F)) y, ?_⟩,
      by simp only [Spec.algebraMap, Spec.map_algHom_comp_map_algebraMap]⟩
    simp only [← hχ, ← Scheme.Hom.comp_apply, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← AlgHom.comp_toRingHom, AlgHom.toRingHom_eq_coe]

/-- **A scheme that is étale locally the pinched scheme has an ordinary node or a smooth point
over the pinched point.** Let `A`, `S₁`, `S₂`, `ε₁`, `ε₂` and `B` be as in
`isOrdinaryNodeOrSmoothAt_equalizer`. Let `X` be a scheme over the field `F`, `V` an affine open
of `X` and `C` an `F`-algebra with étale maps of `F`-algebras `p : Γ(X, V) → C` and `q : B → C`.
If the image in `Spec B` of a point `x` of `Spec C` is the pinched point, then the image of `x`
in `X` is an ordinary node or a smooth point. -/
theorem isOrdinaryNodeOrSmoothAt_of_etale_equalizer {X : Scheme.{u}} (fX : X ⟶ Spec (.of F))
    {V : X.Opens} (hV : IsAffineOpen V) {C : Type u} [CommRing C] [Algebra F C]
    (ε₁ : S₁ →ₐ[F] F) (ε₂ : S₂ →ₐ[F] F) (g₁ g₂ : A) [IsLocalization.Away g₁ S₁]
    [IsLocalization.Away g₂ S₂] (p : Γ(X, V) →+* C) (hp : p.Etale)
    (hpF : p.comp (@algebraMap F Γ(X, V) _ _ (fX.sectionsAlgebra V)) = algebraMap F C)
    (q : AlgHom.equalizer (ε₁.comp (IsScalarTower.toAlgHom F A S₁))
      (ε₂.comp (IsScalarTower.toAlgHom F A S₂)) →ₐ[F] C) (hq : q.toRingHom.Etale)
    {x : Spec (.of C)} {y : Spec (.of F)}
    (hxy : Spec.map (CommRingCat.ofHom q.toRingHom) x =
      Spec.map (CommRingCat.ofHom ((ε₁.comp (IsScalarTower.toAlgHom F A S₁)).comp
        (AlgHom.equalizer _ _).val).toRingHom) y) :
    IsOrdinaryNodeOrSmoothAt fX (hV.fromSpec (Spec.map (CommRingCat.ofHom p) x)) := by
  have hp' : Etale (Spec.map (CommRingCat.ofHom p)) := HasRingHomProperty.Spec_iff.mpr hp
  have hq' : Etale (Spec.map (CommRingCat.ofHom q.toRingHom)) := HasRingHomProperty.Spec_iff.mpr hq
  -- Both maps from `Spec C` to `Spec F` are the structure morphism.
  have hF : Spec.map (CommRingCat.ofHom q.toRingHom) ≫ Spec.algebraMap F _ =
      (Spec.map (CommRingCat.ofHom p) ≫ hV.fromSpec) ≫ fX := by
    simp only [Category.assoc, fX.fromSpec_toSpec hV, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hpF, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, Spec.algebraMap]
  have hC := (hxy ▸ isOrdinaryNodeOrSmoothAt_equalizer ε₁ ε₂ g₁ g₂ y).comp_of_etale
  rw [hF] at hC
  simpa only [Scheme.Hom.comp_apply] using hC.of_comp

/-- **A scheme that is étale locally a curve with two smooth rational points pinched together has an
ordinary node or a smooth point there**, in terms of the pullback square of the pinching. Let `B` be
the fibre product of algebras `A` and `C` over `D`, all over a field `F`, by `α : B → A` and
`π : A → D`, where `F → C` is surjective and `D` has two augmentations `ρ₁`, `ρ₂` with no common
nonzero element in their kernels. Let `S₁`, `S₂` be the localizations of `A` away from `g₁`, `g₂`,
both standard smooth of relative dimension one over `F`, with augmentations `ε₁`, `ε₂` restricting
to `ρ₁ ∘ π` and `ρ₂ ∘ π` on `A`. Let `X` be a scheme over `F`, `V` an affine open of `X` and `E` an
`F`-algebra with étale maps of `F`-algebras `p : Γ(X, V) → E` and `q : B → E`. If the image in
`Spec B` of a point `x` of `Spec E` is the image of `Spec F` under `ρ₁ ∘ π ∘ α`, then the image of
`x` in `X` is an ordinary node or a smooth point. -/
theorem isOrdinaryNodeOrSmoothAt_of_etale_isPullback {X : Scheme.{u}} (fX : X ⟶ Spec (.of F))
    {V : X.Opens} (hV : IsAffineOpen V) {B C D E : Type u} [CommRing B] [CommRing C] [CommRing D]
    [CommRing E] [Algebra F B] [Algebra F C] [Algebra F D] [Algebra F E] {α : B →ₐ[F] A}
    {γ : B →+* C} {π : A →ₐ[F] D} {δ : C →ₐ[F] D}
    (h : IsPullback (CommRingCat.ofHom α.toRingHom) (CommRingCat.ofHom γ)
      (CommRingCat.ofHom π.toRingHom) (CommRingCat.ofHom δ.toRingHom))
    (hC : Function.Surjective (algebraMap F C)) (ρ₁ ρ₂ : D →ₐ[F] F)
    (hρ : ∀ d, ρ₁ d = 0 → ρ₂ d = 0 → d = 0) (ε₁ : S₁ →ₐ[F] F) (ε₂ : S₂ →ₐ[F] F) (g₁ g₂ : A)
    [IsLocalization.Away g₁ S₁] [IsLocalization.Away g₂ S₂]
    (hε₁ : ε₁.comp (IsScalarTower.toAlgHom F A S₁) = ρ₁.comp π)
    (hε₂ : ε₂.comp (IsScalarTower.toAlgHom F A S₂) = ρ₂.comp π) (p : Γ(X, V) →+* E)
    (hp : p.Etale)
    (hpF : p.comp (@algebraMap F Γ(X, V) _ _ (fX.sectionsAlgebra V)) = algebraMap F E)
    (q : B →ₐ[F] E) (hq : q.toRingHom.Etale) {x : Spec (.of E)} {y : Spec (.of F)}
    (hxy : Spec.map (CommRingCat.ofHom q.toRingHom) x =
      Spec.map (CommRingCat.ofHom ((ρ₁.comp π).comp α).toRingHom) y) :
    IsOrdinaryNodeOrSmoothAt fX (hV.fromSpec (Spec.map (CommRingCat.ofHom p) x)) := by
  let i := h.equivEqualizer hC ρ₁ ρ₂ hρ
  have hq' : (q.comp i.symm.toAlgHom).toRingHom.Etale := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, AlgEquiv.toRingHom_toAlgHom,
      RingEquiv.toRingHom_eq_coe] using
      RingHom.Etale.respectsIso.2 q.toRingHom i.symm.toRingEquiv hq
  have hi : ((ρ₁.comp π).comp α).comp i.symm.toAlgHom =
      (ρ₁.comp π).comp (AlgHom.equalizer _ (ρ₂.comp π)).val :=
    AlgHom.ext fun a ↦ by simp [i]
  have hB := isOrdinaryNodeOrSmoothAt_of_etale_equalizer fX hV ε₁ ε₂ g₁ g₂ p hp hpF
  rw [hε₁, hε₂] at hB
  refine hB _ hq' (y := y) ?_
  simpa only [← hi, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp,
    Spec.map_comp, Scheme.Hom.comp_apply] using
    congrArg (Spec.map (CommRingCat.ofHom i.symm.toAlgHom.toRingHom)) hxy

end TauCeti.AlgebraicGeometry
