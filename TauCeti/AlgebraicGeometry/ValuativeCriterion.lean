/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.Ring.Hom
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Separated
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Lifting valuative squares through charts

Let `f : X ⟶ Y` be a morphism to a separated scheme, for instance an affine one, and let `R` be a
valuation ring with fraction field `K`. To verify the existence part of the valuative criterion
for `f`, one extends `K`-points of `X` to `R`-points. When the `K`-point comes from a ring map
`φ : A → K` through some morphism `Spec A ⟶ X`, for instance an affine chart of `X`, it extends as
soon as `φ` takes values in `R`: compose `Spec R ⟶ Spec A` with the chart. The resulting `R`-point
lies over the given `R`-point of `Y` automatically, because both are morphisms `Spec R ⟶ Y` that
agree on `Spec K`, and such morphisms are equal when `Y` is separated (the uniqueness part of the
valuative criterion).

This reduces the valuative criterion for a scheme covered by affine charts to a statement about
ring maps out of the chart rings. For two charts glued as in the projective line, along the
localizations away from a function and its inverse, a valuation ring contains the value of that
function or of its inverse, so it suffices to extend the `K`-points at which the chosen function
on the chart takes a value in `R`.

Without any separatedness, the existence part of the valuative criterion can be checked on an
open cover of the source: a `K`-point is a single point, so it factors through any open subscheme
containing its image, and an `R`-point of that open subscheme is one of the whole scheme. Hence a
quasi-compact morphism is universally closed as soon as its restrictions to the members of an
open cover are, for instance the structure morphism of a scheme glued from two universally
closed pieces.

## Main results

* `Specializes.exists_valuationRing` realizes each specialization by a morphism from the
  spectrum of a valuation domain.
* `AlgebraicGeometry.ValuativeCommSq.hasLift_of_specMap_comp`: a valuative square over a morphism
  to a separated scheme has a lift as soon as its `K`-point factors through some `Spec A` by a
  ring map `A → K` with image in `R`.
* `AlgebraicGeometry.ValuativeCommSq.isInteger_algebraMap_of_specMap_comp`: such a ring map
  `A → K` sends the image of `R₀` in `A` into `R`, when `Spec A ⟶ X` lies over a base
  `Spec R₀`.
* `AlgebraicGeometry.exists_specMap_comp_eq_of_isLocalizationAway`: a `K`-point of one chart
  `Spec A₁` at which `s` does not vanish is a `K`-point of any second chart overlapping the first
  in `Spec A₁[1/s]`.
* `AlgebraicGeometry.ValuativeCommSq.hasLift_of_twoCharts`: for a scheme covered by two charts
  overlapping in the localizations away from `s₁` and `s₂ = s₁⁻¹`, a valuative square lifts once it
  lifts from each chart whenever its `K`-point sends `s₁`, respectively `s₂`, into `R`.
* `AlgebraicGeometry.ValuativeCriterion.Existence.of_openCover`: the existence part of the
  valuative criterion holds for a morphism once it holds on each member of an open cover of the
  source, since the `K`-point of a valuative square factors through one of them.
* `AlgebraicGeometry.UniversallyClosed.of_openCover`: hence a quasi-compact morphism is universally
  closed once its restriction to each member of an open cover of the source is.
* `AlgebraicGeometry.Scheme.Hom.isIntegralElem_of_forall_specializes`: along a universally closed
  morphism `f`, an element of `κ(y)` which is the residue of a germ at every specialization of `y`
  in its fibre is integral over `κ(f y)`.
* `AlgebraicGeometry.UniversallyClosed.exists_specMap_comp_left_eq`: over a valuation ring `R`
  with fraction field `K`, every `K`-point of a universally closed scheme over `R` extends to a
  section.
* `CategoryTheory.Over.specOverMap_comp_surjective`: extension of points of a universally closed
  scheme from the fraction field of a valuation ring.
* `CategoryTheory.Over.specOverMap_comp_bijective`: for a universally closed and separated scheme
  `X` over any ring `R`, and a valuation ring `O` over `R` with fraction field `M`, restriction
  from the `O`-points of `X` to its `M`-points is bijective.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.7.
* The Stacks Project, Tag 01KF, the valuative criterion for universal closedness.
-/

public section

open CategoryTheory Limits

open AlgebraicGeometry IsLocalRing in
/-- Every specialization on a scheme is the image of the generic-to-closed specialization
of a valuation domain. -/
theorem Specializes.exists_valuationRing.{u} {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (a : Spec (.of V) ⟶ X), a (⊥ : PrimeSpectrum V) = x ∧ a (closedPoint V) = y := by
  -- Factor the local stalk into the residue field as in Mathlib's
  -- ValuativeCriterion.Existence.specializingMap.
  let φ := X.presheaf.stalkSpecializes h ≫ X.residue x
  obtain ⟨V, hV, hloc⟩ := exists_factor_valuationRing φ.hom
  let ψ : X.presheaf.stalk y ⟶ CommRingCat.of V :=
    CommRingCat.ofHom (φ.hom.codRestrict V.toSubring hV)
  let ι : CommRingCat.of V ⟶ X.residueField x := CommRingCat.ofHom V.subtype
  let a := Spec.map ψ ≫ X.fromSpecStalk y
  have fac : Spec.map ι ≫ a = X.fromSpecResidueField x := by
    have eq : ψ ≫ ι = φ := by ext; rfl
    rw [← Spec.map_comp_assoc, eq]
    simp only [φ, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.fromSpecResidueField]
  refine ⟨V, inferInstance, inferInstance, inferInstance, a, ?_, ?_⟩
  · have hι := (Spec.map_bot_eq_bot_iff ι).mpr Subtype.val_injective
    have hgen (z : Spec (X.residueField x)) : a (Spec.map ι z) = x := by
      rw [← Scheme.Hom.comp_apply, fac, X.fromSpecResidueField_apply]
    exact (congrArg a hι.symm).trans (hgen _)
  · have : IsLocalHom ψ.hom := hloc
    refine (Scheme.Hom.comp_apply (Spec.map ψ) (X.fromSpecStalk y) _).trans ?_
    exact (congrArg (X.fromSpecStalk y) (Spec_closedPoint (f := ψ))).trans
      Scheme.fromSpecStalk_closedPoint

namespace AlgebraicGeometry.ValuativeCommSq

universe u

/-- **A valuative square over a morphism to a separated scheme lifts once its `K`-point factors
through `R`**: if the `K`-point `S.i₁` of `X` is `Spec φ` followed by a morphism `Spec A ⟶ X`, and
`φ : A ⟶ K` takes values in the valuation ring `R`, then the square has a lift. -/
theorem hasLift_of_specMap_comp {X Y : Scheme.{u}} [Y.IsSeparated] {f : X ⟶ Y}
    (S : ValuativeCommSq f) {A : CommRingCat.{u}} (c : Spec A ⟶ X) (φ : A ⟶ .of S.K)
    (hφ : Spec.map φ ≫ c = S.i₁) (hR : ∀ a, IsLocalization.IsInteger S.R (φ a)) :
    S.commSq.HasLift := by
  -- `φ` factors through `R`, as `σ : A ⟶ R`.
  let σ : A ⟶ .of S.R := CommRingCat.ofHom
    (φ.hom.codRestrictOfInjective (algebraMap S.R S.K) (IsFractionRing.injective S.R S.K) hR)
  have h₁ : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map σ ≫ c = S.i₁ := by
    rw [← Spec.map_comp_assoc, ← hφ]
    congr 2
    ext a
    exact φ.hom.codRestrictOfInjective_comp_apply (algebraMap S.R S.K)
      (IsFractionRing.injective S.R S.K) hR a
  refine ⟨⟨⟨Spec.map σ ≫ c, h₁, ?_⟩⟩⟩
  -- Both morphisms `Spec R ⟶ Y` lift the same valuative square over `Y ⟶ ⊤_`, and such lifts
  -- are unique because `Y` is separated.
  let S' : ValuativeCommSq (terminal.from Y) :=
    ⟨S.R, S.K, S.i₁ ≫ f, terminal.from _, ⟨terminal.hom_ext _ _⟩⟩
  have := IsSeparated.valuativeCriterion (terminal.from Y) S'
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := S'.commSq.LiftStruct)
    ⟨(Spec.map σ ≫ c) ≫ f, by simpa using h₁ =≫ f, terminal.hom_ext _ _⟩
    ⟨S.i₂, S.commSq.w.symm, terminal.hom_ext _ _⟩)

/-- **A `K`-point over `Spec R₀` sends the functions pulled back from `R₀` into the valuation
ring `R`.** Let `f : X ⟶ Spec R₀`, and let the `K`-point `S.i₁` of `X` be `Spec φ` followed by a
morphism `c : Spec A ⟶ X` lying over `Spec R₀` through the structure map of the `R₀`-algebra `A`.
Then `φ` sends the image of `R₀` in `A` into `R`: both induce the composite `Spec K ⟶ Spec R₀`
around the valuative square, which factors through the `R`-point `S.i₂` of `Spec R₀`. -/
theorem isInteger_algebraMap_of_specMap_comp {R₀ : Type u} [CommRing R₀] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R₀)} (S : ValuativeCommSq f) {A : Type u} [CommRing A] [Algebra R₀ A]
    (c : Spec (.of A) ⟶ X) (hc : c ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₀ A)))
    (φ : CommRingCat.of A ⟶ .of S.K) (hφ : Spec.map φ ≫ c = S.i₁) (r : R₀) :
    IsLocalization.IsInteger S.R (φ (algebraMap R₀ A r)) := by
  obtain ⟨κ, hκ⟩ := Spec.map_surjective S.i₂
  have hκφ : CommRingCat.ofHom (algebraMap R₀ A) ≫ φ =
      κ ≫ CommRingCat.ofHom (algebraMap S.R S.K) := by
    have h : Spec.map φ ≫ c ≫ f = S.i₁ ≫ f := by rw [reassoc_of% hφ]
    rw [← Spec.map_inj]
    simpa [hκ, ← hc, h] using S.commSq.w
  exact ⟨κ r, congr($hκφ r).symm⟩

/-- **Moving a point between two charts through their overlap**: let `Spec A₁₂` be the overlap
of charts `Spec A₁` and `Spec A₂` of `X`, where `A₁ → A₁₂` is the localization away from `s`, and
let `s' ∈ A₂` restrict to the inverse of `s`. A `K`-point `Spec φ` of the first chart with
`φ s ≠ 0` lies in the overlap, so it is a `K`-point `Spec ψ` of the second chart, and
`ψ s' = (φ s)⁻¹`. -/
theorem _root_.AlgebraicGeometry.exists_specMap_comp_eq_of_isLocalizationAway {X : Scheme.{u}}
    {A₁ A₂ A₁₂ : CommRingCat.{u}} (r₁ : A₁ ⟶ A₁₂) (r₂ : A₂ ⟶ A₁₂) (c₁ : Spec A₁ ⟶ X)
    (c₂ : Spec A₂ ⟶ X) (w : Spec.map r₁ ≫ c₁ = Spec.map r₂ ≫ c₂) (s : A₁) (s' : A₂)
    (hloc : letI := r₁.hom.toAlgebra; IsLocalization.Away s A₁₂) (hss' : r₁ s * r₂ s' = 1)
    {K : Type u} [Field K] (φ : A₁ ⟶ .of K) (hφ : φ s ≠ 0) :
    ∃ ψ : A₂ ⟶ .of K, Spec.map ψ ≫ c₂ = Spec.map φ ≫ c₁ ∧ ψ s' = (φ s)⁻¹ := by
  let := r₁.hom.toAlgebra
  -- `φ` extends to the overlap, the localization of `A₁` away from `s`.
  have hu : IsUnit (φ s) := isUnit_iff_ne_zero.mpr hφ
  let l := IsLocalization.Away.lift s (S := A₁₂) (g := φ.hom) hu
  have hl : r₁ ≫ CommRingCat.ofHom l = φ :=
    CommRingCat.hom_ext (IsLocalization.Away.lift_comp s hu)
  have hls : l (r₂ s') * φ s = 1 := by
    rw [← IsLocalization.Away.lift_eq (S := A₁₂) s hu s, ← map_mul, mul_comm]
    exact (congrArg l hss').trans (map_one l)
  refine ⟨r₂ ≫ CommRingCat.ofHom l, ?_, eq_inv_of_mul_eq_one_left hls⟩
  rw [Spec.map_comp_assoc, ← w, ← Spec.map_comp_assoc, hl]

/-- One half of `AlgebraicGeometry.ValuativeCommSq.hasLift_of_twoCharts`: the case where the
`K`-point lies on the first chart. -/
private theorem hasLift_of_twoCharts_of_mem_range {X Y : Scheme.{u}} {f : X ⟶ Y}
    (S : ValuativeCommSq f) {A₁ A₂ A₁₂ : CommRingCat.{u}} (r₁ : A₁ ⟶ A₁₂) (r₂ : A₂ ⟶ A₁₂)
    (c₁ : Spec A₁ ⟶ X) (c₂ : Spec A₂ ⟶ X) [IsOpenImmersion c₁]
    (w : Spec.map r₁ ≫ c₁ = Spec.map r₂ ≫ c₂) (s₁ : A₁) (s₂ : A₂)
    (hloc₁ : letI := r₁.hom.toAlgebra; IsLocalization.Away s₁ A₁₂) (hs : r₁ s₁ * r₂ s₂ = 1)
    (h₁ : ∀ φ : A₁ ⟶ .of S.K, Spec.map φ ≫ c₁ = S.i₁ →
      IsLocalization.IsInteger S.R (φ s₁) → S.commSq.HasLift)
    (h₂ : ∀ ψ : A₂ ⟶ .of S.K, Spec.map ψ ≫ c₂ = S.i₁ →
      IsLocalization.IsInteger S.R (ψ s₂) → S.commSq.HasLift)
    (hrange : Set.range S.i₁ ⊆ Set.range c₁) :
    S.commSq.HasLift := by
  let φ := Spec.preimage (IsOpenImmersion.lift c₁ S.i₁ hrange)
  have hφ : Spec.map φ ≫ c₁ = S.i₁ := by
    simp only [φ, Spec.map_preimage, IsOpenImmersion.lift_fac]
  by_cases hV : IsLocalization.IsInteger S.R (φ s₁)
  · exact h₁ φ hφ hV
  -- Otherwise `φ s₁` is nonzero with inverse in `R`, and the point lies on the second chart.
  have h0 : φ s₁ ≠ 0 := fun h ↦ hV (h ▸ IsLocalization.isInteger_zero)
  obtain ⟨ψ, hψ, hψs⟩ :=
    exists_specMap_comp_eq_of_isLocalizationAway r₁ r₂ c₁ c₂ w s₁ s₂ hloc₁ hs φ h0
  exact h₂ ψ (hψ.trans hφ) <|
    hψs ▸ (ValuationRing.isInteger_or_isInteger S.R (φ s₁)).resolve_left hV

/-- **A valuative square over a scheme glued from two charts lifts once it lifts on each chart
where the chosen function is integral.** Let `X` be covered by open charts `Spec A₁` and
`Spec A₂`, overlapping in `Spec A₁₂`, where `A₁₂` is the localization of `A₁` away from `s₁` and
of `A₂` away from `s₂`, and `s₁ s₂ = 1` on the overlap. If every `K`-point `Spec φ` of the first
chart with `φ s₁ ∈ R` extends to an `R`-point, and likewise on the second chart for `s₂`, then
every valuative square over `X` has a lift: a `K`-point with `φ s₁ ∉ R` has `(φ s₁)⁻¹ ∈ R`,
because `R` is a valuation ring, and lies on the second chart with `ψ s₂ = (φ s₁)⁻¹`. This is
the argument showing that the projective line is universally closed. -/
theorem hasLift_of_twoCharts {X Y : Scheme.{u}} {f : X ⟶ Y} (S : ValuativeCommSq f)
    {A₁ A₂ A₁₂ : CommRingCat.{u}} (r₁ : A₁ ⟶ A₁₂) (r₂ : A₂ ⟶ A₁₂) (c₁ : Spec A₁ ⟶ X)
    (c₂ : Spec A₂ ⟶ X) [IsOpenImmersion c₁] [IsOpenImmersion c₂]
    (w : Spec.map r₁ ≫ c₁ = Spec.map r₂ ≫ c₂)
    (hcover : Set.range c₁ ∪ Set.range c₂ = Set.univ) (s₁ : A₁) (s₂ : A₂)
    (hloc₁ : letI := r₁.hom.toAlgebra; IsLocalization.Away s₁ A₁₂)
    (hloc₂ : letI := r₂.hom.toAlgebra; IsLocalization.Away s₂ A₁₂) (hs : r₁ s₁ * r₂ s₂ = 1)
    (h₁ : ∀ φ : A₁ ⟶ .of S.K, Spec.map φ ≫ c₁ = S.i₁ →
      IsLocalization.IsInteger S.R (φ s₁) → S.commSq.HasLift)
    (h₂ : ∀ ψ : A₂ ⟶ .of S.K, Spec.map ψ ≫ c₂ = S.i₁ →
      IsLocalization.IsInteger S.R (ψ s₂) → S.commSq.HasLift) :
    S.commSq.HasLift := by
  -- `Spec K` is a single point, so the `K`-point factors through any chart containing its image.
  obtain ⟨q⟩ : Nonempty (Spec (.of S.K)) := inferInstanceAs (Nonempty (PrimeSpectrum S.K))
  have hsub {Z : Scheme.{u}} (ι : Z ⟶ X) (h : S.i₁ q ∈ Set.range ι) :
      Set.range S.i₁ ⊆ Set.range ι := by
    rintro _ ⟨q', rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum S.K) q' q]
  rcases (Set.ext_iff.mp hcover (S.i₁ q)).mpr trivial with hq | hq
  · exact hasLift_of_twoCharts_of_mem_range S r₁ r₂ c₁ c₂ w s₁ s₂ hloc₁ hs h₁ h₂ (hsub _ hq)
  · exact hasLift_of_twoCharts_of_mem_range S r₂ r₁ c₂ c₁ w.symm s₂ s₁ hloc₂
      (by rw [mul_comm]; exact hs) h₂ h₁ (hsub _ hq)

end AlgebraicGeometry.ValuativeCommSq

namespace AlgebraicGeometry

universe u

/-- **The existence part of the valuative criterion can be checked on an open cover of the
source**: if the restriction of `f : X ⟶ Y` to each member of an open cover of `X` satisfies the
existence part of the valuative criterion, so does `f`. The `K`-point of a valuative square is a
single point, so it factors through a member of the cover, where it lifts. -/
theorem ValuativeCriterion.Existence.of_openCover {X Y : Scheme.{u}} {f : X ⟶ Y}
    (𝒰 : X.OpenCover) (h : ∀ i, ValuativeCriterion.Existence (𝒰.f i ≫ f)) :
    ValuativeCriterion.Existence f := by
  intro S
  let q : Spec (.of S.K) := default
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (S.i₁ q)
  have hrange : Set.range S.i₁ ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨q', rfl⟩
    rw [Subsingleton.elim q' q]
    exact ⟨y, hy⟩
  -- The `K`-point factors through the member `𝒰.f i` of the cover.
  have hl := IsOpenImmersion.lift_fac (𝒰.f i) S.i₁ hrange
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (h i ⟨S.R, S.K, IsOpenImmersion.lift (𝒰.f i) S.i₁ hrange, S.i₂,
    ⟨by rw [← Category.assoc, hl, S.commSq.w]⟩⟩).exists_lift
  exact ⟨⟨⟨l ≫ 𝒰.f i, by rw [reassoc_of% hl₁, hl], by rwa [Category.assoc]⟩⟩⟩

/-- A universally closed morphism satisfies the existence part of the valuative criterion. -/
theorem UniversallyClosed.valuativeCriterion_existence {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] : ValuativeCriterion.Existence f := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact h.1

/-- **Integrality in residue fields from the fibre.** Let `f : Y ⟶ X` be universally closed and
let `u` be an element of the residue field `κ(y)` of a point `y` of `Y`. If at every specialization
`z` of `y` in the fibre of `f` through `y` the element `u` is the residue at `y` of a germ at `z`,
then `u` is integral, that is algebraic, over `κ(f y)`. For instance, a rational function without
poles on a complete integral curve is algebraic over the base field. -/
theorem Scheme.Hom.isIntegralElem_of_forall_specializes {Y X : Scheme.{u}} (f : Y ⟶ X)
    [UniversallyClosed f] (y : Y) (u : Y.residueField y)
    (h : ∀ (z : Y) (hz : y ⤳ z), f z = f y → ∃ a : Y.presheaf.stalk z,
      Y.residue y (Y.presheaf.stalkSpecializes hz a) = u) :
    (f.residueFieldMap y).hom.IsIntegralElem u := by
  let := (f.residueFieldMap y).hom.toAlgebra
  -- Test integrality on the valuation rings `W` of `κ(y)` containing `κ(f y)`. By the valuative
  -- criterion `W` has a centre `l ζ` in the fibre, and `W` contains the residues of germs there.
  refine (ValuationSubring.isIntegral_iff_forall_algebraMap_mem
    (R := X.residueField (f y))).2 fun W hW ↦ ?_
  let ψ : X.residueField (f y) ⟶ .of W := CommRingCat.ofHom
    ((algebraMap (X.residueField (f y)) (Y.residueField y)).codRestrict W.toSubring hW)
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l : Spec (.of W) ⟶ Y,
      Spec.map (CommRingCat.ofHom (algebraMap W (Y.residueField y))) ≫ l =
        Y.fromSpecResidueField y ∧ l ≫ f = Spec.map ψ ≫ X.fromSpecResidueField (f y) := by
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := UniversallyClosed.valuativeCriterion_existence f
      { R := W
        K := Y.residueField y
        i₁ := Y.fromSpecResidueField y
        i₂ := Spec.map ψ ≫ X.fromSpecResidueField (f y)
        commSq := ⟨by
          rw [← f.SpecMap_residueFieldMap_fromSpecResidueField y, ← Spec.map_comp_assoc]
          -- The inclusion of `W` after the corestriction to `W` is the map of residue fields.
          rfl⟩ }
    exact ⟨l, hl₁, hl₂⟩
  let ζ : Spec (.of W) := IsLocalRing.closedPoint (CommRingCat.of W)
  let η : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
  have hyz : y ⤳ l ζ := by
    have hy : l (Spec.map (CommRingCat.ofHom (algebraMap W (Y.residueField y))) η) = y := by
      rw [← Scheme.Hom.comp_apply, hl₁, Scheme.fromSpecResidueField_apply]
    conv_lhs => rw [← hy]
    exact (IsLocalRing.specializes_closedPoint _).map l.continuous
  have hfz : f (l ζ) = f y := by
    rw [← Scheme.Hom.comp_apply, hl₂, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  obtain ⟨a, rfl⟩ := h (l ζ) hyz hfz
  have key : Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap W (Y.residueField y)) =
      Y.presheaf.stalkSpecializes hyz ≫ Y.residue y := by
    refine Spec.map_injective ?_
    rw [← cancel_mono (Y.fromSpecStalk (l ζ)), Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    rw [hl₁, Scheme.fromSpecResidueField]
  rw [← CommRingCat.comp_apply, ← key, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
    ValuationSubring.algebraMap_apply]
  exact SetLike.coe_mem _

/-- A quasi-compact morphism `f : X ⟶ Y` is universally closed if its restriction to each member
of an open cover of `X` is. The converse fails: an open subscheme of a universally closed scheme
need not be universally closed over the base.
Quasi-compactness cannot be dropped, since universally closed morphisms are quasi-compact:
the disjoint union of infinitely many copies of a point is not universally closed over that
point. -/
theorem UniversallyClosed.of_openCover {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (𝒰 : X.OpenCover) (h : ∀ i, UniversallyClosed (𝒰.f i ≫ f)) : UniversallyClosed f := by
  apply UniversallyClosed.of_valuativeCriterion f
  apply ValuativeCriterion.Existence.of_openCover 𝒰
  intro i
  let := h i
  exact UniversallyClosed.valuativeCriterion_existence _

open TauCeti.AlgebraicGeometry in
/-- **Points over a valuation ring from points over its fraction field.** Let `X` be a universally
closed scheme over `Spec R`, and `O` a valuation ring over `R` with fraction field `M`. Every
`M`-valued point of `X` over `R` extends to an `O`-valued point. -/
theorem _root_.CategoryTheory.Over.specOverMap_comp_surjective {R O M : Type u} [CommRing R]
    [CommRing O] [IsDomain O] [ValuationRing O] [Field M] [Algebra O M] [IsFractionRing O M]
    [Algebra R O] [Algebra R M] [IsScalarTower R O M] (X : Over (Spec (.of R)))
    [UniversallyClosed X.hom] :
    Function.Surjective fun p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O))) ⟶ X ↦
      specOverMap (IsScalarTower.toAlgHom R O M) ≫ p := by
  intro x
  have hw : x.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap O M)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R O)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact Over.w x
  obtain ⟨⟨l⟩⟩ := UniversallyClosed.valuativeCriterion_existence X.hom
    ⟨O, M, x.left, Spec.map (CommRingCat.ofHom (algebraMap R O)), ⟨hw⟩⟩
  refine ⟨Over.homMk l.l l.fac_right, Over.OverMorphism.ext ?_⟩
  rw [Over.comp_left, specOverMap_left, AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom]
  exact l.fac_left

open TauCeti.AlgebraicGeometry in
/-- **Points over a valuation ring and over its fraction field.** Let `X` be a universally closed
and separated scheme over `Spec R`, for example a proper one, and `O` a valuation ring over `R` with
fraction field `M`. Every `M`-valued point of `X` over `R` extends uniquely to an `O`-valued
point. -/
theorem _root_.CategoryTheory.Over.specOverMap_comp_bijective {R O M : Type u} [CommRing R]
    [CommRing O] [IsDomain O] [ValuationRing O] [Field M] [Algebra O M] [IsFractionRing O M]
    [Algebra R O] [Algebra R M] [IsScalarTower R O M] (X : Over (Spec (.of R)))
    [UniversallyClosed X.hom] [IsSeparated X.hom] :
    Function.Bijective fun p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O))) ⟶ X ↦
      specOverMap (IsScalarTower.toAlgHom R O M) ≫ p :=
  ⟨X.specOverMap_comp_injective _ (IsFractionRing.injective O M), X.specOverMap_comp_surjective⟩

open MonoidalCategory TauCeti.AlgebraicGeometry in
/-- **Sections through fraction-field points.** Let `R` be a valuation ring with fraction field
`K` and `A` a universally closed scheme over `R`. Every `K`-point `x` of `A` over `R` is the
restriction of a section of `A` over `R`. -/
theorem UniversallyClosed.exists_specMap_comp_left_eq {R K : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (A : Over (Spec (.of R)))
    [UniversallyClosed A.hom] (x : Spec (.of K) ⟶ A.left)
    (hx : x ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃ P : 𝟙_ (Over (Spec (.of R))) ⟶ A,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ P.left = x := by
  obtain ⟨p, hp⟩ := A.specOverMap_comp_surjective (O := R) (Over.homMk x hx)
  -- the structure morphism of `Spec R` over itself is the spectrum of the identity of `R`
  have hR : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨Over.homMk p.left (((Over.w p).trans hR).trans Over.tensorUnit_hom.symm), ?_⟩
  have h := congrArg Over.Hom.left hp
  rwa [Over.comp_left, specOverMap_left, AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom] at h

end AlgebraicGeometry
