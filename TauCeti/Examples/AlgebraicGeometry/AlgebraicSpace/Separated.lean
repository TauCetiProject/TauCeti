/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel.Examples
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Gluing.Double

/-!
# Examples for separated morphisms of algebraic spaces

* The notions agree with those for schemes.
* The affine line with a doubled origin over a field is quasi-separated and locally separated but
  not separated.
* Let `k` be a field of characteristic different from `2`. The folded line `𝔸¹_k/(Δ ⊔ Γ)`, the
  quotient of the affine line by the étale equivalence relation identifying `x` with `-x` for
  `x ≠ 0`, is not even locally separated over any separated scheme (Stacks, Example 65.14.1 (02Z1)).
  It is quasi-separated if its diagonal is representable by schemes, that is, if it is an algebraic
  space.

## References

* [Stacks Project, Example 65.14.1](https://stacks.math.columbia.edu/tag/02Z1)
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces Polynomial

universe u

-- A morphism of schemes is separated as a morphism of algebraic spaces exactly when it is
-- separated.
example {X Y : Scheme.{u}} (f : X ⟶ Y) : IsSeparatedSpace (yoneda.map f) ↔ IsSeparated f :=
  IsSeparatedSpace.yoneda_map_iff

-- The second projection of a fibre product along a separated morphism of algebraic spaces is
-- separated.
example {F G H : AlgSpace.{u}} (f : F ⟶ H) (g : G ⟶ H) (hf : IsSeparatedSpace f.hom) :
    IsSeparatedSpace (pullback.snd f g).hom :=
  (IsSeparatedSpace.inverseImage AlgSpace.toPresheaf).pullback_snd f g hf

-- Every morphism from a separated scheme, for instance an étale atlas, is separated.
example {F : SchemePresheaf.{u}} {U : Scheme.{u}} [U.IsSeparated] (a : yoneda.obj U ⟶ F) :
    IsSeparatedSpace a :=
  let t : F ⟶ yoneda.obj (⊤_ Scheme.{u}) := { app := fun _ ↦ ↾fun _ ↦ terminal.from _ }
  have h : a ≫ t = yoneda.map (terminal.from U) := by
    ext
    exact terminal.hom_ext _ _
  .of_comp (g := t) (h ▸ IsSeparatedSpace.yoneda_map_iff.2 inferInstance)

namespace TauCeti.AlgebraicGeometry.Spaces.SeparatedExample

variable (k : Type u) [Field k]

/-! ### The affine line with a doubled origin -/

/-- The structure morphism of the affine line with a doubled origin over `k`. -/
noncomputable abbrev doubledOrigin :
    pushout (gmToAffineLine k) (gmToAffineLine k) ⟶ Spec (.of k) :=
  pushout.codiagonal (gmToAffineLine k) ≫ affineLineToSpec k

/-- The complement of the origin is not closed in the affine line. -/
theorem not_isClosedImmersion_gmToAffineLine : ¬ IsClosedImmersion (gmToAffineLine k) := by
  intro h
  have hs : Function.Surjective (algebraMap k[X] (Localization.Away (X : k[X]))) :=
    (HasAffineProperty.SpecMap_iff_of_affineAnd (Q := fun f ↦ Function.Surjective f)
      IsClosedImmersion.hasAffineProperty RingHom.surjective_respectsIso _).1 h
  obtain ⟨p, hp⟩ := hs (IsLocalization.Away.invSelf (X : k[X]))
  refine Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one p ?_)
  apply IsLocalization.injective (Localization.Away (X : k[X]))
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  rw [map_mul, hp, IsLocalization.Away.mul_invSelf, map_one]

-- The affine line with a doubled origin is quasi-separated and locally separated over `k`, and not
-- separated.
example : QuasiSeparatedSpace (yoneda.map (doubledOrigin k)) ∧
    LocallySeparatedSpace (yoneda.map (doubledOrigin k)) ∧
      ¬ IsSeparatedSpace (yoneda.map (doubledOrigin k)) := by
  refine ⟨QuasiSeparatedSpace.yoneda_map_iff.2 ?_, .yoneda_map _, fun h ↦ ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian (pushout.codiagonal (gmToAffineLine k))
    infer_instance
  · have := IsSeparatedSpace.yoneda_map_iff.1 h
    exact not_isClosedImmersion_gmToAffineLine k ((Scheme.isSeparated_pushout_codiagonal_iff _).1
      (IsSeparated.of_comp (pushout.codiagonal (gmToAffineLine k)) (affineLineToSpec k)))

/-! ### The folded line -/

/-- The folded line over `k`: the quotient of the affine line by the relation identifying `x` with
`-x` for `x ≠ 0`. -/
noncomputable abbrev foldedLine : SchemePresheaf.{u} :=
  quotientSpace (coprod.desc (𝟙 _) (gmNeg k ≫ gmToAffineLine k))
    (coprod.desc (𝟙 _) (gmToAffineLine k))

/-- The involution `x ↦ -x` of the affine line. -/
noncomputable abbrev neg : Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (aeval (-X : k[X])).toRingHom)

theorem gmToAffineLine_neg : gmToAffineLine k ≫ neg k = gmNeg k ≫ gmToAffineLine k := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext <;> simp

/-- The origin of the affine line. -/
noncomputable abbrev origin : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom 0))

theorem origin_neg : origin k ≫ neg k = origin k := by
  rw [← Spec.map_comp]
  congr 1
  ext <;> simp

variable {k}

/-- The two projections of the relation defining the folded line agree after composing with a
morphism from the affine line to a scheme which factors through the folded line. -/
theorem coprodDesc_comp_preimage {S : Scheme.{u}} (f : foldedLine k ⟶ yoneda.obj S) :
    coprod.desc (𝟙 _) (gmToAffineLine k) ≫ yoneda.preimage (quotientSpace.π _ _ ≫ f) =
      coprod.desc (𝟙 _) (gmNeg k ≫ gmToAffineLine k) ≫
        yoneda.preimage (quotientSpace.π _ _ ≫ f) :=
  yoneda.map_injective (by
    simpa only [Functor.map_comp, Functor.map_preimage, Category.assoc] using
      TauCeti.CategoryTheory.quotientSheaf.yonedaπ_condition _ _ _ =≫ f)

/-- A morphism from the affine line to a separated scheme which factors through the folded line is
invariant under `x ↦ -x`. -/
theorem neg_comp_preimage {S : Scheme.{u}} [S.IsSeparated] (f : foldedLine k ⟶ yoneda.obj S) :
    neg k ≫ yoneda.preimage (quotientSpace.π _ _ ≫ f) =
      yoneda.preimage (quotientSpace.π _ _ ≫ f) := by
  have : IsDominant (gmToAffineLine k) :=
    ⟨(gmToAffineLine k).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  refine ext_of_isDominant_of_isSeparated (terminal.from S) (terminal.hom_ext _ _)
    (gmToAffineLine k) ?_
  simpa [reassoc_of% gmToAffineLine_neg] using (coprod.inr ≫= coprodDesc_comp_preimage f).symm

/-- **The folded line is not locally separated**, over any separated scheme `S`. If it were, then
`𝔸¹ ⨿ 𝔾_m ⟶ 𝔸¹ ×_S 𝔸¹` would be an embedding, so its image, the union of the lines `y = x` and
`y = -x`, would contain the line `y = x` as an open subset. But every neighbourhood of the origin
meets the other line. -/
theorem not_locallySeparatedSpace_foldedLine (h2 : (2 : k) ≠ 0) {S : Scheme.{u}} [S.IsSeparated]
    (f : foldedLine k ⟶ yoneda.obj S) : ¬ LocallySeparatedSpace f := by
  intro hf
  let q := yoneda.preimage (quotientSpace.π _ _ ≫ f)
  have hq : yoneda.map q = quotientSpace.π _ _ ≫ f := yoneda.map_preimage _
  have hν : neg k ≫ q = q := neg_comp_preimage f
  -- The line `y = -x` in `𝔸¹ ×_S 𝔸¹`.
  let g : Spec (.of k[X]) ⟶ pullback q q := pullback.lift (𝟙 _) (neg k) (by simp [hν])
  let i₁ : Spec (.of k[X]) ⟶ Spec (.of k[X]) ⨿ Spec (.of (Localization.Away (X : k[X]))) :=
    coprod.inl
  let i₂ : Spec (.of (Localization.Away (X : k[X]))) ⟶
      Spec (.of k[X]) ⨿ Spec (.of (Localization.Away (X : k[X]))) :=
    coprod.inr
  let d : Spec (.of k[X]) ⨿ Spec (.of (Localization.Away (X : k[X]))) ⟶ pullback q q :=
    coprod.desc (pullback.diagonal q) (gmToAffineLine k ≫ g)
  have hd : IsImmersion d := hf.isImmersion_of_isPullback
    (TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ
      (EtaleEquivRel.coprodDesc_gmToAffineLine h2.isUnit).isEquivalenceRelation)
    (by simpa only [hq] using (IsPullback.of_hasPullback q q).map yoneda)
    (by ext <;> simp [d, g]) (by ext <;> simp [d, g, gmToAffineLine_neg])
  obtain ⟨V, hV, hVd⟩ := d.isEmbedding.isInducing.isOpen_iff.1
    i₁.isOpenEmbedding.isOpen_range
  -- The two lines meet in the origin.
  let o : Spec (.of k) := IsLocalRing.closedPoint k
  have h₀ : g (origin k o) = d (i₁ (origin k o)) := by
    have : origin k ≫ g = origin k ≫ i₁ ≫ d := by
      ext <;> simp [g, d, i₁, origin_neg]
    simpa only [Scheme.Hom.comp_apply] using congr($this o)
  have ho : origin k o ∈ g ⁻¹' V := by
    rw [Set.mem_preimage, h₀, ← Set.mem_preimage, hVd]
    exact Set.mem_range_self _
  -- So `V` contains a point of `y = -x` other than the origin.
  obtain ⟨_, hy, y, rfl⟩ := nonempty_preirreducible_inter (hV.preimage g.continuous)
    (gmToAffineLine k).isOpenEmbedding.isOpen_range ⟨_, ho⟩ (Set.range_nonempty _)
  have h₁ : d (i₂ y) = g (gmToAffineLine k y) := by
    have : i₂ ≫ d = gmToAffineLine k ≫ g := coprod.inr_desc _ _
    simpa only [Scheme.Hom.comp_apply] using congr($this y)
  obtain ⟨x, hx⟩ : i₂ y ∈ Set.range i₁ := by
    rw [← hVd, Set.mem_preimage, h₁]
    exact hy
  exact inl_ne_inr _ _ _ _ hx

/-- The folded line is not separated over any separated scheme. -/
theorem not_isSeparatedSpace_foldedLine (h2 : (2 : k) ≠ 0) {S : Scheme.{u}} [S.IsSeparated]
    (f : foldedLine k ⟶ yoneda.obj S) : ¬ IsSeparatedSpace f :=
  fun hf ↦ not_locallySeparatedSpace_foldedLine h2 f hf.locallySeparatedSpace

/-- If the folded line has representable diagonal, that is, if it is an algebraic space, then it is
quasi-separated over any scheme `S`: the scheme `𝔸¹ ⨿ 𝔾_m` is quasi-compact. -/
theorem quasiSeparatedSpace_foldedLine (h2 : (2 : k) ≠ 0)
    (hk : RepresentableDiagonal (foldedLine k)) {S : Scheme.{u}}
    (f : foldedLine k ⟶ yoneda.obj S) : QuasiSeparatedSpace f := by
  have h := EtaleEquivRel.coprodDesc_gmToAffineLine h2.isUnit
  let q := yoneda.preimage (quotientSpace.π _ _ ≫ f)
  have hq : yoneda.map q = quotientSpace.π _ _ ≫ f := yoneda.map_preimage _
  have hR := TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ
    (J := Scheme.fppfTopology) h.isEquivalenceRelation
  refine (QuasiSeparatedSpace.iff_of_etaleAtlas hk (quotientSpace.etaleAtlas_π h hk) hR
    (by simpa only [hq] using (IsPullback.of_hasPullback q q).map yoneda)
    (k := pullback.lift _ _ (coprodDesc_comp_preimage f))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2 ?_
  have : _root_.QuasiSeparatedSpace ↥(pullback q q) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst q q)
  infer_instance

end TauCeti.AlgebraicGeometry.Spaces.SeparatedExample
