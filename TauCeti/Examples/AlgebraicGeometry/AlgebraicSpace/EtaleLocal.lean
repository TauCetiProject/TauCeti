/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.Examples.AlgebraicGeometry.Sites.Etale.MorphismProperty
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Data.Nat.Prime.Int

/-!
# Examples for étale-local properties of morphisms of algebraic spaces

Smooth and étale morphisms of schemes keep their meaning for algebraic spaces, identities of
algebraic spaces and étale atlases are étale, and a base change of a smooth morphism of algebraic
spaces is smooth. Closed immersions are not étale local on the source, and for them
`Spaces.EtaleLocal` depends on the square: over the identity of a nonempty scheme `X`, the square
with top arrow the identity of `X` has a closed immersion on top, and the square with top arrow the
fold `X ⨿ X ⟶ X` does not.

Locality on the source and on the target does not by itself make `Spaces.EtaleLocal P` agree with
`P` on morphisms of schemes: `P` must also be stable under postcomposition with open immersions. The
property `twoInvertibleOnClosure` of a morphism `f`, that `2` is invertible at all specialisations
of the points in the image of `f`, is local on both sides and stable under base change. The
inclusion of `Spec ℤ[1/2]` in `Spec ℤ` has it étale locally, and does not have it. Stacks, Example
35.32.2 (04QY) gives another such property. Surjectivity is a simpler case, though it is not
local on the source: every étale morphism of schemes, surjective or not, is surjective étale locally
(`etaleLocal_surjective_yoneda_map`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces Topology

universe u

-- A morphism of schemes is smooth as a morphism of algebraic spaces exactly when it is smooth.
example {X Y : Scheme.{u}} (f : X ⟶ Y) : EtaleLocal @Smooth (yoneda.map f) ↔ Smooth f :=
  EtaleLocal.yoneda_map_iff

-- The same for étale morphisms, flat morphisms and morphisms locally of finite presentation.
example {X Y : Scheme.{u}} (f : X ⟶ Y) : EtaleLocal @Etale (yoneda.map f) ↔ Etale f :=
  EtaleLocal.yoneda_map_iff

example {X Y : Scheme.{u}} (f : X ⟶ Y) : EtaleLocal @Flat (yoneda.map f) ↔ Flat f :=
  EtaleLocal.yoneda_map_iff

example {X Y : Scheme.{u}} (f : X ⟶ Y) :
    EtaleLocal @LocallyOfFinitePresentation (yoneda.map f) ↔ LocallyOfFinitePresentation f :=
  EtaleLocal.yoneda_map_iff

-- The identity of every algebraic space is étale.
example (F : AlgSpace.{u}) : EtaleLocal @Etale (𝟙 F.obj) :=
  -- Instance search does not recover this parent of the `IsMultiplicative` instance.
  have : MorphismProperty.ContainsIdentities @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  .id F.property.exists_etaleAtlas

-- An étale atlas is an étale morphism of algebraic spaces.
example {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) :
    EtaleLocal @Etale a :=
  -- Instance search does not recover this parent of the `IsMultiplicative` instance.
  have : MorphismProperty.ContainsIdentities @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  .of_etale ha.etale

-- The second projection of a fibre product along a smooth morphism of algebraic spaces is smooth.
example {F G H : AlgSpace.{u}} (f : F ⟶ H) (g : G ⟶ H) (hf : EtaleLocal @Smooth f.hom) :
    EtaleLocal @Smooth (pullback.snd f g).hom :=
  have := AlgSpace.etaleLocal_isStableUnderBaseChange @Smooth.{u}
  ((EtaleLocal @Smooth).inverseImage AlgSpace.toPresheaf).pullback_snd f g hf

-- Closed immersions: the identity of a nonempty scheme has the property on the identity square, and
-- fails it on the square whose top arrow is the fold.
example (X : Scheme.{u}) [Nonempty X] :
    EtaleLocal @IsClosedImmersion (𝟙 (yoneda.obj X)) ∧
      ¬ ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ yoneda.obj X) (b : yoneda.obj V ⟶ yoneda.obj X)
        (h : U ⟶ V), EtaleAtlas a → MorphismProperty.presheaf @Etale b →
          a ≫ 𝟙 _ = yoneda.map h ≫ b → IsClosedImmersion h := by
  obtain ⟨he, hs, hid, hfold⟩ := etale_surjective_commSq_coprodDesc_id X
  refine ⟨EtaleLocal.iff_exists_square.2
    ⟨X, X, 𝟙 _, 𝟙 _, 𝟙 X, .of_isIso _, (EtaleAtlas.of_isIso _).etale, by simp, hid⟩,
    fun H ↦ hfold ?_⟩
  exact H (yoneda.map (coprod.desc (𝟙 X) (𝟙 X))) (𝟙 _) _ ((etaleAtlas_yoneda_map_iff _).2 ⟨he, hs⟩)
    (EtaleAtlas.of_isIso _).etale rfl

/-! ### A property for which `EtaleLocal` differs from the property on schemes -/

namespace TauCeti.AlgebraicGeometry.Spaces.EtaleLocalExample

/-- Every étale morphism of schemes, for instance an open immersion, has the property `Surjective`
étale locally, whether it is surjective or not: the identity of its source is a chart. So
`Spaces.EtaleLocal @Surjective` is not surjectivity, which is `Spaces.SurjectiveOnPoints`. -/
theorem etaleLocal_surjective_yoneda_map {U V : Scheme.{u}} (j : U ⟶ V) [Etale j] :
    EtaleLocal @Surjective (yoneda.map j) :=
  have : MorphismProperty.ContainsIdentities @Surjective.{u} := ⟨fun _ ↦ inferInstance⟩
  EtaleLocal.of_etale (MorphismProperty.relative_map (F := yoneda) ‹Etale j›)

/-- The function `2` is invertible at every specialisation of every point in the image. -/
def twoInvertibleOnClosure : MorphismProperty Scheme.{u} := fun X Y f ↦
  ∀ (x : X) (y : Y), f x ⤳ y → y ∈ Y.basicOpen (2 : Γ(Y, ⊤))

/-- The locus where `2` is invertible is compatible with morphisms. -/
theorem mem_basicOpen_two_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    x ∈ X.basicOpen (2 : Γ(X, ⊤)) ↔ f x ∈ Y.basicOpen (2 : Γ(Y, ⊤)) := by
  have h := f.preimage_basicOpen_top (2 : Γ(Y, ⊤))
  rw [map_ofNat] at h
  rw [← h, Scheme.Hom.mem_preimage]

instance : (twoInvertibleOnClosure.{u}).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ g f g' f'} sq hf x y hxy := by
    rw [mem_basicOpen_two_iff g]
    refine hf (g' x) _ ?_
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact hxy.map g.continuous

/-- `twoInvertibleOnClosure` is local on the source for the precoverage of jointly surjective
families with `Q`, for every `Q`. -/
theorem twoInvertibleOnClosure_isLocalAtSource_precoverage (Q : MorphismProperty Scheme.{u}) :
    (twoInvertibleOnClosure.{u}).IsLocalAtSource (Scheme.precoverage Q) :=
  .mk_of_iff_of_zeroHypercover fun f 𝒰 ↦
    ⟨fun hf i x y hxy ↦ hf (𝒰.f i x) y (by simpa using hxy), fun h x y hxy ↦ by
      obtain ⟨i, z, rfl⟩ := Scheme.Cover.exists_eq 𝒰 x
      exact h i z y (by simpa using hxy)⟩

/-- For `Q ≤ @Flat`, `twoInvertibleOnClosure` is local on the target for the precoverage of jointly
surjective families with `Q`; flat morphisms lift generalisations. -/
theorem twoInvertibleOnClosure_isLocalAtTarget_precoverage {Q : MorphismProperty Scheme.{u}}
    (hQ : Q ≤ @Flat) :
    (twoInvertibleOnClosure.{u}).IsLocalAtTarget (Scheme.precoverage Q) :=
  .mk_of_isStableUnderBaseChange fun f 𝒰 h x y hxy ↦ by
    obtain ⟨i, v', rfl⟩ := Scheme.Cover.exists_eq 𝒰 y
    have : Flat (𝒰.f i) := hQ _ (Scheme.Cover.map_prop 𝒰 i)
    obtain ⟨v, hv, hvx⟩ := Flat.generalizingMap (𝒰.f i) hxy
    obtain ⟨z, -, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x v hvx.symm
    exact (mem_basicOpen_two_iff _ _).1 (h i z v' hv)

instance : (twoInvertibleOnClosure.{u}).IsLocalAtSource Scheme.etalePrecoverage :=
  Scheme.etalePrecoverage.eq_def ▸ twoInvertibleOnClosure_isLocalAtSource_precoverage _

instance : (twoInvertibleOnClosure.{u}).IsLocalAtTarget Scheme.etalePrecoverage :=
  Scheme.etalePrecoverage.eq_def ▸
    twoInvertibleOnClosure_isLocalAtTarget_precoverage fun _ _ _ (_ : Etale _) ↦ inferInstance

/-- The inclusion of `Spec ℤ[1/2]`, the locus where `2` is invertible, in `Spec ℤ`. -/
noncomputable abbrev inclusion :
    ((Spec (.of ℤ)).basicOpen (2 : Γ(Spec (.of ℤ), ⊤))).toScheme ⟶ Spec (.of ℤ) :=
  ((Spec (.of ℤ)).basicOpen 2).ι

/-- The inclusion of `Spec ℤ[1/2]` in `Spec ℤ` has `twoInvertibleOnClosure` étale locally, on the
square whose top arrow is the identity of `Spec ℤ[1/2]`. -/
theorem etaleLocal_inclusion : EtaleLocal twoInvertibleOnClosure (yoneda.map inclusion) :=
  EtaleLocal.iff_exists_square.2 ⟨_, _, 𝟙 _, yoneda.map inclusion, 𝟙 _, .of_isIso _,
    MorphismProperty.relative_map (inferInstance : Etale inclusion), by simp,
    fun _ y _ ↦ (mem_basicOpen_two_iff inclusion y).2
      ((Scheme.Opens.ι_apply _ y).symm ▸ y.property)⟩

/-- The inclusion of `Spec ℤ[1/2]` in `Spec ℤ` does not have `twoInvertibleOnClosure`: the generic
point of `Spec ℤ` is in its image and specialises to the point `(2)`, where `2` is not
invertible. -/
theorem not_twoInvertibleOnClosure_inclusion : ¬ twoInvertibleOnClosure inclusion := by
  intro h
  have hb := basicOpen_eq_of_affine (R := .of ℤ) 2
  rw [map_ofNat] at hb
  let x : PrimeSpectrum ℤ := ⊥
  let y : PrimeSpectrum ℤ := ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2
    Int.prime_two⟩
  have hx : x ∈ (Spec (.of ℤ)).basicOpen (2 : Γ(Spec (.of ℤ), ⊤)) := by
    rw [hb]
    refine (PrimeSpectrum.mem_basicOpen 2 x).2 ?_
    rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    exact two_ne_zero
  have hy := h ⟨x, hx⟩ y (by
    rw [inclusion, Scheme.Opens.ι_apply]
    exact (PrimeSpectrum.le_iff_specializes x y).1 bot_le)
  rw [hb] at hy
  exact (PrimeSpectrum.mem_basicOpen 2 y).1 hy (Ideal.mem_span_singleton_self 2)

-- So `EtaleLocal P` and `P` differ on a morphism of schemes.
example : ¬ (EtaleLocal twoInvertibleOnClosure (yoneda.map inclusion) ↔
    twoInvertibleOnClosure inclusion) :=
  fun h ↦ not_twoInvertibleOnClosure_inclusion (h.1 etaleLocal_inclusion)

end TauCeti.AlgebraicGeometry.Spaces.EtaleLocalExample
