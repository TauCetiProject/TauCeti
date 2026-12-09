/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Spectra of split square-zero extensions

Linear maps act contravariantly on the spectra of split square-zero extensions. Maps out of the
spectrum associated to a direct sum are determined by their restrictions to the two summands.
This lets one compute the effect of group operations on first-order points.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (K : Type u) [CommRing K]

/-- The spectrum of the split square-zero extension of `K` by `M`, over `Spec K`. -/
abbrev tangentTest (M : Type u) [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K M))))

/-- The closed immersion given by projection onto the base of a split square-zero extension. -/
def tangentTestReduction (M : Type u) [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
    Over.mk (𝟙 (Spec (.of K))) ⟶ tangentTest K M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M).toRingHom)) (by
    simp only [tangentTest, Over.mk_hom, ← Spec.map_comp, ← Spec.map_id]
    congr 1)

/-- The underlying scheme map is induced by the projection to the base ring. -/
@[simp]
lemma tangentTestReduction_left (M : Type u) [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
    (tangentTestReduction K M).left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M).toRingHom) :=
  (rfl)

/-- The base inclusion in a split square-zero test scheme is a first-order thickening. -/
instance isFirstOrderThickening_tangentTestReduction (M : Type u)
    [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
    IsFirstOrderThickening (tangentTestReduction K M).left := by
  rw [tangentTestReduction_left]
  exact IsFirstOrderThickening.SpecMap_fstHom

variable {K} {M N P : Type u}
  [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N]
  [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P]

/-- Contravariant map of split square-zero test schemes induced by a linear map. -/
def tangentTestMap (f : M →ₗ[K] N) : tangentTest K N ⟶ tangentTest K M :=
  (algSpec (.of K)).map (CommAlgCat.ofHom (TrivSqZeroExt.map f)).op

/-- The underlying scheme map is the spectrum of the induced algebra homomorphism. -/
@[simp]
lemma tangentTestMap_left (f : M →ₗ[K] N) :
    (tangentTestMap f).left = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom) :=
  (rfl)

/-- The identity linear map induces the identity of the test scheme. -/
@[simp]
lemma tangentTestMap_id : tangentTestMap (LinearMap.id : M →ₗ[K] M) = 𝟙 _ := by
  ext : 1
  simp [TrivSqZeroExt.map_id]

/-- Composition of linear maps induces composition in the opposite order. -/
@[reassoc (attr := simp)]
lemma tangentTestMap_comp (g : N →ₗ[K] P) (f : M →ₗ[K] N) :
    tangentTestMap g ≫ tangentTestMap f = tangentTestMap (g.comp f) := by
  ext : 1
  simp only [Over.comp_left, tangentTestMap_left, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦
    DFunLike.congr_fun (TrivSqZeroExt.map_comp_map f g).symm a)

/-- Maps induced by linear maps commute with the inclusions of the base. -/
@[reassoc (attr := simp)]
lemma tangentTestReduction_comp (f : M →ₗ[K] N) :
    tangentTestReduction K N ≫ tangentTestMap f = tangentTestReduction K M := by
  ext : 1
  simp only [Over.comp_left, tangentTestReduction_left, tangentTestMap_left, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦
    DFunLike.congr_fun (TrivSqZeroExt.fstHom_comp_map f) a)

/-- The zero linear map factors through the base of the split thickening. -/
@[simp, reassoc]
lemma tangentTestMap_zero :
    tangentTestMap (0 : M →ₗ[K] N) = toUnit (tangentTest K N) ≫ tangentTestReduction K M := by
  ext : 1
  simp only [Over.comp_left, tangentTestReduction_left, tangentTestMap_left, Over.toUnit_left,
    tangentTest, Over.mk_hom, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
    (by simp [TrivSqZeroExt.algebraMap_eq_inl'])

section Summands

variable {k : Type u} [CommRing k] {L N : Type u}
  [AddCommGroup L] [Module k L] [Module kᵐᵒᵖ L] [IsCentralScalar k L]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- Two maps out of the split thickening of `Spec k` by `L × N` agree if their
restrictions to both summands agree. -/
lemma tangentTest_hom_ext {X : Over (Spec (.of k))}
    {f g : tangentTest k (L × N) ⟶ X}
    (hfst : tangentTestMap (LinearMap.fst k L N) ≫ f =
      tangentTestMap (LinearMap.fst k L N) ≫ g)
    (hsnd : tangentTestMap (LinearMap.snd k L N) ≫ f =
      tangentTestMap (LinearMap.snd k L N) ≫ g) :
    f = g := by
  -- The disjoint union of the two summands maps epimorphically to the split thickening.
  let p := (TrivSqZeroExt.map (LinearMap.fst k L N)).toRingHom
  let q := (TrivSqZeroExt.map (LinearMap.snd k L N)).toRingHom
  let π := Spec.map (CommRingCat.ofHom (p.prod q))
  have hpq : Function.Injective (p.prod q) := by
    intro a b h
    apply TrivSqZeroExt.ext
    · simpa [p] using congrArg (fun z : TrivSqZeroExt k L × TrivSqZeroExt k N ↦ z.1.fst) h
    · exact Prod.ext
        (by simpa [p] using congrArg (fun z : TrivSqZeroExt k L × TrivSqZeroExt k N ↦ z.1.snd) h)
        (by simpa [q] using congrArg (fun z : TrivSqZeroExt k L × TrivSqZeroExt k N ↦ z.2.snd) h)
  have hleft : Spec.map (CommRingCat.ofHom (RingHom.fst _ _)) ≫ π =
      (tangentTestMap (LinearMap.fst k L N)).left := by
    rw [← Spec.map_comp, tangentTestMap_left]
    rfl
  have hright : Spec.map (CommRingCat.ofHom (RingHom.snd _ _)) ≫ π =
      (tangentTestMap (LinearMap.snd k L N)).left := by
    rw [← Spec.map_comp, tangentTestMap_left]
    rfl
  let i := (tangentTestReduction k L).left ≫
    Spec.map (CommRingCat.ofHom (RingHom.fst (TrivSqZeroExt k L) (TrivSqZeroExt k N)))
  have : Surjective (i ≫ π) := by
    dsimp only [i]
    rw [Category.assoc, hleft, ← Over.comp_left, tangentTestReduction_comp]
    infer_instance
  have : Surjective π := Surjective.of_comp i π
  have : IsSchemeTheoreticallyDominant π := (isSchemeTheoreticallyDominant_SpecMap_iff _).2 hpq
  have : Epi π := π.epi_of_surjective_of_app_injective π.app_injective
  apply Over.OverMorphism.ext
  rw [← cancel_epi π, ← cancel_epi (coprodSpec (TrivSqZeroExt k L) (TrivSqZeroExt k N))]
  apply coprod.hom_ext
  · simpa only [← Category.assoc, coprodSpec_inl, hleft, Over.comp_left] using
      congrArg Over.Hom.left hfst
  · simpa only [← Category.assoc, coprodSpec_inr, hright, Over.comp_left] using
      congrArg Over.Hom.left hsnd

end Summands

end

end TauCeti.AlgebraicGeometry
