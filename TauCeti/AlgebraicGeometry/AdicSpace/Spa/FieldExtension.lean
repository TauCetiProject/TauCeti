/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.NormedField
public import TauCeti.RingTheory.Huber.Pair.PowerBounded
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.Algebra.Algebra.Hom

/-!
# Pointed morphisms between adic spectra of field extensions

A point of `Spa(L, L°)` valued in an extension `Ω` over `Spa(K, K°)` amounts to a
continuous `K`-algebra map from `L` into `Ω` via `ofPairHomEquiv`. For algebraic `L/K`,
`AlgHom.isometry` gives automatic continuity, so every embedding defines a point.

In particular, pointed morphisms between connected finite étale field neighbourhoods
are unique when they exist. Their direction is opposite to inclusion of the images
of the embeddings, as needed to index stalks by finite subextensions.
-/

public section

noncomputable section

namespace TauCeti.AdicSpace

open _root_.CategoryTheory Huber

universe u

variable (K L : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

/-- The structure map of the adic spectrum of a normed field extension. -/
def normedFieldMap : ofNormedField L ⟶ ofNormedField K :=
  comapOfPair _ _ (Pair.powerBoundedHom (algebraMap K L) (continuous_algebraMap K L))

@[simp]
theorem ofPairHomEquiv_normedFieldMap :
    (ofPairHomEquiv _ _ (normedFieldMap K L)).toRingHom = algebraMap K L := by
  simp [normedFieldMap]

variable (Ω : Type u) [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
  [NormedAlgebra K Ω]

@[simp]
theorem normedFieldMap_self : normedFieldMap K K = 𝟙 _ := by
  apply (ofPairHomEquiv _ _).injective
  apply Pair.Hom.ext
  simp

/-- Structure maps compose contravariantly in a tower of normed fields. -/
@[reassoc (attr := simp)]
theorem normedFieldMap_comp [NormedAlgebra L Ω] [IsScalarTower K L Ω] :
    normedFieldMap L Ω ≫ normedFieldMap K L = normedFieldMap K Ω := by
  apply (ofPairHomEquiv _ _).injective
  apply Pair.Hom.ext
  simp [IsScalarTower.algebraMap_eq K L Ω]

/-- Points over the base field correspond to continuous algebra maps into the point's field. -/
def normedFieldContinuousHomEquiv :
    (Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K L)) ≃ (L →A[K] Ω) where
  toFun f :=
    { toAlgHom := { (ofPairHomEquiv _ _ f.left).toRingHom with
        commutes' := fun x ↦ by
          have h : f.left ≫ normedFieldMap K L = normedFieldMap K Ω := Over.w f
          have he := congrArg (fun g ↦ (ofPairHomEquiv _ _ g).toRingHom) h
          simpa using RingHom.congr_fun he x }
      cont := (ofPairHomEquiv _ _ f.left).continuous_toRingHom }
  invFun i := Over.homMk
    (comapOfPair _ _ (Pair.powerBoundedHom i.toRingHom i.continuous)) (by
      apply (ofPairHomEquiv _ _).injective
      apply Pair.Hom.ext
      exact RingHom.ext fun x ↦ by simp)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply (ofPairHomEquiv _ _).injective
    apply Pair.Hom.ext
    simp
  right_inv i := by
    ext x
    simp

variable {K L Ω}

@[simp]
theorem normedFieldContinuousHomEquiv_apply (f : Over.mk (normedFieldMap K Ω) ⟶
    Over.mk (normedFieldMap K L)) (x : L) :
    normedFieldContinuousHomEquiv K L Ω f x = (ofPairHomEquiv _ _ f.left).toRingHom x :=
  (rfl)

@[simp]
theorem normedFieldContinuousHomEquiv_symm_apply_left (i : L →A[K] Ω) :
    ((normedFieldContinuousHomEquiv K L Ω).symm i).left =
      comapOfPair _ _ (Pair.powerBoundedHom i.toRingHom i.continuous) :=
  (rfl)

@[simp]
theorem normedFieldContinuousHomEquiv_id :
    normedFieldContinuousHomEquiv K L L (𝟙 _) = ContinuousAlgHom.id K L := by
  ext x
  simp

variable {E : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedAlgebra K E]

/-- Composition over the base reverses the order of the field embeddings. -/
@[simp]
theorem normedFieldContinuousHomEquiv_comp
    (v : Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K E))
    (f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)) :
    normedFieldContinuousHomEquiv K L Ω (v ≫ f) =
      (normedFieldContinuousHomEquiv K E Ω v).comp (normedFieldContinuousHomEquiv K L E f) := by
  ext x
  simp

/-- A map between adic spectra of fields detects equality of maps to a field spectrum. -/
theorem ofNormedField_comp_right_inj (v : ofNormedField Ω ⟶ ofNormedField E)
    {f g : ofNormedField E ⟶ ofNormedField L} : v ≫ f = v ≫ g ↔ f = g := by
  exact ofPair_comp_right_inj v (ofPairHomEquiv _ _ v).toRingHom.injective

/-- A pointing detects equality of morphisms over the base field. -/
theorem overMk_normedFieldMap_comp_right_inj
    (v : Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K E))
    {f g : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)} :
    v ≫ f = v ≫ g ↔ f = g := by
  refine ⟨fun h ↦ Over.OverMorphism.ext ?_, congrArg (v ≫ ·)⟩
  exact (ofNormedField_comp_right_inj v.left).mp (congrArg (fun m ↦ m.left) h)

variable (K L Ω) [Algebra.IsAlgebraic K L]

/-- For algebraic extensions every embedding into the point's field defines a point. -/
def normedFieldHomEquiv :
    (Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K L)) ≃ (L →ₐ[K] Ω) :=
  (normedFieldContinuousHomEquiv K L Ω).trans
    { toFun := fun i ↦ i.toAlgHom
      invFun := fun i ↦ ⟨i, (AlgHom.isometry i).continuous⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

variable {K L Ω}

@[simp]
theorem normedFieldHomEquiv_apply (f : Over.mk (normedFieldMap K Ω) ⟶
    Over.mk (normedFieldMap K L)) (x : L) :
    normedFieldHomEquiv K L Ω f x = (ofPairHomEquiv _ _ f.left).toRingHom x :=
  (rfl)

@[simp]
theorem normedFieldHomEquiv_symm_apply_left (i : L →ₐ[K] Ω) :
    ((normedFieldHomEquiv K L Ω).symm i).left =
      comapOfPair _ _ (Pair.powerBoundedHom i.toRingHom (AlgHom.isometry i).continuous) :=
  (rfl)

@[simp]
theorem normedFieldHomEquiv_id :
    normedFieldHomEquiv K L L (𝟙 _) = AlgHom.id K L := by
  ext x
  simp

variable [Algebra.IsAlgebraic K E]

/-- Composition over the base reverses the order of the field embeddings. -/
@[simp]
theorem normedFieldHomEquiv_comp
    (v : Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K E))
    (f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)) :
    normedFieldHomEquiv K L Ω (v ≫ f) =
      (normedFieldHomEquiv K E Ω v).comp (normedFieldHomEquiv K L E f) := by
  ext x
  simp

/-- A pointed morphism from the field `E` to the field `L` on adic spectra exists exactly
when the image of `L` lies in that of `E`. In that case the pointing determines it uniquely. -/
theorem existsUnique_comp_eq_iff_fieldRange_le
    (v : Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K E))
    (w : Over.mk (normedFieldMap K Ω) ⟶ Over.mk (normedFieldMap K L)) :
    (∃! f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L), v ≫ f = w) ↔
      (normedFieldHomEquiv K L Ω w).fieldRange ≤ (normedFieldHomEquiv K E Ω v).fieldRange := by
  let i := normedFieldHomEquiv K E Ω v
  let j := normedFieldHomEquiv K L Ω w
  have point (f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)) :
      v ≫ f = w ↔ i.comp (normedFieldHomEquiv K L E f) = j := by
    rw [← (normedFieldHomEquiv K L Ω).injective.eq_iff, normedFieldHomEquiv_comp]
  constructor
  · rintro ⟨f, rfl, -⟩
    rw [normedFieldHomEquiv_comp]
    rw [← IntermediateField.toSubalgebra_le_toSubalgebra, AlgHom.fieldRange_toSubalgebra,
      AlgHom.fieldRange_toSubalgebra]
    exact AlgHom.range_comp_le_range _ _
  · intro h
    have hj : j ∈ Set.range (fun g : L →ₐ[K] E ↦ i.comp g) := by
      rw [AlgHom.range_comp_left_of_injective i i.injective]
      exact fun x ↦ h ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := hj
    have hw : v ≫ (normedFieldHomEquiv K L E).symm g = w := by
      rw [point, Equiv.apply_symm_apply]
      exact hg
    exact ⟨_, hw, fun _ hf ↦ (overMk_normedFieldMap_comp_right_inj v).mp (hf.trans hw.symm)⟩

end TauCeti.AdicSpace
