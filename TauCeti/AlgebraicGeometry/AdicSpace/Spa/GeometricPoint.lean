/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.CompletedAlgClosure
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Field neighbourhoods of the adic geometric point

For a separable extension `L/K`, the lifts of the geometric point to `Spa(L, L°)`
correspond to embeddings of `L` into the separable closure. Precomposing a lift with
the adic automorphism of a Galois element postcomposes the embedding with that element.
This fixes the direction of the Galois action on pointed étale neighbourhoods,
as in the stalk convention of the Stacks Project, Tag 03QW.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AdicSpace

namespace TauCeti.CompletedAlgClosure

universe u

variable (K L : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] [Algebra.IsSeparable K L]

/-- Embeddings in the separable closure give exactly the lifts of the geometric point.
The lift attached to an embedding is induced by its composite with the
canonical embedding `separableClosureEmbedding K`. -/
def adicPointHomEquiv :
    (Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) ≃ (L →ₐ[K] SeparableClosure K) :=
  let a : (L →ₐ[K] SeparableClosure K) ≃ (L →ₐ[K] AlgebraicClosure K) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ fun x ↦
      IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K x)
  let b : (L →ₐ[K] AlgebraicClosure K) ≃ (L →ₐ[K] SpectralAlgClosure K) :=
    (AlgEquiv.refl (R := K) (A₁ := L)).arrowCongr (SpectralAlgClosure.algEquiv K)
  let c : (L →ₐ[K] SpectralAlgClosure K) ≃ (L →ₐ[K] CompletedAlgClosure K) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ fun _ ↦ IsAlgClosed.splits _
  (normedFieldHomEquiv K L _).trans ((a.trans b).trans c).symm

variable {K L}

/-- The ring map of the lift sends each element to its embedded value in the completion. -/
@[simp]
theorem ofPairHomEquiv_adicPointHomEquiv_symm_apply (i : L →ₐ[K] SeparableClosure K) (x : L) :
    (ofPairHomEquiv _ _ ((adicPointHomEquiv K L).symm i).left).toRingHom x =
      (SpectralAlgClosure.algEquiv K (i x) : CompletedAlgClosure K) := by
  simp [adicPointHomEquiv,
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply,
    UniformSpace.Completion.algebraMap_def]

/-- Evaluation of the embedding associated to a lift, viewed in the completion. -/
@[simp]
theorem coe_algEquiv_adicPointHomEquiv_apply
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) (x : L) :
    (SpectralAlgClosure.algEquiv K (adicPointHomEquiv K L v x) : CompletedAlgClosure K) =
      (ofPairHomEquiv _ _ v.left).toRingHom x := by
  rw [← ofPairHomEquiv_adicPointHomEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The embedding into the completion factors through the embedding associated to the lift. -/
theorem normedFieldHomEquiv_eq_separableClosureEmbedding_comp
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) :
    normedFieldHomEquiv K L _ v = (separableClosureEmbedding K).comp (adicPointHomEquiv K L v) := by
  ext x
  simp

/-- Precomposing a point by the adic map of `σ` postcomposes its embedding by `σ`. -/
@[simp]
theorem adicPointHomEquiv_adicPointAutMulEquiv_comp (σ : Field.absoluteGaloisGroup K)
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) :
    adicPointHomEquiv K L ((adicPointAutMulEquiv K σ).unop.asIso.hom ≫ v) =
      (absoluteGaloisGroupRestrictEquiv K σ).toAlgHom.comp (adicPointHomEquiv K L v) := by
  apply (AlgHom.cancel_left (separableClosureEmbedding K).injective).mp
  rw [← normedFieldHomEquiv_eq_separableClosureEmbedding_comp]
  ext x
  let τ : Gal(AlgebraicClosure K/K) := σ
  have act (y : SeparableClosure K) :
      σ.toContinuousAlgEquiv (SpectralAlgClosure.algEquiv K y) =
        (SpectralAlgClosure.algEquiv K (τ y) :
          CompletedAlgClosure K) := by
    rw [Field.absoluteGaloisGroup.toContinuousAlgEquiv_coe,
      SpectralAlgClosure.absoluteGaloisGroupEquiv_apply, AlgEquiv.symm_apply_apply]
    -- The absolute Galois group wraps the algebra equivalence. Its underlying algebra
    -- homomorphism and the equivalence have the same function by definition.
    rfl
  rw [AlgHom.comp_apply, separableClosureEmbedding_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    coe_absoluteGaloisGroupRestrictEquiv_apply K σ (adicPointHomEquiv K L v x),
    ← act, coe_algEquiv_adicPointHomEquiv_apply]
  simp

variable {E : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedAlgebra K E] [Algebra.IsSeparable K E]

/-- Passing along a map of field neighbourhoods restricts the embedding. -/
@[simp]
theorem adicPointHomEquiv_comp
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K E))
    (f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L)) :
    adicPointHomEquiv K L (v ≫ f) =
      (adicPointHomEquiv K E v).comp (normedFieldHomEquiv K L E f) := by
  apply (AlgHom.cancel_left (separableClosureEmbedding K).injective).mp
  rw [← normedFieldHomEquiv_eq_separableClosureEmbedding_comp, normedFieldHomEquiv_comp,
    normedFieldHomEquiv_eq_separableClosureEmbedding_comp v, AlgHom.comp_assoc]

/-- A morphism from `Spa(E, E°)` to `Spa(L, L°)` over `Spa(K, K°)` carrying `v` to `w` exists
and is unique exactly when the image of `L` in the separable closure lies in the image of `E`. -/
theorem existsUnique_comp_eq_iff_fieldRange_le
    (v : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K E))
    (w : Over.mk (adicPoint K) ⟶ Over.mk (normedFieldMap K L)) :
    (∃! f : Over.mk (normedFieldMap K E) ⟶ Over.mk (normedFieldMap K L), v ≫ f = w) ↔
      (adicPointHomEquiv K L w).fieldRange ≤ (adicPointHomEquiv K E v).fieldRange := by
  rw [AdicSpace.existsUnique_comp_eq_iff_fieldRange_le v w,
    normedFieldHomEquiv_eq_separableClosureEmbedding_comp w,
    normedFieldHomEquiv_eq_separableClosureEmbedding_comp v,
    ← AlgHom.map_fieldRange, ← AlgHom.map_fieldRange, IntermediateField.map_le_map_iff]

end TauCeti.CompletedAlgClosure
