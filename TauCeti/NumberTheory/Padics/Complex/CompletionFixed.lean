/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.Topology.Algebra.UniformRing
import Mathlib.Topology.MetricSpace.Completion

/-!
# Completion of p-adic fixed fields

The embedding of an intermediate field of the p-adic algebraic closure extends to an
isometric algebra homomorphism on its completion. By Ax–Sen–Tate, the completion of a
subgroup's fixed field is isometrically isomorphic to its fixed subalgebra in `ℂ_p`.
For a normal intermediate field, the completion embedding intertwines restriction of
Galois automorphisms.

## Main results

* `PadicComplex.completionInclusion`: the isometric algebra map from a completed intermediate
  field to `ℂ_p`.
* `PadicComplex.completionFixedSubalgebraEquiv`: the isometric algebra equivalence between the
  completion of a fixed field and the fixed subalgebra.
* `PadicComplex.completionInclusion_restrictNormal_smul`: compatibility with restriction of
  Galois automorphisms.
-/

public section

open TauCeti IntermediateField UniformSpace

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

local notation "Ω" => PadicAlgCl p
local notation "G" => (Ω ≃ₐ[ℚ_[p]] Ω)

/-- The extension of the intermediate-field embedding to the completions. -/
noncomputable def completionInclusion (L : IntermediateField ℚ_[p] Ω) :
    Completion L →ₐ[ℚ_[p]] ℂ_[p] :=
  Completion.mapAlgHom L.val (show Continuous L.val from continuous_subtypeVal)

/-- On the original field the completion inclusion is the given embedding. -/
@[simp]
theorem completionInclusion_coe (L : IntermediateField ℚ_[p] Ω) (x : L) :
    completionInclusion L (x : Completion L) = ((x : Ω) : ℂ_[p]) := by
  exact Completion.mapAlgHom_coe L.val continuous_subtypeVal x

/-- The extension of the field embedding is an isometry. -/
theorem completionInclusion_isometry (L : IntermediateField ℚ_[p] Ω) :
    Isometry (completionInclusion L) := by
  rw [completionInclusion, Completion.coe_mapAlgHom]
  exact isometry_subtypeVal.completion_map

/-- The image of the completed field is its closure in `ℂ_p`. -/
theorem range_completionInclusion (L : IntermediateField ℚ_[p] Ω) :
    Set.range (completionInclusion L) = closure (Set.range fun a : L ↦ ((a : Ω) : ℂ_[p])) := by
  let j := completionInclusion L
  have hclosed : IsClosed (Set.range j) :=
    (completionInclusion_isometry L).isClosedEmbedding.isClosed_range
  have hcoe : (fun a : L ↦ ((a : Ω) : ℂ_[p])) = j ∘ (fun a : L ↦ (a : Completion L)) := by
    funext a
    exact (completionInclusion_coe L a).symm
  rw [hcoe, Set.range_comp]
  refine le_antisymm ?_ (closure_minimal (Set.image_subset_range _ _) hclosed)
  exact (completionInclusion_isometry L).continuous.range_subset_closure_image_dense
    Completion.denseRange_coe

/-- Completing the fixed field of a subgroup yields its fixed `ℚ_p`-subalgebra in `ℂ_p`. -/
noncomputable def completionFixedSubalgebraEquiv (H : Subgroup G) :
    Completion (IntermediateField.fixedField H) ≃ₐ[ℚ_[p]] FixedPoints.subalgebra ℚ_[p] ℂ_[p] H := by
  let L := IntermediateField.fixedField H
  let j := completionInclusion L
  have hrange : Set.range j = MulAction.fixedPoints H ℂ_[p] :=
    (range_completionInclusion L).trans (fixedPoints_eq_closure_fixedField H).symm
  let f : Completion L →ₐ[ℚ_[p]] FixedPoints.subalgebra ℚ_[p] ℂ_[p] H :=
    j.codRestrict _ fun x ↦ hrange.le ⟨x, rfl⟩
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · exact (j.injective_codRestrict _ _).mpr (completionInclusion_isometry L).injective
  · intro x
    obtain ⟨y, hy⟩ := hrange.ge x.property
    exact ⟨y, Subtype.ext hy⟩

/-- The fixed-subalgebra equivalence has the completion inclusion as its underlying map. -/
@[simp]
theorem coe_completionFixedSubalgebraEquiv (H : Subgroup G)
    (x : Completion (IntermediateField.fixedField H)) :
    ((completionFixedSubalgebraEquiv H x : FixedPoints.subalgebra ℚ_[p] ℂ_[p] H) : ℂ_[p]) =
      completionInclusion (IntermediateField.fixedField H) x := by
  unfold completionFixedSubalgebraEquiv
  rfl

/-- The isomorphism with the fixed subalgebra preserves distances. -/
theorem completionFixedSubalgebraEquiv_isometry (H : Subgroup G) :
    Isometry (completionFixedSubalgebraEquiv H) := by
  intro x y
  change edist (((completionFixedSubalgebraEquiv H) x : _) : ℂ_[p])
    (((completionFixedSubalgebraEquiv H) y : _) : ℂ_[p]) = _
  rw [coe_completionFixedSubalgebraEquiv, coe_completionFixedSubalgebraEquiv]
  exact (completionInclusion_isometry _).edist_eq x y

/-- For a normal subextension, restriction of Galois automorphisms is compatible with the
completion inclusion. -/
theorem completionInclusion_restrictNormal_smul (L : IntermediateField ℚ_[p] Ω) [Normal ℚ_[p] L]
    (g : G) (x : Completion L) :
    completionInclusion L (AlgEquiv.restrictNormalHom L g • x) = g • completionInclusion L x := by
  let : IsIsometricSMul (L ≃ₐ[ℚ_[p]] L) L := ⟨fun σ ↦ σ.toAlgHom.isometry⟩
  refine Completion.induction_on x (isClosed_eq ?_ ?_) fun a ↦ ?_
  · exact (completionInclusion_isometry L).continuous.comp (continuous_const_smul _)
  · exact (continuous_const_smul _).comp (completionInclusion_isometry L).continuous
  · rw [Completion.algEquiv_smul_coe, completionInclusion_coe, completionInclusion_coe,
      Completion.algEquiv_smul_coe]
    exact congrArg (fun z : Ω ↦ (z : ℂ_[p])) (AlgEquiv.restrictNormal_commutes g L a)

end PadicComplex
