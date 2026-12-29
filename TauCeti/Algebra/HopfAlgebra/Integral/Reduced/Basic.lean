/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Algebra.HopfAlgebra.Integral.Universal.Norm
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Completion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import TauCeti.Algebra.HopfAlgebra.Integral.ModularAutomorphism
import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# The reduced C*-completion of a compact-type Hopf star algebra

The norm closure of the bounded Haar GNS representation contains the core faithfully
and is a quotient of the universal completion. Its cyclic vector defines a faithful
state extending the algebraic Haar functional. The identity
`AlgebraicHaar.apply_modularAut_symm_mul` determines all matrix coefficients on core vectors
from the image of the cyclic vector, which makes that vector separating even after norm closure.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, §3,
  for the reduced completion and its comparison with the universal completion.
-/

public noncomputable section

open scoped ComplexOrder InnerProductSpace _root_.CStarAlgebra
open TauCeti.CStarAlgebra

namespace TauCeti.AlgebraicHaar

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (h : AlgebraicHaar A)

local notation "H" => h.toStarPositiveFunctional.HilbertGNS
local notation "Λ" => h.toStarPositiveFunctional.hilbertClassMap
local notation "Ω" => h.toStarPositiveFunctional.hilbertCyclicVector

-- Fix the operator-norm topology before synthesizing the closure instances.
local instance : IsTopologicalRing (H →L[ℂ] H) :=
  NonUnitalSeminormedRing.toIsTopologicalRing (α := H →L[ℂ] H)

local instance : ContinuousStar (H →L[ℂ] H) :=
  ⟨(ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).continuous⟩

/-- The reduced algebra is the operator-norm closure of the image of the core in its
Haar GNS representation. -/
def reducedAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (h.gnsRepresentation.range).topologicalClosure

/-- The reduced algebra is the closure of the bundled range of the GNS representation. -/
theorem reducedAlgebra_def :
    h.reducedAlgebra = (h.gnsRepresentation.range).topologicalClosure := (rfl)

/-- The underlying set of the reduced algebra is the operator-norm closure of the GNS image. -/
@[simp]
theorem coe_reducedAlgebra :
    (h.reducedAlgebra : Set (H →L[ℂ] H)) = closure (Set.range h.gnsRepresentation) := by
  rw [reducedAlgebra_def, StarSubalgebra.topologicalClosure_coe]
  exact congrArg closure h.gnsRepresentation.toAlgHom.coe_range

/-- An operator belongs to the reduced algebra exactly when it lies in the norm closure of the
GNS image. -/
theorem mem_reducedAlgebra_iff {T : H →L[ℂ] H} :
    T ∈ h.reducedAlgebra ↔ T ∈ closure (Set.range h.gnsRepresentation) := by
  rw [← SetLike.mem_coe, coe_reducedAlgebra]

/-- Every GNS operator coming from the core belongs to the reduced algebra. -/
@[simp]
theorem gnsRepresentation_mem_reducedAlgebra (a : A) :
    h.gnsRepresentation a ∈ h.reducedAlgebra :=
  StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩

/-- The reduced algebra is closed in the operator norm. -/
instance isClosed_reducedAlgebra : IsClosed (h.reducedAlgebra : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- The canonical map from the algebraic core into its reduced completion. -/
def reducedOf : A →⋆ₐ[ℂ] h.reducedAlgebra :=
  h.gnsRepresentation.codRestrict h.reducedAlgebra h.gnsRepresentation_mem_reducedAlgebra

/-- As an operator, the image of a core element acts by the Haar GNS representation. -/
@[simp]
theorem coe_reducedOf (a : A) :
    (h.reducedOf a : H →L[ℂ] H) = h.gnsRepresentation a :=
  StarAlgHom.coe_codRestrict _ _ _ a

/-- The reduced norm of a core element is the operator norm of its GNS action. -/
theorem norm_reducedOf (a : A) : ‖h.reducedOf a‖ = ‖h.gnsRepresentation a‖ := by
  rw [AddSubgroupClass.coe_norm, h.coe_reducedOf]

/-- The algebraic core embeds faithfully in the reduced completion. -/
theorem reducedOf_injective : Function.Injective h.reducedOf :=
  (StarAlgHom.injective_codRestrict _ _ _).mpr h.gnsRepresentation_injective

/-- The algebraic core is norm dense in the reduced completion. -/
theorem denseRange_reducedOf : DenseRange h.reducedOf := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp, Function.comp_def,
    funext h.coe_reducedOf, coe_reducedAlgebra]

/-- The canonical quotient from the universal completion to the reduced completion. -/
def universalToReduced :
    UniversalCompletion h.bddAbove_representationSeminorms →⋆ₐ[ℂ] h.reducedAlgebra :=
  UniversalCompletion.extend (B := ↥h.reducedAlgebra) _ h.reducedOf

/-- The comparison of completions sends each core element to its reduced image. -/
@[simp]
theorem universalToReduced_of (a : A) :
    h.universalToReduced (UniversalCompletion.of h.bddAbove_representationSeminorms a) =
      h.reducedOf a :=
  UniversalCompletion.extend_of _ _ _

/-- The comparison of completions is surjective. -/
theorem universalToReduced_surjective : Function.Surjective h.universalToReduced := by
  rw [universalToReduced]
  apply UniversalCompletion.extend_surjective
  exact h.denseRange_reducedOf

/-- The extension of the algebraic Haar functional to the reduced completion, given by
the Haar GNS cyclic vector. -/
def reducedHaar : h.reducedAlgebra →P[ℂ] ℂ :=
  letI : NonUnitalContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
    (IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus
      (A := H →L[ℂ] H)).toNonUnitalContinuousFunctionalCalculus
  letI := Subtype.starOrderedRing (𝕜 := ℂ) h.reducedAlgebra
  NonUnitalStarAlgHom.vectorPositiveFunctional (A := ↥h.reducedAlgebra)
    h.reducedAlgebra.subtype.toNonUnitalStarAlgHom Ω

/-- The reduced Haar functional takes the cyclic-vector matrix coefficient. -/
theorem reducedHaar_apply (x : h.reducedAlgebra) :
    h.reducedHaar x = ⟪Ω, (x : H →L[ℂ] H) Ω⟫_ℂ := by
  simp only [reducedHaar, NonUnitalStarAlgHom.vectorPositiveFunctional_apply,
    StarAlgHom.coe_toNonUnitalStarAlgHom, StarSubalgebra.coe_subtype]

/-- The reduced Haar functional extends the algebraic Haar functional. -/
@[simp]
theorem reducedHaar_reducedOf (a : A) : h.reducedHaar (h.reducedOf a) = h a := by
  rw [reducedHaar_apply, coe_reducedOf, ← StarPositiveFunctional.hilbertPositiveLinearMap_apply,
    gnsRepresentation_def, StarPositiveFunctional.hilbertPositiveLinearMap_boundedRepresentation,
    toStarPositiveFunctional_apply]

/-- The algebraic Haar functional has a unique continuous linear extension to the reduced
completion. -/
theorem eq_reducedHaar_of_forall_reducedOf_eq (φ : h.reducedAlgebra →L[ℂ] ℂ)
    (hφ : ∀ a, φ (h.reducedOf a) = h a) :
    φ = (h.reducedHaar : h.reducedAlgebra →L[ℂ] ℂ) := by
  refine ContinuousLinearMap.ext fun x ↦ h.denseRange_reducedOf.induction_on x
    (isClosed_eq φ.continuous (by fun_prop)) fun a ↦ ?_
  simpa only [PositiveContinuousLinearMap.coe_toContinuousLinearMap, reducedHaar_reducedOf]
    using hφ a

/-- The reduced Haar functional is normalized. -/
@[simp]
theorem reducedHaar_one : h.reducedHaar 1 = 1 := by
  rw [← _root_.map_one h.reducedOf, h.reducedHaar_reducedOf, h.map_one]

private theorem inner_reduced_apply_hilbertClassMap (x : h.reducedAlgebra) (b c : A) :
    ⟪Λ b, (x : H →L[ℂ] H) (Λ c)⟫_ℂ =
      ⟪Λ (star (h.modularAut.symm c * star b)), (x : H →L[ℂ] H) Ω⟫_ℂ := by
  refine h.denseRange_reducedOf.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  simp only [coe_reducedOf, gnsRepresentation_hilbertClassMap,
    gnsRepresentation_hilbertCyclicVector, StarPositiveFunctional.inner_hilbertClassMap,
    toStarPositiveFunctional_apply, star_star]
  rw [mul_assoc, h.apply_modularAut_symm_mul, ← mul_assoc]

/-- The Haar cyclic vector is separating for the reduced completion. -/
theorem eq_zero_of_reduced_apply_hilbertCyclicVector_eq_zero {x : h.reducedAlgebra}
    (hx : (x : H →L[ℂ] H) Ω = 0) : x = 0 := by
  apply Subtype.ext
  apply h.toStarPositiveFunctional.hilbertClassMap_clm_ext
  intro c
  simp only [ZeroMemClass.coe_zero, zero_apply]
  apply h.toStarPositiveFunctional.denseRange_hilbertClassMap.eq_zero_of_inner_right ℂ
  intro b
  rw [h.inner_reduced_apply_hilbertClassMap x b c, hx, inner_zero_right]

/-- The reduced Haar functional is faithful. -/
@[simp]
theorem reducedHaar_star_mul_self_eq_zero_iff (x : h.reducedAlgebra) :
    h.reducedHaar (star x * x) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply h.eq_zero_of_reduced_apply_hilbertCyclicVector_eq_zero
    rwa [reducedHaar_apply, ← StarSubalgebra.coe_subtype,
      TauCeti.inner_star_mul_right, inner_self_eq_zero] at hx
  · rintro rfl
    simp

end TauCeti.AlgebraicHaar
