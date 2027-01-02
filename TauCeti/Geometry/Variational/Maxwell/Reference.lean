/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

/-!
# Changing the interior cutoff in a Coulomb sector

Re-expressing a fixed electric field and multiplier relative to a second reference
translates both perturbations by compactly supported smooth functions. The normalized
densities differ by a reference term. Their integrals therefore have the same
derivative in the translated coordinates.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap Filter
open scoped Gradient

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b a d : ContDiffBump (0 : ℝ³)) (c : ℝ)

theorem referenceShift_fst_eq_neg_gradientCLM :
    (referenceShift b a c).1 = -gradientCLM ℝ³ (referenceShift b a c).2 := by
  refine SchwartzMap.ext fun x ↦ ?_
  rw [neg_apply, gradientCLM_apply, referenceShift_fst, referenceShift_snd,
    referenceField_sub_eq_gradient, ← gradient_neg, neg_sub]

@[simp]
theorem referenceShift_self : referenceShift b b c = 0 := by
  apply Prod.ext <;> apply DFunLike.coe_injective
  · rw [referenceShift_fst, sub_self, Prod.fst_zero, FunLike.coe_zero]
  · rw [referenceShift_snd, sub_self, Prod.snd_zero, FunLike.coe_zero]

theorem referenceShift_add_referenceShift :
    referenceShift a d c + referenceShift b a c = referenceShift b d c := by
  apply Prod.ext <;> apply DFunLike.coe_injective
  · simp only [Prod.fst_add, FunLike.coe_add, referenceShift_fst]
    abel
  · simp only [Prod.snd_add, FunLike.coe_add, referenceShift_snd]
    abel

theorem relativeDensity_referenceShift_add (z : ReferencePerturbation) (x : ℝ³) :
    relativeDensity a c (referenceShift b a c + z) x =
      relativeDensity b c z x + relativeDensity a c (referenceShift b a c) x := by
  have he : referenceField a c + ⇑(referenceShift b a c).1 = referenceField b c := by
    rw [referenceShift_fst, add_sub_cancel]
  have hp : referencePotential a c + ⇑(referenceShift b a c).2 = referencePotential b c := by
    rw [referenceShift_snd, add_sub_cancel]
  simp only [relativeDensity_apply, Prod.fst_add, Prod.snd_add, FunLike.coe_add, ← add_assoc,
    he, hp]
  abel

/-- The change of normalization is a constant on the whole sector. -/
theorem relativeEnergy_referenceShift_add (z : ReferencePerturbation) :
    relativeEnergy a c (referenceShift b a c + z) =
      relativeEnergy b c z + relativeEnergy a c (referenceShift b a c) := by
  simp_rw [relativeEnergy_eq_integral, relativeDensity_referenceShift_add]
  exact integral_add (integrable_relativeDensity b c z)
    (integrable_relativeDensity a c (referenceShift b a c))

/-- The first variation is unchanged when the perturbation is translated to a new cutoff. -/
theorem firstVariation_referenceShift_add (z : ReferencePerturbation) :
    firstVariation a c (referenceShift b a c + z) = firstVariation b c z := by
  have h := (hasFDerivAt_comp_add_left (referenceShift b a c)).mpr
    (hasFDerivAt_relativeEnergy a c (referenceShift b a c + z))
  have h' := (hasFDerivAt_relativeEnergy b c z).add_const
    (relativeEnergy a c (referenceShift b a c))
  apply h.unique
  exact h'.congr_of_eventuallyEq (.of_forall fun y ↦ relativeEnergy_referenceShift_add b a c y)

end TauCeti.Maxwell
