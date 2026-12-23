/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity

/-!
# Changing the family of a filtration

If every `Θ i` is filtered by `Ψ`, so is every object filtered by `Θ`. The columns of the
change-of-family map are the multiplicity vectors of the individual `Θ i`. Independence
is needed only for the target family: even if there are different possible outer counts,
they give the same answer after the change of family.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X Y : C} {n m : ℕ}
  {ι : Type*} {Θ : ι → C}

namespace hasFiniteFlag

variable {κ : Type*} {Ψ : κ → C}

variable [EssentiallySmall.{w} C]
  (h : LinearIndependent ℕ (fun j ↦ (ExactK0.of (Ψ j) : ExactK0 E)))

include h

/-- Substitute the multiplicities of each representative into any expansion of the
class of `X`. Only the classes of the refined family need to be independent. -/
theorem multiplicities_eq_of_linearCombination
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure X)
    (hf : ∀ i, E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure (Θ i))
    {c : ι →₀ ℕ}
    (hc : (ExactK0.of X : ExactK0 E) =
      Finsupp.linearCombination ℕ (fun i ↦ ExactK0.of (Θ i)) c) :
    hX.multiplicities = Finsupp.linearCombination ℕ (fun i ↦ (hf i).multiplicities) c := by
  rw [hX.multiplicities_eq_iff_exactK0_of_eq h, hc, Finsupp.linearCombination_linearCombination]
  exact congrArg (fun v ↦ Finsupp.linearCombination ℕ v c)
    (funext fun i ↦ (hf i).exactK0_of_eq_linearCombination)

/-- The intrinsic count vector for a refinement is obtained by multiplying the outer
counts by the matrix of inner multiplicities. -/
theorem multiplicities_of_factors
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hf : ∀ i, E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure (Θ i)) :
    (hX.of_factors hf).multiplicities =
      Finsupp.linearCombination ℕ (fun i ↦ (hf i).multiplicities) hX.multiplicities :=
  (hX.of_factors hf).multiplicities_eq_of_linearCombination h hf hX.exactK0_of_eq_linearCombination

/-- Entrywise change of family, summed over just the labels occurring in the outer flag. -/
theorem multiplicities_of_factors_apply
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hf : ∀ i, E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure (Θ i)) (j : κ) :
    (hX.of_factors hf).multiplicities j =
      ∑ i ∈ hX.multiplicities.support, hX.multiplicities i * (hf i).multiplicities j := by
  rw [hX.multiplicities_of_factors h hf, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.sum, smul_apply, smul_eq_mul]

/-- For an explicit outer flag each factor contributes its own vector. This form requires
filtrations only for the factors actually occurring in the flag. -/
theorem multiplicities_eq_sum_piece (F : FiniteFlag E P X n)
    (hf : ∀ i, E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure (F.piece i)) :
    (F.hasFiniteFlag_of_factors hf).multiplicities = ∑ i, (hf i).multiplicities := by
  rw [multiplicities_eq_iff_exactK0_of_eq h, F.exactK0_of_eq_sum_piece, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hf i).exactK0_of_eq_linearCombination

end hasFiniteFlag

end TauCeti.ExactStructure
