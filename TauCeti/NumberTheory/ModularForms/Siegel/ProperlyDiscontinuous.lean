/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.ProperAction
public import TauCeti.NumberTheory.ModularForms.Siegel.ArithmeticSubgroup
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# Arithmetic subgroups act properly discontinuously on the Siegel upper half space

The Siegel modular group `Γ_g`, the image of `Sp_{2g}(ℤ)` in `Sp_{2g}(ℝ)`, is discrete, since the
inclusion `Sp_{2g}(ℤ) → Sp_{2g}(ℝ)` is an embedding (`Topology.IsClosedEmbedding.GLSymplectic_map`)
of a discrete group. Discreteness passes to commensurable subgroups
(`Subgroup.Commensurable.discreteTopology_iff`), so every arithmetic
subgroup of `Sp_{2g}(ℝ)` is discrete. Since `Sp_{2g}(ℝ)` acts properly on the Siegel upper half
space `H_g` (`TauCeti.SiegelUpperHalfSpace.isProperMap_smul_basePoint`), its discrete subgroups act
properly discontinuously; in particular every arithmetic subgroup does, and so does `Sp_{2g}(ℤ)`
itself, which acts through `Γ_g`. This is the genus-`g` analogue of Mathlib's
`Subgroup.IsArithmetic.properlyDiscontinuous` and `properlyDiscontinuousSL2ZRange` for the upper
half plane.

## Main results

* `TauCeti.GLSymplectic.discreteTopology_siegelModularGroup`: `Γ_g` is discrete in `Sp_{2g}(ℝ)`.
* `TauCeti.GLSymplectic.IsArithmetic.discreteTopology`: every arithmetic subgroup of `Sp_{2g}(ℝ)`
  is discrete, and therefore acts properly discontinuously on `H_g`.
* The instances `ProperlyDiscontinuousSMul (TauCeti.GLSymplectic (Fin g) ℤ)
  (TauCeti.SiegelUpperHalfSpace g)` and
  `ProperlyDiscontinuousSMul (Matrix.symplecticGroup (Fin g) ℤ) (TauCeti.SiegelUpperHalfSpace g)`:
  `Sp_{2g}(ℤ)` acts properly discontinuously on `H_g`. Its
  subgroups, such as the congruence subgroups `TauCeti.GLSymplectic.Gamma`, inherit the
  instance.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular
  Forms* (2008), §2.
* H. Klingen, *Introductory lectures on Siegel modular forms* (1990), Chapter I, §2.
* The degree-one statements are Mathlib's, in
  `Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous` (David Loeffler).
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

/-- **The Siegel modular group is discrete**: it is the image of the discrete group `Sp_{2g}(ℤ)`
under an embedding. -/
instance discreteTopology_siegelModularGroup : DiscreteTopology (siegelModularGroup l) := by
  have : DiscreteTopology (GLSymplectic l ℤ) :=
    (isClosedEmbedding_coe l ℤ).isEmbedding.discreteTopology
  rw [siegelModularGroup_eq_range]
  exact Real.isClosedEmbedding_intCast.GLSymplectic_map.isEmbedding.toHomeomorph.discreteTopology

/-- **Arithmetic subgroups are discrete**, being commensurable with the discrete Siegel modular
group. In particular they act properly discontinuously on the Siegel upper half space. -/
instance IsArithmetic.discreteTopology (Γ : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ] :
    DiscreteTopology Γ :=
  (IsArithmetic.is_commensurable.discreteTopology_iff).2 inferInstance

end GLSymplectic

namespace SiegelUpperHalfSpace

variable {g : ℕ}

/-- **`Sp_{2g}(ℤ)` acts properly discontinuously on the Siegel upper half space**, since it acts
through the discrete Siegel modular group `Γ_g` and the inclusion `Sp_{2g}(ℤ) → Γ_g` is
injective. -/
instance : ProperlyDiscontinuousSMul (GLSymplectic (Fin g) ℤ) (SiegelUpperHalfSpace g) := by
  refine ⟨fun {K L} hK hL ↦ (((Subgroup.properlyDiscontinuousSMul_iff
    (GLSymplectic.siegelModularGroup (Fin g))).1 inferInstance hK hL).preimage
    (GLSymplectic.map_injective (f := Int.castRingHom ℝ) Int.cast_injective).injOn).subset
      fun M hM ↦ ?_⟩
  refine ⟨GLSymplectic.mem_siegelModularGroup_iff.2 ⟨M, rfl⟩, ?_⟩
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, hΩL⟩ := hM
  exact ⟨_, Set.smul_mem_smul_set hΩ, by rwa [GLSymplectic.map_intCast_smul]⟩

/-- **`Sp_{2g}(ℤ)` acts properly discontinuously on the Siegel upper half space**, for Mathlib's
`Matrix.symplecticGroup`. -/
instance : ProperlyDiscontinuousSMul (symplecticGroup (Fin g) ℤ) (SiegelUpperHalfSpace g) where
  finite_disjoint_inter_image {K L} hK hL := by
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := GLSymplectic (Fin g) ℤ) hK hL).preimage
        (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm.injective.injOn).subset
      fun M hM ↦ ?_
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, ← mulEquivSymplecticGroup_smul,
      MulEquiv.apply_symm_apply] using hM

end SiegelUpperHalfSpace

end TauCeti
