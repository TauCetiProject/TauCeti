/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The Haar factor of an expanding automorphism

The Haar factor controls the volumes of iterated images. If inverse iterates
contract every element to the identity, the forward factor is at least one.
The modular character is trivial on each contracted element. When the whole
group contracts, every left Haar measure is also right invariant.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  [doi:10.1007/BF01231565](https://doi.org/10.1007/BF01231565), Lemmas 9.4–9.5
  and Proposition 9.6. The volume comparison for expanding leaves motivates
  the Haar factor bound and the use of right invariance here.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] {D : V ≃ₜ* V}

namespace TauCeti

/-- If inverse iterates converge pointwise to one, the Haar factor is at least one. -/
theorem one_le_mulEquivHaarChar_of_tendsto_iterate_symm
    (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)) : 1 ≤ (mulEquivHaarChar D : ℝ≥0∞) := by
  by_contra! hlt
  obtain ⟨K, hK, hU⟩ := exists_compact_mem_nhds (1 : V)
  have hsum : (∑' n : ℕ, (haar : Measure V) (D.symm^[n] ⁻¹' K)) ≠ ∞ := by
    simp_rw [measure_preimage_iterate_symm (haar : Measure V) D]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_geometric_lt_top.mpr hlt).ne hK.measure_lt_top.ne
  obtain ⟨v, hv⟩ := (ae_eventually_notMem hsum).exists
  obtain ⟨n, hn, hn'⟩ := (hv.and ((hD v).eventually (eventually_mem_set.mpr hU))).exists
  exact hn hn'

omit [MeasurableSpace V] [BorelSpace V] in
/-- The modular character is trivial on each element contracted by an automorphism. -/
theorem modularCharacter_eq_one_of_tendsto_iterate {g : V}
    (hg : Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) : modularCharacter g = 1 := by
  have he (n : ℕ) : modularCharacter (D^[n] g) = modularCharacter g :=
    congrFun (Function.iterate_invariant
      (show modularCharacter ∘ D = modularCharacter from
        funext (D.modularCharacter_apply)) n) g
  have ht := (TauCeti.continuous_modularCharacter.tendsto _).comp hg
  simp only [Function.comp_def, he, map_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end TauCeti

/-- A weakly locally compact space is `σ`-compact if the inverse iterates of some homeomorphism `D`
of it contract every point to one point `x`: it is the union of the images under the iterates of `D`
of a compact neighbourhood of `x`. -/
theorem Homeomorph.sigmaCompactSpace_of_tendsto_iterate_symm {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] (D : X ≃ₜ X) {x : X}
    (hD : ∀ y, Tendsto (fun n ↦ D.symm^[n] y) atTop (𝓝 x)) : SigmaCompactSpace X := by
  obtain ⟨K, hK, hU⟩ := exists_compact_mem_nhds x
  refine ⟨⟨_, fun n ↦ hK.image (D.continuous.iterate n), eq_univ_of_forall fun y ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := ((hD y).eventually (eventually_mem_set.mpr hU)).exists
  exact mem_iUnion.mpr ⟨n, _, hn, D.rightInverse_symm.iterate n y⟩

namespace MeasureTheory.Measure

/-- A locally compact group with a contracting automorphism is unimodular. -/
theorem isMulRightInvariant_of_tendsto_iterate_symm
    (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)) : m.IsMulRightInvariant := by
  have : SigmaCompactSpace V := D.toHomeomorph.sigmaCompactSpace_of_tendsto_iterate_symm hD
  exact isMulRightInvariant_of_modularCharacter_eq_one m fun g ↦
    TauCeti.modularCharacter_eq_one_of_tendsto_iterate (D := D.symm) (hD g)

end MeasureTheory.Measure
