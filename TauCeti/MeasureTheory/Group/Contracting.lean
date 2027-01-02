/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# The Haar factor of an expanding automorphism

The Haar factor controls the volumes of iterated images. If inverse iterates
contract every element to the identity, the forward factor is at least one.
If a family of automorphisms sends an element to the identity in the limit,
the modular character of that element is one. If a sequence of inverse automorphisms
does this for every element, every left Haar measure is also right invariant.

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
/-- If the images of `g` under continuous automorphisms tend to one along a nontrivial
filter, then the modular character of `g` is one. -/
theorem modularCharacter_eq_one_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {e : ι → V ≃ₜ* V} {g : V} (hg : Tendsto (fun i ↦ e i g) l (𝓝 1)) :
    modularCharacter g = 1 := by
  have ht := (TauCeti.continuous_modularCharacter.tendsto _).comp hg
  simp only [Function.comp_def, ContinuousMulEquiv.modularCharacter_apply, map_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

omit [MeasurableSpace V] [BorelSpace V] in
/-- The modular character is trivial on each element contracted by an automorphism. -/
theorem modularCharacter_eq_one_of_tendsto_iterate {g : V}
    (hg : Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) : modularCharacter g = 1 := by
  refine modularCharacter_eq_one_of_tendsto (l := atTop)
    (e := fun n : ℕ ↦ (D : ContinuousAut V) ^ n) ?_
  refine hg.congr' (Eventually.of_forall fun n ↦ ?_)
  simpa only [ContinuousAut.smul_def] using smul_iterate_apply (D : ContinuousAut V) n g

end TauCeti

namespace MeasureTheory.Measure

/-- A locally compact group is unimodular if the inverses of a sequence
of continuous automorphisms converge pointwise to one. -/
theorem isMulRightInvariant_of_tendsto_symm {e : ℕ → V ≃ₜ* V}
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1)) : m.IsMulRightInvariant := by
  obtain ⟨K, hK, hU⟩ := exists_compact_mem_nhds (1 : V)
  have := hK.sigmaCompactSpace_of_tendsto_symm (e := fun n ↦ (e n).toHomeomorph) hU he
  exact isMulRightInvariant_of_modularCharacter_eq_one m fun g ↦
    TauCeti.modularCharacter_eq_one_of_tendsto (e := fun n ↦ (e n).symm) (he g)

/-- A locally compact group with a contracting automorphism is unimodular. -/
theorem isMulRightInvariant_of_tendsto_iterate_symm
    (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)) : m.IsMulRightInvariant := by
  refine isMulRightInvariant_of_tendsto_symm m
    (e := fun n ↦ ((D.symm : TauCeti.ContinuousAut V) ^ n).symm) fun v ↦ ?_
  simp only [ContinuousMulEquiv.symm_symm]
  refine (hD v).congr' (Eventually.of_forall fun n ↦ ?_)
  simpa only [TauCeti.ContinuousAut.smul_def] using
    smul_iterate_apply (D.symm : TauCeti.ContinuousAut V) n v

end MeasureTheory.Measure
