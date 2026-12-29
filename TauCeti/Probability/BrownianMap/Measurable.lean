/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.BrownianMap.ChainDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the chain distance of the Brownian map

The Brownian map is the quotient of `I = [0, 1]` by the chain distance `D*_{e, Z}`
(`TauCeti.chainDist`) of a random pair `(e, Z)` of continuous functions on `I`, the Brownian snake.
To speak of the law of `D*_{e, Z}`, the map `(g, z) ↦ D*_{g, z}` has to be measurable, from pairs
of continuous functions to the continuous functions of two times (`TauCeti.chainDistMap`), both
spaces carrying the Borel sigma algebras of their uniform topologies.

The chain distance need not depend continuously on `g`, but it is the infimum of the costs of
chains, and these have closed sublevel sets in all the variables once the number of segments is
fixed (`TauCeti.isClosed_setOf_exists_mem_chainCosts_le`). So the event `D*_{g, z}(s, t) < a` is a
countable union of closed sets, over the number of segments and the rationals `q < a` bounding
the cost of a chain. This makes `D*_{g, z}(s, t)` jointly Borel measurable in `g`, `z`, `s` and `t`;
the evaluations of a map into continuous functions of two times determine its measurability.

## Main statements

* `Measurable.chainDist`: `D*_{g, z}(s, t)` is measurable in `g`, `z`, `s` and `t`.
* `Measurable.chainDistMap`: `D*_{g, z}` is measurable in `g` and `z` as a continuous function of
  the two times.
* `TauCeti.existsUnique_measurable_and_forall_apply_eq_chainDist`: exactly one Borel measurable
  map sends a pair `(g, z)` to a continuous function of two times whose value at `(s, t)` is
  `D*_{g, z}(s, t)`.

## References

* J.-F. Le Gall, Uniqueness and universality of the Brownian map, *Annals of Probability* 41
  (2013), 2880-2960, arXiv:1105.4842v2, §2.4, where `D*` is defined for the Brownian snake.
-/

public section

open MeasureTheory Set unitInterval

namespace TauCeti

/-- The chain distance `D*_{g, z}(s, t)` is jointly Borel measurable in `g`, `z`, `s` and `t`. -/
private theorem measurable_chainDist_uncurry :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × I × I ↦ chainDist x.1.1 x.1.2 x.2.1 x.2.2 := by
  refine measurable_of_Iio fun a ↦ ?_
  -- `D*_{g, z}(s, t) < a` exactly when some chain with a fixed number of segments costs at most a
  -- rational `q < a`, and each such event is closed
  have h : (fun x : (C(I, ℝ) × C(I, ℝ)) × I × I ↦ chainDist x.1.1 x.1.2 x.2.1 x.2.2) ⁻¹' Iio a =
      ⋃ (k : ℕ) (q : {q : ℚ // (q : ℝ) < a}),
        {x | ∃ c ∈ chainCosts x.1.1 x.1.2 x.2.1 x.2.2 k, c ≤ q} := by
    ext x
    simp only [mem_preimage, mem_Iio, chainDist_lt_iff, mem_iUnion, mem_ofPred_eq,
      Subtype.exists]
    constructor
    · rintro ⟨k, c, hc, hca⟩
      obtain ⟨q, hcq, hqa⟩ := exists_rat_btwn hca
      exact ⟨k, q, hqa, c, hc, hcq.le⟩
    · rintro ⟨k, q, hqa, c, hc, hcq⟩
      exact ⟨k, c, hc, hcq.trans_lt hqa⟩
  rw [h]
  exact .iUnion fun k ↦ .iUnion fun q ↦ (isClosed_setOf_exists_mem_chainCosts_le
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) k q).measurableSet

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `D*_{g, z}(s, t)` is measurable in the coding function `g`, the labels `z` and the two times
`s` and `t`, for the Borel sigma algebra of the uniform topology on `C(I, ℝ)`. -/
@[fun_prop]
theorem _root_.Measurable.chainDist {g z : Ω → C(I, ℝ)} {s t : Ω → I} (hg : Measurable g)
    (hz : Measurable z) (hs : Measurable s) (ht : Measurable t) :
    Measurable fun ω ↦ TauCeti.chainDist (g ω) (z ω) (s ω) (t ω) :=
  measurable_chainDist_uncurry.comp ((hg.prodMk hz).prodMk (hs.prodMk ht))

/-- `D*_{g, z}`, as a continuous function of the two times, is measurable in the coding function
`g` and the labels `z`, for the Borel sigma algebras of the uniform topologies. -/
@[fun_prop]
theorem _root_.Measurable.chainDistMap {g z : Ω → C(I, ℝ)} (hg : Measurable g)
    (hz : Measurable z) : Measurable fun ω ↦ TauCeti.chainDistMap (g ω) (z ω) :=
  ContinuousMap.measurable_iff_eval.2 fun p ↦ by
    simpa using hg.chainDist hz (measurable_const (a := p.1)) (measurable_const (a := p.2))

/-- **The chain distance as a random continuous function.** Exactly one Borel measurable map sends
each pair `(g, z)` of continuous functions on `I` to a continuous function of two times whose value
at `(s, t)` is `D*_{g, z}(s, t)`; it is `(g, z) ↦ TauCeti.chainDistMap g z`. -/
theorem existsUnique_measurable_and_forall_apply_eq_chainDist :
    ∃! F : C(I, ℝ) × C(I, ℝ) → C(I × I, ℝ),
      Measurable F ∧ ∀ p s t, F p (s, t) = chainDist p.1 p.2 s t :=
  ⟨fun p ↦ chainDistMap p.1 p.2, ⟨measurable_fst.chainDistMap measurable_snd,
    fun p s t ↦ chainDistMap_apply p.1 p.2 (s, t)⟩,
    fun _ hF ↦ funext fun p ↦ ContinuousMap.ext fun x ↦
      (hF.2 p x.1 x.2).trans (chainDistMap_apply p.1 p.2 x).symm⟩

end TauCeti
