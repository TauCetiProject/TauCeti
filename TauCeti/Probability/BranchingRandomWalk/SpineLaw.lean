/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.RayMeasure
public import TauCeti.Probability.BranchingRandomWalk.HarmonicWeight
import TauCeti.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The marked law of a branching random walk with a distinguished ray

Let `H` be a harmonic path weight for the family law `L`, with `H 0 0 = 1`, and let `P` be the law
of the field of families. The *spine law* is the measure on pairs `(ω, r)` of an environment and a
ray of slots, whose address `rayAddress r n` is the particle selected in generation `n`, such that

`Q (ω ∈ A, rayAddress r n = u) = ∫_A 1_{u ∈ Gₙ} H n (path of u) dP`

for every address `u` and every event `A` of the families strictly below depth `n`. Here `Gₙ` is
the `n`-th generation. When `L` is a probability measure, so is the spine law. Histories of weight
zero are allowed, and the ray may a priori pass through absent addresses: under the spine law the
selected particles are almost surely all present, with positive weights.

For a fixed environment the weights of the particles are not additive along the tree; they are so
only in conditional mean. The spine law therefore does not come from a random measure on rays, but
is constructed on the environment and the ray together.

## Main definitions

* `TauCeti.BranchingRandomWalk.IsSpineLaw L H Q`: `Q` satisfies the selection identity above.

## Main statements

* `TauCeti.BranchingRandomWalk.IsHarmonicWeight.existsUnique_isSpineLaw`: a measurable harmonic
  weight with `H 0 0 = 1` has exactly one spine law.
* `TauCeti.BranchingRandomWalk.IsSpineLaw.unique`: uniqueness holds as soon as `H 0 0 ≠ ∞`.
* `TauCeti.BranchingRandomWalk.IsSpineLaw.isProbabilityMeasure`: when `L` is a probability
  measure and `H 0 0 = 1`, the spine law is a probability measure.
* `TauCeti.BranchingRandomWalk.IsSpineLaw.ae_present_and_pos`: almost surely, the selected
  particles of all generations are present and have positive weights.
* `TauCeti.BranchingRandomWalk.measurable_position_rayAddress`: the position of the selected
  particle is a random variable.
* `TauCeti.BranchingRandomWalk.IsSpineLaw.measure_fst_mem`: on the events of the families below
  depth `n`, the environment has under the spine law the density `∫ H n dπₙ` with respect to `P`,
  where `πₙ` is the path measure.

## Implementation notes

For a fixed depth `N`, summing over `u` the images of the measures `1_{u ∈ G_N} H N (path of u) P`
under `ω ↦ (ω, r)`, where `r` is a ray through `u`, gives a measure with the selection identity at
depth `N`. By the conditional sum rule it holds at the smaller depths as well. Group the families
at the addresses of length `k` with the slot of index `k` into one coordinate. Then the images of
these measures on the first coordinates are coherent, and
`TauCeti.Measure.exists_map_frestrictLe_eq` gives their projective limit.

## References

* J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*, Adv. in Appl.
  Probab. 36 (2004), §12 (the measure on trees with a distinguished line of descent), here on the
  field of all families, including those at absent addresses.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Preorder
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable {L : Measure Family} {H : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ≥0∞}
  {Q Q' : Measure (Environment × (ℕ → ℕ))}

/-! ### Spine laws -/

/-- A measure `Q` on pairs of an environment and a ray of slots is a *spine law* for the family
law `L` and the path weight `H` when, on every event `A` of the families strictly below depth `n`,
the ray passes through the address `u` of generation `n` with mass the integral over `A` of the
weight of `u`, counted as zero when `u` does not belong to the generation. -/
def IsSpineLaw (L : Measure Family) (H : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (Q : Measure (Environment × (ℕ → ℕ))) : Prop :=
  ∀ (n : ℕ) (A : Set Environment), MeasurableSet[familyFiltration n] A → ∀ u : Address,
    Q {z | z.1 ∈ A ∧ rayAddress z.2 n = u} =
      ∫⁻ ω in A, (generation n ω).indicator (fun v ↦ H n (path n ω v)) u ∂fieldLaw L

theorem isSpineLaw_iff :
    IsSpineLaw L H Q ↔ ∀ (n : ℕ) (A : Set Environment), MeasurableSet[familyFiltration n] A →
      ∀ u : Address, Q {z | z.1 ∈ A ∧ rayAddress z.2 n = u} =
        ∫⁻ ω in A, (generation n ω).indicator (fun v ↦ H n (path n ω v)) u ∂fieldLaw L :=
  Iff.rfl

/-- The selection identity of a spine law. -/
theorem IsSpineLaw.measure_mem_and_rayAddress_eq (hQ : IsSpineLaw L H Q) {n : ℕ}
    {A : Set Environment} (hA : MeasurableSet[familyFiltration n] A) (u : Address) :
    Q {z | z.1 ∈ A ∧ rayAddress z.2 n = u} =
      ∫⁻ ω in A, (generation n ω).indicator (fun v ↦ H n (path n ω v)) u ∂fieldLaw L :=
  hQ n A hA u

/-! ### Measurability along the selected ray -/

/-- The event that the environment lies in `A` and that the ray passes through `u` is
measurable. -/
theorem measurableSet_mem_and_rayAddress_eq {A : Set Environment} (hA : MeasurableSet A) (n : ℕ)
    (u : Address) :
    MeasurableSet {z : Environment × (ℕ → ℕ) | z.1 ∈ A ∧ rayAddress z.2 n = u} :=
  (measurable_fst hA).inter
    ((measurable_rayAddress n).comp measurable_snd (measurableSet_singleton u))

/-- The position of the particle selected in generation `n` is measurable. -/
@[fun_prop]
theorem measurable_position_rayAddress (n : ℕ) :
    Measurable fun z : Environment × (ℕ → ℕ) ↦ position z.1 (rayAddress z.2 n) :=
  ((measurable_pi_iff.2 measurable_position).comp measurable_fst).eval_index
    ((measurable_rayAddress n).comp measurable_snd)

/-- The ancestral path of the particle selected in generation `n` is measurable. -/
@[fun_prop]
theorem measurable_path_rayAddress (n : ℕ) :
    Measurable fun z : Environment × (ℕ → ℕ) ↦ path n z.1 (rayAddress z.2 n) :=
  ((measurable_pi_iff.2 (measurable_path n)).comp measurable_fst).eval_index
    ((measurable_rayAddress n).comp measurable_snd)

/-- The path of the address of generation `n` along a ray records the positions of the addresses
along the ray up to generation `n`. -/
@[simp]
theorem path_rayAddress_apply (n : ℕ) (ω : Environment) (r : ℕ → ℕ) (k : Fin (n + 1)) :
    path n ω (rayAddress r n) k = position ω (rayAddress r k) := by
  rw [path_apply, take_rayAddress r (Nat.lt_succ_iff.1 k.isLt)]

/-! ### Consequences of the selection identity -/

/-- The mass of a set is the sum of the masses of its parts on which the ray passes through a given
address of generation `n`. -/
private theorem tsum_measure_inter_rayAddress_eq (Q : Measure (Environment × (ℕ → ℕ))) (n : ℕ)
    (E : Set (Environment × (ℕ → ℕ))) :
    ∑' u : Address, Q (E ∩ {z | rayAddress z.2 n = u}) = Q E :=
  tsum_measure_inter_preimage_singleton ((measurable_rayAddress n).comp measurable_snd) E

/-- Under a spine law, the events of the families below depth `n` have the mass given by the total
weight `∫ H n dπₙ` of generation `n`. -/
theorem IsSpineLaw.measure_fst_mem (hQ : IsSpineLaw L H Q) {n : ℕ} (hHm : Measurable (H n))
    {A : Set Environment} (hA : MeasurableSet[familyFiltration n] A) :
    Q {z | z.1 ∈ A} = ∫⁻ ω in A, ∫⁻ x, H n x ∂pathMeasure n ω ∂fieldLaw L := by
  calc Q {z | z.1 ∈ A} = ∑' u : Address, Q {z | z.1 ∈ A ∧ rayAddress z.2 n = u} :=
        (tsum_measure_inter_rayAddress_eq Q n _).symm
    _ = ∑' u : Address, ∫⁻ ω in A,
        (generation n ω).indicator (fun v ↦ H n (path n ω v)) u ∂fieldLaw L :=
        tsum_congr (hQ.measure_mem_and_rayAddress_eq hA)
    _ = ∫⁻ ω in A, ∫⁻ x, H n x ∂pathMeasure n ω ∂fieldLaw L := by
        simp_rw [lintegral_pathMeasure]
        exact (lintegral_tsum fun u ↦ (measurable_indicator_generation hHm u).aemeasurable).symm

/-- The total mass of a spine law is the weight `H 0 0` of the root, times the mass of the field
law. -/
theorem IsSpineLaw.measure_univ (hQ : IsSpineLaw L H Q) :
    Q univ = H 0 0 * fieldLaw L univ := by
  have h := hQ.measure_mem_and_rayAddress_eq (n := 0) MeasurableSet.univ []
  simpa using h

/-- When the family law is a probability measure, the spine law of a weight with `H 0 0 = 1` is a
probability measure. -/
theorem IsSpineLaw.isProbabilityMeasure [IsProbabilityMeasure L] (hQ : IsSpineLaw L H Q)
    (hH0 : H 0 0 = 1) : IsProbabilityMeasure Q :=
  ⟨by simp [hQ.measure_univ, hH0]⟩

/-- **The selected particles are present and have positive weights.** Under a spine law, almost
surely, for every `n` the address of generation `n` along the ray is present and has positive
weight. -/
theorem IsSpineLaw.ae_present_and_pos (hQ : IsSpineLaw L H Q) (hHm : ∀ n, Measurable (H n)) :
    ∀ᵐ z ∂Q, ∀ n, Present z.1 (rayAddress z.2 n) ∧
      0 < H n (path n z.1 (rayAddress z.2 n)) := by
  refine ae_all_iff.2 fun n ↦ ?_
  -- It suffices to consider each possible value `u` of the address separately.
  suffices h : ∀ᵐ z ∂Q, ∀ u : Address, ¬ (z.1 ∈ {ω | ¬ (Present ω u ∧ 0 < H n (path n ω u))} ∧
      rayAddress z.2 n = u) by
    filter_upwards [h] with z hz
    by_contra hcon
    exact hz _ ⟨hcon, rfl⟩
  refine ae_all_iff.2 fun u ↦ ?_
  rw [ae_iff]
  simp only [not_not]
  by_cases hu : u.length = n
  · have hA : MeasurableSet[familyFiltration n]
        {ω | ¬ (Present ω u ∧ 0 < H n (path n ω u))} :=
      ((measurableSet_present_familyFiltration hu.le).inter
        ((hHm n).comp (measurable_path_familyFiltration hu.le n) measurableSet_Ioi)).compl
    rw [hQ.measure_mem_and_rayAddress_eq hA]
    refine (setLIntegral_congr_fun (familyFiltration.le n _ hA) fun ω hω ↦ ?_).trans
      lintegral_zero
    refine indicator_apply_eq_zero.2 fun hmem ↦ ?_
    by_contra h0
    exact hω ⟨(mem_generation.1 hmem).2, pos_iff_ne_zero.2 h0⟩
  · refine measure_mono_null (t := ∅) (fun z hz ↦ hu ?_) measure_empty
    rw [← hz.2, length_rayAddress]

/-! ### Coordinates by level -/

/-- The families at the addresses of length `k`, together with a slot. -/
private abbrev Level (k : ℕ) : Type := ({u : Address // u.length = k} → Family) × ℕ

/-- An environment and a ray, with their coordinates grouped by level. -/
private def levels : Environment × (ℕ → ℕ) ≃ᵐ ∀ k, Level k where
  toFun z k := (fun u ↦ z.1 u, z.2 k)
  invFun x := (fun u ↦ (x u.length).1 ⟨u, rfl⟩, fun k ↦ (x k).2)
  left_inv _ := rfl
  right_inv x := by
    funext k
    refine Prod.ext (funext fun ⟨u, hu⟩ ↦ ?_) rfl
    subst hu
    rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- The coordinates of the levels up to `n`. -/
private def firstLevels (n : ℕ) (z : Environment × (ℕ → ℕ)) : ∀ k : Finset.Iic n, Level k :=
  frestrictLe n (levels z)

private theorem frestrictLe_comp_levels (n : ℕ) : frestrictLe n ∘ levels = firstLevels n := rfl

private theorem frestrictLe₂_comp_firstLevels (n : ℕ) :
    frestrictLe₂ n.le_succ ∘ firstLevels (n + 1) = firstLevels n := by
  rw [← frestrictLe_comp_levels, ← frestrictLe_comp_levels, ← comp_assoc,
    frestrictLe₂_comp_frestrictLe]

private theorem measurable_firstLevels (n : ℕ) : Measurable (firstLevels n) :=
  (measurable_frestrictLe n).comp levels.measurable

/-- The selection events at depth `n` are read off the levels up to `n`. -/
private theorem exists_firstLevels_preimage_eq {n : ℕ} {A : Set Environment}
    (hA : MeasurableSet[familyFiltration n] A) (u : Address) :
    ∃ T, MeasurableSet T ∧
      firstLevels n ⁻¹' T = {z | z.1 ∈ A ∧ rayAddress z.2 n = u} := by
  have hcoord (k : ℕ) (hk : k ≤ n) :
      Measurable[MeasurableSpace.comap (firstLevels n) inferInstance] fun z ↦ levels z k :=
    (measurable_pi_apply (⟨k, Finset.mem_Iic.2 hk⟩ : Finset.Iic n)).comp
      (comap_measurable (firstLevels n))
  have hfst : @Measurable _ _ (MeasurableSpace.comap (firstLevels n) inferInstance)
      (familyFiltration n) (Prod.fst : Environment × (ℕ → ℕ) → Environment) := by
    rw [measurable_iff_le_map, familyFiltration_le_iff]
    intro v hv
    exact (measurable_pi_apply (⟨v, rfl⟩ : {w : Address // w.length = v.length})).comp
      (measurable_fst.comp (hcoord v.length hv.le))
  -- The address of generation `n` does not change when the later slots are replaced by zero.
  have hsnd : Measurable[MeasurableSpace.comap (firstLevels n) inferInstance]
      fun z : Environment × (ℕ → ℕ) ↦ rayAddress z.2 n := by
    have hcut (z : Environment × (ℕ → ℕ)) :
        rayAddress z.2 n = rayAddress (fun k ↦ if k < n then z.2 k else 0) n :=
      rayAddress_eq_rayAddress_iff.2 fun i hi ↦ (ite_eq_left hi).symm
    simp_rw [hcut]
    refine (measurable_rayAddress n).comp
      ((@measurable_pi_iff _ _ _ (MeasurableSpace.comap (firstLevels n) inferInstance) _ _).2
        fun k ↦ ?_)
    by_cases hk : k < n
    · simp only [hk, ite_true]
      exact measurable_snd.comp (hcoord k hk.le)
    · simp only [hk, ite_false]
      exact measurable_const
  exact MeasurableSpace.measurableSet_comap.1 ((hfst hA).inter (hsnd (measurableSet_singleton u)))

/-- Two measures which agree on the selection events at depth `n + 1` have the same image on the
levels up to `n`. -/
private theorem map_firstLevels_eq {n : ℕ}
    (h : ∀ A : Set Environment, MeasurableSet[familyFiltration (n + 1)] A → ∀ u : Address,
      Q {z | z.1 ∈ A ∧ rayAddress z.2 (n + 1) = u} =
        Q' {z | z.1 ∈ A ∧ rayAddress z.2 (n + 1) = u}) :
    Q.map (firstLevels n) = Q'.map (firstLevels n) := by
  ext T hT
  rw [Measure.map_apply (measurable_firstLevels n) hT,
    Measure.map_apply (measurable_firstLevels n) hT,
    ← tsum_measure_inter_rayAddress_eq Q (n + 1), ← tsum_measure_inter_rayAddress_eq Q' (n + 1)]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : ∃ r, rayAddress r (n + 1) = u
  · -- Replace the ray by a fixed ray `r` through `u`.
    obtain ⟨r, rfl⟩ := hu
    have hset : firstLevels n ⁻¹' T ∩ {z | rayAddress z.2 (n + 1) = rayAddress r (n + 1)} =
        {z | z.1 ∈ {ω | firstLevels n (ω, r) ∈ T} ∧
          rayAddress z.2 (n + 1) = rayAddress r (n + 1)} := by
      ext ⟨ω, s⟩
      refine and_congr_left fun hs ↦ ?_
      have : firstLevels n (ω, s) = firstLevels n (ω, r) :=
        funext fun k ↦ Prod.ext rfl
          (rayAddress_eq_rayAddress_iff.1 hs k (Nat.lt_succ_of_le (Finset.mem_Iic.1 k.property)))
      exact iff_of_eq (congrArg (· ∈ T) this)
    rw [hset]
    refine h _ ?_ _
    have hfirst : Measurable[familyFiltration (n + 1)] fun ω ↦ firstLevels n (ω, r) := by
      refine (@measurable_pi_iff _ _ _ (familyFiltration (n + 1)) _ _).2 fun k ↦ ?_
      refine Measurable.prodMk ((@measurable_pi_iff _ _ _ (familyFiltration (n + 1)) _ _).2
        fun v ↦ measurable_eval_familyFiltration ?_) measurable_const
      exact Nat.lt_succ_of_le (v.property.trans_le (Finset.mem_Iic.1 k.property))
    exact hfirst hT
  · have hempty : {z : Environment × (ℕ → ℕ) | rayAddress z.2 (n + 1) = u} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ hu ⟨z.2, hz⟩
    rw [hempty, inter_empty, measure_empty, measure_empty]

/-! ### Existence and uniqueness -/

/-- **Uniqueness of the spine law.** Two spine laws for a weight that is finite at the root are
equal. -/
theorem IsSpineLaw.unique (hQ : IsSpineLaw L H Q) (hQ' : IsSpineLaw L H Q') (hH0 : H 0 0 ≠ ∞) :
    Q = Q' := by
  have hfin : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    rw [hQ.measure_univ]
    by_cases hL : IsProbabilityMeasure L
    · simpa using hH0.lt_top
    · simp [fieldLaw_eq_zero hL]
  refine levels.map_measurableEquiv_injective (TauCeti.Measure.ext_of_map_frestrictLe fun n ↦ ?_)
  rw [Measure.map_map (measurable_frestrictLe n) levels.measurable,
    Measure.map_map (measurable_frestrictLe n) levels.measurable, frestrictLe_comp_levels]
  exact map_firstLevels_eq fun A hA u ↦ (hQ _ A hA u).trans (hQ' _ A hA u).symm

/-- For every depth `N` there is a measure with the selection identity at all depths up to `N`. -/
private theorem IsHarmonicWeight.exists_measure_mem_and_rayAddress_eq (hH : IsHarmonicWeight L H)
    (hHm : ∀ n, Measurable (H n)) (N : ℕ) :
    ∃ ν : Measure (Environment × (ℕ → ℕ)), ∀ m ≤ N, ∀ A : Set Environment,
      MeasurableSet[familyFiltration m] A → ∀ u : Address,
        ν {z | z.1 ∈ A ∧ rayAddress z.2 m = u} =
          ∫⁻ ω in A, (generation m ω).indicator (fun v ↦ H m (path m ω v)) u ∂fieldLaw L := by
  -- Choose a ray `r v` through every address `v` without the letter zero.
  have hray (v : Address) : ∃ r, 0 ∉ v → rayAddress r v.length = v := by
    by_cases hv : 0 ∈ v
    · exact ⟨0, fun h ↦ (h hv).elim⟩
    · exact (rayCylinder_nonempty hv).imp fun r hr _ ↦ mem_rayCylinder.1 hr
  choose r hr using hray
  refine ⟨Measure.sum fun v : Address ↦ ((fieldLaw L).withDensity fun ω ↦
    (generation N ω).indicator (fun v ↦ H N (path N ω v)) v).map fun ω ↦ (ω, r v), ?_⟩
  intro m hm A hA u
  have hA' : MeasurableSet A := familyFiltration.le m _ hA
  rw [Measure.sum_apply_of_countable]
  by_cases hu : u.length = m
  · rw [← hH.tsum_indicator_setLIntegral_generation hHm hm hA hu]
    refine tsum_congr fun v ↦ ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_mem_and_rayAddress_eq hA' m u)]
    by_cases hv : 0 ∉ v ∧ v.length = N
    · have hv' : rayAddress (r v) m = v.take m := by
        rw [← take_rayAddress (r v) (hm.trans_eq hv.2.symm), hr v hv.1]
      by_cases hvu : v.take m = u
      · simp [hv', hvu, withDensity_apply _ hA']
      · simp [hv', hvu]
    · have hzero (ω : Environment) :
          (generation N ω).indicator (fun v ↦ H N (path N ω v)) v = 0 :=
        indicator_of_notMem (fun hmem ↦ hv ⟨(mem_generation.1 hmem).2.zero_notMem,
          (mem_generation.1 hmem).1⟩) _
      simp [hzero, indicator_apply]
  · have hempty : {z : Environment × (ℕ → ℕ) | z.1 ∈ A ∧ rayAddress z.2 m = u} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ hu (by rw [← hz.2, length_rayAddress])
    simp [hempty, hu]

/-- Existence of the spine law when the family law is a probability measure. -/
private theorem IsHarmonicWeight.exists_isSpineLaw [IsProbabilityMeasure L]
    (hH : IsHarmonicWeight L H) (hHm : ∀ n, Measurable (H n)) (hH0 : H 0 0 = 1) :
    ∃ Q, IsSpineLaw L H Q := by
  choose ν hν using fun n ↦ hH.exists_measure_mem_and_rayAddress_eq hHm (n + 1)
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) := by
    have h := hν n 0 (Nat.zero_le _) univ MeasurableSet.univ []
    exact ⟨by simpa [hH0] using h⟩
  -- The images on the first levels are coherent, so they have a projective limit `μ`.
  obtain ⟨μ, -, hμ⟩ := TauCeti.Measure.exists_map_frestrictLe_eq
    (fun n ↦ (ν n).map (firstLevels n)) fun n ↦ by
      rw [Measure.map_map (measurable_frestrictLe₂ n.le_succ) (measurable_firstLevels (n + 1)),
        frestrictLe₂_comp_firstLevels]
      exact map_firstLevels_eq fun A hA u ↦
        (hν (n + 1) (n + 1) (Nat.le_succ _) A hA u).trans (hν n (n + 1) le_rfl A hA u).symm
  refine ⟨μ.map levels.symm, fun n A hA u ↦ ?_⟩
  have hmap : (μ.map levels.symm).map (firstLevels n) = (ν n).map (firstLevels n) := by
    rw [← frestrictLe_comp_levels, ← Measure.map_map (measurable_frestrictLe n) levels.measurable,
      MeasurableEquiv.map_map_symm, hμ n, frestrictLe_comp_levels]
  obtain ⟨T, hT, hTeq⟩ := exists_firstLevels_preimage_eq hA u
  rw [← hν n n (Nat.le_succ n) A hA u, ← hTeq, ← Measure.map_apply (measurable_firstLevels n) hT,
    hmap, Measure.map_apply (measurable_firstLevels n) hT]

/-- **Existence and uniqueness of the spine law.** A measurable harmonic path weight `H` with
`H 0 0 = 1` has exactly one spine law: a measure on pairs of an environment and a ray of slots
under which, on every event of the families strictly below depth `n`, the ray passes through the
address `u` of generation `n` with mass the integral of the weight of `u`. When `L` is a
probability measure, it is a probability measure by
`TauCeti.BranchingRandomWalk.IsSpineLaw.isProbabilityMeasure`. -/
theorem IsHarmonicWeight.existsUnique_isSpineLaw (hH : IsHarmonicWeight L H)
    (hHm : ∀ n, Measurable (H n)) (hH0 : H 0 0 = 1) : ∃! Q, IsSpineLaw L H Q := by
  have hex : ∃ Q, IsSpineLaw L H Q := by
    by_cases hL : IsProbabilityMeasure L
    · exact hH.exists_isSpineLaw hHm hH0
    · exact ⟨0, fun n A _ u ↦ by simp [fieldLaw_eq_zero hL]⟩
  obtain ⟨Q, hQ⟩ := hex
  exact ⟨Q, hQ, fun Q' hQ' ↦ hQ'.unique hQ (by simp [hH0])⟩

end TauCeti.BranchingRandomWalk
