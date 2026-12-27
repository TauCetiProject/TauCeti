/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Matched.Limit
import TauCeti.MeasureTheory.Group.Displacement
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Component symmetries from shearing limits

Consider two sequences of points `a i` and `g i • a i` with a common limit.
For each precision and all sufficiently large `i`, we can choose an averaging
set `T` and a subset `S` whose relative measure has a common positive lower bound.
For every `u ∈ S` and every `v ∈ T`, the displacement `u * g i * v⁻¹` has
a coordinate under `q` close to a prescribed value.
The group elements `u` and `v` act on the second and first sequences, respectively.

Uniform returns let us choose both parameters so the translated points
give matched components. If the coordinate map `q` is continuous, compactness
gives an element with the prescribed coordinate that fixes the component
measure of the common limit.
This is the measure step in the shearing argument. The averaging sets can
be powers of a neighborhood or images under iterates of an automorphism.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of
  unipotent groups over local fields on homogeneous spaces*, Invent. Math.
  116 (1994), Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Pointwise Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

section Returns

variable {X : Type*} [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- The points of `Q` lie in one compact component domain `C`. For each positive
error bound, a compact family of translates of `C` contains all but that fraction
of each orbit segment from `Q` with parameter set in `F`. -/
def HasUniformReturns (U : Subgroup G) [MeasurableSpace U] (μ : Measure X) [IsFiniteMeasure μ]
    (m : Measure U) (F : Set (Set U)) (Q : Set X) : Prop :=
  ∃ C : Set X, IsComponentDomain U μ C ∧ Q ⊆ C ∧ ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set U,
    IsCompact V ∧ ∀ x ∈ Q, ∀ T ∈ F, m (T ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m T

theorem hasUniformReturns_iff {U : Subgroup G} [MeasurableSpace U] {μ : Measure X}
    [IsFiniteMeasure μ] {m : Measure U} {F : Set (Set U)} {Q : Set X} :
    U.HasUniformReturns μ m F Q ↔
      ∃ C : Set X, IsComponentDomain U μ C ∧ Q ⊆ C ∧ ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set U,
        IsCompact V ∧ ∀ x ∈ Q, ∀ T ∈ F, m (T ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m T :=
  Iff.rfl

end Returns

section Limits

variable {Y : Type*} [Dist Y]

/-- The sets `D i` specify the allowed displacements at index `i`. Every subsequential
limit of allowed displacements normalizes `U`.

For each `ε > 0`, one finite bound `L` works for all sufficiently large `i`.
For each such `i`, a measurable `T ∈ F` contains a subset `S` with
`0 < m S < ∞` and `m T ≤ L * m S`. For every `u ∈ S` and every `v ∈ T`,
the displacement `b = u * g i * v⁻¹` lies in `D i` and its coordinate `q b`
satisfies `dist y (q b) ≤ ε`.

A compact neighborhood `B` of the identity in `U` and a compact set `W` in `G` work for
all precisions and indices above. For each `u ∈ S`, some `v` satisfies `B * {v} ⊆ T`
and `u * g i * v⁻¹ ∈ W`. -/
def IsShearingLimit (U : Subgroup G) [MeasurableSpace U] (m : Measure U) (F : Set (Set U))
    (g : ℕ → G) (q : G → Y) (y : Y) : Prop :=
  ∃ (B : Set U) (W : Set G) (D : ℕ → Set G), IsCompact B ∧ B ∈ 𝓝 1 ∧ IsCompact W ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (f : ℕ → G) (b : G),
      (∀ᶠ i in atTop, f i ∈ D (φ i)) → Tendsto f atTop (𝓝 b) →
      b ∈ Subgroup.normalizer (U : Set G)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ i in atTop,
      ∃ T ∈ F, MeasurableSet T ∧ ∃ S ⊆ T, m S ≠ 0 ∧ m S ≠ ∞ ∧ m T ≤ L * m S ∧
        (∀ u ∈ S, ∃ v : U, u.val * g i * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ T) ∧
        ∀ u ∈ S, ∀ v ∈ T, u.val * g i * v.val⁻¹ ∈ D i ∧ dist y (q (u.val * g i * v.val⁻¹)) ≤ ε

theorem isShearingLimit_iff {U : Subgroup G} [MeasurableSpace U] {m : Measure U}
    {F : Set (Set U)} {g : ℕ → G} {q : G → Y} {y : Y} :
    U.IsShearingLimit m F g q y ↔
      ∃ (B : Set U) (W : Set G) (D : ℕ → Set G), IsCompact B ∧ B ∈ 𝓝 1 ∧ IsCompact W ∧
        (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (f : ℕ → G) (b : G),
          (∀ᶠ i in atTop, f i ∈ D (φ i)) → Tendsto f atTop (𝓝 b) →
          b ∈ Subgroup.normalizer (U : Set G)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ i in atTop,
          ∃ T ∈ F, MeasurableSet T ∧ ∃ S ⊆ T, m S ≠ 0 ∧ m S ≠ ∞ ∧ m T ≤ L * m S ∧
            (∀ u ∈ S, ∃ v : U, u.val * g i * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ T) ∧
            ∀ u ∈ S, ∀ v ∈ T, u.val * g i * v.val⁻¹ ∈ D i ∧
              dist y (q (u.val * g i * v.val⁻¹)) ≤ ε :=
  Iff.rfl

end Limits

variable {X Y : Type*} [MetricSpace Y] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G]
  [ContinuousSMul G X] {U : Subgroup G} [MeasurableSpace U] [BorelSpace U]
  [SecondCountableTopology U] {m : Measure U} [m.IsMulRightInvariant]
  {μ : Measure X} [IsFiniteMeasure μ] {Q : Set X} {F : Set (Set U)}
  {g : ℕ → G} {q : G → Y} {y : Y} {a : ℕ → X} {x : X}

/-- Suppose the coordinate map `q` is continuous. Suppose `a i` and `g i • a i` tend
to `x` and frequently lie together in a set with uniform returns. Then a shearing
limit `y` is the image under `q` of an element that normalizes `U` and preserves
the component measure at `x`. -/
theorem IsShearingLimit.exists_mem_smulStabilizer (hs : U.IsShearingLimit m F g q y)
    (hQ : U.HasUniformReturns μ m F Q) (hq : Continuous q)
    (ha : Tendsto a atTop (𝓝 x)) (ht : Tendsto (fun i ↦ g i • a i) atTop (𝓝 x))
    (hp : ∃ᶠ i in atTop, a i ∈ Q ∧ g i • a i ∈ Q) :
    ∃ b ∈ Subgroup.normalizer (U : Set G), b ∈ (actionComponentKernel U μ x).smulStabilizer G ∧
      q b = y := by
  obtain ⟨B, W, D, hb, h1, hw, hn, he⟩ := isShearingLimit_iff.mp hs
  obtain ⟨C, hc, hqc, hv⟩ := hasUniformReturns_iff.mp hQ
  have := hb.locallyCompactSpace_of_mem_nhds_of_group h1
  -- One averaging set contains a right translate of B and has finite positive measure.
  have : m.inv.IsHaarMeasure := by
    obtain ⟨L, hl, hL⟩ := he 1 zero_lt_one
    obtain ⟨i, T, _, _, S, _, hs0, hs', hratio, hmoves, _⟩ := hL.exists
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hs0
    obtain ⟨v, _, hv⟩ := hmoves u hu
    have hle : m B ≤ m ((· * v) ⁻¹' T) := measure_mono fun w h ↦ hv w h
    rw [measure_preimage_mul_right] at hle
    have hfin := (hle.trans hratio).trans_lt (ENNReal.mul_lt_top hl.lt_top hs'.lt_top)
    have hm : m ≠ 0 := fun h ↦ hs0 (by simp [h])
    obtain ⟨A, hA, ha⟩ := m.exists_isCompact_measure_ne_zero hm
    have : m.inv.IsOpenPosMeasure :=
      isOpenPosMeasure_of_mulLeftInvariant_of_compact _ hA.inv (by simpa using ha)
    have hB := inv_mem_nhds_one U h1
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior m.inv B⁻¹ hb.inv
      ⟨1, mem_interior_iff_mem_nhds.mpr hB⟩ (m.inv.measure_pos_of_mem_nhds hB).ne'
      (by simpa using hfin.ne)
  have : IsFiniteMeasureOnCompacts m := by
    simpa only [Measure.inv_inv] using (inferInstance : IsFiniteMeasureOnCompacts m.inv.inv)
  have : m.IsOpenPosMeasure := by
    simpa only [Measure.inv_inv] using (inferInstance : m.inv.inv.IsOpenPosMeasure)
  obtain ⟨K, hk, hpair⟩ := exists_displacement_pairs m hw hb h1
  have hU := U.isClosed_of_weaklyLocallyCompactSpace
  suffices hh : ∃ b ∈ K, b ∈ Subgroup.normalizer (U : Set G) ∧
      b ∈ (actionComponentKernel U μ x).smulStabilizer G ∧ q b = y by
    obtain ⟨b, _, hb⟩ := hh
    exact ⟨b, hb⟩
  apply hc.exists_mem_smulStabilizer_of_frequently_componentMatched hU hk hq.continuousOn ha ht hn
  intro ε hε
  obtain ⟨L, hl, hL⟩ := he ε hε
  obtain ⟨r, hr, hr'⟩ := hpair L hl
  obtain ⟨V, hV, hret⟩ := hv r hr
  refine ⟨V, hV, (hp.and_eventually hL).mono ?_⟩
  rintro i ⟨hi, T, hT, htm, S, hsf, hs0, hs', hratio, hmoves, hd⟩
  obtain ⟨u, hu, v, hv, hu', hv', hk⟩ := hr' (g i) S T _ _ htm
    hs0 hs' hratio (hret _ hi.2 T hT) (hret _ hi.1 T hT) hmoves
  obtain ⟨hD, hdist⟩ := hd u hu v hv
  refine ⟨_, hk, hD, hc.componentMatched_of_smul_mem_smul (hqc hi.1) (hqc hi.2)
    (r := v) (s := u) ?_ ?_ ?_, hdist⟩
  · exact by_contra fun hh ↦ hv' ⟨hv, hh⟩
  · exact by_contra fun hh ↦ hu' ⟨hsf hu, hh⟩
  · simp [Subgroup.smul_def, mul_smul]

end Subgroup
