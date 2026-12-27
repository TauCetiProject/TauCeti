/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Matched.Limit
import TauCeti.MeasureTheory.Group.Displacement
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Component symmetries from shearing limits

Consider two sequences of points `a i` and `g i • a i` with a common limit.
On a positive fraction of an averaging set, the displacements `u * g i * v⁻¹`
have coordinates close to a prescribed value. The group elements `u` and `v`
act on the second and first sequences, respectively.

Uniform returns let us choose both parameters so the translated points
give matched components. A compactness argument then gives the prescribed
value at an element that fixes the component measure of the common limit.
This is the measure step in the shearing argument. The averaging sets can
be powers of a neighborhood or images under iterates of an automorphism.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of
  unipotent groups over local fields on homogeneous spaces*, Invent. Math.
  116 (1994), Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

section Returns

variable {X : Type*} [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- The points of `Q` lie in one compact component domain `C`. For each positive
error bound, a compact family of translates of `C` contains all but that fraction
of each orbit segment from `Q` with parameter set in `F`. -/
def UniformReturns (U : Subgroup G) [MeasurableSpace U] (μ : Measure X) [IsFiniteMeasure μ]
    (m : Measure U) (F : Set (Set U)) (Q : Set X) : Prop :=
  ∃ C : Set X, IsComponentDomain U μ C ∧ Q ⊆ C ∧ ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set U,
    IsCompact V ∧ ∀ x ∈ Q, ∀ T ∈ F, m (T ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m T

theorem uniformReturns_iff {U : Subgroup G} [MeasurableSpace U] {μ : Measure X}
    [IsFiniteMeasure μ] {m : Measure U} {F : Set (Set U)} {Q : Set X} :
    UniformReturns U μ m F Q ↔
      ∃ C : Set X, IsComponentDomain U μ C ∧ Q ⊆ C ∧ ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set U,
        IsCompact V ∧ ∀ x ∈ Q, ∀ T ∈ F, m (T ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m T :=
  Iff.rfl

end Returns

section Limits

variable {Y : Type*} [Dist Y]

/-- For each precision, a positive fraction of an averaging set gives
displacements with coordinates near `y`. Each such `u` admits a correction `v`
with displacement in a fixed compact set `W` and with `B * {v}` inside the
averaging set. Every subsequential limit of allowed displacements normalizes `U`. -/
def ShearingLimit (U : Subgroup G) [MeasurableSpace U] (m : Measure U) (F : Set (Set U))
    (g : ℕ → G) (q : G → Y) (y : Y) : Prop :=
  ∃ (B : Set U) (W : Set G) (D : ℕ → Set G), IsCompact B ∧ B ∈ 𝓝 1 ∧ IsCompact W ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (f : ℕ → G) (b : G),
      (∀ᶠ i in atTop, f i ∈ D (φ i)) → Tendsto f atTop (𝓝 b) →
      b ∈ Subgroup.normalizer (U : Set G)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ i in atTop,
      ∃ T ∈ F, MeasurableSet T ∧ ∃ S ⊆ T, m S ≠ 0 ∧ m S ≠ ∞ ∧ m T ≤ L * m S ∧
        (∀ u ∈ S, ∃ v : U, u.val * g i * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ T) ∧
        ∀ u ∈ S, ∀ v ∈ T, u.val * g i * v.val⁻¹ ∈ D i ∧ dist y (q (u.val * g i * v.val⁻¹)) ≤ ε

theorem shearingLimit_iff {U : Subgroup G} [MeasurableSpace U] {m : Measure U}
    {F : Set (Set U)} {g : ℕ → G} {q : G → Y} {y : Y} :
    ShearingLimit U m F g q y ↔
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
  [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
  {μ : Measure X} [IsFiniteMeasure μ] {Q : Set X} {F : Set (Set U)}
  {g : ℕ → G} {q : G → Y} {y : Y} {a : ℕ → X} {x : X}

/-- Suppose that `a i` and `g i • a i` tend to `x` and frequently lie together in
a set of uniform returns. A shearing limit `y` is the image under `q` of an element
that normalizes `U` and preserves the component measure at `x`. -/
theorem ShearingLimit.exists_mem_smulStabilizer (hs : ShearingLimit U m F g q y)
    (hQ : UniformReturns U μ m F Q) (hq : Continuous q)
    (ha : Tendsto a atTop (𝓝 x)) (ht : Tendsto (fun i ↦ g i • a i) atTop (𝓝 x))
    (hp : ∃ᶠ i in atTop, a i ∈ Q ∧ g i • a i ∈ Q) :
    ∃ b ∈ Subgroup.normalizer (U : Set G), b ∈ (actionComponentKernel U μ x).smulStabilizer G ∧
      q b = y := by
  obtain ⟨B, W, D, hb, h1, hw, hn, he⟩ := shearingLimit_iff.mp hs
  obtain ⟨C, hc, hqc, hv⟩ := uniformReturns_iff.mp hQ
  obtain ⟨K, hk, hpair⟩ := exists_displacement_pairs m hw hb h1
  have := hb.locallyCompactSpace_of_mem_nhds_of_group h1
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

end TauCeti
