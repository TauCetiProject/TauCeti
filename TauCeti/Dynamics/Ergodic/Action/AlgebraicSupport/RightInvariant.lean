/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.LeftInvariant
public import TauCeti.Topology.Algebra.Group.Generation.Flows
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# The right symmetries of a minimal support

The polynomial recurrence argument applies at almost every lift.
Continuity extends the resulting right symmetries to all essential lifts.
The generation hypothesis then extends the conclusion to the whole group.
-/

public section

open Subgroup TauCeti MeasureTheory Set MulAction Filter
open scoped Topology

namespace MvPolynomial.MinimalSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : MinimalSupport c x ν M) (ha : HasAlgebraicTranslates c) (hc : Continuous c)
  {U : Subgroup G} [ConnectedSpace U] [SMulInvariantMeasure U X ν]

include hM ha hc

/-- The conjugate of each generating flow at any essential lift is a
right symmetry of the minimal set. -/
theorem mul_flow_mem {u : ℝ → G} (hp : HasPolynomialTranslates c u)
    (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hu : ∀ t, u t ∈ U) {m : G} (he : m ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    {y : G} (hy : y ∈ M) (s : ℝ) : y * m⁻¹ * u s * m ∈ M := by
  let π : G → X := fun g ↦ g • x
  let T : X → X := (u 1 • ·)
  have ht : MeasurePreserving T ν ν := measurePreserving_smul (⟨_, hu 1⟩ : U) ν
  have hit (n : ℕ) (z : X) : T^[n] z = u n • z := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm, hm, mul_smul]
  have hπ : Continuous π := continuous_id.smul continuous_const
  have hclosed := hM.algebraic.isClosed hc
  have hr := Conservative.ae_exists_lift_return (π := π) (M := M)
    (fun _ hV ↦ (hπ.measurableSet_image_inter_open hclosed hV).nullMeasurableSet)
    ht.conservative
  have : SecondCountableTopology (stabilizer G x) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G x : Set G))
  have : Countable (stabilizer G x) := countable_of_Lindelof_of_discrete
  have hg := ae_all_iff.mpr fun n : ℕ ↦
    (ht.iterate n).quasiMeasurePreserving.ae (hM.ae_mul_right ha)
  apply mem_of_ae_of_mem_essentialLifts π ν M
    (S := {b | y * b⁻¹ * u s * b ∈ M}) (hclosed.preimage (by fun_prop)) _ he
  filter_upwards [hr, hg] with z hz hgood a haM haz
  obtain ⟨n, b, hn, hb, hmem⟩ := hz a haM haz
  change a • x = z at haz
  let γ (i : ℕ) := (u (n i) * a)⁻¹ * b i
  have hγ (i : ℕ) (w : G) (hw : w ∈ M) : w * (γ i)⁻¹ ∈ M := by
    have hua := hM.mul_mem ha hc U (hu (n i)) haM
    have heq : (u (n i) * a) • x = T^[n i] z := by rw [hit, mul_smul, haz]
    simpa [γ] using hgood (n i) (b i) (hmem i).1 (hmem i).2 _ hua heq w hw
  apply hM.algebraic.mul_mem_of_return hc hp hm
    (tendsto_natCast_atTop_atTop.comp hn) hγ _ hy
  simpa only [γ, Function.comp_apply, mul_inv_cancel_left] using hb

/-- Right invariance under the conjugate of the full generated subgroup. -/
theorem mul_group_mem {P : G → Prop} (hU : GeneratedByFlows U P)
    (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) → (∀ t, P (u t)) → HasPolynomialTranslates c u)
    {m : G} (he : m ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    {y : G} (hy : y ∈ M) {g : G} (hg : g ∈ U) : y * m⁻¹ * g * m ∈ M := by
  let H : Subgroup G :=
    { carrier := {b | ∀ z, z ∈ M ↔ z * m⁻¹ * b * m ∈ M}
      one_mem' := by simp
      mul_mem' := by
        intro a b h₁ h₂ z
        exact (h₁ z).trans (by simpa [mul_assoc] using h₂ (z * m⁻¹ * a * m))
      inv_mem' := by
        intro a h z
        simpa [mul_assoc] using (h (z * m⁻¹ * a⁻¹ * m)).symm }
  have hle : U ≤ H := by
    apply hU.le
    intro u hcu h0 hm hu t z
    have hu' {w : G} (hw : w ∈ M) := hM.mul_flow_mem ha hc
      (hp u hcu h0 hm (fun r ↦ (hu r).2)) h0 hm (fun r ↦ (hu r).1) he hw
    constructor
    · exact fun hz ↦ hu' hz t
    · intro hz
      have hinv : u (-t) = (u t)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])
      simpa [mul_assoc, hinv] using hu' hz (-t)
  exact (hle hg y).mp hy

end MvPolynomial.MinimalSupport
