/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.LeftInvariant
public import TauCeti.Topology.Algebra.Group.Generation.Flows
import TauCeti.Dynamics.Ergodic.Conservative
public import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet.Return
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Compactness.Lindelof

/-!
# The right symmetries of a minimal support

For an essential lift `m` in a minimal algebraic support, right translation
by each element of the conjugate subgroup `m⁻¹ U m` preserves the support
when the generating flows have polynomial translates.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open Subgroup TauCeti MeasureTheory Set MulAction Filter
open scoped Topology

namespace TauCeti.IsMinimalAlgebraicSupport

/-- Suppose the stabilizer of `x` is discrete and `T` is quasi-measure-preserving.
For almost every `z`, right translation between two lifts of `T z` in the
minimal support preserves that support. -/
theorem ae_mul_inv_mul_mem_of_quasiMeasurePreserving {R G X Y ι : Type*}
    [CommSemiring R] [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace X] [MeasurableSpace Y] [MulAction G X] {ν : Measure X} {μ : Measure Y}
    {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → R} {M : Set G}
    (hM : IsMinimalAlgebraicSupport c x ν M) (ha : HasAlgebraicTranslates c)
    {T : Y → X} (ht : QuasiMeasurePreserving T μ ν) :
    ∀ᵐ z ∂μ, ∀ a ∈ M, a • x = T z → ∀ b ∈ M, b • x = T z →
      ∀ y ∈ M, y * (a⁻¹ * b) ∈ M := by
  have : Countable (stabilizer G x) := countable_of_Lindelof_of_discrete
  exact ht.ae (hM.ae_mul_inv_mul_mem ha)

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : IsMinimalAlgebraicSupport c x ν M) (ha : HasAlgebraicTranslates c) (hc : Continuous c)
  {U : Subgroup G} [SMulInvariantMeasure U X ν]

include hM ha hc

/-- The conjugate of each generating flow at any essential lift is a
right symmetry of the minimal set. -/
private theorem mul_inv_mul_flow_mul_mem [ConnectedSpace U] (u : AddChar ℝ G)
    (hp : HasPolynomialTranslates c u)
    (hu : ∀ t, u t ∈ U) {m : G} (he : m ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    {y : G} (hy : y ∈ M) (s : ℝ) : y * m⁻¹ * u s * m ∈ M := by
  let π : G → X := fun g ↦ g • x
  let T : X → X := (u 1 • ·)
  have ht : MeasurePreserving T ν ν := by
    simpa only [T, Subgroup.smul_def] using measurePreserving_smul (⟨_, hu 1⟩ : U) ν
  have hit (n : ℕ) (z : X) : T^[n] z = u n • z := by
    simp only [T, smul_iterate, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have hπ : Continuous π := continuous_id.smul continuous_const
  have hclosed := hM.algebraic.isClosed hc
  have hr := Conservative.ae_exists_lift_return (π := π) (M := M)
    (fun _ hV ↦ (hπ.measurableSet_image_of_isLocallyClosed
      (hclosed.isLocallyClosed.inter hV.isLocallyClosed)).nullMeasurableSet)
    ht.conservative
  have hg := ae_all_iff.mpr fun n : ℕ ↦
    hM.ae_mul_inv_mul_mem_of_quasiMeasurePreserving ha (ht.iterate n).quasiMeasurePreserving
  apply mem_of_ae_of_mem_essentialLifts π ν M
    (S := {b | y * b⁻¹ * u s * b ∈ M}) (hclosed.preimage (by fun_prop)) _ he
  filter_upwards [hr, hg] with z hz hgood a haM haz
  obtain ⟨n, b, hn, hb, hmem⟩ := hz a haM haz
  have haz : a • x = z := haz
  let γ (i : ℕ) := (u (n i) * a)⁻¹ * b i
  have hγ (i : ℕ) (w : G) (hw : w ∈ M) : w * (γ i)⁻¹ ∈ M := by
    have hua := hM.mul_mem_of_mem_subgroup ha hc (hu (n i)) haM
    have heq : (u (n i) * a) • x = T^[n i] z := by rw [hit, mul_smul, haz]
    simpa only [γ, mul_inv_rev, inv_inv] using
      hgood (n i) (b i) (hmem i).1 (hmem i).2 _ hua heq w hw
  apply hM.algebraic.mul_mem_of_return (u := u) hc hp
    (tendsto_natCast_atTop_atTop.comp hn) hγ _ hy
  simpa only [γ, Function.comp_apply, mul_inv_cancel_left] using hb

/-- Right invariance under the conjugate of the full generated subgroup. -/
theorem mul_inv_mul_mul_mem {P : G → Prop} (hU : GeneratedByFlows U P)
    (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) → (∀ t, P (u t)) → HasPolynomialTranslates c u)
    {m : G} (he : m ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    {y : G} (hy : y ∈ M) {g : G} (hg : g ∈ U) : y * m⁻¹ * g * m ∈ M := by
  have := hU.connectedSpace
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
    let ψ : AddChar ℝ G := ⟨u, h0, hm⟩
    have hu' {w : G} (hw : w ∈ M) := hM.mul_inv_mul_flow_mul_mem ha hc ψ
      (hp u hcu h0 hm (fun r ↦ (hu r).2)) (fun r ↦ (hu r).1) he hw
    constructor
    · exact fun hz ↦ hu' hz t
    · intro hz
      have hzt := hu' hz (-t)
      rw [ψ.map_neg_eq_inv] at hzt
      simpa [mul_assoc, ψ] using hzt
  exact (hle hg y).mp hy

end TauCeti.IsMinimalAlgebraicSupport
