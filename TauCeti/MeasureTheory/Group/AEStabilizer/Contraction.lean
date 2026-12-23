/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AEStabilizer
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup

/-!
# Double cosets of an event stabilizer

The stabilizer of a finite measure event up to a null set contains limits of double
cosets of elements that tend to the identity. In particular, it contains
both contraction subgroups of each of its elements.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)

open Set Filter MeasureTheory
open TauCeti.ContinuousAut (conj)
open scoped Topology symmDiff ENNReal

open TauCeti

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {A : Set X}

omit [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
private theorem measure_symmDiff_double_coset (hA : NullMeasurableSet A μ) {u v : G}
    (hu : u ∈ aestabilizer G μ A) (hv : v ∈ aestabilizer G μ A) (g : G) :
    μ ((((u * g * v) • ·) ⁻¹' A) ∆ A) = μ (((g • ·) ⁻¹' A) ∆ A) := by
  have hpre (x : G) (hx : x ∈ aestabilizer G μ A) : (x • ·) ⁻¹' A =ᵐ[μ] A :=
    inv_mem_aestabilizer_iff.mp (Subgroup.inv_mem _ hx)
  have hm := measurePreserving_smul (g * v) μ
  have h := hm.quasiMeasurePreserving.preimage_ae_eq (hpre u hu)
  rw [← (measurePreserving_smul v μ).measure_preimage
    ((hA.preimage (measurePreserving_smul g μ).quasiMeasurePreserving).symmDiff hA),
    preimage_symmDiff]
  have he (x y : G) : ((x * y) • ·) ⁻¹' A = (y • ·) ⁻¹' ((x • ·) ⁻¹' A) := by
    ext z
    simp only [mem_preimage, mul_smul]
  rw [mul_assoc, he, ← he g v]
  exact measure_congr (ae_eq_set_symmDiff h (hpre v hv).symm)

variable {ι : Type*} {l : Filter ι}

private theorem tendsto_symmDiff_preimage (hA : NullMeasurableSet A μ) (hf : μ A ≠ ∞)
    {g : ι → G} {b : G} (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ μ (((g i • ·) ⁻¹' A) ∆ ((b • ·) ⁻¹' A))) l (𝓝 0) := by
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  exact tendsto_measure_symmDiff_preimage_nhds_zero ((F.continuous.tendsto b).comp hg)
    (.of_forall fun i ↦ measurePreserving_smul (g i) μ) (measurePreserving_smul b μ)
    hA hf

/-- A limit of displacements preserves the event when the left and right
corrections preserve it and the original elements tend to the identity. -/
theorem mem_aestabilizer_of_tendsto_mul_mul [l.NeBot] {g u v : ι → G} {b : G}
    (hA : NullMeasurableSet A μ) (hf : μ A ≠ ∞) (hg : Tendsto g l (𝓝 1))
    (hu : ∀ᶠ i in l, u i ∈ aestabilizer G μ A) (hv : ∀ᶠ i in l, v i ∈ aestabilizer G μ A)
    (ht : Tendsto (fun i ↦ u i * g i * v i) l (𝓝 b)) : b ∈ aestabilizer G μ A := by
  have h₁ := tendsto_symmDiff_preimage (μ := μ) hA hf ht
  have h₂ := tendsto_symmDiff_preimage (μ := μ) hA hf hg
  simp only [one_smul, show (fun x : X ↦ x) ⁻¹' A = A from rfl] at h₂
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  apply (Subgroup.inv_mem_iff _).mp
  rw [inv_mem_aestabilizer_iff, ← measure_symmDiff_eq_zero_iff]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hsum
  filter_upwards [hu, hv] with i hi hj
  rw [← measure_symmDiff_double_coset hA hi hj (g i),
    symmDiff_comm _ ((b • ·) ⁻¹' A)]
  exact measure_symmDiff_le _ _ _

/-- The Mautner phenomenon for a single event. If `s` preserves the event up to
a null set, then so does each element contracted by conjugation by `s`. -/
theorem contractingSubgroup_le_aestabilizer [IsTopologicalGroup G]
    (hA : NullMeasurableSet A μ) (hf : μ A ≠ ∞) {s : G}
    (hs : s ∈ aestabilizer G μ A) : contractingSubgroup (conj s) ≤ aestabilizer G μ A := by
  intro g hg
  have ht := mem_contractingSubgroup.mp hg
  simp only [ContinuousAut.iterate_conj] at ht
  have hp (n : ℕ) := (aestabilizer G μ A).pow_mem hs n
  refine mem_aestabilizer_of_tendsto_mul_mul (u := fun n ↦ (s ^ n)⁻¹) (v := fun n ↦ s ^ n)
    hA hf ht (.of_forall fun n ↦ Subgroup.inv_mem _ (hp n)) (.of_forall hp) ?_
  simpa [mul_assoc] using (tendsto_const_nhds (x := g) (f := atTop (α := ℕ)))

end MulAction
