/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Setoid.Partition
public import TauCeti.Order.Setoid.Partition.Split

/-!
# Averages over the parts of a finite partition

For a finite family of sets `P` and a function `h`, `TauCeti.partitionAverage μ P h` is the sum
over `A ∈ P` of the indicator of `A` with value the average of `h` over `A`. When the members of
`P` are pairwise disjoint it equals, on each part, the average of `h` over that part, and it has
the same integral as `h` over every measurable part of finite measure. For a finite measurable
partition and a finite measure, a function that is constant on the parts and has the same
integrals as `h` over them agrees almost everywhere with the partition average of `h`. Splitting
one part `S` of a partition (`TauCeti.IsSplit`) leaves the partition average unchanged outside `S`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {P : Finset (Set Ω)}

/-- The function equal on each member `A` of `P` to the average of `h` over `A`, summed over the
members containing the point. -/
def partitionAverage (μ : Measure Ω) (P : Finset (Set Ω)) (h : Ω → E) (ω : Ω) : E :=
  ∑ A ∈ P, A.indicator (fun _ => ⨍ x in A, h x ∂μ) ω

/-- Unfolding of `TauCeti.partitionAverage`. -/
theorem partitionAverage_def (μ : Measure Ω) (P : Finset (Set Ω)) (h : Ω → E) (ω : Ω) :
    partitionAverage μ P h ω = ∑ A ∈ P, A.indicator (fun _ => ⨍ x in A, h x ∂μ) ω :=
  (rfl)

/-- On a member `A` of a pairwise disjoint finite family, the partition average of `h` is the
average of `h` over `A`. -/
theorem partitionAverage_eq_of_mem (hP : (P : Set (Set Ω)).PairwiseDisjoint id) {A : Set Ω}
    (hA : A ∈ P) {ω : Ω} (hω : ω ∈ A) (h : Ω → E) :
    partitionAverage μ P h ω = ⨍ x in A, h x ∂μ := by
  rw [partitionAverage_def,
    Finset.sum_eq_single (f := fun B => B.indicator (fun _ => ⨍ x in B, h x ∂μ) ω) A
    (fun B hB hBA => indicator_of_notMem (fun hωB => disjoint_left.1 (hP hB hA hBA) hωB hω) _)
    (fun hA' => absurd hA hA'), indicator_of_mem hω]

/-- Over a measurable member `A` of finite measure of a pairwise disjoint finite family, the
partition average of `h` has the same integral as `h`. -/
theorem setIntegral_partitionAverage [CompleteSpace E]
    (hP : (P : Set (Set Ω)).PairwiseDisjoint id) {A : Set Ω} (hA : A ∈ P) (hAm : MeasurableSet A)
    (hμA : μ A ≠ ⊤) (h : Ω → E) :
    ∫ x in A, partitionAverage μ P h x ∂μ = ∫ x in A, h x ∂μ := by
  rw [setIntegral_congr_fun hAm (fun x hx => partitionAverage_eq_of_mem hP hA hx h),
    setIntegral_const, measure_smul_setAverage _ hμA]

/-- For a finite partition into measurable sets and a finite measure, a function `g` that is
constant on every part and has the same integral as `h` over each part agrees almost everywhere
with the partition average of `h`. -/
theorem partitionAverage_ae_eq [IsFiniteMeasure μ] [CompleteSpace E]
    (hP : Setoid.IsPartition (P : Set (Set Ω))) (hPm : ∀ A ∈ P, MeasurableSet A) {h g : Ω → E}
    (hg : ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, g x = g y)
    (hint : ∀ A ∈ P, ∫ x in A, h x ∂μ = ∫ x in A, g x ∂μ) : partitionAverage μ P h =ᵐ[μ] g := by
  classical
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_)
    ((measure_biUnion_null_iff (P.filter fun A => μ A = 0).countable_toSet).2
      fun A hA => (Finset.mem_filter.1 hA).2))
  obtain ⟨A, ⟨hA, hωA⟩, -⟩ := hP.2 ω
  refine mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨hA, by_contra fun hμA => hω ?_⟩, hωA⟩
  have hμA' : μ.real A ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff]
  rw [partitionAverage_eq_of_mem hP.pairwiseDisjoint hA hωA, setAverage_eq, hint A hA,
    setIntegral_congr_fun (hPm A hA) (fun x hx => hg A hA x hx ω hωA), setIntegral_const,
    smul_smul, inv_mul_cancel₀ hμA', one_smul]

/-- Outside the part `S` split from the partition `P` to the pairwise disjoint family `P'`, the
partition averages over `P` and `P'` agree. -/
theorem partitionAverage_eq_of_isSplit {P' : Finset (Set Ω)} {S : Set Ω}
    (hP : Setoid.IsPartition (P : Set (Set Ω))) (hP' : (P' : Set (Set Ω)).PairwiseDisjoint id)
    (hs : IsSplit P P' S) {ω : Ω} (hω : ω ∉ S) (h : Ω → E) :
    partitionAverage μ P' h ω = partitionAverage μ P h ω := by
  obtain ⟨A, ⟨hA, hωA⟩, -⟩ := hP.2 ω
  have hAS : A ≠ S := fun h => hω (h ▸ hωA)
  rw [partitionAverage_eq_of_mem hP' (hs.mem_of_ne A hA hAS) hωA,
    partitionAverage_eq_of_mem hP.pairwiseDisjoint hA hωA]

end TauCeti
