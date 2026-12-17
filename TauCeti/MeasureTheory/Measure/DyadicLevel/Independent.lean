/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.DyadicLevel
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.MeasureTheory.Measure.Partition
import TauCeti.Order.Disjoint
import TauCeti.Probability.Independence.Halving

/-!
# Independent refinements of dyadic levels

The join of two independent dyadic algebras is dyadic: its cells are the intersections
of their cells. On an atomless probability space, a dyadic algebra admits independent
uniform labels of any prescribed binary length. Joining their algebra to any earlier
dyadic level inserts additional fair splits without revealing information about the
original terminal algebra. This permits idle generations in a binary martingale.
The independent information is supplied by
`ProbabilityTheory.exists_indep_comap_forall_noAtoms_trim`; Sierpiński's partition
theorem then gives any prescribed finite number of equal-mass labels.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.6.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {a b m : MeasurableSpace Ω} {μ : Measure Ω}

/-- Over a cover `Q`, the pieces `D i ∩ Q j` with `i ∈ I` make up `⋃ i ∈ I, D i`. -/
private theorem biUnion_preimage_fst_inter {ι κ : Type*} (D : ι → Set Ω) {Q : κ → Set Ω}
    (hQ : ⋃ j, Q j = univ) (I : Set ι) :
    ⋃ p ∈ Prod.fst ⁻¹' I, D p.1 ∩ Q p.2 = ⋃ i ∈ I, D i := by
  have hQ' (ω) : ∃ j, ω ∈ Q j := mem_iUnion.mp (hQ.symm ▸ mem_univ ω)
  simp [Set.ext_iff, hQ', and_comm]

/-- Over a cover `D`, the pieces `D i ∩ Q j` with `j ∈ I` make up `⋃ j ∈ I, Q j`. -/
private theorem biUnion_preimage_snd_inter {ι κ : Type*} {D : ι → Set Ω} (Q : κ → Set Ω)
    (hD : ⋃ i, D i = univ) (I : Set κ) :
    ⋃ p ∈ Prod.snd ⁻¹' I, D p.1 ∩ Q p.2 = ⋃ j ∈ I, Q j := by
  rw [← biUnion_preimage_fst_inter Q hD I]
  simp [Set.ext_iff, and_comm]

/-- The join of independent dyadic algebras is dyadic. -/
theorem DyadicLevel.sup (ha : DyadicLevel μ a) (hb : DyadicLevel μ b)
    (hind : Indep a b μ) : DyadicLevel μ (a ⊔ b) := by
  obtain ⟨k, D, hD, hDd, hDc, hDa⟩ := dyadicLevel_iff.mp ha
  obtain ⟨l, Q, hQ, hQd, hQc, hQa⟩ := dyadicLevel_iff.mp hb
  let P : Fin (2 ^ k) × Fin (2 ^ l) → Set Ω := fun i ↦ D i.1 ∩ Q i.2
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    by_cases h : i.1 = j.1
    · exact (hQd (fun h' ↦ hij (Prod.ext h h'))).mono inter_subset_right inter_subset_right
    · exact (hDd h).mono inter_subset_left inter_subset_left
  have hPc : ⋃ i, P i = univ := by
    rw [iUnion_prod']
    simp only [P, ← inter_iUnion, hQc, inter_univ, hDc]
  let H := cellAlgebra (a ⊔ b) μ P hPd hPc
  have haH : a ≤ H := fun A hA ↦ by
    obtain ⟨I, hI⟩ := hDa A hA
    exact measurableSet_cellAlgebra_iff.mpr ⟨(le_sup_left : a ≤ a ⊔ b) _ hA, Prod.fst ⁻¹' I,
      (biUnion_preimage_fst_inter D hQc I).symm ▸ hI⟩
  have hbH : b ≤ H := fun A hA ↦ by
    obtain ⟨I, hI⟩ := hQa A hA
    exact measurableSet_cellAlgebra_iff.mpr ⟨(le_sup_right : b ≤ a ⊔ b) _ hA, Prod.snd ⁻¹' I,
      (biUnion_preimage_snd_inter Q hDc I).symm ▸ hI⟩
  refine DyadicLevel.of_fintype (ι := Fin (2 ^ k) × Fin (2 ^ l)) (D := P)
    (k := k + l) (by simp [pow_add])
    (fun i ↦ ⟨((le_sup_left : a ≤ a ⊔ b) _ (hD i.1).1).inter
      ((le_sup_right : b ≤ a ⊔ b) _ (hQ i.2).1), ?_⟩)
    hPd hPc (fun A hA ↦ (measurableSet_cellAlgebra_iff.mp ((sup_le haH hbH) A hA)).2)
  rw [(Indep_iff _ _ μ).mp hind _ _ (hD i.1).1 (hQ i.2).1, (hD i.1).2,
    (hQ i.2).2, pow_add]

/-- A dyadic algebra on an atomless space admits an independent atomless subalgebra.
The independence includes the null sets of the original algebra. -/
theorem DyadicLevel.exists_indep_noAtoms_trim [NoAtoms μ] (ha : DyadicLevel μ a)
    (ham : a ≤ m) :
    ∃ H : MeasurableSpace Ω, ∃ hHm : H ≤ m, Indep a H μ ∧ NoAtoms (μ.trim hHm) := by
  classical
  have : IsProbabilityMeasure μ := DyadicLevel.isProbabilityMeasure ham ha
  obtain ⟨k, D, hD, hDd, hDc, hDa⟩ := dyadicLevel_iff.mp ha
  obtain ⟨idx, hpre⟩ := hDd.exists_preimage_singleton_eq hDc
  obtain ⟨H, hHm, hind, hno⟩ := exists_indep_comap_forall_noAtoms_trim
    (μ := μ) (fun i ↦ hpre i ▸ ham _ (hD i).1)
  have haH : Indep a H μ := by
    apply (Indep_iff _ _ μ).mpr
    intro A B hA hB
    obtain ⟨I, hI⟩ := hDa A hA
    have heq : A =ᵐ[μ] idx ⁻¹' I := by
      rw [← biUnion_preimage_singleton idx I]
      simpa only [hpre] using hI
    rw [measure_congr (heq.inter EventuallyEqSet.rfl), measure_congr heq]
    exact (Indep_iff _ _ μ).mp hind _ _ ⟨I, trivial, rfl⟩ hB
  exact ⟨H, hHm, haH, hno H hHm le_rfl⟩

/-- On an atomless space, a dyadic algebra has an independent uniform label of any
prescribed binary length. The join with the label algebra is again dyadic.

Independence is from the whole original algebra, including its extra null sets,
so the same label can be adjoined to every earlier level of a finite filtration. -/
theorem DyadicLevel.exists_indep_uniform [NoAtoms μ] (ha : DyadicLevel μ a)
    (ham : a ≤ m) (r : ℕ) :
    ∃ ξ : Ω → Fin (2 ^ r), Measurable ξ ∧
      (∀ i, μ (ξ ⁻¹' {i}) = 2⁻¹ ^ r) ∧
      Indep a (MeasurableSpace.comap ξ ⊤) μ ∧
      DyadicLevel μ (a ⊔ MeasurableSpace.comap ξ ⊤) := by
  classical
  have : IsProbabilityMeasure μ := DyadicLevel.isProbabilityMeasure ham ha
  obtain ⟨H, hHm, haH, hno⟩ := ha.exists_indep_noAtoms_trim ham
  have : NoAtoms (μ.trim hHm) := hno
  have hHmass : (μ.trim hHm) univ = 1 := by
    rw [trim_measurableSet_eq hHm MeasurableSet.univ, measure_univ]
  obtain ⟨Q, hQm, hQd, hQc, hQμ⟩ := NoAtoms.exists_partition_measure_eq_div
    (μ := μ.trim hHm) MeasurableSet.univ (measure_ne_top _ _) (2 ^ r)
  obtain ⟨ξ, hξpre⟩ := hQd.exists_preimage_singleton_eq hQc
  have hξm : Measurable[H] ξ := measurable_to_countable' fun i ↦ hξpre i ▸ hQm i
  have hξμ (i) : μ (ξ ⁻¹' {i}) = 2⁻¹ ^ r := by
    rw [hξpre, ← trim_measurableSet_eq hHm (hQm i), hQμ]
    simp [hHmass, ENNReal.inv_pow]
  have hξi : Indep a (MeasurableSpace.comap ξ ⊤) μ :=
    indep_of_indep_of_le_right haH hξm.comap_le
  exact ⟨ξ, hξm.mono hHm le_rfl, hξμ, hξi, ha.sup (dyadicLevel_comap (by simp) hξμ) hξi⟩

/-- An atomless space allows a genuinely larger dyadic algebra to be obtained by
adjoining independent information. Conditioning observables of `a` on an earlier
algebra enlarged by `H` therefore leaves their conditional means unchanged. -/
theorem DyadicLevel.exists_strict_indep_refinement [NoAtoms μ] (ha : DyadicLevel μ a)
    (ham : a ≤ m) :
    ∃ H : MeasurableSpace Ω, H ≤ m ∧ Indep a H μ ∧ a < a ⊔ H ∧
      DyadicLevel μ (a ⊔ H) := by
  have : IsProbabilityMeasure μ := DyadicLevel.isProbabilityMeasure ham ha
  obtain ⟨ξ, hξm, hξμ, hind, hdy⟩ := ha.exists_indep_uniform ham 1
  refine ⟨MeasurableSpace.comap ξ ⊤, hξm.comap_le, hind, ?_, hdy⟩
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hle : MeasurableSpace.comap ξ ⊤ ≤ a := heq ▸ le_sup_right
  have hself := indep_of_indep_of_le_left hind hle
  have h01 := measure_eq_zero_or_one_of_indep_self hself
    (t := ξ ⁻¹' {0}) ⟨{0}, trivial, rfl⟩
  rcases h01 with h | h <;> simp [hξμ] at h

end TauCeti
