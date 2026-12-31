/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Representation

import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Connectivity
import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Switching

/-!
# The Simon–Lieb inequality for Ising spins

Let `J` be a ferromagnetic coupling on a finite set `V` of sites and `Λ ⊆ V`. The Simon–Lieb
inequality bounds the correlation of a site `o ∈ Λ` with a site `y ∉ Λ` by a sum over the pairs that
leave `Λ`,
`⟨σ_o σ_y⟩_V ≤ ∑_{u ∈ Λ, v ∉ Λ} ⟨σ_o σ_u⟩_Λ J_{uv} ⟨σ_v σ_y⟩_V`,
where the first correlation on the right is that of the model on `Λ` alone.

**Proof.** Multiply by `Z_∅(J) Z_∅(J_Λ)`, where `J_Λ` is the restriction of `J` to the pairs
inside `Λ`. The left side becomes a sum over a current `n₁` with sources `{o} ∆ {y}` and a current
`n₂` inside `Λ` without sources. A path from `o` to `y` in `n₁` leaves `Λ` through a pair `{u, v}`
after a path from `o` to `u` in the part of `n₁ + n₂` inside `Λ`. For a given `{u, v}`, one unit
of current on this pair is removed from `n₁`, at the cost of a factor `J_{uv}`. The switching
lemma with a restricted second current then turns the sum into `Z_{o,u}(J_Λ) Z_{v,y}(J)`.

## Main declarations

* `sourcePartitionFunction_mul_le_sum_boundary`: the inequality for the sums over currents.
* `integral_mul_gibbsMeasure_rademacherMeasure_le_sum_boundary`: the Simon–Lieb inequality.
* `integral_mul_gibbsMeasure_rademacherMeasure_le_sum_compl_singleton`: the case `Λ = {o}`, for
  `y ≠ o`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Lemma 5.7 and footnote 5.
* The proof is adapted from LML (https://github.com/anhhuyalex/LML at commit
  b7f89bbbaba0620760fb5964cbea4b02acacbdae, Apache 2.0), files
  `LeanMachineLearning/ForMathlib/Probability/Gibbs/RandomCurrent.lean` and
  `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingGraphInequalities.lean`.
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped ENNReal symmDiff

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ}

/-- For a set `S` of pairs, the sum of the weights of the currents `n₂` carried by `S`, without
sources, for which the part of `n₁ + n₂` on `S` admits a subcurrent with sources `B`. -/
private def switchedWeight (J : Sym2 V → ℝ) (S : Set (Sym2 V)) (B : Finset V) (n₁ : Current V) :
    ℝ≥0∞ :=
  open scoped Classical in
  ∑' n₂ : Current V, if sources n₂ = ∅ ∧
      (Subtype.val ⁻¹' S).indicator (n₁ + n₂) ∈ subcurrentEvent B then
    ENNReal.ofReal (currentWeight (S.indicator J) n₂) else 0

/-- The product `Z_A(J) Z_B(J|_S)` after switching the sources `B`. -/
private theorem ofReal_mul_ofReal_eq_tsum_switchedWeight (hJ : ∀ e : Edge V, 0 ≤ J e)
    (S : Set (Sym2 V)) (A B : Finset V) :
    ENNReal.ofReal (sourcePartitionFunction J A) *
        ENNReal.ofReal (sourcePartitionFunction (S.indicator J) B) =
      ∑' n₁ : Current V, if sources n₁ = A ∆ B then
        switchedWeight J S B n₁ * ENNReal.ofReal (currentWeight J n₁) else 0 := by
  classical
  have hK (e : Edge V) : 0 ≤ S.indicator J e := Set.indicator_apply_nonneg fun _ ↦ hJ e
  have hsw := switching_lemma_indicator S (fun e _ ↦ hJ e) A B 1
  simp only [Pi.one_apply, one_mul] at hsw
  rw [ofReal_sourcePartitionFunction_mul_ofReal hJ hK, hsw]
  refine tsum_congr fun n₁ ↦ ?_
  split_ifs with h
  · rw [switchedWeight, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n₂ ↦ ?_
    simp only [h, true_and, ite_mul, zero_mul]
    congr 1
    exact mul_comm _ _
  · simp [h]

/-- The combinatorial step: a current `n₁` with sources `{o} ∆ {y}` leaves `Λ` through some pair
`{u, v}` that carries current, and its part inside `Λ` joins `o` to `u`. So, for every second
current `n₂`, the part of `n₁ + n₂` inside `Λ` admits a subcurrent with sources `{o} ∆ {u}`. -/
private theorem switchedWeight_empty_le {Λ : Finset V} {o y : V} (ho : o ∈ Λ) (hy : y ∉ Λ)
    {n₁ : Current V} (h₁ : sources n₁ = {o} ∆ {y}) :
    switchedWeight J (Λ : Set V).sym2 ∅ n₁ ≤ ∑ u ∈ Λ, ∑ v ∈ Λᶜ,
      open scoped Classical in
      if ∃ h : ¬ s(u, v).IsDiag, n₁ ⟨s(u, v), h⟩ ≠ 0 then
        switchedWeight J (Λ : Set V).sym2 ({o} ∆ {u}) n₁ else 0 := by
  classical
  obtain ⟨u, hu, v, hv, huv, hne, hou⟩ :=
    exists_boundary_edge_of_reachable (Λ := (Λ : Set V)) ho hy (reachable_of_sources_eq h₁)
  have hmem (n₂ : Current V) : (Subtype.val ⁻¹' (Λ : Set V).sym2).indicator (n₁ + n₂) ∈
      subcurrentEvent ({o} ∆ {u}) :=
    isUpperSet_subcurrentEvent _ (Set.indicator_mono le_self_add)
      (mem_subcurrentEvent_symmDiff_iff.2 hou)
  calc switchedWeight J (Λ : Set V).sym2 ∅ n₁
      ≤ switchedWeight J (Λ : Set V).sym2 ({o} ∆ {u}) n₁ := by
        simp only [switchedWeight, hmem, and_true]
        refine tsum_le_tsum fun n₂ ↦ ?_
        split_ifs with h h'
        exacts [le_rfl, absurd h.1 h', zero_le, le_rfl]
    _ = if ∃ h : ¬ s(u, v).IsDiag, n₁ ⟨s(u, v), h⟩ ≠ 0 then
          switchedWeight J (Λ : Set V).sym2 ({o} ∆ {u}) n₁ else 0 := (ite_eq_left ⟨huv, hne⟩).symm
    _ ≤ _ := (single_le_sum (fun _ _ ↦ zero_le) (mem_compl.2 hv)).trans
        (single_le_sum (f := fun u ↦ ∑ v ∈ Λᶜ, if ∃ h : ¬ s(u, v).IsDiag, n₁ ⟨s(u, v), h⟩ ≠ 0 then
          switchedWeight J (Λ : Set V).sym2 ({o} ∆ {u}) n₁ else 0) (fun _ _ ↦ zero_le) hu)

/-- The terms with a given pair `{u, v}` outside `S`: they sum to at most
`Z_{o,u}(J_S) J_{uv} Z_{v,y}(J)`, where `J_S` is the restriction of `J` to `S`. One unit of current
on `{u, v}` is removed, and the switching lemma is applied backwards. -/
private theorem tsum_boundary_le (hJ : ∀ e : Edge V, 0 ≤ J e) {S : Set (Sym2 V)} (o y : V) {u v : V}
    (hS : s(u, v) ∉ S) (huv : ¬ s(u, v).IsDiag) :
    ∑' n₁ : Current V, (if sources n₁ = {o} ∆ {y} ∧ n₁ ⟨s(u, v), huv⟩ ≠ 0 then
        switchedWeight J S ({o} ∆ {u}) n₁ * ENNReal.ofReal (currentWeight J n₁) else 0) ≤
      ENNReal.ofReal (sourcePartitionFunction (S.indicator J) ({o} ∆ {u}) *
        J s(u, v) * sourcePartitionFunction J ({v} ∆ {y})) := by
  classical
  set e : Edge V := ⟨s(u, v), huv⟩ with he
  have hG (n₁ : Current V) : switchedWeight J S ({o} ∆ {u}) (n₁ + Pi.single e 1) =
      switchedWeight J S ({o} ∆ {u}) n₁ := by
    have hr (n₂ : Current V) : (Subtype.val ⁻¹' S).indicator (n₁ + Pi.single e 1 + n₂) =
        (Subtype.val ⁻¹' S).indicator (n₁ + n₂) := by
      ext e'
      by_cases he' : e' = e
      · simp [he', he, hS]
      · simp [Set.indicator, he']
    simp only [switchedWeight, hr]
  have hAB : ({o} ∆ {y}) ∆ sources (Pi.single e 1) = ({v} ∆ {y} : Finset V) ∆ ({o} ∆ {u}) := by
    have huv' : u ≠ v := by simpa using huv
    rw [he, sources_single]
    ext a
    simp only [mem_symmDiff, mem_insert, mem_singleton]
    grind
  refine (tsum_mul_ofReal_currentWeight_ne_zero_le (hJ e) _ fun n ↦ (hG n).le).trans_eq ?_
  rw [hAB, ← ofReal_mul_ofReal_eq_tsum_switchedWeight hJ,
    ← ENNReal.ofReal_mul (sourcePartitionFunction_nonneg hJ _), ← ENNReal.ofReal_mul (hJ e)]
  congr 1
  ring

/-- **The Simon–Lieb inequality for sums over currents.** Let `Λ` be a set of sites with `o ∈ Λ` and
`y ∉ Λ`. For a ferromagnetic coupling `J` with restriction `J_Λ` to the pairs inside `Λ`,
`Z_{o,y}(J) Z_∅(J_Λ) ≤ ∑_{u ∈ Λ, v ∉ Λ} Z_{o,u}(J_Λ) J_{uv} Z_{v,y}(J)`. The sources are written as
symmetric differences, so that they are empty if the two sites agree. -/
theorem sourcePartitionFunction_mul_le_sum_boundary (hJ : ∀ e : Edge V, 0 ≤ J e) {Λ : Finset V}
    {o y : V} (ho : o ∈ Λ) (hy : y ∉ Λ) :
    sourcePartitionFunction J ({o} ∆ {y}) *
        sourcePartitionFunction ((Λ : Set V).sym2.indicator J) ∅ ≤
      ∑ u ∈ Λ, ∑ v ∈ Λᶜ, sourcePartitionFunction ((Λ : Set V).sym2.indicator J) ({o} ∆ {u}) *
        J s(u, v) * sourcePartitionFunction J ({v} ∆ {y}) := by
  classical
  set S : Set (Sym2 V) := (Λ : Set V).sym2 with hS
  have hJ₀ := sourcePartitionFunction_nonneg hJ
  have hK₀ := sourcePartitionFunction_nonneg (J := S.indicator J) fun e ↦
    Set.indicator_apply_nonneg fun _ ↦ hJ e
  have hne {u v : V} (hu : u ∈ Λ) (hv : v ∈ Λᶜ) : ¬ s(u, v).IsDiag := by
    simpa using ne_of_mem_of_not_mem hu (mem_compl.1 hv)
  have hnn (u : V) (hu : u ∈ Λ) (v : V) (hv : v ∈ Λᶜ) :
      0 ≤ sourcePartitionFunction (S.indicator J) ({o} ∆ {u}) * J s(u, v) *
        sourcePartitionFunction J ({v} ∆ {y}) :=
    mul_nonneg (mul_nonneg (hK₀ _) (hJ ⟨_, hne hu hv⟩)) (hJ₀ _)
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun u hu ↦ sum_nonneg (hnn u hu)),
    ENNReal.ofReal_mul (hJ₀ _), ofReal_mul_ofReal_eq_tsum_switchedWeight hJ,
    ENNReal.ofReal_sum_of_nonneg fun u hu ↦ sum_nonneg (hnn u hu)]
  calc _ ≤ ∑' n₁ : Current V, ∑ u ∈ Λ, ∑ v ∈ Λᶜ,
        (if sources n₁ = {o} ∆ {y} ∧ ∃ h : ¬ s(u, v).IsDiag, n₁ ⟨s(u, v), h⟩ ≠ 0 then
          switchedWeight J S ({o} ∆ {u}) n₁ * ENNReal.ofReal (currentWeight J n₁) else 0) := by
        refine tsum_le_tsum fun n₁ ↦ ?_
        rw [← bot_eq_empty, symmDiff_bot]
        split_ifs with h
        · refine (mul_le_mul_left (switchedWeight_empty_le ho hy h) _).trans_eq ?_
          simp only [sum_mul, ite_mul, zero_mul, h, true_and, hS]
        · exact zero_le
    _ = ∑ u ∈ Λ, ∑ v ∈ Λᶜ, ∑' n₁ : Current V,
        (if sources n₁ = {o} ∆ {y} ∧ ∃ h : ¬ s(u, v).IsDiag, n₁ ⟨s(u, v), h⟩ ≠ 0 then
          switchedWeight J S ({o} ∆ {u}) n₁ * ENNReal.ofReal (currentWeight J n₁) else 0) := by
        simp only [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    _ ≤ _ := by
        refine sum_le_sum fun u hu ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (hnn u hu)]
        refine sum_le_sum fun v hv ↦ ?_
        simpa only [exists_prop_of_true (hne hu hv)] using
          tsum_boundary_le (S := S) hJ o y (by simp [hS, mem_compl.1 hv]) (hne hu hv)

/-- **The Simon–Lieb inequality for Ising spins.** Let `J` be a ferromagnetic coupling on a finite
set `V` of sites, `Λ ⊆ V`, `o ∈ Λ` and `y ∉ Λ`. Then
`⟨σ_o σ_y⟩_V ≤ ∑_{u ∈ Λ, v ∉ Λ} ⟨σ_o σ_u⟩_Λ J_{uv} ⟨σ_v σ_y⟩_V`, where `⟨·⟩_Λ` is the Gibbs measure
on `Λ` of the restriction of `J`. -/
theorem integral_mul_gibbsMeasure_rademacherMeasure_le_sum_boundary
    (hJ : ∀ e : Edge V, 0 ≤ J e) {Λ : Finset V} {o y : V} (ho : o ∈ Λ) (hy : y ∉ Λ) :
    ∫ σ, σ o * σ y ∂gibbsMeasure J rademacherMeasure ≤
      ∑ u : Λ, ∑ v ∈ Λᶜ,
        (∫ σ, σ ⟨o, ho⟩ * σ u ∂gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) rademacherMeasure) *
          J s(u.val, v) * ∫ σ, σ v * σ y ∂gibbsMeasure J rademacherMeasure := by
  set K : Sym2 V → ℝ := (Λ : Set V).sym2.indicator J with hK
  have hcomp : K ∘ Sym2.map ((↑) : Λ → V) = J ∘ Sym2.map (↑) := by
    ext e
    refine Set.indicator_of_mem ?_ _
    induction e with
    | _ x y => simp
  have hrestrict (u : Λ) : ∫ σ, σ ⟨o, ho⟩ * σ u
        ∂gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) rademacherMeasure =
      sourcePartitionFunction K ({o} ∆ {u.val}) / sourcePartitionFunction K ∅ := by
    rw [← hcomp, ← gibbsMeasure_map_restrict
      (fun x _ y hy ↦ Set.indicator_of_notMem (by simp [hy]) _)
      (isAdmissible_rademacherMeasure.partitionFunction_ne_top _),
      integral_map (by fun_prop) (by fun_prop), ← integral_mul_gibbsMeasure_rademacherMeasure]
    simp only [Finset.restrict_def, hK]
  have hJ₀ := sourcePartitionFunction_empty_pos J
  have hK₀ := sourcePartitionFunction_empty_pos K
  simp only [hrestrict, integral_mul_gibbsMeasure_rademacherMeasure]
  rw [sum_coe_sort Λ fun u ↦ ∑ v ∈ Λᶜ, sourcePartitionFunction K ({o} ∆ {u}) /
    sourcePartitionFunction K ∅ * J s(u, v) *
      (sourcePartitionFunction J ({v} ∆ {y}) / sourcePartitionFunction J ∅), div_le_iff₀ hJ₀,
    ← mul_le_mul_iff_left₀ hK₀]
  refine (sourcePartitionFunction_mul_le_sum_boundary hJ ho hy).trans_eq ?_
  simp only [sum_mul]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  field_simp
  simp only [hK]
  ring

/-- **The Simon–Lieb inequality for a single site** `Λ = {o}` and `y ≠ o`: the correlation
`⟨σ_o σ_y⟩` is at most the sum over the sites `v ≠ o` of `J_{ov} ⟨σ_v σ_y⟩`. -/
theorem integral_mul_gibbsMeasure_rademacherMeasure_le_sum_compl_singleton
    (hJ : ∀ e : Edge V, 0 ≤ J e) {o y : V} (hoy : y ≠ o) :
    ∫ σ, σ o * σ y ∂gibbsMeasure J rademacherMeasure ≤
      ∑ v ∈ {o}ᶜ, J s(o, v) * ∫ σ, σ v * σ y ∂gibbsMeasure J rademacherMeasure := by
  have h := integral_mul_gibbsMeasure_rademacherMeasure_le_sum_boundary hJ
    (mem_singleton_self o) (notMem_singleton.2 hoy)
  have ho : (default : ({o} : Finset V)) = ⟨o, mem_singleton_self o⟩ := Subsingleton.elim _ _
  simpa [integral_mul_gibbsMeasure_rademacherMeasure, ho,
    (sourcePartitionFunction_empty_pos _).ne'] using h

end TauCeti.LatticeFieldTheory
