/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.NoOppositeCovectors
import TauCeti.Algebra.BigOperators.ZeroSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Normed.Module.Cone

/-!
# The joint wave front condition for finitely many distributions

Let `S i` be finitely many complex distributions on an open set `Ω` of a real inner product space
`E`. They have **no covectors with zero sum** (`Distribution.NoZeroSumCovectors`) if at every point
`x` the only way to write `0 = ∑ i, ξ i`, with each `ξ i` either `0` or a frequency of `WF(S i)` at
`x`, is `ξ = 0`. For two distributions this is Hörmander's condition
(`Distribution.noZeroSumCovectors_pair_iff`), and it passes to subfamilies
(`Distribution.NoZeroSumCovectors.comp_injective`).

Under this condition products of localized Fourier transforms are integrable. Let `L i : D → E` be
linear maps with zero sum and no common nonzero zero. For `z ≠ 0` the frequencies `L i z` have zero
sum and are not all zero, so one of them is a nonzero frequency at which its distribution is
microlocally smooth. The corresponding factor of `∏ i, S i (φ i e_(L i z))` decays rapidly in a cone
around `z`, while the others grow at most polynomially, and finitely many such cones cover
`D \ {0}`.

## Main declarations

* `Distribution.NoZeroSumCovectors`: the joint wave front condition for a finite family.
* `Distribution.noZeroSumCovectors_pair_iff`: for two distributions it is Hörmander's condition.
* `Distribution.exists_mem_nhds_forall_one_add_norm_pow_mul_prod_le`: rapid decay of products of
  localized Fourier transforms.
* `Distribution.NoZeroSumCovectors.exists_mem_nhds_forall_integrable`: products of localized Fourier
  transforms are integrable under the joint condition.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the condition for two distributions, and the decay argument).
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace MeasureTheory Module
open scoped Distributions Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-! ### The joint wave front condition -/

section Condition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ι → 𝓓'(Ω, ℂ)}

/-- The finitely many distributions `S i` have **no covectors with zero sum** if at every point `x`
the only way to write `0 = ∑ i, ξ i`, with each `ξ i` either `0` or a frequency of the wave front
set of `S i` at `x`, is `ξ = 0`. For two distributions this is Hörmander's condition
(`Distribution.noZeroSumCovectors_pair_iff`). For three or more it is stronger than Hörmander's
condition for each pair. -/
def NoZeroSumCovectors (S : ι → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ (x : E) (ξ : ι → E), (∀ i, ξ i = 0 ∨ (x, ξ i) ∈ (S i).waveFrontSet) → ∑ i, ξ i = 0 → ξ = 0

/-- Unfolding `Distribution.NoZeroSumCovectors`. -/
theorem noZeroSumCovectors_iff : NoZeroSumCovectors S ↔ ∀ (x : E) (ξ : ι → E),
    (∀ i, ξ i = 0 ∨ (x, ξ i) ∈ (S i).waveFrontSet) → ∑ i, ξ i = 0 → ξ = 0 :=
  Iff.rfl

/-- The joint wave front condition passes to subfamilies, and does not depend on the order of the
distributions. -/
theorem NoZeroSumCovectors.comp_injective (h : NoZeroSumCovectors S) {f : κ → ι}
    (hf : Function.Injective f) : NoZeroSumCovectors (S ∘ f) := fun x ↦
  TauCeti.forall_eq_zero_of_sum_eq_zero_comp (p := fun i ξ ↦ (x, ξ) ∈ (S i).waveFrontSet) (h x) hf

/-- For two distributions the joint condition is Hörmander's condition at every point. -/
theorem noZeroSumCovectors_pair_iff {S T : 𝓓'(Ω, ℂ)} :
    NoZeroSumCovectors ![S, T] ↔ ∀ x, NoOppositeCovectorsOn S T {x} := by
  simp only [noOppositeCovectorsOn_singleton_iff]
  refine forall_congr' fun x ↦ (TauCeti.forall_eq_zero_of_sum_eq_zero_fin_two_iff
    (p := fun i ξ ↦ (x, ξ) ∈ (![S, T] i).waveFrontSet)).trans <| forall_congr' fun ξ ↦
      ⟨fun h hS ↦ h (mem_waveFrontSet_iff.1 hS).2.1 hS, fun h _ hS ↦ h hS⟩

/-- Under the joint condition any two of the distributions satisfy Hörmander's condition, so that
their product is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectorsOn (h : NoZeroSumCovectors S) {i j : ι} (hij : i ≠ j)
    (x : E) : NoOppositeCovectorsOn (S i) (S j) {x} := by
  refine noZeroSumCovectors_pair_iff.1 ?_ x
  convert h.comp_injective (f := ![i, j]) (by
    simp [Function.Injective, Fin.forall_fin_two, hij, hij.symm]) using 1
  ext k : 1
  fin_cases k <;> rfl

end Condition

/-! ### Rapid decay of products of localized Fourier transforms -/

section Decay

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {S : ι → 𝓓'(Ω, ℂ)} {x : E}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ E] in
/-- Along a linear map `L`, a localized Fourier transform grows at most polynomially. -/
private theorem exists_norm_localFourier_comp_le (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (L : D →L[ℝ] E) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ z, ‖T.localFourier φ (L z)‖ ≤ C * (1 + ‖z‖) ^ k := by
  obtain ⟨C, k, hC⟩ := exists_norm_localFourier_le T φ
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C * (1 + ‖L‖) ^ k, k, by positivity, fun z ↦ (hC _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [L.le_opNorm z, norm_nonneg z, norm_nonneg L]

/-- Near a vector `z₀` such that `S i` is microlocally smooth at `(x, L i z₀)` with `L i z₀ ≠ 0`,
the product of the localized Fourier transforms `(S j).localFourier (φ j) (L j z)` decays rapidly
in a cone. -/
private theorem exists_nhds_cone_forall_one_add_norm_pow_mul_prod_le (L : ι → D →L[ℝ] E) {i : ι}
    {z₀ : D} (hz₀ : L i z₀ ≠ 0) (hS : (S i).IsMicrolocallySmoothAt x (L i z₀)) :
    ∃ W ∈ 𝓝 x, ∃ Γ : Set D, IsOpen Γ ∧ z₀ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ z ∈ Γ, t • z ∈ Γ) ∧
      ∀ φ : ι → 𝓓(Ω, ℂ), (∀ j, tsupport (φ j) ⊆ W) → ∀ N : ℕ, ∃ C, ∀ z ∈ Γ,
        (1 + ‖z‖) ^ N * ∏ j, ‖(S j).localFourier (φ j) (L j z)‖ ≤ C := by
  classical
  obtain ⟨W, hW, Γ, hΓ, hzΓ, hcone, hdecay⟩ := hS.exists_nhds_cone
  have hL0 : 0 < ‖L i z₀‖ := norm_pos_iff.2 hz₀
  have hz0 : 0 < ‖z₀‖ := norm_pos_iff.2 fun h ↦ hz₀ (by simp [h])
  set c := 2 * ‖z₀‖ / ‖L i z₀‖
  have hc : 0 < c := by positivity
  refine ⟨W, hW, L i ⁻¹' Γ ∩ {z | ‖z‖ < c * ‖L i z‖}, (hΓ.preimage (L i).continuous).inter
    (isOpen_lt (by fun_prop) (by fun_prop)), ⟨hzΓ, ?_⟩, fun t ht z hz ↦ ⟨?_, ?_⟩,
    fun φ hφ N ↦ ?_⟩
  · simp only [mem_ofPred_eq, c, div_mul_cancel₀ _ hL0.ne']
    linarith
  · simpa using hcone t ht _ hz.1
  · simp only [mem_ofPred_eq, map_smul, norm_smul, mul_left_comm c]
    exact mul_lt_mul_of_pos_left hz.2 (norm_pos_iff.2 ht.ne')
  choose C k hC0 hC using fun j ↦ exists_norm_localFourier_comp_le (S j) (φ j) (L j)
  set K := ∑ j ∈ Finset.univ.erase i, k j
  obtain ⟨A, hA⟩ := hdecay (φ i) (hφ i) (N + K)
  refine ⟨(1 + c) ^ (N + K) * (∏ j ∈ Finset.univ.erase i, C j) * A, fun z hz ↦ ?_⟩
  have hprod : ∏ j ∈ Finset.univ.erase i, ‖(S j).localFourier (φ j) (L j z)‖ ≤
      (∏ j ∈ Finset.univ.erase i, C j) * (1 + ‖z‖) ^ K := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    gcongr with j _
    exact hC j z
  have hCprod : 0 ≤ ∏ j ∈ Finset.univ.erase i, C j := Finset.prod_nonneg fun j _ ↦ hC0 j
  have hzL : 1 + ‖z‖ ≤ (1 + c) * (1 + ‖L i z‖) := by
    have hz' : ‖z‖ < c * ‖L i z‖ := hz.2
    nlinarith [norm_nonneg (L i z)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc (1 + ‖z‖) ^ N * (‖(S i).localFourier (φ i) (L i z)‖ *
        ∏ j ∈ Finset.univ.erase i, ‖(S j).localFourier (φ j) (L j z)‖)
      ≤ (1 + ‖z‖) ^ N * (‖(S i).localFourier (φ i) (L i z)‖ *
        ((∏ j ∈ Finset.univ.erase i, C j) * (1 + ‖z‖) ^ K)) := by gcongr
    _ = (1 + ‖z‖) ^ (N + K) * (∏ j ∈ Finset.univ.erase i, C j) *
        ‖(S i).localFourier (φ i) (L i z)‖ := by ring
    _ ≤ ((1 + c) * (1 + ‖L i z‖)) ^ (N + K) * (∏ j ∈ Finset.univ.erase i, C j) *
        ‖(S i).localFourier (φ i) (L i z)‖ := by gcongr
    _ = (1 + c) ^ (N + K) * (∏ j ∈ Finset.univ.erase i, C j) *
        ((1 + ‖L i z‖) ^ (N + K) * ‖(S i).localFourier (φ i) (L i z)‖) := by rw [mul_pow]; ring
    _ ≤ (1 + c) ^ (N + K) * (∏ j ∈ Finset.univ.erase i, C j) * A := by
        gcongr
        exact hA _ hz.1

variable [FiniteDimensional ℝ D]

/-- **Rapid decay of products of localized Fourier transforms.** Let `L i : D → E` be linear maps
such that for every `z ≠ 0` one of the `S i` is microlocally smooth at `(x, L i z)`, with
`L i z ≠ 0`. Then there is a neighbourhood `W` of `x` such that, for all cutoffs `φ i` supported in
`W`, the product `∏ i, S i (φ i e_(L i z))` decays rapidly in `z`. -/
theorem exists_mem_nhds_forall_one_add_norm_pow_mul_prod_le (L : ι → D →L[ℝ] E)
    (h : ∀ z, z ≠ 0 → ∃ i, L i z ≠ 0 ∧ (S i).IsMicrolocallySmoothAt x (L i z)) :
    ∃ W ∈ 𝓝 x, ∀ φ : ι → 𝓓(Ω, ℂ), (∀ i, tsupport (φ i) ⊆ W) → ∀ N : ℕ, ∃ C, ∀ z,
      (1 + ‖z‖) ^ N * ∏ i, ‖(S i).localFourier (φ i) (L i z)‖ ≤ C := by
  classical
  choose i hi hS using fun z : sphere (0 : D) 1 ↦ h z (ne_zero_of_mem_unit_sphere z)
  choose W hW Γ hΓ hzΓ hcone hdecay using fun z : sphere (0 : D) 1 ↦
    exists_nhds_cone_forall_one_add_norm_pow_mul_prod_le L (hi z) (hS z)
  obtain ⟨t, ht⟩ := TauCeti.exists_finset_compl_singleton_subset_biUnion hΓ hzΓ hcone
  refine ⟨⋂ z ∈ t, W z, (biInter_finset_mem t).2 fun z _ ↦ hW z, fun φ hφ N ↦ ?_⟩
  choose! C hC using fun (z) (hz : z ∈ t) ↦
    hdecay z φ (fun i ↦ (hφ i).trans (biInter_subset_of_mem hz)) N
  obtain ⟨C', -, hC'⟩ := TauCeti.exists_forall_le_of_diff_singleton_subset_biUnion (V := univ)
    (fun _ hz ↦ ht hz.2) hC
  exact ⟨C', fun z ↦ hC' z (mem_univ z)⟩

variable [MeasurableSpace D] [BorelSpace D]

/-- **Absolute convergence under the joint wave front condition.** Suppose that the `S i` have no
covectors with zero sum, and that the linear maps `L i : D → E` have zero sum and no common nonzero
zero. Then there is a neighbourhood `W` of `x ∈ Ω` such that `z ↦ ∏ i, S i (φ i e_(L i z))` is
integrable for all cutoffs `φ i` supported in `W`. -/
theorem NoZeroSumCovectors.exists_mem_nhds_forall_integrable (h : NoZeroSumCovectors S)
    (hx : x ∈ Ω) (L : ι → D →L[ℝ] E) (hsum : ∀ z, ∑ i, L i z = 0)
    (hinj : ∀ z, (∀ i, L i z = 0) → z = 0) (μ : Measure D) [μ.IsAddHaarMeasure] :
    ∃ W ∈ 𝓝 x, ∀ φ : ι → 𝓓(Ω, ℂ), (∀ i, tsupport (φ i) ⊆ W) →
      Integrable (fun z ↦ ∏ i, (S i).localFourier (φ i) (L i z)) μ := by
  obtain ⟨W, hW, hdecay⟩ := exists_mem_nhds_forall_one_add_norm_pow_mul_prod_le (S := S) (x := x) L
    fun z hz ↦ by
      by_contra! hcon
      refine hz (hinj z (congrFun (h x (fun i ↦ L i z) (fun i ↦ ?_) (hsum z))))
      exact or_iff_not_imp_left.2 fun hi ↦ mem_waveFrontSet_iff.2 ⟨hx, hi, hcon i hi⟩
  refine ⟨W, hW, fun φ hφ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hdecay φ hφ (finrank ℝ D + 1)
  refine ((integrable_one_add_norm (μ := μ) (r := (finrank ℝ D + 1 : ℕ)) (by simp)).const_mul
    C).mono' (continuous_finsetProd _ fun i _ ↦ ((S i).continuous_localFourier (φ i)).comp
      (L i).continuous).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm, norm_prod]
  exact hC z

end Decay

end Distribution
