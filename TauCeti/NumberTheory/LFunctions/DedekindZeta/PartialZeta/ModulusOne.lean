/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed

/-!
# The partial zeta functions of the ideal classes

At the trivial modulus the ray classes are the ideal classes, and the partial zeta function
`partialZeta (Modulus.one K) c` is the continuation of `ζ(s, c) = ∑_{𝔟 ∈ c} N(𝔟) ^ (-s)`, the
sum over the nonzero integral ideals of the class `c`. Hecke's completed partial zeta function
`completedPartialZeta I` (Neukirch VII (5.9)) is, on `Re s > 1`,

`Z(I, s) = |d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ(s, c)`

for the class `c` of the ideals `𝔟` with `𝔟 I` principal, that is the class `[I]⁻¹`. Since
`Z(I, ·)` is meromorphic on `ℂ`, with simple poles at `0` and `1` only, and the reciprocal
`invDedekindZetaCompletionFactor K` of the archimedean factor is entire, their product continues
`ζ(s, c)` to the whole plane. So `partialZeta (Modulus.one K) c` agrees with its Dirichlet series
on `Re s > 1` and is analytic away from `s = 1`: at `s = 0` the zero of the reciprocal factor
cancels the pole of `Z(I, ·)`.

The partial zeta functions of the ideal classes sum to the continued Dedekind zeta function, and
each has a simple pole at `s = 1`, all with the same residue `κ_K / h`, where
`κ_K = dedekindZeta_residue K` is the residue of `ζ_K` and `h` the class number: the residue of
`Z(I, ·)` at `1` does not depend on `I`, and the residues of the `h` classes add up to `κ_K`.

For a modulus with nontrivial finite part or with real places the ray classes are no longer ideal
classes, and Hecke's theta series of an ideal lattice does not see them; this file treats the
trivial modulus only.

## Main results

* `TauCeti.LFunctions.partialZeta_eq_LSeries_of_modulus_one`: on `Re s > 1` the partial zeta
  function of an ideal class is its Dirichlet series.
* `TauCeti.LFunctions.partialZeta_eventuallyEq_invDedekindZetaCompletionFactor_mul` and
  `TauCeti.LFunctions.completedPartialZeta_eq_partialZeta`: the relation between the partial zeta
  function of the class `[I]⁻¹` and Hecke's completed partial zeta function of `I`, as germs at
  every point and pointwise on `Re s > 0`, `s ≠ 1`.
* `TauCeti.LFunctions.analyticAt_partialZeta_iff_of_modulus_one`: it is analytic exactly away
  from `s = 1`.
* `TauCeti.LFunctions.sum_sum_partialZeta_eq_dedekindZeta_of_modulus_one` and
  `TauCeti.LFunctions.tendsto_sub_one_mul_sum_partialZeta_of_modulus_one_eq_dedekindZeta_residue`:
* `TauCeti.LFunctions.sum_partialZeta_of_modulus_one`: the partial zeta functions of the ideal
  classes sum to `dedekindZetaC K` away from `s = 1`.
* `TauCeti.LFunctions.tendsto_sub_one_mul_partialZeta_of_modulus_one` and
  `TauCeti.LFunctions.meromorphicOrderAt_partialZeta_one_of_modulus_one`: a simple pole at `s = 1`
  with residue `κ_K / h`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

public section

open Complex Filter NumberField NumberField.InfinitePlace Set
open scoped nonZeroDivisors Topology

namespace TauCeti.LFunctions

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The reciprocal archimedean factor times a completed partial zeta function is meromorphic. -/
private theorem meromorphic_invDedekindZetaCompletionFactor_mul_completedPartialZeta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Meromorphic (invDedekindZetaCompletionFactor K * completedPartialZeta I) :=
  fun s ↦ (analyticAt_invDedekindZetaCompletionFactor K s).meromorphicAt.mul
    (meromorphic_completedPartialZeta I s)

/-- The reciprocal archimedean factor times a completed partial zeta function is analytic away
from `0` and `1`. -/
private theorem analyticAt_invDedekindZetaCompletionFactor_mul_completedPartialZeta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ (invDedekindZetaCompletionFactor K * completedPartialZeta I) s :=
  (analyticAt_invDedekindZetaCompletionFactor K s).mul (analyticAt_completedPartialZeta I h0 h1)

/-- On `Re s > 1`, the reciprocal archimedean factor times `Z(I, s)` is the Dirichlet series of
the ideal class `[I]⁻¹`. -/
private theorem eqOn_invDedekindZetaCompletionFactor_mul_completedPartialZeta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    EqOn (invDedekindZetaCompletionFactor K * completedPartialZeta I)
      (LSeries (normCoeff K (rayClassCoeff (Modulus.one K)
        (oneEquivClassGroup.symm (ClassGroup.mk K I)⁻¹)))) {s | 1 < s.re} := fun s hs ↦ by
  rw [Pi.mul_apply, completedPartialZeta_eq_mul_LSeries_rayClassCoeff_one I hs, ← mul_assoc,
    invDedekindZetaCompletionFactor_mul_eq_one K (zero_lt_one.trans hs), one_mul]

/-- The reciprocal archimedean factor times a completed partial zeta function is analytic on
`Re s > 1`. -/
private theorem analyticOnNhd_invDedekindZetaCompletionFactor_mul_completedPartialZeta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    AnalyticOnNhd ℂ (invDedekindZetaCompletionFactor K * completedPartialZeta I)
      {s | 1 < s.re} := fun s hs ↦ by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  exact analyticAt_invDedekindZetaCompletionFactor_mul_completedPartialZeta I h0 h1

/-- The partial zeta function of the class `[I]⁻¹` is the normal form of the reciprocal
archimedean factor times `Z(I, ·)`. -/
private theorem partialZeta_eq_toMeromorphicNFOn (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    partialZeta (Modulus.one K) (oneEquivClassGroup.symm (ClassGroup.mk K I)⁻¹) =
      toMeromorphicNFOn (invDedekindZetaCompletionFactor K * completedPartialZeta I) univ := by
  rw [partialZeta_def]
  exact meromorphicContinuation_eq_toMeromorphicNFOn
    (meromorphic_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (analyticOnNhd_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (eqOn_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)

/-- **The partial zeta function of an ideal class and Hecke's completion, as germs.** At every
complex number `s`, including the poles `0` and `1` of `Z(I, ·)`, the partial zeta function of the
class `[I]⁻¹` has the punctured germ of
`invDedekindZetaCompletionFactor K z * completedPartialZeta I z`. -/
theorem partialZeta_eventuallyEq_invDedekindZetaCompletionFactor_mul
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    partialZeta (Modulus.one K) (oneEquivClassGroup.symm (ClassGroup.mk K I)⁻¹) =ᶠ[𝓝[≠] s]
      fun z ↦ invDedekindZetaCompletionFactor K z * completedPartialZeta I z := by
  rw [partialZeta_def]
  exact meromorphicContinuation_eventuallyEq
    (meromorphic_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (analyticOnNhd_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (eqOn_invDedekindZetaCompletionFactor_mul_completedPartialZeta I) s

/-- **The partial zeta function of an ideal class from Hecke's completion.** Away from `0` and `1`,
the partial zeta function of the class `[I]⁻¹` is
`|d_K| ^ (-s / 2) Γ_ℝ(s)⁻¹ ^ r₁ Γ_ℂ(s)⁻¹ ^ r₂ Z(I, s)`. -/
theorem partialZeta_eq_invDedekindZetaCompletionFactor_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    partialZeta (Modulus.one K) (oneEquivClassGroup.symm (ClassGroup.mk K I)⁻¹) s =
      invDedekindZetaCompletionFactor K s * completedPartialZeta I s := by
  rw [partialZeta_def]
  exact meromorphicContinuation_apply
    (meromorphic_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (analyticOnNhd_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (eqOn_invDedekindZetaCompletionFactor_mul_completedPartialZeta I)
    (analyticAt_invDedekindZetaCompletionFactor_mul_completedPartialZeta I h0 h1)

/-- **Hecke's completed partial zeta function completes the partial zeta function**, Neukirch VII
(5.4) and (5.9): on `Re s > 0`, `s ≠ 1`, the completed partial zeta function of `I` is
`|d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂` times the partial zeta function of the class `[I]⁻¹` of
the trivial modulus, the class of the ideals `𝔟` with `𝔟 I` principal. -/
theorem completedPartialZeta_eq_partialZeta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) :
    completedPartialZeta I s =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
        Gammaℂ s ^ nrComplexPlaces K *
        partialZeta (Modulus.one K) (oneEquivClassGroup.symm (ClassGroup.mk K I)⁻¹) s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [partialZeta_eq_invDedekindZetaCompletionFactor_mul I h0 h1, mul_left_comm, ← mul_assoc,
    invDedekindZetaCompletionFactor_mul_eq_one K hs, one_mul]

/-- **The partial zeta function of an ideal class on the half-plane of convergence**: on
`Re s > 1`, the partial zeta function of a class `c` of the trivial modulus is its Dirichlet
series `∑_{𝔟 ∈ c} N(𝔟) ^ (-s)`. So the series continues meromorphically to the whole plane. -/
theorem partialZeta_eq_LSeries_of_modulus_one (c : RayClassGroup (Modulus.one K)) {s : ℂ}
    (hs : 1 < s.re) :
    partialZeta (Modulus.one K) c s =
      LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s := by
  obtain ⟨I, rfl⟩ := exists_oneEquivClassGroup_symm_eq c
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [partialZeta_eq_invDedekindZetaCompletionFactor_mul I h0 h1]
  exact eqOn_invDedekindZetaCompletionFactor_mul_completedPartialZeta I hs

/-- **The partial zeta function of an ideal class is analytic away from `s = 1`.** At `s = 0` the
zero of the reciprocal archimedean factor cancels the simple pole of `Z(I, ·)`. -/
@[fun_prop]
theorem analyticAt_partialZeta_of_modulus_one (c : RayClassGroup (Modulus.one K)) {s : ℂ}
    (hs : s ≠ 1) : AnalyticAt ℂ (partialZeta (Modulus.one K) c) s := by
  obtain ⟨I, rfl⟩ := exists_oneEquivClassGroup_symm_eq c
  have hm := meromorphic_invDedekindZetaCompletionFactor_mul_completedPartialZeta I
  rw [partialZeta_eq_toMeromorphicNFOn, ← (meromorphicNFOn_toMeromorphicNFOn _ univ
      (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_toMeromorphicNFOn hm.meromorphicOn (mem_univ s)]
  by_cases h0 : s = 0
  · subst h0
    exact meromorphicOrderAt_invDedekindZetaCompletionFactor_mul_zero_nonneg K
      (meromorphic_completedPartialZeta I 0) (meromorphicOrderAt_completedPartialZeta_zero I).ge
  · exact (analyticAt_invDedekindZetaCompletionFactor_mul_completedPartialZeta I h0 hs)
      |>.meromorphicOrderAt_nonneg

/-- On `Re s > 1`, the sum of the continued partial zeta functions at the trivial modulus
agrees with Mathlib's `NumberField.dedekindZeta K`. -/
theorem sum_partialZeta_eq_dedekindZeta_of_modulus_one [Fintype (RayClassGroup (Modulus.one K))]
    {s : ℂ} (hs : 1 < s.re) :
    ∑ c, partialZeta (Modulus.one K) c s = dedekindZeta K s := by
  simp only [partialZeta_eq_LSeries_of_modulus_one _ hs]
  exact sum_LSeries_rayClassCoeff_one hs

/-- As real `s` decreases to `1`, `(s - 1)` times the sum of the continued partial zeta
functions at the trivial modulus tends to `NumberField.dedekindZeta_residue K`. -/
theorem tendsto_sub_one_mul_sum_partialZeta_of_modulus_one_eq_dedekindZeta_residue
    [Fintype (RayClassGroup (Modulus.one K))] :
    Tendsto (fun s : ℝ ↦ (s - 1) * ∑ c, partialZeta (Modulus.one K) c s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
  refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hre : 1 < (s : ℂ).re := hs
  rw [sum_partialZeta_eq_dedekindZeta_of_modulus_one hre]

/-- **The partial zeta functions of the ideal classes sum to `ζ_K`**: away from `s = 1`, the sum
over the classes of the trivial modulus of their partial zeta functions is the continued Dedekind
zeta function. On `Re s > 1` both sides are Mathlib's `dedekindZeta K s`. -/
theorem sum_partialZeta_of_modulus_one [Fintype (RayClassGroup (Modulus.one K))] {s : ℂ}
    (hs : s ≠ 1) :
    ∑ c, partialZeta (Modulus.one K) c s = dedekindZetaC K s := by
  refine eqOn_dedekindZetaC_of_eqOn_dedekindZeta K (Z := fun z ↦ ∑ c, partialZeta _ c z)
    (fun z hz ↦ Finset.analyticAt_fun_sum _ fun c _ ↦ analyticAt_partialZeta_of_modulus_one c hz)
    (fun _ hz ↦ sum_partialZeta_eq_dedekindZeta_of_modulus_one hz) (mem_compl_singleton_iff.mpr hs)

/-- Near `s = 1`, `(s - 1)` times the partial zeta function of any ideal class tends to the same
limit, the value at `1` of the reciprocal archimedean factor times the residue `2 a₀` of `Z(I, ·)`.
-/
private theorem tendsto_sub_one_mul_partialZeta_invDedekindZetaCompletionFactor
    (c : RayClassGroup (Modulus.one K)) :
    Tendsto (fun s : ℂ ↦ (s - 1) * partialZeta (Modulus.one K) c s) (𝓝[≠] 1)
      (𝓝 (invDedekindZetaCompletionFactor K 1 * (2 * mellinConstant K))) := by
  obtain ⟨I, rfl⟩ := exists_oneEquivClassGroup_symm_eq c
  refine (((analyticAt_invDedekindZetaCompletionFactor K 1).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).mul (tendsto_sub_one_mul_completedPartialZeta I)).congr' ?_
  filter_upwards [partialZeta_eventuallyEq_invDedekindZetaCompletionFactor_mul I 1] with s hs
  rw [hs]
  ring

/-- The common limit of `(s - 1) ζ(s, c)` at `s = 1`, summed over the `h` ideal classes, is the
residue `κ_K` of `ζ_K`. -/
private theorem card_mul_invDedekindZetaCompletionFactor_mul_mellinConstant :
    (Nat.card (RayClassGroup (Modulus.one K)) : ℂ) *
        (invDedekindZetaCompletionFactor K 1 * (2 * mellinConstant K)) =
      dedekindZeta_residue K := by
  let _ := Fintype.ofFinite (RayClassGroup (Modulus.one K))
  have hsum := tendsto_finsetSum Finset.univ fun c _ ↦
    tendsto_sub_one_mul_partialZeta_invDedekindZetaCompletionFactor (K := K) c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
  have hofReal : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact mem_compl_singleton_iff.mpr (by exact_mod_cast hs.ne')
  have hreal := tendsto_sub_one_mul_sum_partialZeta_of_modulus_one_eq_dedekindZeta_residue
    (K := K)
  simp only [Finset.mul_sum] at hreal
  exact tendsto_nhds_unique (hsum.comp hofReal) hreal

/-- **The residue of the partial zeta function of an ideal class**: as `s → 1`,
`(s - 1) ζ(s, c) → κ_K / h`, where `κ_K = dedekindZeta_residue K` is the residue of `ζ_K` and
`h = #Cl_K` is the number of ideal classes. Every ideal class has the same residue. -/
theorem tendsto_sub_one_mul_partialZeta_of_modulus_one (c : RayClassGroup (Modulus.one K)) :
    Tendsto (fun s : ℂ ↦ (s - 1) * partialZeta (Modulus.one K) c s) (𝓝[≠] 1)
      (𝓝 (dedekindZeta_residue K / Nat.card (RayClassGroup (Modulus.one K)) : ℂ)) := by
  have h := card_mul_invDedekindZetaCompletionFactor_mul_mellinConstant (K := K)
  have hcard : (Nat.card (RayClassGroup (Modulus.one K)) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, eq_comm, ofReal_eq_zero] at h
    exact (dedekindZeta_residue_pos K).ne' h
  rw [← h, mul_div_cancel_left₀ _ hcard]
  exact tendsto_sub_one_mul_partialZeta_invDedekindZetaCompletionFactor c

/-- The partial zeta function of an ideal class has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_partialZeta_one_of_modulus_one (c : RayClassGroup (Modulus.one K)) :
    meromorphicOrderAt (partialZeta (Modulus.one K) c) 1 = (-1 : ℤ) := by
  refine (meromorphic_partialZeta _ c 1).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul ?_
    (tendsto_sub_one_mul_partialZeta_of_modulus_one c)
  exact div_ne_zero (ofReal_ne_zero.mpr (dedekindZeta_residue_pos K).ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- The partial zeta function of an ideal class is analytic at `s` if and only if `s ≠ 1`. -/
@[simp]
theorem analyticAt_partialZeta_iff_of_modulus_one (c : RayClassGroup (Modulus.one K)) {s : ℂ} :
    AnalyticAt ℂ (partialZeta (Modulus.one K) c) s ↔ s ≠ 1 := by
  refine ⟨fun han ↦ ?_, analyticAt_partialZeta_of_modulus_one c⟩
  rintro rfl
  have hnonneg := han.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_partialZeta_one_of_modulus_one] at hnonneg
  exact absurd hnonneg (by decide)

end TauCeti.LFunctions
