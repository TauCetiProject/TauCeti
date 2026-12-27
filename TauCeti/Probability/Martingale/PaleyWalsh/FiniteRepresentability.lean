/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Transfer of Paley–Walsh bounds under finite representability

Every fixed finite Paley–Walsh transform bound passes to a finitely representable space
with the same constant. This is the finite-test argument underlying stability of the UMD
property under finite representability and, in particular, passage to subspaces.

Only finitely many amplitudes occur before the terminal time. Their span is finite
dimensional, so almost isometric embeddings suffice to transfer the test. The bits may
have any joint law: measurability of their terminal prefix is the only assumption. The
scalar coefficients are arbitrary, so the result applies both to real signs and to complex
phases and contractions.

For cotype, take the product of counting measure on the jump indices with the
s-finite measure driving the bits. The same finite-dimensional comparison transfers
the bound at each depth. On uniform cubes, `paleyWalshProcess_finiteWordBits` then
gives the test for reflexivity in every finitely representable Banach space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 307–309.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 E F Ω : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}

private theorem exists_finiteDimensional_amplitudes
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) :
    ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S)
      (w : (k : ℕ) → (Fin k → Bool) → S),
      ∀ k < n, ∀ e, (w k e : E) = v k e := by
  classical
  let a : (Σ k : Fin n, Fin k.val → Bool) → E := fun i ↦ v i.1 i.2
  let S := Submodule.span 𝕜 (Set.range a)
  have hmem (k : ℕ) (hk : k < n) (e : Fin k → Bool) : v k e ∈ S :=
    Submodule.subset_span ⟨⟨⟨k, hk⟩, e⟩, rfl⟩
  refine ⟨S, FiniteDimensional.span_of_finite 𝕜 (Set.finite_range a),
    fun k e ↦ if hk : k < n then ⟨v k e, hmem k hk e⟩ else 0, ?_⟩
  intro k hk e
  simp [hk]

/-- A fixed finite Paley–Walsh transform estimate in `F` holds with the same constant in
every space finitely representable in `F`. This allows any scalar coefficients, any joint
law of the bits with a.e. measurable terminal prefix, and every extended exponent. -/
theorem FinitelyRepresentable.paleyWalshProcess_transform_bound
    (h : FinitelyRepresentable 𝕜 E F) (n : ℕ)
    (hr : AEMeasurable (bitPrefix r n) μ) (c : ℕ → 𝕜) (p C : ℝ≥0∞)
    (hF : ∀ v : (k : ℕ) → (Fin k → Bool) → F,
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ)
    (v : (k : ℕ) → (Fin k → Bool) → E) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  obtain ⟨S, hS, w, hw⟩ := exists_finiteDimensional_amplitudes (𝕜 := 𝕜) v n
  let := hS
  have hmeas (a : ℕ → 𝕜) :=
    aestronglyMeasurable_paleyWalshProcess_of_aemeasurable_bitPrefix
      (μ := μ) 0 (fun k e ↦ a k • w k e) (n : ℤ) (by simpa using hr)
  have hcoe (a : ℕ → 𝕜) :
      S.subtypeL ∘ paleyWalshProcess r 0 (fun k e ↦ a k • w k e) n =
        paleyWalshProcess r 0 (fun k e ↦ a k • v k e) n := by
    ext ω
    have hm := S.subtype.map_paleyWalshProcess r 0 (fun k e ↦ a k • w k e) n ω
    rw [map_zero] at hm
    simp only [Function.comp_apply, Submodule.coe_subtypeL]
    rw [hm, paleyWalshProcess_apply, paleyWalshProcess_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Int.toNat_natCast, Finset.mem_range] at hk
    simp [paleyWalshIncrement_apply, hw k hk]
  have hnorm (a : ℕ → 𝕜) :
      eLpNorm (paleyWalshProcess r (0 : S) (fun k e ↦ a k • w k e) n) p μ =
        eLpNorm (paleyWalshProcess r 0 (fun k e ↦ a k • v k e) n) p μ := by
    rw [← hcoe a]
    exact eLpNorm_congr_norm_ae (hmeas a)
      (S.subtypeL.continuous.comp_aestronglyMeasurable (hmeas a)) (ae_of_all μ fun _ ↦ by simp)
  have htest := (h.submodule S).eLpNorm_le_of_forall_comp (hmeas c) (hmeas (fun _ ↦ 1))
    (p := p) (q := p) (C := C) (fun T ↦ ?_)
  · rw [hnorm c, hnorm (fun _ ↦ 1)] at htest
    simpa only [one_smul] using htest
  · have hm (a : ℕ → 𝕜) :
        T ∘ paleyWalshProcess r 0 (fun k e ↦ a k • w k e) n =
          paleyWalshProcess r 0 (fun k e ↦ a k • T (w k e)) n := by
      ext ω
      simpa only [Function.comp_apply, ContinuousLinearMap.coe_coe, map_zero, map_smul] using
        T.toLinearMap.map_paleyWalshProcess r 0 (fun k e ↦ a k • w k e) n ω
    rw [hm c, hm (fun _ ↦ 1)]
    simpa only [one_smul] using hF (fun k e ↦ T (w k e))

private theorem aestronglyMeasurable_paleyWalshIncrement_prod {G : Type*}
    [Neg G] [TopologicalSpace G] {n : ℕ} (hr : AEMeasurable (bitPrefix r n) μ)
    (v : (j : ℕ) → (Fin j → Bool) → G) :
    AEStronglyMeasurable (fun z : Fin n × Ω ↦ paleyWalshIncrement r v z.1 z.2)
      (Measure.count.prod μ) := by
  refine aestronglyMeasurable_uncurry_of_countable
    (f := fun i : Fin n ↦ paleyWalshIncrement r v i) fun i ↦ ?_
  rw [paleyWalshIncrement_eq_comp_bitPrefix]
  refine StronglyMeasurable.of_discrete.aestronglyMeasurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun j ↦ ?_)
  simpa only [bitPrefix_apply, Fin.val_castLE] using hr.eval (Fin.castLE i.isLt j)

-- Counting the jumps makes the left side of the cotype estimate a single Lᵠ seminorm.
private theorem rpow_sum_eLpNorm_paleyWalshIncrement_eq_prod {G : Type*} [SeminormedAddCommGroup G]
    [SFinite μ] {n : ℕ} (hr : AEMeasurable (bitPrefix r n) μ) {q : ℝ} (hq : 0 < q)
    (v : (j : ℕ) → (Fin j → Bool) → G) :
    (∑ i : Fin n, eLpNorm (paleyWalshIncrement r v i) (.ofReal q) μ ^ q) ^ (1 / q) =
      eLpNorm (fun z : Fin n × Ω ↦ paleyWalshIncrement r v z.1 z.2)
        (.ofReal q) (Measure.count.prod μ) := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (aestronglyMeasurable_paleyWalshIncrement_prod hr v),
    eLpNorm_count_eq_tsum (by simpa using hq) ENNReal.ofReal_ne_top, tsum_fintype,
    ENNReal.toReal_ofReal hq.le]
  simp only [eNorm_eq_self]

/-- At each depth, a cotype estimate on zero-start Paley–Walsh paths passes to a
finitely representable space with the same constant. The bits may have any joint law
with a.e. measurable terminal prefix under an s-finite measure. -/
theorem FinitelyRepresentable.paleyWalshProcess_cotype_bound [SFinite μ]
    (h : FinitelyRepresentable 𝕜 E F) (n : ℕ) (hr : AEMeasurable (bitPrefix r n) μ)
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞}
    (hF : ∀ v : (j : ℕ) → (Fin j → Bool) → F,
      (∑ i : Fin n, eLpNorm (paleyWalshIncrement r v i) (.ofReal q) μ ^ q) ^ (1 / q) ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) (.ofReal q) μ)
    (v : (j : ℕ) → (Fin j → Bool) → E) :
    (∑ i : Fin n, eLpNorm (paleyWalshIncrement r v i) (.ofReal q) μ ^ q) ^ (1 / q) ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) (.ofReal q) μ := by
  obtain ⟨S, hS, w, hw⟩ := exists_finiteDimensional_amplitudes (𝕜 := 𝕜) v n
  let := hS
  let d (z : Fin n × Ω) := paleyWalshIncrement r w z.1 z.2
  have ht : eLpNorm d (.ofReal q) (Measure.count.prod μ) ≤
      C * eLpNorm (paleyWalshProcess r 0 w n) (.ofReal q) μ := by
    apply (h.submodule S).eLpNorm_le_of_forall_comp
      (aestronglyMeasurable_paleyWalshIncrement_prod hr w)
      (aestronglyMeasurable_paleyWalshProcess_of_aemeasurable_bitPrefix 0 w n (by simpa using hr))
    intro T
    have hT := hF (fun k e ↦ T (w k e))
    rw [rpow_sum_eLpNorm_paleyWalshIncrement_eq_prod hr hq] at hT
    have hm := T.toLinearMap.map_paleyWalshProcess r 0 w n
    simp only [ContinuousLinearMap.coe_coe, map_zero] at hm
    simpa only [Function.comp_def, d, hm, map_paleyWalshIncrement _ (fun _ _ ↦ T)] using hT
  rw [← S.subtypeₗᵢ.eLpNorm_comp d, ← S.subtypeₗᵢ.eLpNorm_comp (paleyWalshProcess r 0 w n)] at ht
  rw [rpow_sum_eLpNorm_paleyWalshIncrement_eq_prod hr hq]
  have hcoe (z : Fin n × Ω) : (d z : E) = paleyWalshIncrement r v z.1 z.2 := by
    simp only [d, paleyWalshIncrement_apply]
    split <;> simp [hw _ z.1.isLt]
  have hterm (e) : ↑(paleyWalshProcess r 0 w n e : S) = paleyWalshProcess r 0 v n e := by
    simp only [paleyWalshProcess_zero_eq_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hcoe (i, e)
  simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, hcoe, hterm] using ht

end TauCeti
