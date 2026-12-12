/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Embedding
public import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# Randomized embeddings into product Bochner spaces

A finite family `d i` of Bochner `Lᵖ` functions with norms bounded below by `θ > 0`
gives a linear embedding of the real finite supremum space into `Lᵖ` on the product
with an independent uniform sign cube. The map is represented by
`(ε, ω) ↦ ∑ i, ε i • (a i • d i ω)`. Its operator norm is the Rademacher moment of
the family in `Lᵖ`, and its inverse on its range has norm at most `θ⁻¹`.

These are the randomized embeddings used with bounded martingales whose jumps
have a uniform lower norm bound in the reflexivity argument for randomized
martingale inequalities.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, proof of Theorem 4.3.3, pp. 306–307, and the authors' errata, p. 307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι Ω E : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
  [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Randomizing a finite family of `Lᵖ` functions bounded below in norm embeds the
finite real supremum space into the product Bochner space. The exact operator norm
and inverse bound are retained by Fubini's isometry. The section formula holds for
almost every sign vector and almost every point of the original space. -/
theorem exists_rademacherEmbedding_Lp (hp : p ≠ ∞) (d : ι → Lp E p μ)
    {θ : ℝ≥0} (hθ : 0 < θ) (hd : ∀ i, (θ : ℝ) ≤ ‖d i‖) :
    ∃ T : PiLp ∞ (fun _ : ι ↦ ℝ) →L[ℝ]
        Lp E p ((uniformOn (Set.univ : Set (ι → ℤˣ))).prod μ),
      ‖T‖ = rademacherMoment p.toReal d ∧ AntilipschitzWith θ⁻¹ T ∧
      ∀ a, ∀ᵐ ε ∂uniformOn (Set.univ : Set (ι → ℤˣ)),
        (fun ω ↦ T a (ε, ω)) =ᵐ[μ] fun ω ↦ ∑ i, ε i • (a i • d i ω) := by
  let e := Lp.curryEquiv ℝ E (uniformOn (Set.univ : Set (ι → ℤˣ))) μ hp
  let S := rademacherSynthesis p d
  let T := e.symm.toLinearIsometry.toContinuousLinearMap.comp S
  have hTa (a) : T a = e.symm (S a) := by
    simp only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
  refine ⟨T, ?_, ?_, fun a ↦ ?_⟩
  · simpa only [T, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp] using norm_rademacherSynthesis hp d
  · refine T.antilipschitz_of_bound fun a ↦ ?_
    have hnorm : ‖T a‖ = ‖S a‖ := by rw [hTa, e.symm.norm_map]
    rw [hnorm]
    exact S.bound_of_antilipschitz (antilipschitzWith_rademacherSynthesis hp d hθ hd) a
  · filter_upwards [Lp.ae_ae_curryEquiv_symm_apply ℝ hp (S a),
      coeFn_rademacherSynthesis (p := p) d a] with ε hε hS
    rw [hS] at hε
    simp only [Units.smul_def] at hε ⊢
    filter_upwards [hε, Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ (ε i : ℤ) • (a i • d i)), (Filter.eventually_all).2
      (fun i ↦ Lp.coeFn_smul ((ε i : ℤ) : ℝ) (a i • d i)), (Filter.eventually_all).2
      (fun i ↦ Lp.coeFn_smul (a i) (d i))] with ω hω hsum hsign hcoeff
    simp only [Int.cast_smul_eq_zsmul] at hsign
    rw [hTa, ← hω, hsum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hsign i, Pi.smul_apply, hcoeff i, Pi.smul_apply]

end TauCeti
