/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pullback

/-!
# Compactly supported perturbations keep the end of a PSS plane

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K_p` be Hamiltonian perturbations that
depend on a parameter `p` and are `H(t) dt` far out on the end of a PSS plane, for a Hamiltonian `H`
that does not depend on `p`. Generic choices of data are made by adding to `K_p` a term `χ(p) h ds`,
where `h` is a smooth function with compact support on `ℂ × V`. Such a term vanishes far out on the
end, beyond a height that depends only on the support.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn`: the perturbed
  family is smooth, and is `H(t) dt` beyond a height that is the same for all `h` supported in a
  given compact set and for all parameters.

The counterpart for the pair of pants is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 8.1, on Hamiltonian perturbations.
-/

public section

open Function Set TopologicalSpace
open scoped Distributions

namespace TauCeti.Floer.PSSPlane

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Compactly supported perturbations of a family of data keep its end.** For `p ∈ O` let `K_p` be
a perturbation on the plane which is `H(t) dt` beyond the height `T₀` of the end of the PSS plane
`q`, smooth in all variables on `O × ℂ × V`, let `C ⊆ ℂ × V` be compact and let `χ` be a smooth
function on `O`. Then there is a height `T₁ ≥ T₀` such that for every smooth function `h` supported
in `C` the perturbations `K_p + χ(p) h ds` are again smooth on `O × ℂ × V`, and `H(t) dt` beyond
`T₁`. -/
theorem exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn
    (q : PSSPlane) {O : Set P} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H (q.endCoord w).im x • q.endAngularForm w)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    {χ : P → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O) (C : Compacts ((ℝ × ℝ) × V)) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (K' : P → ℂ → V → ℂ →L[ℝ] ℝ),
      (∀ p w x, K' p w x =
        K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) →
      (∀ p ∈ O, ∀ w x, w ≠ 0 → T₁ ≤ q.endSign * (q.endCoord w).re →
        K' p w x = H (q.endCoord w).im x • q.endAngularForm w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K' p (Complex.equivRealProdCLM.symm z) x 1))
        ((O ×ˢ univ) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K' p (Complex.equivRealProdCLM.symm z) x Complex.I))
        ((O ×ˢ univ) ×ˢ univ) := by
  -- The points of `ℂ` below `C` lie in a disc of radius `R`.
  obtain ⟨R, hR⟩ := ((C.isCompact.image continuous_fst).image
    Complex.equivRealProdCLM.symm.continuous).isBounded.exists_norm_le
  refine ⟨T₀ ⊔ (Real.log (R ⊔ 1) / (2 * Real.pi) + 1), le_sup_left,
    fun h K' hK' ↦ ⟨fun p hp w x hw hT ↦ ?_, ?_, ?_⟩⟩
  · have h0 : h (Complex.equivRealProdCLM w, x) = 0 := h.zero_on_compl fun hmem ↦ by
      have hwR := (hR _ (mem_image_of_mem _ (mem_image_of_mem Prod.fst hmem))).trans
        (le_max_left R 1)
      rw [ContinuousLinearEquiv.symm_apply_apply] at hwR
      have hlog := div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.2 hw) hwR)
        Real.two_pi_pos.le
      rw [← q.endSign_mul_re_endCoord] at hlog
      linarith [le_sup_right.trans hT]
    rw [hK', hKH p hp w x hw (le_sup_left.trans hT),
      perturbationOfComponents_eq (L := 0) (by simpa using .inr h0) (by simp), add_zero]
  · refine (hKs.add ((hχ.comp contDiff_fst.fst.contDiffOn
      (fun r (hr : r ∈ (O ×ˢ (univ : Set (ℝ × ℝ))) ×ˢ (univ : Set V)) ↦ hr.1.1)).mul
      (h.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn)).congr fun r _ ↦ ?_
    simp [uncurry, hK']
  · exact hKt.congr fun r _ ↦ by simp [uncurry, hK']

end TauCeti.Floer.PSSPlane
