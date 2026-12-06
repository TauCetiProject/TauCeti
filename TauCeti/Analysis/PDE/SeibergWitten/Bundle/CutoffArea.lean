/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic

/-!
# Pairings of the cutoff current with closed forms

Let `(V, J, ∇)` be a Hermitian line over an oriented manifold `M` without boundary, with real
curvature form `f` (`CovariantDerivative.lineCurvatureForm`), so that `i F_∇ = -f`, and let

`Θ = i F_∇ + d(χ(|α|²) τ) = d(χ(|α|²) τ) - f`

be the cutoff current of a smooth section `α` (`CovariantDerivative.cutoffCurrent`). This file
shows that the pairing `∫_M Θ ∧ ζ` with a compactly supported closed form `ζ` is determined by
the line: it equals `-∫_M f' ∧ ζ` for the curvature form `f'` of any unitary connection `∇'` on
`(V, J)`, and so does not depend on the section `α`, the cutoff `χ` or the connection `∇`.

* **Connection independence.** Two unitary connections differ by `θ ⊗ J` for a smooth one-form
  `θ` (`CovariantDerivative.lineDifferenceForm`), and their curvature forms differ by the exact
  form `dθ` (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_add_mextDeriv`). The wedge
  of an exact form with a compactly supported closed form integrates to zero on a manifold without
  boundary (`TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`), so
  `∫_M f' ∧ ζ = ∫_M f ∧ ζ`
  (`CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_eq`).
* **The cutoff current.** `Θ + f = d(χ(|α|²) τ)` is exact, so `∫_M Θ ∧ ζ = -∫_M f ∧ ζ`
  (`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq_neg`), and the
  pairing is the same for any two sections, cutoffs and unitary connections
  (`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a closed symplectic
four-manifold `(X, ω)` to pseudoholomorphic curves, `V` is the twisting line `E`, the connection
and the section `α` vary with the parameter `r` and the solution, and `ζ = ω`. The pairing
`∫_X Θ ∧ ω`, the area of the cutoff current, is then the same for every `r` and every solution:
it is `-∫_X f₀ ∧ ω` for any fixed unitary connection with curvature form `f₀`, which by the
Chern–Weil formula, not used here, is `2π ⟨c₁(E) ∪ [ω], [X]⟩`. This is what turns the bound of
the mass of the cutoff current by its area plus a small cone defect into an `r`-independent mass
bound.

## Main results

* `CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_eq`:
  `∫_M f' ∧ ζ = ∫_M f ∧ ζ` for the curvature forms of any two unitary connections.
* `CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq_neg`:
  `∫_M Θ ∧ ζ = -∫_M f' ∧ ζ` for the curvature form `f'` of any unitary connection.
* `CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq`: the pairing of the
  cutoff current does not depend on the section, the cutoff or the unitary connection.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
-/

public section

noncomputable section

open Bundle Filter TauCeti
open scoped ContDiff Manifold Topology

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞] {J : Π x : M, V x →L[ℝ] V x} {l : ℕ}

/-- **The pairing of the curvature form with a compactly supported closed form does not depend on
the unitary connection**: on an oriented manifold without boundary, the curvature forms `f` and
`f'` of two unitary connections on a Hermitian line satisfy `∫_M f' ∧ ζ = ∫_M f ∧ ζ` for every
compactly supported closed form `ζ`. -/
theorem integralTopForm_lineCurvatureForm_wedge_eq (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov'.lineCurvatureForm J).wedge ζ.val) =
      integralTopForm o ((cov.lineCurvatureForm J).wedge ζ.val) := by
  let f' : SmoothForm I M ℝ 2 := ⟨_, hL'.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let f : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let θ : SmoothForm I M ℝ 1 :=
    ⟨_, (hL'.isSmoothForm_lineDifferenceForm hL).mem_smoothBundleForms⟩
  -- The curvature forms differ by the exterior derivative of the difference form.
  have hexact : f' - f ∈ exactForms I M 2 := by
    rw [exactForms_succ]
    refine ⟨θ, Subtype.ext ?_⟩
    simp only [θ, f', f, mextDerivₗ_apply, Submodule.coe_sub]
    rw [hL'.lineCurvatureForm_eq_add_mextDeriv hL, add_sub_cancel_left]
  exact integralTopForm_wedge_eq_of_sub_mem_exactForms o hexact hζ

/-- **The pairing of the cutoff current with a compactly supported closed form.** On an oriented
manifold without boundary, the cutoff current `Θ = d(χ(|α|²) τ) - f` of a smooth section `α` of a
Hermitian line, for a smooth cutoff `χ` vanishing near `0`, satisfies `∫_M Θ ∧ ζ = -∫_M f' ∧ ζ`
for every compactly supported closed form `ζ`, where `f'` is the curvature form of any unitary
connection on the line, in particular of the connection defining `Θ`. -/
theorem integralTopForm_cutoffCurrent_wedge_eq_neg (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) =
      -integralTopForm o ((cov'.lineCurvatureForm J).wedge ζ.val) := by
  rw [hL.integralTopForm_lineCurvatureForm_wedge_eq hL' o hζ]
  let Θ : SmoothForm I M ℝ 2 :=
    ⟨_, (hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).mem_smoothBundleForms⟩
  let f : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let τ : SmoothForm I M ℝ 1 :=
    ⟨_, (isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀).mem_smoothBundleForms⟩
  -- `Θ - (0 - f) = Θ + f = d(χ(|α|²) τ)` is exact.
  have hexact : Θ - (0 - f) ∈ exactForms I M 2 := by
    rw [exactForms_succ]
    refine ⟨τ, Subtype.ext ?_⟩
    simp only [Θ, f, τ, mextDerivₗ_apply, zero_sub, sub_neg_eq_add, Submodule.coe_add]
    funext x
    rw [Pi.add_apply, CovariantDerivative.cutoffCurrent_apply, sub_add_cancel]
  rw [integralTopForm_wedge_eq_of_sub_mem_exactForms o hexact hζ,
    integralTopForm_wedge_sub_left o 0 f ((mem_compactlySupportedClosedForms I).1 hζ).1]
  simp [f]

/-- **The pairing of the cutoff current is topological**: on an oriented manifold without
boundary, the cutoff currents of two smooth sections of a Hermitian line, for two unitary
connections and two smooth cutoffs vanishing near `0`, have the same pairing with every compactly
supported closed form. -/
theorem integralTopForm_cutoffCurrent_wedge_eq (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {α α' : Π x : M, V x} (hα : CMDiff ∞ (T% α))
    (hα' : CMDiff ∞ (T% α')) {χ χ' : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ' : ContDiff ℝ ∞ χ') (hχ₀' : χ' =ᶠ[𝓝 0] 0) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov'.cutoffCurrent J χ' α').wedge ζ.val) =
      integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) := by
  rw [hL'.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα' hχ' hχ₀' o hζ,
    hL.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα hχ hχ₀ o hζ]

end CovariantDerivative.IsHermitianLine
