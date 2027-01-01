/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.FormCurrent
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic

/-!
# Currents of cohomologous forms

Let `M` be an oriented manifold without boundary. The current `[A] ζ = ∫_M A ∧ ζ` of a smooth form
`A` (`TauCeti.Manifold.Orientation.formCurrent`) takes the same value as the current of `B` on every
compactly supported closed form, if `A - B` is exact
(`TauCeti.Manifold.Orientation.formCurrent_apply_ofSmoothForm_eq_of_sub_mem_exactForms`). So the
values of the current of a closed form on closed forms depend only on its de Rham class, and they
persist in weak limits of currents of forms in a fixed class.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {k l : ℕ}

/-- **Currents of cohomologous forms agree on closed forms.** If `A - B` is exact, then
`∫ A ∧ φ = ∫ B ∧ φ` for every compactly supported closed form `φ`, in terms of the currents of `A`
and `B`. The primitive of `A - B` need not be compactly supported. -/
theorem formCurrent_apply_ofSmoothForm_eq_of_sub_mem_exactForms
    (o : Manifold.Orientation I M (Fin (k + l))) {A B : SmoothForm I M ℝ k}
    (hAB : A - B ∈ exactForms I M k) {φ : SmoothForm I M ℝ l}
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val)) (hφ : φ.IsClosed) :
    o.formCurrent A.val (TestForm.ofSmoothForm φ hc) =
      o.formCurrent B.val (TestForm.ofSmoothForm φ hc) := by
  rw [formCurrent_apply o ((isSmoothForm_def ∞ _).1 A.isSmoothForm).continuous,
    formCurrent_apply o ((isSmoothForm_def ∞ _).1 B.isSmoothForm).continuous,
    TestForm.coe_formEquiv_ofSmoothForm]
  exact integralTopForm_wedge_eq_of_sub_mem_exactForms o hAB
    ((mem_compactlySupportedClosedForms I).2 ⟨(mem_compactlySupportedForms I).2 hc,
      (mem_closedForms I φ).2 ((SmoothForm.isClosed_def φ).1 hφ)⟩)

end TauCeti.Manifold.Orientation
