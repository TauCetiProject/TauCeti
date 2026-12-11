/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Strip.Translation

/-!
# Differentiating the translation action on `W^{1,p}` of the cylinder

Translation in the `s` direction acts on the Sobolev space `W^{1,p}(ℝ × S¹, V)` of the cylinder
by linear isometries (`TauCeti.StripSobolev.translate`). Its orbit maps lose a derivative: the
value `b ↦ ξ (· + b, ·)` of the translates of an element `ξ` is differentiable as a map into
`Lᵖ(ℝ × S¹, V)`, with derivative the translate of the `s`-derivative `ξ_s`
(`TauCeti.CylinderSobolev.hasDerivAt_valueL_translate`), and for `p < ∞` it is continuously
differentiable (`TauCeti.CylinderSobolev.contDiff_valueL_translate`). For `p = ∞` the space is
only the closure of the test sections, not `W^{1,∞}`. These are the cylinder cases
of `TauCeti.StripSobolev.hasDerivAt_fst_translateLp` and
`TauCeti.StripSobolev.contDiff_fst_translateLp`: the test sections of the cylinder are `C²` and
vanish for `|s|` large.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The test sections of the cylinder are `C¹` and vanish for `|s|` large. -/
private theorem contDiff_and_exists_of_mem_testSection {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection V) :
    ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  ⟨(mem_testSection_iff.1 hξ).1.of_le (by norm_num), (mem_testSection_iff.1 hξ).2.2⟩

/-- **The derivative of the translation orbit in `W^{1,p}(ℝ × S¹, V)`.** For every `1 ≤ p ≤ ∞`,
the value `b ↦ ξ (· + b, ·)` of the translates of an element `ξ` of
`TauCeti.CylinderSobolev.W1p V p` has derivative `ξ_s (· + a, ·)` in `Lᵖ(ℝ × S¹, V)` at every `a`.
For `p < ∞` this is the Sobolev space of the cylinder; for `p = ∞` it is only the closure of the
test sections, not `W^{1,∞}`. -/
theorem hasDerivAt_valueL_translate (x : W1p V p) (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ valueL p (translate p (testSection V) b x))
      (derivSL p (translate p (testSection V) a x)) a := by
  simp only [valueL_eq_compLpL, derivSL_eq_compLpL, coe_translate]
  exact hasDerivAt_fst_translateLp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property a

/-- **The translation orbit in `W^{1,p}(ℝ × S¹, V)` is `C¹` into `Lᵖ`** for `p < ∞`. -/
theorem contDiff_valueL_translate (hp : p ≠ ∞) (x : W1p V p) :
    ContDiff ℝ 1 fun b : ℝ ↦ valueL p (translate p (testSection V) b x) := by
  simp only [valueL_eq_compLpL, coe_translate]
  exact contDiff_fst_translateLp hp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property

end TauCeti.CylinderSobolev
