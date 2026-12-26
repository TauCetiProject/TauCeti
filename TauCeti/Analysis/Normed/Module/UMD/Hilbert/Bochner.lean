/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Hilbert
import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
import TauCeti.Analysis.Normed.Module.UMD.Sequence
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteRepresentability

/-!
# Sharp UMD constants of Hilbert-valued Bochner spaces

Let `H` be a real or complex inner product space, `ν` an arbitrary measure and `p > 1` a
testing exponent. When the integrability exponent `q` lies between `2` and `p`, including
both endpoints, the optimal UMD constant of the Bochner space `L^q(ν; H)` at exponent `p` is
at most `max p (Real.conjExponent p) - 1`. It is equal to this value when `H` is nonzero and
`ν` has a measurable set of positive finite mass. At `q = 2` the Bochner space is itself a
Hilbert space, and taking `H` to be the scalar field recovers the scalar Lebesgue spaces.

The upper bound uses finite representability: `L^q(ν; H)` is finitely representable in
scalar `L^q(ν ⊗ γ)` for the standard Gaussian law `γ`, which in turn is finitely representable
in the scalar sequence space `ℓ^q`. Optimal UMD constants cannot increase along finite
representability, and the sharp constant of scalar `ℓ^q` is known for `q` between `2` and `p`.
The universal lower bound on nonzero spaces gives equality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, 4.2.22, pp. 297–298.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UMD

variable {α H : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup H]
  {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- For a real inner product space `H` and an arbitrary measure, the UMD constant of
`L^q(ν; H)` at exponent `p > 1` is at most `max p (Real.conjExponent p) - 1` whenever `q`
lies between `2` and `p`. -/
theorem beta_hilbertLp_real_le [InnerProductSpace ℝ H] (hp : 1 < p)
    (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta ℝ (Lp H (.ofReal q) ν) (.ofReal p) ≤ .ofReal (max p (Real.conjExponent p) - 1) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  calc beta ℝ (Lp H (.ofReal q) ν) (.ofReal p)
      ≤ beta ℝ (lp (fun _ : ℕ ↦ ℝ) (.ofReal q)) (.ofReal p) :=
        (((gaussianReal 0 1).finitelyRepresentable_bochner_hilbert_real ν H
          ENNReal.ofReal_ne_top).trans
            (finitelyRepresentable_Lp_lp ℝ ℝ ENNReal.ofReal_ne_top _)).beta_le _
    _ = _ := beta_lp_real_between hp hq

/-- For a complex inner product space `H` and an arbitrary measure, the complex-phase UMD
constant of `L^q(ν; H)` at exponent `p > 1` is at most `max p (Real.conjExponent p) - 1`
whenever `q` lies between `2` and `p`. -/
theorem beta_hilbertLp_complex_le [InnerProductSpace ℂ H] (hp : 1 < p)
    (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta ℂ (Lp H (.ofReal q) ν) (.ofReal p) ≤ .ofReal (max p (Real.conjExponent p) - 1) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  calc beta ℂ (Lp H (.ofReal q) ν) (.ofReal p)
      ≤ beta ℂ (lp (fun _ : ℕ ↦ ℂ) (.ofReal q)) (.ofReal p) :=
        (((gaussianReal 0 1).finitelyRepresentable_bochner_hilbert_complex ν H
          ENNReal.ofReal_ne_top).trans
            (finitelyRepresentable_Lp_lp ℂ ℂ ENNReal.ofReal_ne_top _)).beta_le _
    _ = _ := beta_lp_complex_between hp hq

/-- The sharp UMD constant of real Hilbert-valued `L^q(ν; H)` at exponent `p > 1` is
`max p (Real.conjExponent p) - 1` whenever `q` lies between `2` and `p`, including both
endpoints, `H` is nonzero and `ν` has a measurable set of positive finite mass. -/
@[simp]
theorem beta_hilbertLp_real_between [InnerProductSpace ℝ H] [Nontrivial H]
    (hν : ∃ s : Set α, MeasurableSet s ∧ ν s ≠ 0 ∧ ν s ≠ ∞) (hp : 1 < p)
    (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta ℝ (Lp H (.ofReal q) ν) (.ofReal p) = .ofReal (max p (Real.conjExponent p) - 1) := by
  have : Nontrivial (Lp H (.ofReal q) ν) :=
    (nontrivial_Lp_iff ENNReal.ofReal_ne_top).2 ⟨inferInstance, hν⟩
  exact (beta_hilbertLp_real_le hp hq).antisymm (max_conjExponent_sub_one_le_beta hp)

/-- The sharp complex-phase UMD constant of complex Hilbert-valued `L^q(ν; H)` at exponent
`p > 1` is `max p (Real.conjExponent p) - 1` whenever `q` lies between `2` and `p`, including
both endpoints, `H` is nonzero and `ν` has a measurable set of positive finite mass. -/
@[simp]
theorem beta_hilbertLp_complex_between [InnerProductSpace ℂ H] [Nontrivial H]
    (hν : ∃ s : Set α, MeasurableSet s ∧ ν s ≠ 0 ∧ ν s ≠ ∞) (hp : 1 < p)
    (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta ℂ (Lp H (.ofReal q) ν) (.ofReal p) = .ofReal (max p (Real.conjExponent p) - 1) := by
  have : Nontrivial (Lp H (.ofReal q) ν) :=
    (nontrivial_Lp_iff ENNReal.ofReal_ne_top).2 ⟨inferInstance, hν⟩
  exact (beta_hilbertLp_complex_le hp hq).antisymm (max_conjExponent_sub_one_le_beta hp)

end TauCeti.UMD
