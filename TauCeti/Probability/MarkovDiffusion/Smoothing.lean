/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.SemiboundedForm
import TauCeti.Analysis.Semigroups.Generator.Smoothing

/-!
# Smoothing by the semigroup of a diffusion triple

Let `P_t` be the semigroup on `L²(μ)` of a diffusion triple, with generator `L` and closed Dirichlet
form `ℰ`. Since `L` is symmetric and nonpositive, `P_t` regularizes: for `t > 0` it maps all of
`L²(μ)` into the domain `𝒟(L)` of the generator, and `‖L (P_t u)‖₂ ≤ ‖u‖₂ / t`. The energy
`ℰ(P_t u)` is nonincreasing in `t`: on `[0, ∞)` for `u ∈ 𝒟(ℰ)`, and on `(0, ∞)` for every `u`.

The decay of the energy is the case `q = ℰ` of the decay along the semigroup of a semibounded form
(`TauCeti.SemiboundedForm.antitone_form_semigroup_apply_self`).

## Main statements

* `TauCeti.DiffusionTriple.semigroup_mem_domain_generator`: `P_t u ∈ 𝒟(L)` for `t > 0`.
* `TauCeti.DiffusionTriple.norm_generator_semigroup_le_div`: `‖L (P_t u)‖₂ ≤ ‖u‖₂ / t`.
* `TauCeti.DiffusionTriple.closedDirichletForm_form_semigroup_self_le`: `ℰ(P_t u, P_t u) ≤ ℰ(u, u)`.
* `TauCeti.DiffusionTriple.antitone_closedDirichletForm_form_semigroup_self`,
  `TauCeti.DiffusionTriple.closedDirichletForm_form_semigroup_self_le_of_le`: the energy is
  nonincreasing in time.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: §3.1.4.
* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: §1.3.
-/

public section

noncomputable section

open MeasureTheory TauCeti.Semigroups
open scoped InnerProductSpace NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {s t : ℝ≥0}

private theorem isFormalAdjoint_semigroup_generator :
    T.semigroup.toStronglyContinuousSemigroup.generator.IsFormalAdjoint
      T.semigroup.toStronglyContinuousSemigroup.generator := by
  rw [semigroup_generator]
  exact isFormalAdjoint_generator

/-- **The semigroup maps into the domain of the generator**: `P_t u ∈ 𝒟(L)` for every `u ∈ L²(μ)`
and every `t > 0`. -/
theorem semigroup_mem_domain_generator (ht : 0 < t) (u : Lp ℝ 2 T.μ) :
    T.semigroup t u ∈ T.generator.domain := by
  rw [← semigroup_generator]
  exact StronglyContinuousSemigroup.apply_mem_generator_domain_of_isFormalAdjoint
    isFormalAdjoint_semigroup_generator ht u

/-- **The smoothing bound of the semigroup**: `‖L (P_t u)‖₂ ≤ ‖u‖₂ / t` for every `u ∈ L²(μ)` and
every `t > 0`. -/
theorem norm_generator_semigroup_le_div (ht : 0 < t) (u : Lp ℝ 2 T.μ) :
    ‖T.generator ⟨T.semigroup t u, semigroup_mem_domain_generator ht u⟩‖ ≤ ‖u‖ / t := by
  have h := StronglyContinuousSemigroup.norm_generator_apply_le_div
    isFormalAdjoint_semigroup_generator T.semigroup.real_inner_generator_nonpos ht u
  exact (congrArg norm (semigroup_generator_apply _ _)).symm.trans_le h

private theorem semigroup_generator_eq_neg_operator :
    T.semigroup.toStronglyContinuousSemigroup.generator =
      -T.closedDirichletForm.operator dense_domain_closedDirichletForm :=
  T.semigroup_generator.trans T.generator_def

/-- The semigroup preserves the domain `𝒟(ℰ)` of the closed Dirichlet form. -/
theorem semigroup_mem_domain_closedDirichletForm {u : Lp ℝ 2 T.μ}
    (hu : u ∈ T.closedDirichletForm.domain) (t : ℝ≥0) :
    T.semigroup t u ∈ T.closedDirichletForm.domain :=
  SemiboundedForm.semigroup_apply_mem_domain semigroup_generator_eq_neg_operator hu t

/-- **The energy is nonincreasing in time**: `t ↦ ℰ(P_t u, P_t u)` is nonincreasing on `[0, ∞)` for
`u ∈ 𝒟(ℰ)`. -/
theorem antitone_closedDirichletForm_form_semigroup_self (u : T.closedDirichletForm.domain) :
    Antitone fun t : ℝ≥0 ↦ T.closedDirichletForm.form
      ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩
      ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩ :=
  SemiboundedForm.antitone_form_semigroup_apply_self semigroup_generator_eq_neg_operator u

/-- **The energy does not increase along the semigroup**: `ℰ(P_t u, P_t u) ≤ ℰ(u, u)` for
`u ∈ 𝒟(ℰ)`. -/
theorem closedDirichletForm_form_semigroup_self_le (u : T.closedDirichletForm.domain) (t : ℝ≥0) :
    T.closedDirichletForm.form
        ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩
        ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩ ≤
      T.closedDirichletForm.form u u := by
  simpa only [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    StronglyContinuousSemigroup.map_zero_apply] using
    antitone_closedDirichletForm_form_semigroup_self u (zero_le (a := t))

/-- **The energy is nonincreasing at positive times**: `ℰ(P_t u, P_t u) ≤ ℰ(P_s u, P_s u)` for
`0 < s ≤ t` and every `u ∈ L²(μ)`, also outside `𝒟(ℰ)`. -/
theorem closedDirichletForm_form_semigroup_self_le_of_le (hs : 0 < s) (hst : s ≤ t)
    (u : Lp ℝ 2 T.μ) :
    T.closedDirichletForm.form
        ⟨T.semigroup t u, domain_generator_le (semigroup_mem_domain_generator (hs.trans_le hst) u)⟩
        ⟨T.semigroup t u,
          domain_generator_le (semigroup_mem_domain_generator (hs.trans_le hst) u)⟩ ≤
      T.closedDirichletForm.form
        ⟨T.semigroup s u, domain_generator_le (semigroup_mem_domain_generator hs u)⟩
        ⟨T.semigroup s u, domain_generator_le (semigroup_mem_domain_generator hs u)⟩ :=
  SemiboundedForm.form_semigroup_apply_self_le_of_le semigroup_generator_eq_neg_operator hs hst u

end TauCeti.DiffusionTriple
