/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.Smoothing
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Smoothing by the semigroup of a diffusion triple

Let `P_t` be the semigroup on `L²(μ)` of a diffusion triple, with generator `L` and closed Dirichlet
form `ℰ`. Since `L` is symmetric and nonpositive, `P_t` regularizes: for `t > 0` it maps all of
`L²(μ)` into the domain `𝒟(L)` of the generator, and `‖L (P_t u)‖₂ ≤ ‖u‖₂ / t`. The energy
`ℰ(P_t u)` is nonincreasing in `t`: on `[0, ∞)` for `u ∈ 𝒟(ℰ)`, and on `(0, ∞)` for every `u`.

For `u ∈ 𝒟(L)` the monotonicity of the energy holds for every semigroup with symmetric generator
(`TauCeti.Semigroups.StronglyContinuousSemigroup.antitone_neg_inner_generator_apply`), hence it
holds on `(0, ∞)` for every `u`. For `u ∈ 𝒟(ℰ)` and `t > 0` one has
`ℰ(P_{2t} u, u) = -⟪L (P_t u), P_t u⟫ = ℰ(P_t u, P_t u)`, so that

`0 ≤ ℰ(P_{2t} u - u, P_{2t} u - u) = ℰ(P_{2t} u, P_{2t} u) - 2 ℰ(P_t u, P_t u) + ℰ(u, u)`,

and `ℰ(P_{2t} u, P_{2t} u) ≤ ℰ(P_t u, P_t u)` gives `ℰ(P_t u, P_t u) ≤ ℰ(u, u)`.

## Main statements

* `TauCeti.DiffusionTriple.semigroup_mem_domain_generator`: `P_t u ∈ 𝒟(L)` for `t > 0`.
* `TauCeti.DiffusionTriple.norm_generator_semigroup_le_div`: `‖L (P_t u)‖₂ ≤ ‖u‖₂ / t`.
* `TauCeti.DiffusionTriple.closedDirichletForm_semigroup_self_le`: `ℰ(P_t u, P_t u) ≤ ℰ(u, u)`.
* `TauCeti.DiffusionTriple.antitone_closedDirichletForm_semigroup`,
  `TauCeti.DiffusionTriple.closedDirichletForm_semigroup_self_le_of_le`: the energy is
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

private theorem semigroup_generator_apply {u : Lp ℝ 2 T.μ}
    (hu : u ∈ T.semigroup.toStronglyContinuousSemigroup.generator.domain)
    (hu' : u ∈ T.generator.domain) :
    T.semigroup.toStronglyContinuousSemigroup.generator ⟨u, hu⟩ = T.generator ⟨u, hu'⟩ :=
  LinearPMap.congr_fun T.semigroup_generator hu hu'

private theorem semigroup_sub_apply (hst : s ≤ t) (u : Lp ℝ 2 T.μ) :
    T.semigroup (t - s) (T.semigroup s u) = T.semigroup t u :=
  T.semigroup.toStronglyContinuousSemigroup.map_tsub_apply_apply hst u

/-- The semigroup preserves the domain of the generator. -/
theorem semigroup_mem_domain_generator_of_mem {u : Lp ℝ 2 T.μ} (hu : u ∈ T.generator.domain)
    (t : ℝ≥0) : T.semigroup t u ∈ T.generator.domain := by
  rw [← semigroup_generator] at hu ⊢
  exact T.semigroup.map_mem_generator_domain t hu

/-- The generator commutes with the semigroup on `𝒟(L)`. -/
theorem generator_semigroup (u : T.generator.domain) (t : ℝ≥0) :
    T.generator ⟨T.semigroup t u, semigroup_mem_domain_generator_of_mem u.property t⟩ =
      T.semigroup t (T.generator u) := by
  have hu : (u : Lp ℝ 2 T.μ) ∈ T.semigroup.toStronglyContinuousSemigroup.generator.domain := by
    rw [semigroup_generator]
    exact u.property
  have h := T.semigroup.generator_map_generator_domain t ⟨u, hu⟩
  rw [semigroup_generator_apply hu u.property] at h
  exact (semigroup_generator_apply (T.semigroup.map_mem_generator_domain t hu) _).symm.trans h

/-- **The semigroup maps into the domain of the generator**: `P_t u ∈ 𝒟(L)` for every `u ∈ L²(μ)`
and every `t > 0`. -/
theorem semigroup_mem_domain_generator (ht : 0 < t) (u : Lp ℝ 2 T.μ) :
    T.semigroup t u ∈ T.generator.domain := by
  rw [← semigroup_generator]
  exact StronglyContinuousSemigroup.apply_mem_domain_of_isFormalAdjoint
    isFormalAdjoint_semigroup_generator ht u

/-- **The smoothing bound of the semigroup**: `‖L (P_t u)‖₂ ≤ ‖u‖₂ / t` for every `u ∈ L²(μ)` and
every `t > 0`. -/
theorem norm_generator_semigroup_le_div (ht : 0 < t) (u : Lp ℝ 2 T.μ) :
    ‖T.generator ⟨T.semigroup t u, semigroup_mem_domain_generator ht u⟩‖ ≤ ‖u‖ / t := by
  have h := StronglyContinuousSemigroup.norm_generator_apply_le_div
    isFormalAdjoint_semigroup_generator T.semigroup.real_inner_generator_nonpos ht u
  exact (congrArg norm (semigroup_generator_apply _ _)).symm.trans_le h

/-- The semigroup preserves the domain `𝒟(ℰ)` of the closed Dirichlet form. -/
theorem semigroup_mem_domain_closedDirichletForm {u : Lp ℝ 2 T.μ}
    (hu : u ∈ T.closedDirichletForm.domain) (t : ℝ≥0) :
    T.semigroup t u ∈ T.closedDirichletForm.domain := by
  rcases eq_zero_or_pos t with rfl | ht
  · rwa [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      StronglyContinuousSemigroup.map_zero_apply]
  · exact domain_generator_le (semigroup_mem_domain_generator ht u)

/-- The energy does not increase along the semigroup when the initial value lies in `𝒟(L)`. -/
private theorem closedDirichletForm_semigroup_self_le_of_mem_domain_generator
    (u : T.generator.domain) (t : ℝ≥0) :
    T.closedDirichletForm.form
        ⟨T.semigroup t u, domain_generator_le (semigroup_mem_domain_generator_of_mem u.property t)⟩
        ⟨T.semigroup t u,
          domain_generator_le (semigroup_mem_domain_generator_of_mem u.property t)⟩ ≤
      T.closedDirichletForm.form ⟨u, domain_generator_le u.property⟩
        ⟨u, domain_generator_le u.property⟩ := by
  have h := StronglyContinuousSemigroup.antitone_neg_inner_generator_apply
    (S := T.semigroup.toStronglyContinuousSemigroup) isFormalAdjoint_semigroup_generator
    ⟨u, by rw [semigroup_generator]; exact u.property⟩ (zero_le (a := t))
  simp only [StronglyContinuousSemigroup.map_zero_apply] at h
  rw [semigroup_generator_apply _ u.property, semigroup_generator_apply
    (u := T.semigroup.toStronglyContinuousSemigroup t u) _
    (semigroup_mem_domain_generator_of_mem u.property t)] at h
  rw [closedDirichletForm_form_eq_neg_inner_generator u,
    closedDirichletForm_form_eq_neg_inner_generator
      ⟨T.semigroup t u, semigroup_mem_domain_generator_of_mem u.property t⟩]
  exact h

/-- **The energy does not increase along the semigroup**: `ℰ(P_t u, P_t u) ≤ ℰ(u, u)` for
`u ∈ 𝒟(ℰ)`. -/
theorem closedDirichletForm_semigroup_self_le (u : T.closedDirichletForm.domain) (t : ℝ≥0) :
    T.closedDirichletForm.form
        ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩
        ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩ ≤
      T.closedDirichletForm.form u u := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact le_of_eq (by simp only [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      StronglyContinuousSemigroup.map_zero_apply])
  set v : T.generator.domain :=
    ⟨T.semigroup t (u : Lp ℝ 2 T.μ), semigroup_mem_domain_generator ht _⟩
  set w : T.generator.domain :=
    ⟨T.semigroup t (v : Lp ℝ 2 T.μ), semigroup_mem_domain_generator ht _⟩
  -- `ℰ(P_t v, u) = -⟪P_t (L v), u⟫ = -⟪L v, P_t u⟫ = ℰ(v, v)` for `v = P_t u`.
  have hcross : T.closedDirichletForm.form ⟨w, domain_generator_le w.property⟩ u =
      T.closedDirichletForm.form ⟨v, domain_generator_le v.property⟩
        ⟨v, domain_generator_le v.property⟩ := by
    rw [closedDirichletForm_form_eq_neg_inner_generator,
      closedDirichletForm_form_eq_neg_inner_generator, generator_semigroup v t,
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (T.isSelfAdjoint_semigroup t)).apply_clm]
  have hle := closedDirichletForm_semigroup_self_le_of_mem_domain_generator v t
  have hsymm := T.closedDirichletForm.form_apply_eq_star u ⟨w, domain_generator_le w.property⟩
  have hnonneg := T.closedDirichletForm_form_self_nonneg
    (⟨w, domain_generator_le w.property⟩ - u)
  simp only [map_sub, LinearMap.sub_apply, hcross, hsymm, star_trivial] at hnonneg
  linarith

/-- **The energy is nonincreasing in time**: `t ↦ ℰ(P_t u, P_t u)` is nonincreasing on `[0, ∞)` for
`u ∈ 𝒟(ℰ)`. -/
theorem antitone_closedDirichletForm_semigroup (u : T.closedDirichletForm.domain) :
    Antitone fun t : ℝ≥0 ↦ T.closedDirichletForm.form
      ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩
      ⟨T.semigroup t u, semigroup_mem_domain_closedDirichletForm u.property t⟩ := by
  intro s t hst
  have h := closedDirichletForm_semigroup_self_le
    ⟨T.semigroup s u, semigroup_mem_domain_closedDirichletForm u.property s⟩ (t - s)
  simp only [semigroup_sub_apply hst] at h
  exact h

/-- **The energy is nonincreasing at positive times**: `ℰ(P_t u, P_t u) ≤ ℰ(P_s u, P_s u)` for
`0 < s ≤ t` and every `u ∈ L²(μ)`, also outside `𝒟(ℰ)`. -/
theorem closedDirichletForm_semigroup_self_le_of_le (hs : 0 < s) (hst : s ≤ t)
    (u : Lp ℝ 2 T.μ) :
    T.closedDirichletForm.form
        ⟨T.semigroup t u, domain_generator_le (semigroup_mem_domain_generator (hs.trans_le hst) u)⟩
        ⟨T.semigroup t u,
          domain_generator_le (semigroup_mem_domain_generator (hs.trans_le hst) u)⟩ ≤
      T.closedDirichletForm.form
        ⟨T.semigroup s u, domain_generator_le (semigroup_mem_domain_generator hs u)⟩
        ⟨T.semigroup s u, domain_generator_le (semigroup_mem_domain_generator hs u)⟩ := by
  have h := closedDirichletForm_semigroup_self_le
    ⟨T.semigroup s u, domain_generator_le (semigroup_mem_domain_generator hs u)⟩ (t - s)
  simp only [semigroup_sub_apply hst] at h
  exact h

end TauCeti.DiffusionTriple
