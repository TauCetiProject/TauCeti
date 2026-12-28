/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.DirichletForm
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.LowerSemicontinuous
import TauCeti.MeasureTheory.Function.Lp.LipschitzComp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Contractions operate on the domain of the Dirichlet form

Let `(E, μ, Γ)` be a diffusion triple with closed Dirichlet form `ℰ` on `L²(μ)`, of domain `𝒟(ℰ)`
(`TauCeti.DiffusionTriple.closedDirichletForm`). A *normal contraction* is a function `g : ℝ → ℝ`
with `g 0 = 0` and `|g(r) - g(s)| ≤ |r - s|`, such as `r ↦ |r|`, `r ↦ max r 0` or `r ↦ min r 1`.
This file proves that normal contractions **operate** on `ℰ`: if `u ∈ 𝒟(ℰ)` then `g ∘ u ∈ 𝒟(ℰ)`, and
`ℰ(g ∘ u, g ∘ u) ≤ ℰ(u, u)`. More generally, for a `K`-Lipschitz `g` with `g 0 = 0`,
`ℰ(g ∘ u, g ∘ u) ≤ K² ℰ(u, u)`.

This is the Beurling–Deny property of the form. It is what makes the semigroup of the triple
sub-Markov: positivity preserving and contractive for the `L^∞` norm.

For a smooth `g` and a test function `f ∈ A₀` it is the chain rule `Γ(g(f), g(f)) = g'(f)² Γ(f, f)`
(`TauCeti.DiffusionTriple.dirichletForm_comp_self_le`). An element `u` of `𝒟(ℰ)` is approximated by
test functions `fₙ`, and a Lipschitz `g` by smooth functions `gₙ` with the same Lipschitz constant.
Then `gₘ ∘ fₙ → gₘ ∘ u` as `n → ∞` and `gₘ ∘ u → g ∘ u` as `m → ∞` in `L²(μ)`, a priori not in the
form norm, which is enough because closed forms are lower semicontinuous
(`TauCeti.SemiboundedForm.IsClosed.exists_re_form_self_le_of_tendsto`).

## Main statements

* `TauCeti.DiffusionTriple.compLp_mem_domain_closedDirichletForm`,
  `TauCeti.DiffusionTriple.closedDirichletForm_form_compLp_self_le`: Lipschitz functions vanishing
  at the origin operate on `𝒟(ℰ)`, with `ℰ(g ∘ u, g ∘ u) ≤ K² ℰ(u, u)`.
* `TauCeti.DiffusionTriple.abs_mem_domain_closedDirichletForm`,
  `TauCeti.DiffusionTriple.closedDirichletForm_form_abs_self_le`: the case of the absolute value.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: §3.1.4.
* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: Theorem 1.4.1.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge Tracts in Mathematics 92, Cambridge
  University Press, 1989: Theorems 1.3.2 and 1.3.3.
* D. Chafaï, *MarkovDiffusionOperators*, a Lean formalization of Bakry–Gentil–Ledoux,
  [github.com/djalilchafai/MarkovDiffusionOperators](https://github.com/djalilchafai/MarkovDiffusionOperators)
  (Apache-2.0), which proves the case of the absolute value and of truncation in its file
  `BGL/Semigroup/Markov.lean`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {g : ℝ → ℝ} {K : ℝ≥0}

/-- **Smooth Lipschitz functions operate on test functions**: `ℰ(ψ(f), ψ(f)) ≤ K² ℰ(f, f)` for
`f ∈ A₀` and a smooth `K`-Lipschitz `ψ` with `ψ 0 = 0`. -/
theorem dirichletForm_comp_self_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
    (hK : LipschitzWith K ψ) (f : T.A₀) :
    T.dirichletForm ⟨ψ ∘ f, comp_mem_of_contDiff hψ hψ0 f.property⟩
      ⟨ψ ∘ f, comp_mem_of_contDiff hψ hψ0 f.property⟩ ≤ K ^ 2 * T.dirichletForm f f := by
  have hψf := comp_mem_of_contDiff hψ hψ0 f.property
  rw [dirichletForm_apply, dirichletForm_apply, ← integral_const_mul]
  refine integral_mono_ae (integrable_of_mem (T.Γ_mem _ hψf _ hψf))
    ((integrable_of_mem (T.Γ_mem _ f.property _ f.property)).const_mul _) ?_
  filter_upwards [Γ_comp_self hψ hψ0 f.property, T.Γ_self_nonneg f f.property] with x hx h0
  rw [hx]
  refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) h0
  simpa using norm_deriv_le_of_lipschitz hK (x₀ := (f : E → ℝ) x)

/-- Composing the class of a test function `f` with a smooth Lipschitz function `ψ` gives the class
of `ψ(f)`. -/
theorem compLp_toL2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
    (hK : LipschitzWith K ψ) (f : T.A₀) :
    hK.compLp hψ0 (T.toL2 f) = T.toL2 ⟨ψ ∘ f, comp_mem_of_contDiff hψ hψ0 f.property⟩ :=
  Lp.ext <| (hK.coeFn_compLp hψ0 _).trans <| ((coeFn_toL2 f).fun_comp ψ).trans
    (coeFn_toL2 (T := T) ⟨ψ ∘ f, comp_mem_of_contDiff hψ hψ0 f.property⟩).symm

/-- Smooth Lipschitz functions operate on `𝒟(ℰ)`. -/
private theorem exists_form_compLp_le_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ0 : ψ 0 = 0) (hK : LipschitzWith K ψ) (u : T.closedDirichletForm.domain) :
    ∃ h : hK.compLp hψ0 (u : Lp ℝ 2 T.μ) ∈ T.closedDirichletForm.domain,
      T.closedDirichletForm.form ⟨_, h⟩ ⟨_, h⟩ ≤ K ^ 2 * T.closedDirichletForm.form u u := by
  obtain ⟨f, hfu, hf⟩ := mem_domain_closedDirichletForm_iff.1 u.property
  refine isClosed_closedDirichletForm.exists_re_form_self_le_of_tendsto
    (((hK.continuous_compLp hψ0).tendsto _).comp hfu)
    ((tendsto_dirichletForm_closedDirichletForm_form hfu hf hfu hf).const_mul ((K : ℝ) ^ 2))
    (.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, compLp_toL2 hψ hψ0 hK]
  exact ⟨toL2_mem_domain_closedDirichletForm _, by
    simpa using dirichletForm_comp_self_le hψ hψ0 hK (f n)⟩

/-- Lipschitz functions operate on `𝒟(ℰ)`, membership and energy bound together. -/
private theorem exists_form_compLp_le (hg : LipschitzWith K g) (hg0 : g 0 = 0)
    (u : T.closedDirichletForm.domain) :
    ∃ h : hg.compLp hg0 (u : Lp ℝ 2 T.μ) ∈ T.closedDirichletForm.domain,
      T.closedDirichletForm.form ⟨_, h⟩ ⟨_, h⟩ ≤ K ^ 2 * T.closedDirichletForm.form u u := by
  obtain ⟨φ, hφ, -, hφK, -, hφg⟩ := hg.exists_seq_contDiff_lipschitzWith_tendsto
  -- Normalize the approximations to vanish at the origin.
  have hψ0 (n : ℕ) : φ n 0 - φ n 0 = 0 := sub_self _
  have hψK (n : ℕ) : LipschitzWith K fun r ↦ φ n r - φ n 0 :=
    .of_dist_le_mul fun r s ↦ by simpa using (hφK n).dist_le_mul r s
  exact isClosed_closedDirichletForm.exists_re_form_self_le_of_tendsto
    (hg.tendsto_compLp hg0 hψK hψ0 ENNReal.ofNat_ne_top _
      (.of_forall fun x ↦ by simpa [hg0] using (hφg _).sub (hφg 0)))
    tendsto_const_nhds (.of_forall fun n ↦
      exists_form_compLp_le_of_contDiff ((hφ n).sub contDiff_const) (hψ0 n) (hψK n) u)

/-- **Lipschitz functions operate on the domain of the Dirichlet form**: if `g` is Lipschitz with
`g 0 = 0` and `u ∈ 𝒟(ℰ)`, then `g ∘ u ∈ 𝒟(ℰ)`. -/
theorem compLp_mem_domain_closedDirichletForm (hg : LipschitzWith K g) (hg0 : g 0 = 0)
    {u : Lp ℝ 2 T.μ} (hu : u ∈ T.closedDirichletForm.domain) :
    hg.compLp hg0 u ∈ T.closedDirichletForm.domain :=
  (exists_form_compLp_le hg hg0 ⟨u, hu⟩).1

/-- **Contractions do not increase the Dirichlet form**: `ℰ(g ∘ u, g ∘ u) ≤ K² ℰ(u, u)` for
`u ∈ 𝒟(ℰ)` and a `K`-Lipschitz `g` with `g 0 = 0`. For `K = 1` this is the Beurling–Deny property
of normal contractions, `ℰ(g ∘ u, g ∘ u) ≤ ℰ(u, u)`. -/
theorem closedDirichletForm_form_compLp_self_le (hg : LipschitzWith K g) (hg0 : g 0 = 0)
    (u : T.closedDirichletForm.domain) :
    T.closedDirichletForm.form
        ⟨hg.compLp hg0 (u : Lp ℝ 2 T.μ), compLp_mem_domain_closedDirichletForm hg hg0 u.property⟩
        ⟨hg.compLp hg0 (u : Lp ℝ 2 T.μ), compLp_mem_domain_closedDirichletForm hg hg0 u.property⟩ ≤
      K ^ 2 * T.closedDirichletForm.form u u :=
  (exists_form_compLp_le hg hg0 u).2

/-- If `u ∈ 𝒟(ℰ)` then `|u| ∈ 𝒟(ℰ)`. -/
theorem abs_mem_domain_closedDirichletForm {u : Lp ℝ 2 T.μ}
    (hu : u ∈ T.closedDirichletForm.domain) : |u| ∈ T.closedDirichletForm.domain := by
  rw [← Lp.normLp_real_eq_abs, Lp.normLp_eq_compLp]
  exact compLp_mem_domain_closedDirichletForm lipschitzWith_one_norm norm_zero hu

/-- **Taking absolute values does not increase the Dirichlet form**: `ℰ(|u|, |u|) ≤ ℰ(u, u)` for
`u ∈ 𝒟(ℰ)`. -/
theorem closedDirichletForm_form_abs_self_le (u : T.closedDirichletForm.domain) :
    T.closedDirichletForm.form
        ⟨|(u : Lp ℝ 2 T.μ)|, abs_mem_domain_closedDirichletForm u.property⟩
        ⟨|(u : Lp ℝ 2 T.μ)|, abs_mem_domain_closedDirichletForm u.property⟩ ≤
      T.closedDirichletForm.form u u := by
  simpa only [← Lp.normLp_eq_compLp, Lp.normLp_real_eq_abs, NNReal.coe_one, one_pow, one_mul] using
    closedDirichletForm_form_compLp_self_le lipschitzWith_one_norm norm_zero u

end TauCeti.DiffusionTriple
