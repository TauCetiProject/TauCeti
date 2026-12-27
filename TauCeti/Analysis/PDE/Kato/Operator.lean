/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Accretive
public import TauCeti.Analysis.PDE.EnergyForm.Complex
import TauCeti.Analysis.Sobolev.W1p.Complex.WholeSpace

/-!
# The operator `-div A∇` with complex coefficients

Let `Ω ⊆ ℝ^ι` be open, `μ` an additive Haar measure and `A` a field of complex matrices, essentially
bounded on `Ω`. This file defines the operator `L = -div A∇` in `L²(Ω; ℂ)` as the operator of the
form `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` (`TauCeti.PDE.energyFormComplexW12L`) on `W^{1,2}(Ω; ℂ)`: a
function `u` is in its domain if `u ∈ W^{1,2}(Ω; ℂ)` and `J(u, v) = ⟪L u, v⟫` for some
`L u ∈ L²(Ω; ℂ)` and all `v ∈ W^{1,2}(Ω; ℂ)`. No symmetry of `A` is assumed. If `Ω` is not the whole
space, this is the operator with Neumann boundary conditions.

## Main declarations

* `TauCeti.PDE.neumannOperatorComplex`: the operator, the case of
  `ContinuousLinearMap.closedFormOperator` for the form above
  (`TauCeti.PDE.neumannOperatorComplex_eq_closedFormOperator`), with its domain
  `TauCeti.PDE.mem_domain_neumannOperatorComplex_iff`,
  `TauCeti.PDE.value_mem_domain_neumannOperatorComplex`, its values
  `TauCeti.PDE.neumannOperatorComplex_apply_eq`, the form identity
  `TauCeti.PDE.inner_neumannOperatorComplex`, its graph
  `TauCeti.PDE.mem_graph_neumannOperatorComplex_iff` and its restrictions
  `TauCeti.PDE.le_neumannOperatorComplex_iff`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.isMaximalAccretive_neumannOperatorComplex`: if `A` is
  uniformly elliptic on `Ω`, then `L` is maximal accretive.
* `TauCeti.PDE.IsUniformlyEllipticComplex.eq_neumannOperatorComplex_of_isMaximalAccretive`: if `A`
  is uniformly elliptic on `Ω`, then `L` is the only maximal accretive operator represented by `J`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.adjoint_neumannOperatorComplex`: if `A` is uniformly
  elliptic on `Ω`, then the adjoint of `L` is the operator of the conjugate transpose field `Aᴴ`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.div_mul_norm_inner_neumannOperatorComplex_le_re`: if `A`
  is uniformly elliptic on `Ω` with constants `λ ≤ Λ`, then the numerical range of `L` lies in the
  sector of half-angle `arccos (λ / Λ)`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.ker_neumannOperatorComplex_top_eq_bot`: if `A` is
  uniformly elliptic on all of `ℝ^ι`, with `ι` nonempty, then `L` is injective.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato square
  root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002), 633–654.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}

/-- The operator `L = -div A∇` in `L²(Ω; ℂ)` of a field `A` of complex matrices that is essentially
bounded on `Ω`: the operator of the form `TauCeti.PDE.energyFormComplexW12L` on `W^{1,2}(Ω; ℂ)`.
Taking all of `W^{1,2}(Ω; ℂ)` as the form domain gives Neumann boundary conditions. -/
def neumannOperatorComplex
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) :
    Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  ComplexW12.value.closedFormOperator ComplexW12.value_injective ComplexW12.denseRange_value
    (energyFormComplexW12L hA)

/-- The operator `-div A∇` is the operator represented by `energyFormComplexW12L`. -/
theorem neumannOperatorComplex_eq_closedFormOperator
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω)) :
    neumannOperatorComplex hA =
      ComplexW12.value.closedFormOperator ComplexW12.value_injective ComplexW12.denseRange_value
        (energyFormComplexW12L hA) :=
  (rfl)

/-- **Domain of `-div A∇`.** A function `x ∈ L²(Ω; ℂ)` lies in it exactly when `x` is the value of
some `u ∈ W^{1,2}(Ω; ℂ)` for which some `h ∈ L²(Ω; ℂ)` satisfies `J(u, v) = ⟪h, v⟫` for all `v`. -/
theorem mem_domain_neumannOperatorComplex_iff
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    {x : Lp ℂ 2 (μ.restrict Ω)} :
    x ∈ (neumannOperatorComplex hA).domain ↔
      ∃ u : ComplexW12 μ Ω, ComplexW12.value u = x ∧
        ∃ h : Lp ℂ 2 (μ.restrict Ω), ∀ v,
          energyFormComplexW12L hA u v = ⟪h, ComplexW12.value v⟫_ℂ :=
  ContinuousLinearMap.mem_domain_closedFormOperator_iff _ _ _ _

/-- If `J(u, v) = ⟪h, v⟫` for all `v`, then `u` lies in the domain of `-div A∇`. -/
theorem value_mem_domain_neumannOperatorComplex
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    {u : ComplexW12 μ Ω} {h : Lp ℂ 2 (μ.restrict Ω)}
    (hu : ∀ v, energyFormComplexW12L hA u v = ⟪h, ComplexW12.value v⟫_ℂ) :
    ComplexW12.value u ∈ (neumannOperatorComplex hA).domain :=
  ContinuousLinearMap.apply_mem_domain_closedFormOperator _ _ _ _ hu

/-- **Values of `-div A∇`.** If `x` in the domain is the value of `u ∈ W^{1,2}(Ω; ℂ)` and
`J(u, v) = ⟪h, v⟫` for all `v`, then `-div A∇` sends `x` to `h`. -/
theorem neumannOperatorComplex_apply_eq
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    {x : (neumannOperatorComplex hA).domain} {u : ComplexW12 μ Ω} {h : Lp ℂ 2 (μ.restrict Ω)}
    (hx : ComplexW12.value u = x)
    (hu : ∀ v, energyFormComplexW12L hA u v = ⟪h, ComplexW12.value v⟫_ℂ) :
    neumannOperatorComplex hA x = h :=
  ContinuousLinearMap.closedFormOperator_apply_eq _ _ _ _ hx hu

/-- **Form identity of `L = -div A∇`.** If `x` in the domain is the value of `u ∈ W^{1,2}(Ω; ℂ)`,
then `⟪L x, v⟫ = J(u, v)` for every `v ∈ W^{1,2}(Ω; ℂ)`. -/
theorem inner_neumannOperatorComplex
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    {x : (neumannOperatorComplex hA).domain} {u : ComplexW12 μ Ω} (hx : ComplexW12.value u = x)
    (v : ComplexW12 μ Ω) :
    ⟪neumannOperatorComplex hA x, ComplexW12.value v⟫_ℂ = energyFormComplexW12L hA u v :=
  ContinuousLinearMap.inner_closedFormOperator _ _ _ _ hx v

/-- **Graph of `-div A∇`.** The pair `(x, h)` lies in it exactly when `x` is the value of some
`u ∈ W^{1,2}(Ω; ℂ)` with `J(u, v) = ⟪h, v⟫` for all `v`. -/
theorem mem_graph_neumannOperatorComplex_iff
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    {p : Lp ℂ 2 (μ.restrict Ω) × Lp ℂ 2 (μ.restrict Ω)} :
    p ∈ (neumannOperatorComplex hA).graph ↔
      ∃ u : ComplexW12 μ Ω, ComplexW12.value u = p.1 ∧
        ∀ v, energyFormComplexW12L hA u v = ⟪p.2, ComplexW12.value v⟫_ℂ :=
  ContinuousLinearMap.mem_graph_closedFormOperator_iff _ _ _ _

/-- **Restrictions of `-div A∇`.** A partial linear operator `T` in `L²(Ω; ℂ)` is a restriction of
`-div A∇` exactly when every `x` in its domain is the value of some `u ∈ W^{1,2}(Ω; ℂ)` with
`J(u, v) = ⟪T x, v⟫` for all `v`. -/
theorem le_neumannOperatorComplex_iff
    (hA : MemLp (fun x => toEuclideanCLM (𝕜 := ℂ) (A x)) ∞ (μ.restrict Ω))
    {T : Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω)} :
    T ≤ neumannOperatorComplex hA ↔
      ∀ x : T.domain, ∃ u : ComplexW12 μ Ω,
        ComplexW12.value u = (x : Lp ℂ 2 (μ.restrict Ω)) ∧
          ∀ v, energyFormComplexW12L hA u v = ⟪T x, ComplexW12.value v⟫_ℂ :=
  ContinuousLinearMap.le_closedFormOperator_iff _ _ _ _

namespace IsUniformlyEllipticComplex

variable {lam Lam : ℝ}

/-- If `A` is uniformly elliptic on `Ω`, then the operator `-div A∇` in `L²(Ω; ℂ)` is maximal
accretive. -/
theorem isMaximalAccretive_neumannOperatorComplex
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) :
    (neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM).IsMaximalAccretive :=
  ContinuousLinearMap.isMaximalAccretive_closedFormOperator _ _ _ _
    hA.re_energyFormComplexW12L_self_nonneg hA.pos
    hA.mul_norm_sq_le_re_energyFormComplexW12L_self_add_mul_norm_value_sq

/-- **Uniqueness of `-div A∇`.** If `A` is uniformly elliptic on `Ω`, then `-div A∇` is the only
maximal accretive operator `T` in `L²(Ω; ℂ)` that the form represents: every `x` in the domain of
`T` is the value of some `u ∈ W^{1,2}(Ω; ℂ)` with `J(u, v) = ⟪T x, v⟫` for all `v`. -/
theorem eq_neumannOperatorComplex_of_isMaximalAccretive
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    {T : Lp ℂ 2 (μ.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (μ.restrict Ω)} (hT : T.IsMaximalAccretive)
    (hrep : ∀ x : T.domain, ∃ u : ComplexW12 μ Ω,
      ComplexW12.value u = (x : Lp ℂ 2 (μ.restrict Ω)) ∧
        ∀ v, energyFormComplexW12L hA.memLp_top_toEuclideanCLM u v =
          ⟪T x, ComplexW12.value v⟫_ℂ) :
    T = neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM :=
  (ContinuousLinearMap.existsUnique_maximalAccretive_of_closed_form ComplexW12.value
    ComplexW12.value_injective ComplexW12.denseRange_value
    (energyFormComplexW12L hA.memLp_top_toEuclideanCLM)
    hA.re_energyFormComplexW12L_self_nonneg hA.pos
    hA.mul_norm_sq_le_re_energyFormComplexW12L_self_add_mul_norm_value_sq).unique
    ⟨hT, hrep⟩ ⟨hA.isMaximalAccretive_neumannOperatorComplex,
      (le_neumannOperatorComplex_iff _).1 le_rfl⟩

/-- If `A` is uniformly elliptic on `Ω`, then the adjoint of the operator `-div A∇` in `L²(Ω; ℂ)` is
the operator `-div Aᴴ∇` of the conjugate transpose field. -/
theorem adjoint_neumannOperatorComplex (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) :
    (neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM).adjoint =
      neumannOperatorComplex hA.conjTranspose.memLp_top_toEuclideanCLM :=
  ContinuousLinearMap.adjoint_closedFormOperator_of_garding _ _ _ _ _ hA.pos
    hA.mul_norm_sq_le_re_energyFormComplexW12L_self_add_mul_norm_value_sq
    (energyFormComplexW12L_conjTranspose _ _)

/-- If `A` is uniformly elliptic on `Ω` with constants `λ ≤ Λ`, then the numerical range of the
operator `L = -div A∇` in `L²(Ω; ℂ)` lies in the sector of half-angle `arccos (λ / Λ)`:
`(λ / Λ) ‖⟪L x, x⟫‖ ≤ Re ⟪L x, x⟫` for every `x` in the domain of `L`. -/
theorem div_mul_norm_inner_neumannOperatorComplex_le_re
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    (x : (neumannOperatorComplex (Ω := Ω) hA.memLp_top_toEuclideanCLM).domain) :
    lam / Lam * ‖⟪neumannOperatorComplex _ x, (x : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ‖ ≤
      (⟪neumannOperatorComplex _ x, (x : Lp ℂ 2 (μ.restrict Ω))⟫_ℂ).re := by
  obtain ⟨u, hu, -⟩ := (mem_domain_neumannOperatorComplex_iff _).1 x.property
  rw [← hu, inner_neumannOperatorComplex _ hu u]
  have hnorm : ‖energyFormComplexW12L hA.memLp_top_toEuclideanCLM u u‖ ≤
      Lam * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient u‖ :=
    (norm_energyFormComplexW12L_apply_le _ u u).trans (by
      gcongr
      exact hA.norm_toLp_toEuclideanCLM_le)
  have hre := mul_norm_gradient_sq_le_re_energyFormComplexW12L_self
    hA.memLp_top_toEuclideanCLM hA.accretive u
  rw [div_mul_eq_mul_div, div_le_iff₀ hA.upper_pos]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hA.pos.le,
    mul_le_mul_of_nonneg_left hre hA.upper_pos.le]

/-- **Injectivity of `-div A∇` on the whole space.** For `ι` nonempty, if `A` is uniformly elliptic
on `ℝ^ι`, then the operator `-div A∇` in `L²(ℝ^ι; ℂ)` has trivial kernel. On a nonempty open
set of finite measure this fails, since the constants are in the kernel. -/
theorem ker_neumannOperatorComplex_top_eq_bot [Nonempty ι]
    (hA : IsUniformlyEllipticComplex (μ.restrict (⊤ : Opens (EuclideanSpace ℝ ι))) A lam Lam) :
    (neumannOperatorComplex (Ω := ⊤) hA.memLp_top_toEuclideanCLM).ker = ⊥ := by
  refine ContinuousLinearMap.ker_closedFormOperator_eq_bot _ _ _ _ fun u hu =>
    ComplexW12.eq_zero_of_gradient_eq_zero ?_
  have h := mul_norm_gradient_sq_le_re_energyFormComplexW12L_self
    hA.memLp_top_toEuclideanCLM hA.accretive u
  rw [hu, Complex.zero_re] at h
  exact norm_eq_zero.1 (sq_eq_zero_iff.1
    ((nonpos_of_mul_nonpos_right h hA.pos).antisymm (sq_nonneg _)))

end IsUniformlyEllipticComplex

end TauCeti.PDE
