/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ZeroBoundaryApproximation

/-!
# The Aubin–Nitsche duality estimate for Lagrange elements

On a Lipschitz domain `Ω ⊆ ℝᵈ`, `1 ≤ d ≤ 3`, on which the Dirichlet problem for `-Δ` is `H²`
regular, a function `e ∈ H¹₀(Ω)` that is orthogonal in the Dirichlet form to the zero-boundary
Lagrange functions of positive degree on a shape-regular mesh of size `h` satisfies

`‖e‖_{L²} ≤ C h ‖∇e‖_{L²}`

(`TauCeti.exists_norm_value_le_mul_meshSize_mul_norm_gradient`). The dual solution is in `H²(Ω)`,
and it is approximated to first order by Lagrange functions with zero boundary values. The estimate
applies to the error of the energy projection onto the finite element space, and it gives the
approximation property of multigrid methods.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.4.3, p. 162.
-/

public section

open MeasureTheory TauCeti.PDE

namespace TauCeti

variable {d : ℕ} [NeZero d] {k : ℕ}

/-- **Duality estimate for the zero-boundary Lagrange space.** Let `0 < d ≤ 3` and `k ≥ 1`. For all
real `σ` and `Creg` there is `C ≥ 0` such that for every mesh whose cells satisfy `h_K ≤ σ ρ_K`,
whose open domain `Ω` is a Lipschitz domain, and on which the Dirichlet problem for `-Δ` is `H²`
regular with constant `Creg`, every `e ∈ H¹₀(Ω)` with `∫ ∇v · ∇e = 0` for all Lagrange finite
element functions `v ∈ H¹₀(Ω)` of degree `k` satisfies `‖e‖_{L²} ≤ C h ‖∇e‖_{L²}`, where `h` is the
mesh size. -/
theorem exists_norm_value_le_mul_meshSize_mul_norm_gradient (hd : d ≤ 3) (σ Creg : ℝ)
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
      (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E →
      HasAdjointH2Regularity volume M.domainOpens
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ e : W1p0 volume M.domainOpens 2,
        (∀ v ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
          dirichletFormH1L0 M.domainOpens v e = 0) →
        ‖W1p.value (e : W1p volume M.domainOpens 2)‖ ≤
          C * M.meshSize * ‖W1p.gradient (e : W1p volume M.domainOpens 2)‖ := by
  obtain ⟨C, hC, h⟩ := exists_mem_lagrangeSubmoduleW1p0_norm_gradient_sub_le (d := d) (p := 2)
    ENNReal.ofNat_ne_top (by norm_num; exact_mod_cast hd.trans_lt (by norm_num)) σ hk
  refine ⟨C * max Creg 0, by positivity, fun M hM E _ _ hΩ hreg e he ↦ ?_⟩
  refine ((hreg.mono (le_max_left Creg 0)).norm_value_le
    (Vh := M.lagrangeSubmoduleW1p0 k M.domainOpens 2) zero_le_one
    (memLp_energyIntegrand_const_zero_zero 1) (fun x hx ↦
      (uniformlyEllipticOn_const_one_one _).upper_bound hx)
    (fun v hv ↦ ?_) (mul_nonneg hC M.meshSize_nonneg) (h M hM hΩ)).trans_eq (by ring)
  rw [← dirichletFormH1L0_apply, dirichletFormH1L0_comm, he v hv]

end TauCeti
