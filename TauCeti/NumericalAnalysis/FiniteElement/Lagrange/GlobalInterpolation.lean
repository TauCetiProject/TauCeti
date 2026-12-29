/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# Interpolation error of Lagrange elements on the whole mesh domain

Let `Ω` be the open region covered by a simplicial mesh of `ℝᵈ` of mesh size `h` whose cells satisfy
`h_K ≤ σ ρ_K`, and let `v` be the Lagrange interpolant of degree `k` of a function
`u ∈ W^{s+1,p}(Ω)`, `s ≤ k`, with a representative continuous on the closed region. This file sums
the cellwise estimates of
`TauCeti.exists_globalInterpolation_norm_value_add_mul_norm_gradient_le` over the mesh:

`‖u - v‖_{Lᵖ(Ω)} ≤ C h ^ (s + 1) |u|_{s+1,p}` and `‖∇(u - v)‖_{Lᵖ(Ω)} ≤ C h ^ s |u|_{s+1,p}`

(`TauCeti.exists_norm_value_sub_le_and_norm_gradient_sub_le_of_eqOn_globalNodes`), where
`d < (s + 1) p`, or `p = 1` and `d ≤ s + 1`, and `C` depends only on `d, k, s, p` and `σ`. Only the
orders `0` and `1` can be summed in this way, since a Lagrange function is in general not in
`W^{2,p}(Ω)`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Corollary 19.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Theorem 4.4.20.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NeZero d] in
/-- Cellwise bounds `‖F_K‖ ≤ C h_K ^ m |u|_{s+1,p,K}` of the restrictions `F_K` of a class `F` give
the bound `‖F‖ ≤ C h ^ m |u|_{s+1,p}` on the mesh domain. -/
private theorem norm_le_mul_meshSize_pow_mul_of_forall_cellOpen {E : Type*} [NormedAddCommGroup E]
    {M : SimplicialMesh d} {s : ℕ} {u : Wkp volume M.domainOpens p (s + 1)} {C : ℝ≥0}
    (m : ℕ) {F : Lp E p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {FK : ∀ i, Lp E p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))))}
    (hF : ∀ i, FK i =ᵐ[volume.restrict (M.cell i).cellOpen] F)
    (h : ∀ i, ‖FK i‖ ≤ C * (M.cell i).cellDiam ^ m *
      ‖Wkp.iteratedGradient s (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)‖) :
    ‖F‖ ≤ C * M.meshSize ^ m * ‖Wkp.iteratedGradient s u‖ := by
  have hh := M.meshSize_nonneg
  refine M.norm_le_mul_norm_of_forall_cellOpen (by positivity) fun i => ?_
  refine Lp.eLpNorm_le_mul_eLpNorm_of_norm_le (hF i)
    (Wkp.iteratedGradient_restrictL_ae (M.cellOpen_le_domainOpens i) s u) ((h i).trans ?_)
  have hK := (M.cell i).cellDiam_nonneg
  gcongr
  exact (M.cell i).cellDiam_def ▸ M.diam_le_meshSize i

/-- **Interpolation error on the mesh domain.** Let `1 ≤ k`, `s ≤ k`, `1 ≤ p ≤ ∞`, and let
`d < (s + 1) p`, or `p = 1` and `d ≤ s + 1`. For every real `σ` there is `C ≥ 0` such that for every
mesh of mesh size `h` whose cells satisfy `h_K ≤ σ ρ_K`, every `u ∈ W^{s+1,p}` of the open mesh
domain represented by a function `f` continuous on the mesh region, and every `V ∈ W^{1,p}`
represented by the function of the Lagrange space of degree `k` that agrees with `f` at the global
nodes, `‖u - V‖_{Lᵖ} ≤ C h ^ (s + 1) |u|_{s+1,p}` and `‖∇(u - V)‖_{Lᵖ} ≤ C h ^ s |u|_{s+1,p}`. -/
theorem exists_norm_value_sub_le_and_norm_gradient_sub_le_of_eqOn_globalNodes (σ : ℝ) {k s : ℕ}
    (hk : 1 ≤ k) (hs : s ≤ k) (hsob : (d : ℝ≥0∞) < (s + 1 : ℕ) * p ∨ (p = 1 ∧ d ≤ s + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (u : Wkp volume M.domainOpens p (s + 1)) (f v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f M.domain →
        ⇑(Wkp.value (s + 1) u) =ᵐ[volume.restrict M.domainOpens] f →
        v ∈ M.lagrangeSpace k → EqOn v f (M.globalNodes k) →
        ∀ V : W1p volume M.domainOpens p, W1p.value V =ᵐ[volume.restrict M.domainOpens] v →
          ‖W1p.value (Wkp.firstOrder s u - V)‖ ≤
              C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl u ∧
            ‖W1p.gradient (Wkp.firstOrder s u - V)‖ ≤
              C * M.meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl u := by
  obtain ⟨C, hC, hCM⟩ := exists_globalInterpolation_norm_value_add_mul_norm_gradient_le
    (d := d) (p := p) σ hk hs hsob
  refine ⟨C, hC, fun M hM u f v hf hu hv hvf V hV => ?_⟩
  obtain rfl := (M.coe_lagrangeEquivW1p_eq_iff ⟨v, hv⟩ V).2 hV
  lift C to ℝ≥0 using hC
  have hb (i) := Wkp.seminorm_succ_self_apply (p := p) s le_rfl
      (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u) ▸
    hCM M u hf hu ⟨v, hv⟩ hvf i (hM i)
  rw [Wkp.seminorm_succ_self_apply]
  constructor
  · refine norm_le_mul_meshSize_pow_mul_of_forall_cellOpen (s + 1)
      (FK := fun i => W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) _))
      (fun i => W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) _) fun i => ?_
    have hK := (M.cell i).cellDiam_nonneg
    exact le_of_add_le_of_nonneg_left (hb i) (by positivity)
  · refine norm_le_mul_meshSize_pow_mul_of_forall_cellOpen s
      (FK := fun i => W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) _))
      (fun i => W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) _) fun i => ?_
    exact le_of_mul_le_mul_left ((le_of_add_le_of_nonneg_right (hb i)
      (norm_nonneg _)).trans_eq (by ring)) (M.cell i).cellDiam_pos

end TauCeti
