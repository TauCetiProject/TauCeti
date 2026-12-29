/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# The Fortin operator of the MINI element

The MINI element for the Stokes problem approximates each velocity component by continuous piecewise
affine functions enriched with one bubble per cell, and the pressure by continuous piecewise affine
functions. Its stability rests on a Fortin operator: a velocity `u` in `W^{1,p}_0` is replaced by a
discrete velocity `v` with the same divergence tested against every discrete pressure.

Given a piecewise affine approximation `u₁` of `u`, take `v = u₁ + b`, where `b` is the cell bubble
with the same integral as `u - u₁` over every cell. Then `v - u` has integral zero over every cell.
The gradient of a piecewise affine pressure `r` is constant on each cell, so integration by parts
gives `∫ ∂ₗ(v - u) r = -∫ (v - u) ∂ₗ r = 0`
(`TauCeti.SimplicialMesh.setIntegral_inner_gradient_mul_eq_of_setIntegral_eq`). The local stability
of the bubble correction gives, on every cell with `h_K ≤ σ ρ_K`,

`‖∇v‖_{Lᵖ(K)} ≤ ‖∇u₁‖_{Lᵖ(K)} + C h_K⁻¹ ‖u - u₁‖_{Lᵖ(K)}`.

The approximation `u₁` is arbitrary here. A quasi-interpolant for which the right-hand side is
bounded by the gradient of `u` near `K` makes `u ↦ v` bounded in `W^{1,p}` uniformly in the mesh.
Scott–Zhang interpolation of degree one is such a quasi-interpolant on meshes with connected stars:
it preserves `W^{1,p}_0`, and `h_K⁻¹ ‖u - u₁‖_{Lᵖ(K)} + ‖∇(u - u₁)‖_{Lᵖ(K)}` is bounded by the
gradient norms of `u` on the cells meeting `K`. Since a shape-regular cell meets a bounded number of
cells, summing the `p`-th powers of the local bounds gives `‖∇vₗ‖_{Lᵖ} ≤ C ‖∇uₗ‖_{Lᵖ}`. This is the
Fortin operator which, combined with the continuous inf-sup condition for the divergence, gives the
uniform discrete inf-sup condition of the MINI pair.

## Main results

* `TauCeti.SimplicialMesh.exists_mem_sup_bubbleSpace_setIntegral_eq`: the bubble correction of a
  piecewise affine approximation of a scalar function.
* `TauCeti.SimplicialMesh.exists_mini_fortin`: the resulting velocity, with the divergence identity
  and the local bound.
* `TauCeti.SimplicialMesh.exists_mini_fortin_norm_gradient_le`: with Scott–Zhang interpolation as
  the approximation, the velocity is bounded in the `W^{1,p}` seminorm uniformly in the mesh.

## References

* D. N. Arnold, F. Brezzi and M. Fortin, *A stable finite element for the Stokes equations*,
  Calcolo 21 (1984), 337–344.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 54.5.
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The bubble correction of a piecewise affine approximation.** Let `1 ≤ p < ∞`. For every real
`σ` there is `C ≥ 0` such that for every mesh of `ℝᵈ`, every `u ∈ W^{1,p}` of the open mesh domain
and every continuous piecewise affine `u₁ ∈ W^{1,p}_0`, some `v ∈ W^{1,p}_0` represented by the sum
of a continuous piecewise affine function and a cell bubble has the same integral as `u` over every
cell and satisfies `‖v - u₁‖_{Lᵖ(K)} + h_K ‖∇(v - u₁)‖_{Lᵖ(K)} ≤ C ‖u - u₁‖_{Lᵖ(K)}` on every cell
`K` with `h_K ≤ σ ρ_K`. -/
theorem exists_mem_sup_bubbleSpace_setIntegral_eq (hp : p ≠ ∞) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (u : W1p volume M.domainOpens p)
      (u₁ : W1p0 volume M.domainOpens p),
      u₁ ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens p →
      ∃ v : W1p0 volume M.domainOpens p,
        (∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
          W1p.value (v : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f) ∧
        (∀ i, ∫ x in (M.cell i).closedInterior, W1p.value (v : W1p volume M.domainOpens p) x =
          ∫ x in (M.cell i).closedInterior, W1p.value u x) ∧
        ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
          ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (v - u₁ : W1p volume M.domainOpens p))‖ +
              (M.cell i).cellDiam *
                ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
                  (v - u₁ : W1p volume M.domainOpens p))‖ ≤
            C * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (u - u₁ : W1p volume M.domainOpens p))‖ := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_bubbleCorrection (d := d) (p := p) σ
  refine ⟨C, hC₀, fun M u u₁ hu₁ ↦ ?_⟩
  obtain ⟨f₁, hf₁, huf₁⟩ := M.mem_lagrangeSubmoduleW1p_iff.1 (M.mem_lagrangeSubmoduleW1p0_iff.1 hu₁)
  set w : W1p volume M.domainOpens p := u - (u₁ : W1p volume M.domainOpens p)
  obtain ⟨b, hb, -⟩ := M.exists_W1p0_of_mem_bubbleSpace (p := p) hp
    (M.bubbleCorrection_mem_bubbleSpace (W1p.value w))
  have hvb : W1p.value ((u₁ + b : W1p0 volume M.domainOpens p) : W1p volume M.domainOpens p)
      =ᵐ[volume.restrict M.domainOpens] f₁ + M.bubbleCorrection (W1p.value w) :=
    W1p.value_add_ae_of_ae_eq huf₁ hb
  refine ⟨u₁ + b, ⟨_, Submodule.add_mem_sup hf₁ (M.bubbleCorrection_mem_bubbleSpace _), hvb⟩,
    fun i ↦ ?_, fun i hi ↦ ?_⟩
  · -- On each closed cell `v = u₁ + b` with `∫_K b = ∫_K (u - u₁)`.
    have hbw : ∫ x in (M.cell i).closedInterior, W1p.value (b : W1p volume M.domainOpens p) x =
        ∫ x in (M.cell i).closedInterior, W1p.value w x := by
      rw [integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) hb),
        M.setIntegral_bubbleCorrection]
    have hint (g : W1p volume M.domainOpens p) := M.integrableOn_value_closedInterior g i
    rw [Submodule.coe_add,
      integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) (W1p.value_add_ae _ _))]
    simp only [Pi.add_apply]
    rw [integral_add (hint _) (hint _), hbw,
      integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) (W1p.value_sub_ae _ _))]
    simp only [Pi.sub_apply]
    rw [integral_sub (hint _) (hint _), add_sub_cancel]
  · have hμ := ((M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume).symm
    rw [← Affine.Simplex.coe_cellOpen] at hμ
    have hwi := W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) w
    have hw : MemLp (W1p.value w) p (volume.restrict (M.cell i).closedInterior) := by
      rw [← hμ]
      exact (Lp.memLp (W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w))).ae_eq hwi
    have hnorm : ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ =
        lpNorm (W1p.value w) p (volume.restrict (M.cell i).closedInterior) := by
      rw [Lp.norm_def, eLpNorm_congr_ae hwi, hμ, toReal_eLpNorm]
    rw [hnorm, Submodule.coe_add, add_sub_cancel_left]
    exact hC M b hb i hi hw

/-- **The Fortin property of the MINI element.** Let `1 ≤ p < ∞`. For every real `σ` there is
`C ≥ 0` such that for every mesh of `ℝᵈ`, every velocity `u` with components in `W^{1,p}_0` of the
open mesh domain and every velocity `u₁` with continuous piecewise affine components in `W^{1,p}_0`,
there is a velocity `v` such that

* every component of `v` is the sum of a continuous piecewise affine function and a cell bubble;
* `∫ (div v) r = ∫ (div u) r` for every continuous piecewise affine pressure `r`;
* `‖∇vₗ‖_{Lᵖ(K)} ≤ ‖∇(u₁)ₗ‖_{Lᵖ(K)} + C h_K⁻¹ ‖uₗ - (u₁)ₗ‖_{Lᵖ(K)}` for every component and every
  cell `K` with `h_K ≤ σ ρ_K`.

Compare Ern–Guermond II, Lemma 54.5. -/
theorem exists_mini_fortin (hp : p ≠ ∞) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (u u₁ : Fin d → W1p0 volume M.domainOpens p),
      (∀ l, u₁ l ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens p) →
      ∃ v : Fin d → W1p0 volume M.domainOpens p,
        (∀ l, ∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
          W1p.value (v l : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f) ∧
        (∀ r ∈ M.lagrangeSpace 1,
          ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (v l : W1p volume M.domainOpens p) x l) * r x =
            ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (u l : W1p volume M.domainOpens p) x l) * r x) ∧
        ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball → ∀ l,
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (v l : W1p volume M.domainOpens p))‖ ≤
            ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (u₁ l : W1p volume M.domainOpens p))‖ +
            C * (M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (u l - u₁ l : W1p volume M.domainOpens p))‖ := by
  obtain ⟨C, hC₀, hC⟩ := exists_mem_sup_bubbleSpace_setIntegral_eq (d := d) hp σ
  refine ⟨C, hC₀, fun M u u₁ hu₁ ↦ ?_⟩
  choose v hv hmean hbound using fun l ↦ hC M (u l) (u₁ l) (hu₁ l)
  refine ⟨v, hv, fun r hr ↦ ?_, fun i hi l ↦ ?_⟩
  · have hint (g : Fin d → W1p volume M.domainOpens p) (l : Fin d) :
        Integrable (fun x ↦ W1p.gradient (g l) x l * r x) (volume.restrict M.domainOpens) := by
      simpa [EuclideanSpace.inner_single_right] using
        M.integrable_inner_gradient_mul_of_mem_lagrangeSpace (g l) hr
          (EuclideanSpace.single l (1 : ℝ))
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ ↦ hint (fun l ↦ v l) l,
      integral_finsetSum _ fun l _ ↦ hint (fun l ↦ u l) l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simpa [EuclideanSpace.inner_single_right] using
      M.setIntegral_inner_gradient_mul_eq_of_setIntegral_eq (hmean l) hr
        (EuclideanSpace.single l (1 : ℝ))
  · have h := (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound l i hi)
    rw [← le_div_iff₀' (M.cell i).cellDiam_pos] at h
    calc _ = ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (u₁ l : W1p volume M.domainOpens p)) +
            W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (v l - u₁ l : W1p volume M.domainOpens p))‖ := by
          rw [← map_add, ← map_add, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact h.trans_eq (by ring))

omit [NeZero d] in
open scoped Classical in
/-- The local step behind `TauCeti.SimplicialMesh.exists_mini_fortin_norm_gradient_le`: on one
cell, the bound of `TauCeti.SimplicialMesh.exists_mini_fortin` for an approximation `u₁` whose
scaled error is at most `C₂ S`, with `S` the sum of the gradient norms of `u` on the cells meeting
the cell. -/
private theorem norm_gradient_restrictL_le_of_scottZhang (M : SimplicialMesh d) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) {u u₁ v : W1p0 volume M.domainOpens p} (i : Fin M.numCells)
    (hloc : ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (v : W1p volume M.domainOpens p))‖ ≤
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (u₁ : W1p volume M.domainOpens p))‖ +
      C₁ * (M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (u - u₁ : W1p volume M.domainOpens p))‖)
    (happrox : (M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
        ((u : W1p volume M.domainOpens p) - (u₁ : W1p volume M.domainOpens p)))‖ +
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
        ((u : W1p volume M.domainOpens p) - (u₁ : W1p volume M.domainOpens p)))‖ ≤
      C₂ * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
        ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j)
          (u : W1p volume M.domainOpens p))‖) :
    ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (v : W1p volume M.domainOpens p))‖ ≤
      (1 + (1 + C₁) * C₂) *
        ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
        ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j)
          (u : W1p volume M.domainOpens p))‖ := by
  set R := W1p.restrictL (mu := volume) (p := p) (M.cellOpen_le_domainOpens i)
  set S := ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
    ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) (u : W1p volume M.domainOpens p))‖
  -- The cell itself is among the cells meeting it.
  have hu : ‖W1p.gradient (R u)‖ ≤ S :=
    Finset.single_le_sum (f := fun j ↦ ‖W1p.gradient (W1p.restrictL
        (M.cellOpen_le_domainOpens j) (u : W1p volume M.domainOpens p))‖)
      (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, M.nonempty_closedInterior_inter_self i⟩)
  have hu₁ : ‖W1p.gradient (R u₁)‖ ≤ ‖W1p.gradient (R u)‖ + ‖W1p.gradient (R (u - u₁))‖ := by
    rw [map_sub, map_sub]
    simpa only [sub_sub_cancel] using
      norm_sub_le (W1p.gradient (R u)) (W1p.gradient (R u) - W1p.gradient (R u₁))
  have hh := inv_nonneg.2 (M.cell i).cellDiam_nonneg
  calc _ ≤ ‖W1p.gradient (R u)‖ + (‖W1p.gradient (R (u - u₁))‖ +
        C₁ * ((M.cell i).cellDiam⁻¹ * ‖W1p.value (R (u - u₁))‖)) := by
        linarith
    _ ≤ S + (1 + C₁) * (C₂ * S) := by
        gcongr
        nlinarith [norm_nonneg (W1p.gradient (R (u - u₁))),
          mul_nonneg hh (norm_nonneg (W1p.value (R (u - u₁))))]
    _ = _ := by ring

/-- **A uniformly bounded Fortin operator for the MINI element.** Let `1 ≤ p < ∞`. For every real
`σ` there is `C ≥ 0` such that for every mesh of `ℝᵈ` with connected stars whose cells satisfy
`h_K ≤ σ ρ_K`, and every velocity `u` with components in `W^{1,p}_0` of the open mesh domain,
there is a velocity `v` such that

* every component of `v` is the sum of a continuous piecewise affine function and a cell bubble;
* `∫ (div v) r = ∫ (div u) r` for every continuous piecewise affine pressure `r`;
* `‖∇vₗ‖_{Lᵖ} ≤ C ‖∇uₗ‖_{Lᵖ}` for every component.

The constant depends only on `d`, `p` and `σ`, not on the mesh. The velocity is that of
`TauCeti.SimplicialMesh.exists_mini_fortin` with Scott–Zhang interpolation as the piecewise affine
approximation (Ern–Guermond II, Lemma 54.5). -/
theorem exists_mini_fortin_norm_gradient_le (hp : p ≠ ∞) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ u : Fin d → W1p0 volume M.domainOpens p,
      ∃ v : Fin d → W1p0 volume M.domainOpens p,
        (∀ l, ∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
          W1p.value (v l : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f) ∧
        (∀ r ∈ M.lagrangeSpace 1,
          ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (v l : W1p volume M.domainOpens p) x l) * r x =
            ∫ x in M.domainOpens,
              (∑ l, W1p.gradient (u l : W1p volume M.domainOpens p) x l) * r x) ∧
        ∀ l, ‖W1p.gradient (v l : W1p volume M.domainOpens p)‖ ≤
          C * ‖W1p.gradient (u l : W1p volume M.domainOpens p)‖ := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
  obtain ⟨C₁, hC₁, hF⟩ := exists_mini_fortin (d := n + 1) hp σ
  obtain ⟨C₂, hC₂, hSZ⟩ :=
    exists_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_le (n := n) hp one_pos σ
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
  have hr₀ : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  set D : ℝ := 1 + (1 + C₁) * C₂
  set N : ℝ := (((n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊ : ℕ) : ℝ)
  set K : ℝ := D ^ p.toReal * (N ^ (p.toReal - 1) * N)
  refine ⟨K ^ p.toReal⁻¹, by positivity, fun M hσ hM u ↦ ?_⟩
  -- The piecewise affine approximation is Scott–Zhang interpolation of degree one.
  obtain ⟨I, L, hL, hIL, -, -, hzero⟩ := M.exists_scottZhangProjection (p := p) one_pos hp
  let u₁ (l : Fin (n + 1)) : W1p0 volume M.domainOpens p :=
    ⟨I (u l), (hzero _ (u l).property).2⟩
  obtain ⟨v, hv, hdiv, hloc⟩ :=
    hF M u u₁ fun l ↦ M.mem_lagrangeSubmoduleW1p0_iff.2 (I (u l)).property
  refine ⟨v, hv, hdiv, fun l ↦ ?_⟩
  have happrox (i : Fin M.numCells) := hSZ M hσ hM L hL (u l) _ (hIL (u l)) i
  simp only [LinearEquiv.apply_symm_apply] at happrox
  have hsum := M.sum_rpow_le_of_le_sum_inter_nonempty hσ (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) hr fun i ↦
      M.norm_gradient_restrictL_le_of_scottZhang hC₁ i (hloc i (hσ i) l) (happrox i)
  rw [← M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _
      fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) _,
    ← M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _
      fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) _] at hsum
  -- Taking `p`-th roots of `‖∇vₗ‖ ^ p ≤ K ‖∇uₗ‖ ^ p`.
  have hK : 0 ≤ K := by positivity
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr₀,
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_inv_rpow hK hr₀.ne']
  exact hsum

end SimplicialMesh

end TauCeti
