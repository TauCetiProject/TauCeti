/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# The Fortin operator of the MINI element

The MINI element for the Stokes problem approximates each velocity component by continuous piecewise
affine functions enriched with one bubble per cell, and the pressure by continuous piecewise affine
functions. Its stability rests on a Fortin operator: a velocity `u` in `W^{1,p}_0` is replaced by a
discrete velocity `v` with the same divergence tested against every discrete pressure.

Given a piecewise affine approximation `u₁` of `u`, take `v = u₁ + b`, where `b` is the cell bubble
with the same integral as `u - u₁` over every cell. Then `v - u` has integral zero over every cell.
The gradient of a piecewise affine pressure `r` is constant on each cell, so integration by parts
gives `∫ ∂ₗ(v - u) r = -∫ (v - u) ∂ₗ r = 0`. The local stability of the bubble correction gives, on
every cell with `h_K ≤ σ ρ_K`,

`‖∇v‖_{Lᵖ(K)} ≤ ‖∇u₁‖_{Lᵖ(K)} + C h_K⁻¹ ‖u - u₁‖_{Lᵖ(K)}`.

The approximation `u₁` is arbitrary here. A quasi-interpolant for which the right-hand side is
bounded by the gradient of `u` near `K` makes `u ↦ v` bounded in `W^{1,p}` uniformly in the mesh.

## Main results

* `TauCeti.SimplicialMesh.setIntegral_inner_gradient_mul_value_eq_of_setIntegral_eq`: functions of
  `W^{1,p}_0` with equal cell means have equal derivatives when tested against continuous piecewise
  affine functions.
* `TauCeti.SimplicialMesh.exists_mem_sup_bubbleSpace_setIntegral_eq`: the bubble correction of a
  piecewise affine approximation of a scalar function.
* `TauCeti.SimplicialMesh.exists_mini_fortin`: the resulting velocity, with the divergence identity
  and the local bound.

## References

* D. N. Arnold, F. Brezzi and M. Fortin, *A stable finite element for the Stokes equations*,
  Calcolo 21 (1984), 337–344.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 54.5.
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [NeZero d] in
/-- The integral over a closed cell, as a linear functional on `W^{1,p}` of the open mesh domain. -/
private theorem exists_linearMap_eq_setIntegral_value (M : SimplicialMesh d) (i : Fin M.numCells) :
    ∃ L : W1p volume M.domainOpens p →ₗ[ℝ] ℝ,
      ∀ u, L u = ∫ x in (M.cell i).closedInterior, W1p.value u x := by
  have : IsFiniteMeasure (volume.restrict
      ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [(M.cell i).restrict_cellOpen]
    exact isFiniteMeasure_restrict.2 (M.cell i).isCompact_closedInterior.measure_lt_top.ne
  refine ⟨(W1p.integralL.comp (W1p.restrictL (M.cellOpen_le_domainOpens i))).toLinearMap,
    fun u ↦ ?_⟩
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, W1p.integralL_apply,
    integral_congr_ae (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u),
    (M.cell i).restrict_cellOpen]

/-- **Derivatives of functions with zero cell means are orthogonal to `P₁`.** Let `p` and `q` be
Hölder conjugate exponents. If `w ∈ W^{1,p}_0` of the open mesh domain has integral zero over every
cell and `r ∈ W^{1,q}` is represented by a continuous piecewise affine function, then
`∫ ⟪∇w, e⟫ r = 0` for every direction `e`: after an integration by parts, `w` is integrated against
`⟪∇r, e⟫`, which is constant on every cell. -/
theorem setIntegral_inner_gradient_mul_value_eq_zero (M : SimplicialMesh d) [p.HolderConjugate q]
    {w : W1p0 volume M.domainOpens p}
    (h0 : ∀ i, ∫ x in (M.cell i).closedInterior,
      W1p.value (w : W1p volume M.domainOpens p) x = 0)
    {r : W1p volume M.domainOpens q} (hr : r ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens q)
    (e : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.domainOpens,
      ⟪W1p.gradient (w : W1p volume M.domainOpens p) x, e⟫_ℝ * W1p.value r x = 0 := by
  obtain ⟨w, hw⟩ := w
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hparts := W1p.setIntegral_inner_gradient_mul_value_eq_neg r hw e
  have hint : Integrable (fun x ↦ ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x)
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.gradient r)).inner_const e).integrable_mul (Lp.memLp (W1p.value w))
  -- On each cell `⟪∇r, e⟫` is constant, so the integral over the cell vanishes.
  have hcell (i) : ∫ x in (M.cell i).closedInterior,
      ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x = 0 := by
    obtain ⟨s, hs, -, hgrad⟩ := M.exists_cellPolynomial_ae_eq_value_gradient hr i
    obtain ⟨c, hc⟩ := (mem_polynomialsDegLE_zero_iff (Fin d)).1
      (fderiv_apply_mem_polynomialsDegLE hs e)
    have hcongr : (fun x ↦ ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x)
        =ᵐ[volume.restrict (M.cell i).closedInterior] fun x ↦ c * W1p.value w x := by
      filter_upwards [hgrad] with x hx
      rw [hx, inner_gradient_left, show fderiv ℝ s x e = c from congrFun hc x]
    rw [integral_congr_ae hcongr, integral_const_mul, h0 i, mul_zero]
  have hzero : ∫ x in M.domainOpens, ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x = 0 := by
    generalize (fun x ↦ ⟪W1p.gradient r x, e⟫_ℝ * W1p.value w x) = f at hint hcell ⊢
    have hμ := M.restrict_domainOpens.trans M.restrict_domain
    rw [hμ] at hint ⊢
    rw [integral_sum_measure hint, tsum_fintype, Finset.sum_eq_zero fun i _ ↦ hcell i]
  rw [hzero, zero_eq_neg] at hparts
  rw [← hparts]
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

/-- **Equal cell means give equal derivatives against `P₁`.** Let `p` and `q` be Hölder conjugate
exponents. If `u, v ∈ W^{1,p}_0` of the open mesh domain have the same integral over every cell,
then `∫ ⟪∇v, e⟫ r = ∫ ⟪∇u, e⟫ r` for every direction `e` and every `r ∈ W^{1,q}` represented by a
continuous piecewise affine function. -/
theorem setIntegral_inner_gradient_mul_value_eq_of_setIntegral_eq (M : SimplicialMesh d)
    [p.HolderConjugate q] {u v : W1p0 volume M.domainOpens p}
    (huv : ∀ i, ∫ x in (M.cell i).closedInterior, W1p.value (v : W1p volume M.domainOpens p) x =
      ∫ x in (M.cell i).closedInterior, W1p.value (u : W1p volume M.domainOpens p) x)
    {r : W1p volume M.domainOpens q} (hr : r ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens q)
    (e : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.domainOpens,
        ⟪W1p.gradient (v : W1p volume M.domainOpens p) x, e⟫_ℝ * W1p.value r x =
      ∫ x in M.domainOpens,
        ⟪W1p.gradient (u : W1p volume M.domainOpens p) x, e⟫_ℝ * W1p.value r x := by
  have hint (g : W1p volume M.domainOpens p) :
      Integrable (fun x ↦ ⟪W1p.gradient g x, e⟫_ℝ * W1p.value r x)
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.gradient g)).inner_const e).integrable_mul (Lp.memLp (W1p.value r))
  have h := M.setIntegral_inner_gradient_mul_value_eq_zero (w := v - u) (fun i ↦ by
    obtain ⟨L, hL⟩ := M.exists_linearMap_eq_setIntegral_value (p := p) i
    rw [← hL, Submodule.coe_sub, map_sub, hL, hL, huv i, sub_self]) hr e
  rw [← sub_eq_zero, ← integral_sub (hint v) (hint u), ← h]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_sub_ae (v : W1p volume M.domainOpens p) u] with x hx
  rw [Submodule.coe_sub, hx, Pi.sub_apply, inner_sub_left, sub_mul]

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
  obtain ⟨C, hC₀, hC⟩ := exists_norm_restrictL_le_of_ae_eq_bubbleCorrection (d := d) (p := p) σ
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
    obtain ⟨L, hL⟩ := M.exists_linearMap_eq_setIntegral_value (p := p) i
    have hle : volume.restrict (M.cell i).closedInterior ≤
        volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [M.restrict_domainOpens]
      exact Measure.restrict_mono (M.closedInterior_subset_domain i) le_rfl
    have hbw : L b = L w := by
      rw [hL, hL, integral_congr_ae (ae_mono hle hb), M.setIntegral_bubbleCorrection]
    rw [← hL, ← hL, Submodule.coe_add, map_add, hbw, ← map_add]
    exact congrArg L (add_sub_cancel (u₁ : W1p volume M.domainOpens p) u)
  · have hμ := (M.cell i).restrict_cellOpen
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
* `∫ (div v) r = ∫ (div u) r` for every continuous piecewise affine pressure `r`, as an element of
  `W^{1,q}` for the conjugate exponent `q`;
* `‖∇vₗ‖_{Lᵖ(K)} ≤ ‖∇(u₁)ₗ‖_{Lᵖ(K)} + C h_K⁻¹ ‖uₗ - (u₁)ₗ‖_{Lᵖ(K)}` for every component and every
  cell `K` with `h_K ≤ σ ρ_K`.

Compare Ern–Guermond II, Lemma 54.5. -/
theorem exists_mini_fortin (hp : p ≠ ∞) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (u u₁ : Fin d → W1p0 volume M.domainOpens p),
      (∀ l, u₁ l ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens p) →
      ∃ v : Fin d → W1p0 volume M.domainOpens p,
        (∀ l, ∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
          W1p.value (v l : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] f) ∧
        (∀ q : ℝ≥0∞, ∀ [Fact (1 ≤ q)] [p.HolderConjugate q],
          ∀ r ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens q,
            ∫ x in M.domainOpens,
                (∑ l, W1p.gradient (v l : W1p volume M.domainOpens p) x l) * W1p.value r x =
              ∫ x in M.domainOpens,
                (∑ l, W1p.gradient (u l : W1p volume M.domainOpens p) x l) * W1p.value r x) ∧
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
  refine ⟨v, hv, fun q _ _ r hr ↦ ?_, fun i hi l ↦ ?_⟩
  · have hint (g : Fin d → W1p volume M.domainOpens p) (l : Fin d) :
        Integrable (fun x ↦ W1p.gradient (g l) x l * W1p.value r x)
          (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa [EuclideanSpace.inner_single_right, Pi.mul_def] using
        ((Lp.memLp (W1p.gradient (g l))).inner_const
          (EuclideanSpace.single l (1 : ℝ))).integrable_mul (Lp.memLp (W1p.value r))
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ ↦ hint (fun l ↦ v l) l,
      integral_finsetSum _ fun l _ ↦ hint (fun l ↦ u l) l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simpa [EuclideanSpace.inner_single_right] using
      M.setIntegral_inner_gradient_mul_value_eq_of_setIntegral_eq (hmean l) hr
        (EuclideanSpace.single l (1 : ℝ))
  · have h := (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound l i hi)
    rw [← le_div_iff₀' (M.cell i).cellDiam_pos] at h
    calc _ = ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (u₁ l : W1p volume M.domainOpens p)) +
            W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (v l - u₁ l : W1p volume M.domainOpens p))‖ := by
          rw [← map_add, ← map_add, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact h.trans_eq (by ring))

end SimplicialMesh

end TauCeti
