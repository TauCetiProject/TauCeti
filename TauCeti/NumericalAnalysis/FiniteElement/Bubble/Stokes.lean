/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues

/-!
# Stokes pressure tests with cell bubbles

`exists_bubble_lift_pressure_oscillation` shows that MINI bubbles detect the deviation
of a continuous piecewise affine pressure from its cell means. The test velocity has gradient
norm at most the L² norm of this deviation, and its divergence pairs with the pressure to give
a fixed positive multiple of the squared deviation. The multiple depends only on the dimension
and shape bound.

The constant gradient `g` on a cell of diameter `h` gives a pressure oscillation bounded by
`h ‖g‖` pointwise. Choose `0 ≤ t ≤ h²` so that `t ‖g‖²` is the mean squared oscillation.
Prescribing bubble means proportional to `-t g` with `bubbleCorrection` then gives the
desired pairing by integration by parts.

On a single simplex this gives the full inf-sup bound for mean-zero affine pressures.
In dimension `d`, polynomial velocity components with zero boundary values first suffice
in degree `d + 1`. In particular, on one triangle the MINI bubble suffices while both
linear and quadratic velocities vanish.

## References

* D. N. Arnold, F. Brezzi and M. Fortin, *A stable finite element for the Stokes equations*,
  Calcolo 21 (1984), 337–344.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 54.5 and Lemmas 54.8–54.9.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" m:max => W1p volume (domainOpens m) 2
local notation "V" m:max => W1p0 volume (domainOpens m) 2
local notation "K" m:max i:max => Affine.Simplex.closedInterior (cell m i)

-- A constant gradient g gives oscillation at most h |g| on the cell. Choose t so that
-- the moment in direction -t g recovers exactly the squared L² oscillation.
omit [NeZero d] in
private theorem exists_pressure_weight {q : H M} {Q : E → ℝ}
    (hQ : W1p.value q =ᵐ[volume.restrict M.domainOpens] Q) (i : Fin M.numCells) (g : E)
    (hg : ∀ x ∈ K M i, ∀ y ∈ K M i, Q x - Q y = ⟪g, x - y⟫) :
    ∃ t ∈ Icc 0 ((M.cell i).cellDiam ^ 2), t * (‖g‖ ^ 2 * volume.real (K M i)) =
      ∫ x in K M i, ‖W1p.value q x - ⨍ y in K M i, W1p.value q y‖ ^ 2 := by
  obtain ⟨y, hy⟩ := (M.cell i).nonempty_closedInterior
  have hfin : volume (K M i) ≠ ∞ := (M.cell i).isCompact_closedInterior.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (K M i)) := isFiniteMeasure_restrict.mpr hfin
  have hm := (Lp.memLp (W1p.value q)).mono_measure (M.restrict_closedInterior_le i)
  have hi := (hm.sub (memLp_const (Q y))).integrable_norm_pow two_ne_zero
  apply intermediate_value_Icc (sq_nonneg (M.cell i).cellDiam)
    (continuous_id.mul (continuous_const (y := ‖g‖ ^ 2 * volume.real (K M i)))).continuousOn
  refine ⟨by simp only [Pi.mul_apply, id_eq, zero_mul]; positivity, ?_⟩
  refine (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hfin
    (M.integrableOn_value_closedInterior q i) (c := Q y) hi).trans ?_
  calc
    _ ≤ ∫ _x in K M i, (‖g‖ * (M.cell i).cellDiam) ^ 2 := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [ae_mono (M.restrict_closedInterior_le i) hQ,
        ae_restrict_mem (M.cell i).isClosed_closedInterior.measurableSet] with x hx hxK
      rw [Pi.sub_apply, hx, hg x hxK y hy]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [← dist_eq_norm]
          exact (M.cell i).dist_le_cellDiam hxK hy) (norm_nonneg _))) 2
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Pi.mul_apply, id_eq]; ring

-- Integration by parts pairs each constant pressure gradient with the cell means.
private theorem setIntegral_div_mul_eq_of_bubble_means {q : H M} {v : Fin d → V M}
    {g : Fin M.numCells → E} {t : Fin M.numCells → ℝ} {β : ℝ}
    (hg : ∀ i, ∀ᵐ x ∂volume.restrict (K M i), W1p.gradient q x = g i)
    (hv : ∀ l i, ∫ x in K M i, W1p.value (v l : H M) x =
      volume.real (K M i) * (-(β * t i) * g i l)) :
    ∫ x in M.domainOpens, (∑ l, W1p.gradient (v l : H M) x l) * W1p.value q x =
      β * ∑ i, t i * (‖g i‖ ^ 2 * volume.real (K M i)) := by
  rw [W1p.setIntegral_sum_gradient_mul_value_eq_neg, M.setIntegral_domainOpens_eq_sum
    (W1p.integrable_sum_gradient_mul_value q fun l ↦ (v l : H M)),
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := (hg i).mono fun x hx ↦
    congrArg (fun z : E ↦ ∑ l, z l * W1p.value (v l : H M) x) hx
  rw [integral_congr_ae he, integral_finsetSum _ fun l _ ↦
    (M.integrableOn_value_closedInterior (v l : H M) i).const_mul (g i l),
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, hv]
  ring

/-- **Bubble test for the oscillation of a piecewise affine pressure.** With a common
shape bound, the divergence of a bubble velocity pairs with the pressure to give a uniform
positive multiple of the sum of the squared cell oscillations. The squared gradient norm
is at most that sum. The estimate needs no connectivity condition on vertex stars. -/
theorem exists_bubble_lift_pressure_oscillation (σ : ℝ) :
    ∃ β > (0 : ℝ), ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
        ∃ v : Fin d → V M,
          (∀ l, ∃ f ∈ M.bubbleSpace,
            W1p.value (v l : H M) =ᵐ[volume.restrict M.domainOpens] f) ∧
          ∑ l, ‖W1p.gradient (v l : H M)‖ ^ 2 ≤
            ∑ i, ∫ x in K M i, ‖W1p.value q x - ⨍ y in K M i, W1p.value q y‖ ^ 2 ∧
          ∫ x in M.domainOpens, (∑ l, W1p.gradient (v l : H M) x l) * W1p.value q x =
          β * ∑ i, ∫ x in K M i, ‖W1p.value q x - ⨍ y in K M i, W1p.value q y‖ ^ 2 := by
  obtain ⟨C, hC, hmean⟩ := exists_bubble_mean (d := d) σ
  refine ⟨C⁻¹, by positivity, fun M hσ q hq ↦ ?_⟩
  obtain ⟨Q, hQ, hqQ⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hq
  choose g hg hgQ using M.exists_gradient_ae_eq_const_of_mem_lagrangeSpace_one hQ hqQ
  choose t ht he using fun i ↦ M.exists_pressure_weight hqQ i (g i) (hgQ i)
  choose v hv hvmean hvb using fun l ↦ hmean M fun i ↦ -(C⁻¹ * t i) * g i l
  refine ⟨v, hv, ?_, ?_⟩
  · simp only [M.norm_gradient_sq_eq_sum, ← he]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd := (M.cell i).cellDiam_pos
    refine le_of_mul_le_mul_left ?_ (pow_pos hd 2)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ ↦ hvb l i (hσ i)).trans ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc
      _ = t i * (t i * (g i l ^ 2 * volume.real (K M i))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht i).2
        (mul_nonneg (ht i).1 (by positivity))
  · simp only [← he]
    exact M.setIntegral_div_mul_eq_of_bubble_means hg hvmean

/-- **Stability of the MINI bubble on one simplex.** The constant is uniform over all
single-cell meshes with the given shape bound. Only the bubble enrichment is needed
to test a mean-zero affine pressure. -/
theorem exists_bubble_lift_of_numCells_eq_one (σ : ℝ) :
    ∃ β > (0 : ℝ), ∀ M : SimplicialMesh d, M.numCells = 1 →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
        (∫ x in M.domainOpens, W1p.value q x) = 0 →
        ∃ v : Fin d → V M,
          (∀ l, ∃ f ∈ M.bubbleSpace,
            W1p.value (v l : H M) =ᵐ[volume.restrict M.domainOpens] f) ∧
          √(∑ l, ‖W1p.gradient (v l : H M)‖ ^ 2) ≤ ‖W1p.value q‖ ∧
          ∫ x in M.domainOpens, (∑ l, W1p.gradient (v l : H M) x l) * W1p.value q x =
            β * ‖W1p.value q‖ ^ 2 := by
  obtain ⟨β, hβ, h⟩ := exists_bubble_lift_pressure_oscillation (d := d) σ
  refine ⟨β, hβ, fun M hM hσ q hq hzero ↦ ?_⟩
  let : Unique (Fin M.numCells) := by rw [hM]; infer_instance
  obtain ⟨v, hv, hb, he⟩ := h M hσ q hq
  have hs : ∑ i, ∫ x in K M i, ‖W1p.value q x - ⨍ y in K M i, W1p.value q y‖ ^ 2 =
      ‖W1p.value q‖ ^ 2 := by
    rw [Lp.norm_sq_eq_integral_of_ae_eq .rfl, M.setIntegral_domainOpens_eq_sum
      ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    rw [M.setIntegral_domainOpens_eq_sum ((Lp.memLp _).integrable one_le_two),
      Fintype.sum_unique] at hzero
    simp only [Fintype.sum_unique, setAverage_eq, hzero, smul_zero, sub_zero]
  rw [hs] at hb he
  exact ⟨v, hv, Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hb⟩, he⟩

/-- **Sharp degree threshold on a single simplex.** A zero-boundary Lagrange velocity
of degree `k` gives the Stokes inf-sup bound against mean-zero affine pressures exactly
when `d < k`. In particular the Taylor–Hood pair fails on a single triangle or tetrahedron,
and the unenriched affine pair fails in every positive dimension. -/
theorem exists_stokes_infSup_iff_of_numCells_eq_one (hM : M.numCells = 1) (k : ℕ) :
    (∃ β > (0 : ℝ), ∀ q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2,
      (∫ x in M.domainOpens, W1p.value q x) = 0 →
      ∃ v : Fin d → V M, (∀ l, v l ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2) ∧
        √(∑ l, ‖W1p.gradient (v l : H M)‖ ^ 2) ≤ ‖W1p.value q‖ ∧
        β * ‖W1p.value q‖ ^ 2 ≤
          ∫ x in M.domainOpens, (∑ l, W1p.gradient (v l : H M) x l) * W1p.value q x) ↔
    d < k := by
  constructor
  · rintro ⟨β, hβ, h⟩
    by_contra! hk
    let S := LinearMap.ker (W1p.integralL.toLinearMap.domRestrict
      (M.lagrangeSubmoduleW1p 1 M.domainOpens 2))
    have hdim : Module.finrank ℝ S = d :=
      M.finrank_ker_integralL_lagrangeSubmoduleW1p_one_of_numCells_eq_one hM 2
    have hker : S ≠ ⊥ := fun hS ↦ by
      rw [hS, finrank_bot] at hdim
      exact (NeZero.ne d) hdim.symm
    obtain ⟨q, hq, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    unfold S at hq
    have hz : (∫ x in M.domainOpens, W1p.value (q : H M) x) = 0 := by
      simpa only [LinearMap.mem_ker, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
        W1p.integralL_apply] using hq
    obtain ⟨v, hv, -, he⟩ := h q q.property hz
    have hv0 (l) : v l = 0 := by
      simpa only [M.lagrangeSubmoduleW1p0_eq_bot_of_numCells_le_one hM.le hk 2,
        Submodule.mem_bot] using hv l
    have hpos : 0 < ‖W1p.value (q : H M)‖ :=
      norm_pos_iff.mpr fun hzero ↦
        hne (Subtype.ext (W1p.ext_value (hzero.trans (map_zero _).symm)))
    have hzero : ∀ᵐ x ∂volume.restrict M.domainOpens,
        (∑ l, W1p.gradient (v l : H M) x l) * W1p.value (q : H M) x = 0 := by
      filter_upwards [Lp.coeFn_zero E 2 (volume.restrict (M.domainOpens : Set E))] with x hx
      simp only [hv0, Submodule.coe_zero, map_zero, hx, Pi.zero_apply, PiLp.zero_apply,
        Finset.sum_const_zero, zero_mul]
    rw [integral_eq_zero_of_ae hzero] at he
    exact (mul_pos hβ (pow_pos hpos 2)).not_ge he
  · intro hk
    let : Unique (Fin M.numCells) := by rw [hM]; infer_instance
    let σ := (M.cell default).cellDiam / (M.cell default).cellInball
    have hσ (i) : (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball := by
      rw [Subsingleton.elim i default]
      exact (div_mul_cancel₀ _ (M.cell default).cellInball_pos.ne').symm.le
    obtain ⟨β, hβ, h⟩ := exists_bubble_lift_of_numCells_eq_one (d := d) σ
    refine ⟨β, hβ, fun q hq hz ↦ ?_⟩
    obtain ⟨v, hv, hb, he⟩ := h M hM hσ q hq hz
    refine ⟨v, fun l ↦ ?_, hb, he.ge⟩
    obtain ⟨f, hf, hvf⟩ := hv l
    exact M.mem_lagrangeSubmoduleW1p0_iff.mpr (M.mem_lagrangeSubmoduleW1p_iff.mpr
      ⟨f, M.lagrangeSpace_mono hk (M.bubbleSpace_le_lagrangeSpace hf), hvf⟩)

end TauCeti.SimplicialMesh
