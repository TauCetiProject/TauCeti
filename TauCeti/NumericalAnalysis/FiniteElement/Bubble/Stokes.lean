/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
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

open MeasureTheory Set Module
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

-- Prescribe the mean of a scalar bubble independently on every cell.
private theorem exists_bubble_mean (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (M : SimplicialMesh d) (a : Fin M.numCells → ℝ),
      ∃ v : W1p0 volume M.domainOpens 2,
        (∃ f ∈ M.bubbleSpace, W1p.value (v : H M) =ᵐ[volume.restrict M.domainOpens] f) ∧
        (∀ i, ∫ x in K M i, W1p.value (v : H M) x = volume.real (K M i) * a i) ∧
        ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
          (M.cell i).cellDiam ^ 2 *
            ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (v : H M))‖ ^ 2 ≤
          C ^ 2 * (volume.real (K M i) * (a i) ^ 2) := by
  obtain ⟨C, hC, hstab⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_bubbleCorrection (d := d) (p := 2) σ
  refine ⟨C + 1, by positivity, fun M a ↦ ?_⟩
  let w := M.brokenPolyToLp 2 fun i ↦ MvPolynomial.C (a i)
  have hw (i) : ⇑w =ᵐ[volume.restrict (K M i)] fun _ ↦ a i := by
    simpa only [polynomialEvalₗ_C] using
      M.coeFn_brokenPolyToLp 2 (fun j ↦ MvPolynomial.C (a j)) i
  obtain ⟨v, hv, -⟩ := M.exists_W1p0_of_mem_bubbleSpace (p := 2) (by simp)
    (M.bubbleCorrection_mem_bubbleSpace w)
  refine ⟨v, ⟨_, M.bubbleCorrection_mem_bubbleSpace w, hv⟩, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) hv),
      M.setIntegral_bubbleCorrection, integral_congr_ae (hw i), setIntegral_const, smul_eq_mul]
  have hm := (Lp.memLp w).mono_measure (M.restrict_closedInterior_le i)
  have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (hstab M v hv i hi hm)
  have hs : lpNorm w 2 (volume.restrict (K M i)) ^ 2 = volume.real (K M i) * a i ^ 2 := by
    rw [lpNorm_two_eq_sqrt_integral_norm_sq hm.aestronglyMeasurable, Real.sq_sqrt (by positivity),
      integral_congr_ae ((hw i).mono fun x hx ↦ congrArg (fun z : ℝ ↦ ‖z‖ ^ 2) hx),
      setIntegral_const, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [← hs, ← mul_pow, ← mul_pow]
  have := (M.cell i).cellDiam_pos
  exact pow_le_pow_left₀ (by positivity) (hb.trans
    (mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg)) 2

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

omit [NeZero d] in
/-- On a single simplex, there are `d` independent mean-zero affine pressures. -/
theorem finrank_ker_integralL_lagrangeSubmoduleW1p_one_of_numCells_eq_one (hM : M.numCells = 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    finrank ℝ (LinearMap.ker (W1p.integralL.toLinearMap.domRestrict
      (M.lagrangeSubmoduleW1p 1 M.domainOpens p))) = d := by
  let : Unique (Fin M.numCells) := by rw [hM]; infer_instance
  let i : Fin M.numCells := default
  have hnodes : M.globalNodes 1 = range (M.cell i).points := by
    rw [← (M.cell i).range_node_one]
    refine Subset.antisymm ?_ (M.range_node_subset_globalNodes 1 i)
    intro x hx
    obtain ⟨j, α, rfl⟩ := (M.mem_globalNodes 1).mp hx
    rw [Subsingleton.elim j i]
    exact mem_range_self _
  have hdim : finrank ℝ (M.lagrangeSubmoduleW1p 1 M.domainOpens p) = d + 1 := by
    rw [M.finrank_lagrangeSubmoduleW1p one_pos, hnodes,
      ← Nat.card_congr (Equiv.ofInjective _ (M.cell i).independent.injective), Nat.card_fin]
  let L : Module.Dual ℝ (M.lagrangeSubmoduleW1p 1 M.domainOpens p) :=
    W1p.integralL.toLinearMap.domRestrict _
  have hu : (W1p.const 1 : W1p volume M.domainOpens p) ∈
      M.lagrangeSubmoduleW1p 1 M.domainOpens p := by
    let c : polynomialsDegLE (Fin d) 1 := ⟨_, const_mem_polynomialsDegLE _ 1 1⟩
    refine M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨_, (M.lagrangeOfPolynomial 1 c).property,
      (W1p.value_const_ae _).trans ?_⟩
    exact ((M.eqOn_lagrangeOfPolynomial 1 c).mono M.domainOpens_subset_domain).symm.aeEq_restrict
      M.domainOpens.isOpen.measurableSet
  have hL : L ≠ 0 := by
    intro h
    unfold L at h
    have hz := LinearMap.congr_fun h ⟨_, hu⟩
    have hne : (M.domainOpens : Set E).Nonempty :=
      ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i)).mono (M.cellOpen_le_domainOpens i)
    have hpos := M.domainOpens.isOpen.measure_pos volume hne
    simp only [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, W1p.integralL_const,
      mul_one, LinearMap.zero_apply] at hz
    exact (ENNReal.toReal_pos hpos.ne' (isFiniteMeasure_restrict.mp inferInstance)).ne' hz
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero
    (V₁ := M.lagrangeSubmoduleW1p 1 M.domainOpens p) (f := L) hL
  rw [hdim] at hker
  exact Nat.add_right_cancel hker

/-- With at most one simplex, all Lagrange velocities of degree at most `d` with
zero boundary values vanish. Every node of degree `d` lies on a boundary facet. -/
theorem lagrangeSubmoduleW1p0_eq_bot_of_numCells_le_one (hM : M.numCells ≤ 1)
    {k : ℕ} (hk : k ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    M.lagrangeSubmoduleW1p0 k M.domainOpens p = ⊥ := by
  refine eq_bot_iff.mpr fun u hu ↦ ?_
  have hu' := M.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le (M.lagrangeSpace_mono hk) hu
  obtain ⟨f, hf, he⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp
    (M.mem_lagrangeSubmoduleW1p0_iff.mp hu')
  have hb := M.eqOn_zero_frontier_of_mem_w1p0Submodule (p := p) ⟨f, hf⟩
    (by rw [(M.coe_lagrangeEquivW1p_eq_iff _ _).mpr he]; exact u.property)
  have hd := NeZero.pos d
  have hf0 : (⟨f, hf⟩ : M.lagrangeSpace d) = 0 := by
    apply (M.lagrangeNodesEquiv d hd).injective
    ext x
    rw [map_zero, M.lagrangeNodesEquiv_apply]
    obtain ⟨i, α, hx⟩ := (M.mem_globalNodes d).mp x.property
    have ha : ∃ a, α.val a = 0 := by
      by_contra! h
      have hle := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ Nat.one_le_iff_ne_zero.mpr (h a)
      simp [α.sum_eq] at hle
    obtain ⟨a, ha⟩ := ha
    have hface : M.IsBoundaryFacet i a :=
      M.isBoundaryFacet_iff.mpr fun j hji ↦ (hji (Fin.ext (by omega))).elim
    apply hb
    rw [← hx]
    exact hface.closedInterior_subset_frontier
      (((M.cell i).node_mem_closedInterior_faceOpposite_iff hd α a).mpr ha)
  have hf' : f = 0 := congrArg Subtype.val hf0
  rw [hf'] at he
  rw [Submodule.mem_bot]
  exact Subtype.ext (W1p.ext_value_ae (he.trans W1p.value_zero_ae.symm))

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
    have hdim := M.finrank_ker_integralL_lagrangeSubmoduleW1p_one_of_numCells_eq_one hM 2
    let S := LinearMap.ker (W1p.integralL.toLinearMap.domRestrict
      (M.lagrangeSubmoduleW1p 1 M.domainOpens 2))
    have hker : S ≠ ⊥ := by
      have hn : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℝ) (M := S)
        ((NeZero.pos d).trans_eq hdim.symm)
      exact Submodule.nontrivial_iff_ne_bot.mp hn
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
