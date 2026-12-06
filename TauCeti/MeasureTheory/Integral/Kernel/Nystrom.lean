/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.CollectivelyCompact
public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Nyström method

Let `G` be a compact metric space with a finite measure `μ` and `k` a continuous kernel on
`G × G`. A quadrature rule with nodes `x₁, …, x_N` and weights `w₁, …, w_N` replaces the integral
operator `(A φ)(y) = ∫ k(y, z) φ(z) dμ(z)` on `C(G, 𝕜)` by the *Nyström operator*
`(Aₙ φ)(y) = ∑ⱼ wⱼ φ(xⱼ) k(y, xⱼ)`, and the integral equation `φ - A φ = f` by `φ - Aₙ φ = f`.
The second equation is equivalent to an `N × N` linear system for the nodal values `φ(xⱼ)`,
together with the Nyström interpolation formula.

For a sequence of rules that converge on every continuous function, the Nyström operators are
collectively compact and converge pointwise to `A`, but not in norm: if `μ` has no atoms, then
`‖A‖ ≤ ‖A - Aₙ‖` for every single rule. Collective compactness is enough for convergence of the
method: if `1 - A` is injective, then from some index on the Nyström equations are uniquely
solvable with uniformly bounded inverses, and the error is bounded by the quadrature error
`‖(A - Aₙ) φ‖` of the exact solution.

## Main definitions

* `TauCeti.nystromOperator k x w`: the Nyström operator `φ ↦ ∑ⱼ wⱼ φ(xⱼ) k(·, xⱼ)`.

## Main results

* `TauCeti.isCollectivelyCompact_of_apply_curry_mul`: operators `(Bᵢ g)(y) = Lᵢ(k(y, ·) g)` with
  a continuous kernel `k` and uniformly bounded functionals `Lᵢ` are collectively compact, and
  `TauCeti.tendsto_of_apply_curry_mul`: for them pointwise convergence is uniform convergence.
* `TauCeti.nystrom_iff_nodal_system`: the Nyström equation is equivalent to the nodal system
  together with the Nyström interpolation formula.
* `TauCeti.norm_kernelOperator_le_norm_sub_nystromOperator`: for a measure without atoms,
  `‖A‖ ≤ ‖A - Aₙ‖`.
* `TauCeti.isCollectivelyCompact_nystromOperator`: the Nyström operators of convergent rules are
  collectively compact and converge pointwise to the integral operator.
* `TauCeti.exists_nystrom_convergence`: convergence of the Nyström method.

## Implementation notes

Writing `Lₙ g = ∑ⱼ wₙⱼ g(xₙⱼ)`, we have `(Aₙ φ)(y) = Lₙ(k(y, ·) φ)`. By the Banach–Steinhaus
theorem the functionals `Lₙ` are uniformly bounded, so the uniform continuity of `y ↦ k(y, ·)`
makes the images of the unit ball uniformly equicontinuous
(`TauCeti.uniformEquicontinuous_apply_curry_mul`), and the Arzelà–Ascoli theorem gives
collective compactness. Equicontinuity also upgrades pointwise convergence of `Aₙ φ` to uniform
convergence. For the norm inequality, a continuous cutoff that vanishes at the nodes and equals
`1` off a set of small measure turns the norming test functions of `A` into test functions
annihilated by `Aₙ`.

The collective compactness and the convergence of the method are adapted from B. Braams,
`lean-NASC` (https://github.com/bjbraams/lean-NASC), file
`NASC/IntegralEquations/Fredholm.lean`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer 2014, Theorems 12.7 and 12.8 and
  Corollary 12.9.
* K. E. Atkinson, *The Numerical Solution of Integral Equations of the Second Kind*, Cambridge
  University Press 1997, Section 4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace TauCeti

section Nystrom

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [TopologicalSpace G]

/-- **The Nyström operator** of the kernel `k` and the rule with nodes `x` and weights `w`:
`φ ↦ ∑ⱼ wⱼ φ(xⱼ) k(·, xⱼ)`. -/
def nystromOperator (k : C(G × G, 𝕜)) {N : ℕ} (x : Fin N → G) (w : Fin N → 𝕜) :
    C(G, 𝕜) →L[𝕜] C(G, 𝕜) :=
  ∑ j, (w j • ContinuousMap.evalCLM (M := 𝕜) 𝕜 (x j)).smulRight
    (k.comp ((ContinuousMap.id G).prodMk (ContinuousMap.const G (x j))))

/-- The Nyström operator evaluates as its defining sum. -/
@[simp]
theorem nystromOperator_apply (k : C(G × G, 𝕜)) {N : ℕ} (x : Fin N → G) (w : Fin N → 𝕜)
    (φ : C(G, 𝕜)) (y : G) :
    nystromOperator k x w φ y = ∑ j, w j * φ (x j) * k (y, x j) := by
  simp [nystromOperator, mul_assoc]

/-- **The nodal system** (Kress, Theorem 12.7): `φ` solves the Nyström equation iff its nodal
values solve the linear system and `φ` is given by the Nyström interpolation formula; conversely
every solution `c` of the system gives the solution `f + ∑ⱼ wⱼ cⱼ k(·, xⱼ)`, with nodal
values `c`. -/
theorem nystrom_iff_nodal_system (k : C(G × G, 𝕜)) {N : ℕ} (x : Fin N → G) (w : Fin N → 𝕜)
    (f : C(G, 𝕜)) :
    (∀ φ : C(G, 𝕜), φ - nystromOperator k x w φ = f ↔
      (∀ i, φ (x i) - ∑ j, w j * k (x i, x j) * φ (x j) = f (x i)) ∧
        ∀ y, φ y = f y + ∑ j, w j * k (y, x j) * φ (x j)) ∧
    ∀ c : Fin N → 𝕜, (∀ i, c i - ∑ j, w j * k (x i, x j) * c j = f (x i)) →
      let φ := f + ∑ j, (w j * c j) • k.comp ((ContinuousMap.id G).prodMk
        (ContinuousMap.const G (x j)))
      φ - nystromOperator k x w φ = f ∧ ∀ i, φ (x i) = c i := by
  have key : ∀ (φ : C(G, 𝕜)) (y : G),
      nystromOperator k x w φ y = ∑ j, w j * k (y, x j) * φ (x j) := by
    intro φ y; rw [nystromOperator_apply]; congr 1; ext j; ring
  have hφ : ∀ φ : C(G, 𝕜), φ - nystromOperator k x w φ = f ↔
      ∀ y, φ y = f y + ∑ j, w j * k (y, x j) * φ (x j) := by
    intro φ
    constructor
    · intro h y
      have := congrArg (fun g : C(G, 𝕜) ↦ g y) h
      simp only [ContinuousMap.sub_apply, key] at this
      rw [← this]; ring
    · intro h; ext y
      simp only [ContinuousMap.sub_apply, key]
      rw [h y]; ring
  refine ⟨fun φ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hφ]
    exact ⟨fun h ↦ ⟨fun i ↦ by rw [h (x i)]; ring, h⟩, fun h ↦ h.2⟩
  · intro φ
    have hval : ∀ y, φ y = f y + ∑ j, w j * k (y, x j) * c j := by
      intro y
      simp only [φ, ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, ContinuousMap.comp_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ContinuousMap.prodMk, ContinuousMap.coe_mk, ContinuousMap.id_apply,
        ContinuousMap.const_apply]
      ring
    have hnod : ∀ i, φ (x i) = c i := by
      intro i; rw [hval]; have := hc i; linear_combination -this
    refine ⟨(hφ φ).2 fun y ↦ ?_, hnod⟩
    rw [hval y]; simp only [hnod]

/-- The Nyström operator applies the quadrature functional `g ↦ ∑ⱼ wⱼ g(xⱼ)` to `k(y, ·) φ`. -/
private theorem nystromOperator_apply_eq_quadrature (k : C(G × G, 𝕜)) {N : ℕ} (x : Fin N → G)
    (w : Fin N → 𝕜) (φ : C(G, 𝕜)) (y : G) :
    nystromOperator k x w φ y =
      (∑ j, w j • ContinuousMap.evalCLM (M := 𝕜) 𝕜 (x j)) (k.curry y * φ) := by
  simp only [nystromOperator_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.mul_apply, ContinuousMap.curry_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Nystrom

section Convergence

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [MetricSpace G] [CompactSpace G]

/-- **Bounded functionals of kernel sections are equicontinuous.** For a continuous kernel `k`
and functionals `Lᵢ` on `C(G, 𝕜)` of norm at most `M`, the functions `y ↦ Lᵢ(k(y, ·) g)`, for all
`i` and all `g` with `‖g‖ ≤ R`, are uniformly equicontinuous. -/
theorem uniformEquicontinuous_apply_curry_mul {ι : Type*} (k : C(G × G, 𝕜))
    (L : ι → C(G, 𝕜) →L[𝕜] 𝕜) {M : ℝ} (hL : ∀ i, ‖L i‖ ≤ M) (R : ℝ) :
    UniformEquicontinuous (fun t : ι × closedBall (0 : C(G, 𝕜)) R ↦
      fun y ↦ L t.1 (k.curry y * t.2.val)) := by
  obtain ⟨M, hM, hL⟩ : ∃ M', 0 ≤ M' ∧ ∀ i, ‖L i‖ ≤ M' :=
    ⟨max M 0, le_max_right _ _, fun i ↦ (hL i).trans (le_max_left _ _)⟩
  obtain ⟨R', hR, hRR'⟩ : ∃ R', 0 ≤ R' ∧ R ≤ R' := ⟨max R 0, le_max_right _ _, le_max_left _ _⟩
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hk⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous k.curry.continuous)
      (ε / (M * R' + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y z hyz t ↦ ?_⟩
  have ht : ‖t.2.val‖ ≤ R' :=
    (by simpa only [mem_closedBall, dist_zero_right] using t.2.property : ‖t.2.val‖ ≤ R).trans hRR'
  rw [dist_eq_norm, ← map_sub, ← sub_mul]
  calc
    _ ≤ ‖L t.1‖ * ‖(k.curry y - k.curry z) * t.2.val‖ := (L t.1).le_opNorm _
    _ ≤ M * (‖k.curry y - k.curry z‖ * R') := by
      apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
      exact mul_le_mul (hL _) (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) (by positivity) hM
    _ = (M * R') * dist (k.curry y) (k.curry z) := by rw [dist_eq_norm]; ring
    _ ≤ (M * R') * (ε / (M * R' + 1)) :=
      mul_le_mul_of_nonneg_left (hk hyz).le (mul_nonneg hM hR)
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < M * R' + 1), mul_add,
        mul_one, mul_comm ε]
      linarith

/-- **Collective compactness from bounded functionals of kernel sections.** Operators `Bᵢ` on
`C(G, 𝕜)` of the form `(Bᵢ g)(y) = Lᵢ(k(y, ·) g)`, with a continuous kernel `k` and uniformly
bounded functionals `Lᵢ`, are collectively compact, by the Arzelà–Ascoli theorem. -/
theorem isCollectivelyCompact_of_apply_curry_mul {ι : Type*} (k : C(G × G, 𝕜))
    {B : ι → C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (L : ι → C(G, 𝕜) →L[𝕜] 𝕜) {M : ℝ}
    (hL : ∀ i, ‖L i‖ ≤ M) (hB : ∀ i g y, B i g y = L i (k.curry y * g)) :
    IsCollectivelyCompact B := by
  obtain ⟨M, hM, hL⟩ : ∃ M', 0 ≤ M' ∧ ∀ i, ‖L i‖ ≤ M' :=
    ⟨max M 0, le_max_right _ _, fun i ↦ (hL i).trans (le_max_left _ _)⟩
  let e := ContinuousMap.isometryEquivBoundedOfCompact G 𝕜
  let F : ι × closedBall (0 : C(G, 𝕜)) 1 → BoundedContinuousFunction G 𝕜 :=
    fun t ↦ e (B t.1 t.2.val)
  have hF (t : ι × closedBall (0 : C(G, 𝕜)) 1) (y : G) :
      F t y = L t.1 (k.curry y * t.2.val) := by
    simpa only [F, e, ContinuousMap.isometryEquivBoundedOfCompact_apply,
      BoundedContinuousFunction.mkOfCompact_apply] using hB t.1 t.2.val y
  have heq : UniformEquicontinuous (fun t y ↦ F t y) := by
    simp only [hF]
    exact uniformEquicontinuous_apply_curry_mul k L hL 1
  have hk (y : G) : ‖k.curry y‖ ≤ ‖k‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ k.norm_coe_le_norm (y, z)
  have heq' : UniformEquicontinuous (fun g : range F ↦ (g.val : G → 𝕜)) := by
    rw [Metric.uniformEquicontinuous_iff] at heq ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := heq ε hε
    refine ⟨δ, hδ, fun y z hyz g ↦ ?_⟩
    obtain ⟨t, ht⟩ := g.property
    exact ht ▸ h y z hyz t
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : 𝕜) (M * ‖k‖)) (isCompact_closedBall _ _) (range F) (by
      rintro _ y ⟨t, rfl⟩
      have ht : ‖t.2.val‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using t.2.property
      rw [mem_closedBall, dist_zero_right, hF]
      exact ((L t.1).le_opNorm _).trans (mul_le_mul (hL _)
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans (hk _)))
        (norm_nonneg _) hM))
    heq'.equicontinuous
  refine .of_isCompact_subset (hcompact.image e.symm.isometry.continuous) fun i g hg ↦ ?_
  exact ⟨F (i, ⟨g, mem_closedBall_zero_iff.2 hg⟩), subset_closure (mem_range_self _),
    e.symm_apply_apply _⟩

/-- **Uniform convergence from bounded functionals of kernel sections.** For operators `Bᵢ` on
`C(G, 𝕜)` of the form `(Bᵢ g)(y) = Lᵢ(k(y, ·) g)`, with a continuous kernel `k` and uniformly
bounded functionals `Lᵢ`, pointwise convergence of `Bᵢ g` to `f` is uniform convergence. -/
theorem tendsto_of_apply_curry_mul {ι : Type*} {l : Filter ι} (k : C(G × G, 𝕜))
    {B : ι → C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (L : ι → C(G, 𝕜) →L[𝕜] 𝕜) {M : ℝ}
    (hL : ∀ i, ‖L i‖ ≤ M) (hB : ∀ i g y, B i g y = L i (k.curry y * g)) {g f : C(G, 𝕜)}
    (hpoint : ∀ y, Tendsto (fun i ↦ L i (k.curry y * g)) l (𝓝 (f y))) :
    Tendsto (fun i ↦ B i g) l (𝓝 f) := by
  have hg : g ∈ closedBall (0 : C(G, 𝕜)) ‖g‖ := by
    simp only [mem_closedBall, dist_zero_right, le_refl]
  have heq : Equicontinuous (fun i y ↦ B i g y) := by
    simp only [hB]
    exact (uniformEquicontinuous_apply_curry_mul k L hL ‖g‖).equicontinuous.comp
      (fun i ↦ (i, ⟨g, hg⟩))
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply UniformFun.tendsto_iff_tendstoUniformly.mp
    ((heq.tendsto_uniformFun_iff_pi l f).mpr (tendsto_pi_nhds.mpr ?_))
  simpa only [hB] using hpoint

variable [MeasurableSpace G] [OpensMeasurableSpace G]

/-- For a finite measure without atoms, the norming test functions of the integral operator at a
point `y₀` can be chosen to vanish at the nodes of a rule, so that the Nyström operator
annihilates them. -/
private theorem exists_nystromOperator_eq_zero (μ : Measure G) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (k : C(G × G, 𝕜)) {N : ℕ} (x : Fin N → G) (w : Fin N → 𝕜) (y₀ : G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : C(G, 𝕜), ‖ψ‖ ≤ 1 ∧ nystromOperator k x w ψ = 0 ∧
      ∫ y, ‖k (y₀, y)‖ ∂μ - δ ≤ ‖∫ y, k (y₀, y) * ψ y ∂μ‖ := by
  -- A small open neighbourhood `U` of the nodes, with `‖k‖ μ(U) ≤ δ / 2`.
  have hS : IsClosed (range x) := (finite_range x).isClosed
  have hη : 0 < δ / (2 * (‖k‖ + 1)) := by positivity
  obtain ⟨r, hrU, hr⟩ : ∃ r, μ (thickening r (range x)) <
      ENNReal.ofReal (δ / (2 * (‖k‖ + 1))) ∧ 0 < r := by
    have h := tendsto_measure_thickening_of_isClosed (μ := μ) ⟨1, one_pos, measure_ne_top _ _⟩ hS
    rw [(finite_range x).measure_zero μ] at h
    exact ((h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).and
      self_mem_nhdsWithin).exists
  set U := thickening r (range x)
  have hUk : ‖k‖ * μ.real U ≤ δ / 2 := calc
    _ ≤ (‖k‖ + 1) * (δ / (2 * (‖k‖ + 1))) := mul_le_mul (by linarith)
        (ENNReal.toReal_le_of_le_ofReal hη.le hrU.le) measureReal_nonneg (by positivity)
    _ = δ / 2 := by field_simp
  -- A cutoff `χ` that vanishes at the nodes and equals `1` off `U`.
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isClosed hS
    isOpen_thickening.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (self_subset_thickening hr _))
  -- A norming test function `ψ` of `A` at `y₀`, multiplied by the cutoff.
  obtain ⟨ψ, hψ, hle⟩ :=
    exists_norm_le_one_integral_norm_sub_le_norm_integral μ k y₀ (half_pos hδ)
  let ψ' : C(G, 𝕜) := ⟨fun y ↦ (χ y : 𝕜) * ψ y, by fun_prop⟩
  refine ⟨ψ', (ContinuousMap.norm_le _ zero_le_one).2 fun y ↦ ?_, ?_, ?_⟩
  · simp only [ψ', ContinuousMap.coe_mk, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (hχ01 y).1]
    simpa only [mul_one] using
      mul_le_mul (hχ01 y).2 ((ψ.norm_coe_le_norm y).trans hψ) (norm_nonneg _) zero_le_one
  · ext y
    simp [ψ', hχ0 (mem_range_self _)]
  -- Cutting off changes the integral by at most `‖k‖ μ(U) ≤ δ / 2`.
  have hcut : ‖∫ y, k (y₀, y) * ψ y ∂μ - ∫ y, k (y₀, y) * ψ' y ∂μ‖ ≤ δ / 2 := by
    rw [← integral_sub (Continuous.integrable_of_compactSpace (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun y hy ↦ by
        simp [ψ', hχ1 (mem_compl hy)]]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ U) fun y _ ↦ ?_).trans hUk
    have hy : k (y₀, y) * ψ y - k (y₀, y) * ψ' y = k (y₀, y) * ψ y * ((1 - χ y : ℝ) : 𝕜) := by
      simp only [ψ', ContinuousMap.coe_mk, RCLike.ofReal_sub, RCLike.ofReal_one]
      ring
    rw [hy, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 (hχ01 y).2)]
    calc
      _ ≤ ‖k‖ * 1 * 1 := mul_le_mul (mul_le_mul (k.norm_coe_le_norm _)
          ((ψ.norm_coe_le_norm y).trans hψ) (norm_nonneg _) (norm_nonneg _))
          (by linarith [(hχ01 y).1]) (by linarith [(hχ01 y).2]) (by positivity)
      _ = ‖k‖ := by ring
  linarith [norm_sub_norm_le (∫ y, k (y₀, y) * ψ y ∂μ) (∫ y, k (y₀, y) * ψ' y ∂μ)]

/-- **The Nyström operators stay away from the integral operator** (Kress, proof of
Theorem 12.8): for a finite measure without atoms, `‖A‖ ≤ ‖A - Aₙ‖` for the integral operator
`A` of a continuous kernel and the Nyström operator `Aₙ` of any rule. -/
theorem norm_kernelOperator_le_norm_sub_nystromOperator (μ : Measure G) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (k : C(G × G, 𝕜)) {N : ℕ} (x : Fin N → G) (w : Fin N → 𝕜) :
    ‖kernelOperator μ k‖ ≤ ‖kernelOperator μ k - nystromOperator k x w‖ := by
  rw [norm_kernelOperator]
  refine Real.iSup_le (fun y₀ ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _)
  obtain ⟨ψ, hψ, hAn, hle⟩ := exists_nystromOperator_eq_zero μ k x w y₀ hδ
  have hA : ‖∫ y, k (y₀, y) * ψ y ∂μ‖ ≤ ‖kernelOperator μ k - nystromOperator k x w‖ := calc
    _ = ‖(kernelOperator μ k - nystromOperator k x w) ψ y₀‖ := by
      rw [sub_apply, hAn, sub_zero, kernelOperator_apply]
    _ ≤ ‖(kernelOperator μ k - nystromOperator k x w) ψ‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ _ := ContinuousLinearMap.unit_le_opNorm _ ψ hψ
  linarith

/-- **Nyström operators of convergent rules** (Kress, Theorem 12.8): if `∑ⱼ wₙⱼ g(xₙⱼ) → ∫ g dμ`
for every continuous `g`, the Nyström operators are collectively compact and converge pointwise to
the integral operator, and for a measure without atoms `‖A‖ ≤ ‖A - Aₙ‖` for every `n`. -/
theorem isCollectivelyCompact_nystromOperator (μ : Measure G) [IsFiniteMeasure μ]
    (k : C(G × G, 𝕜)) {N : ℕ → ℕ} {x : (n : ℕ) → Fin (N n) → G} {w : (n : ℕ) → Fin (N n) → 𝕜}
    (hQ : ∀ g : C(G, 𝕜),
      Tendsto (fun n ↦ ∑ j, w n j * g (x n j)) atTop (𝓝 (∫ y, g y ∂μ)))
    {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A) :
    IsCollectivelyCompact (fun n ↦ nystromOperator k (x n) (w n)) ∧
      (∀ φ, Tendsto (fun n ↦ nystromOperator k (x n) (w n) φ) atTop (𝓝 (A φ))) ∧
      (NullSingletonClass μ → ∀ n, ‖A‖ ≤ ‖A - nystromOperator k (x n) (w n)‖) := by
  let L (n : ℕ) : C(G, 𝕜) →L[𝕜] 𝕜 := ∑ j, w n j • ContinuousMap.evalCLM (M := 𝕜) 𝕜 (x n j)
  have hL (n : ℕ) (g : C(G, 𝕜)) : L n g = ∑ j, w n j * g (x n j) := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul]
  -- Convergence on each continuous function bounds the quadrature functionals uniformly.
  obtain ⟨M, hM⟩ := banach_steinhaus (g := L) fun g ↦ by
    obtain ⟨M, hM⟩ := (hQ g).norm.bddAbove_range
    exact ⟨M, fun n ↦ by simpa only [hL] using hM (mem_range_self n)⟩
  have hB (n : ℕ) (g : C(G, 𝕜)) (y : G) :
      nystromOperator k (x n) (w n) g y = L n (k.curry y * g) :=
    nystromOperator_apply_eq_quadrature k (x n) (w n) g y
  have hpoint (g : C(G, 𝕜)) (y : G) :
      Tendsto (fun n ↦ L n (k.curry y * g)) atTop (𝓝 (A g y)) := by
    simpa only [hL, isKernelOperator_iff.1 hA g y, ContinuousMap.mul_apply,
      ContinuousMap.curry_apply] using hQ (k.curry y * g)
  refine ⟨isCollectivelyCompact_of_apply_curry_mul k L hM hB,
    fun φ ↦ tendsto_of_apply_curry_mul k L hM hB (hpoint φ), fun _ n ↦ ?_⟩
  rw [(isKernelOperator_iff_eq_kernelOperator μ).1 hA]
  exact norm_kernelOperator_le_norm_sub_nystromOperator μ k (x n) (w n)

/-- **Convergence of the Nyström method** (Kress, Corollary 12.9; Atkinson, Theorem 4.1.2): for
a convergent quadrature and a uniquely solvable equation, eventually the Nyström equations are
uniquely solvable with uniformly bounded inverses and `‖φ - φₙ‖ ≤ C ‖(A - Aₙ) φ‖`. -/
theorem exists_nystrom_convergence (μ : Measure G) [IsFiniteMeasure μ] (k : C(G × G, 𝕜))
    {N : ℕ → ℕ} {x : (n : ℕ) → Fin (N n) → G} {w : (n : ℕ) → Fin (N n) → 𝕜}
    (hQ : ∀ g : C(G, 𝕜),
      Tendsto (fun n ↦ ∑ j, w n j * g (x n j)) atTop (𝓝 (∫ y, g y ∂μ)))
    {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A)
    (hinj : Function.Injective (1 - A : C(G, 𝕜) →L[𝕜] C(G, 𝕜))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, IsUnit (1 - nystromOperator k (x n) (w n)) ∧
      ‖Ring.inverse (1 - nystromOperator k (x n) (w n))‖ ≤ C ∧
      ∀ φ f : C(G, 𝕜), φ - A φ = f →
        ‖φ - Ring.inverse (1 - nystromOperator k (x n) (w n)) f‖ ≤
          C * ‖(A - nystromOperator k (x n) (w n)) φ‖ := by
  obtain ⟨hcc, hpt, -⟩ := isCollectivelyCompact_nystromOperator μ k hQ hA
  obtain ⟨C, hC⟩ := eventually_secondKind_boundedInverse hinj hcc hpt
  refine ⟨C, hC.mono fun n ⟨hu, hnorm, hbd⟩ ↦ ⟨hu, hnorm, fun φ f hφ ↦ ?_⟩⟩
  set An := nystromOperator k (x n) (w n)
  -- `Ring.inverse (1 - Aₙ) f` solves the Nyström equation with right-hand side `f`.
  have hsol : Ring.inverse (1 - An) f - An (Ring.inverse (1 - An) f) = f := by
    simpa [sub_apply] using congr($(Ring.mul_inverse_cancel _ hu) f)
  have h := hbd φ f _ f hφ hsol
  rw [sub_self, norm_zero, add_zero] at h
  rwa [norm_sub_rev, ← neg_sub An A, neg_apply, norm_neg]

end Convergence

end TauCeti
