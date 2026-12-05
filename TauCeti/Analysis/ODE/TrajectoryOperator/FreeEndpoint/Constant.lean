/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel

/-!
# Free endpoint variables at a constant symmetric coefficient

Let `B` be a bounded symmetric operator on a real inner product space `E`. This is the linearized
coefficient along a constant trajectory of a negative gradient flow: at a point `x` of a critical
manifold `C` of a Morse–Bott function, `B` is the Hessian at `x`, with `ker B = T_x C`. On the
spaces weighted by `exp w`, the trajectory operator `u ↦ u' + B u` sees only the solutions decaying
to `0`. Free endpoint variables in subspaces `K 0` and `K 1` of `ker B` are attached at `-∞` and at
`+∞` through `C¹` cutoffs `χ 0` and `χ 1` with `χ 0 + χ 1 = 1`, `χ 0 → 1` at `-∞` and `χ 1 → 1` at
`+∞`. This file computes the kernel and the cokernel of the resulting extended operator
(`TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint`).

* **The solutions with weighted asymptotics are the constants**
  (`TauCeti.mem_weightedAsymptoticSolutions_const_iff`). For a weight `w` bounded below, a solution
  `u` of `u' + B u = 0` whose weighted difference `exp w • (u - χ 0 • v 0 - χ 1 • v 1)` from free
  variables `v i ∈ K i` is square integrable is the constant `u = v 0 = v 1`. The input is that a
  constant symmetric coefficient has no nonzero square-integrable solution
  (`LinearMap.IsSymmetric.eq_zero_of_hasDerivAt_of_memLp`).
* **The kernel of the extended operator**
  (`TauCeti.WeakDerivStep.mem_ker_coprod_endTailL_const_iff`) consists of the pairs of the zero
  path and equal free variables at the two ends: these are the constant solutions at the points of
  `K 0 ⊓ K 1`, and the kernel has dimension `dim (K 0 ⊓ K 1)`
  (`TauCeti.WeakDerivStep.finrank_ker_coprod_endTailL_const`).
* **The cokernel.** For finite-dimensional `E`, take the weight slope `w'` tending to `δ⁻ < 0` at
  `-∞` and to `δ⁺ > 0` at `+∞`, below the spectral gaps of `B` at `0`. Then the extended operator
  has index `dim K 0 + dim K 1 - dim ker B` (for `K 0 = K 1 = ker B` this is
  `TauCeti.WeakDerivStep.index_coprod_endTailL_ker_eq_finrank_pointSpectralSubspace_sub_finrank_add`
  with equal limits), so its cokernel has dimension `dim ker B - dim (K 0 ⊔ K 1)`.
  The extended operator is onto exactly when `K 0 ⊔ K 1 = ker B`
  (`TauCeti.WeakDerivStep.surjective_coprod_endTailL_const_iff`).

With `K 0 = K 1 = ker B` this says that the constant trajectory at a point of a critical manifold
is a regular point of the Morse–Bott trajectory problem with free endpoints: the extended operator
is onto (`TauCeti.WeakDerivStep.surjective_coprod_endTailL_ker_const`), and its kernel is the
tangent space `ker B = T_x C` of the constant trajectories. The universal transversality argument
by variations of the metric needs a nonconstant trajectory, so the constant trajectories are
treated separately in this way. With `K 0 = ker B` and `K 1 = 0`, fixing the endpoint at `+∞`, the
extended operator is onto with zero kernel, hence bijective.

## References

* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

section WeightedLimit

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ → ℝ}

/-- **A weight bounded below only improves integrability.** If `w` is bounded below and
`exp w • f` is square integrable, so is `f`. -/
theorem memLp_of_memLp_exp_smul (hbdd : BddBelow (range w)) {f : ℝ → F}
    (hf : AEStronglyMeasurable f) (hexp : MemLp (fun s ↦ Real.exp (w s) • f s) 2) : MemLp f 2 := by
  obtain ⟨m, hm⟩ := hbdd
  refine hexp.of_le_mul (c := Real.exp (-m)) hf (.of_forall fun s ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  have hms : m ≤ w s := hm ⟨s, rfl⟩
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by linarith))

/-- **Limits of weighted square-integrable functions vanish.** Let `w` be a weight bounded below and
`f` a function with `exp w • f` square integrable. If `f` converges along a filter `l` all of whose
sets have infinite measure, such as `atTop` or `atBot`, its limit is `0`. -/
theorem eq_zero_of_tendsto_of_memLp_exp_smul (hbdd : BddBelow (range w)) {f : ℝ → F}
    (hf : MemLp (fun s ↦ Real.exp (w s) • f s) 2) {l : Filter ℝ} (hl : ∀ S ∈ l, volume S = ∞)
    {L : F} (hfL : Tendsto f l (𝓝 L)) : L = 0 := by
  -- Otherwise `‖exp w • f‖² > (exp m ‖L‖ / 2)²` on a set of `l`, for a lower bound `m` of `w`,
  -- which is not integrable.
  obtain ⟨m, hm⟩ := hbdd
  by_contra hL
  have hL2 : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.2 hL)
  have hS : {s | (Real.exp m * (‖L‖ / 2)) ^ 2 < ‖Real.exp (w s) • f s‖ ^ 2} ∈ l := by
    filter_upwards [(tendsto_order.1 hfL.norm).1 _ (half_lt_self (norm_pos_iff.2 hL))] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact pow_lt_pow_left₀ (mul_lt_mul' (Real.exp_le_exp.2 (hm ⟨s, rfl⟩)) hs hL2.le
      (Real.exp_pos _)) (by positivity) two_ne_zero
  exact (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).measure_gt_lt_top
    (by positivity)).ne (hl _ hS)

end WeightedLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : E →L[ℝ] E}
  {w : ℝ → ℝ} {K : Fin 2 → Submodule ℝ E} {χ : Fin 2 → ℝ → ℝ}

/-- **The solutions with weighted asymptotics of a constant symmetric equation are constant.** Let
`B` be a bounded symmetric operator, `w` a weight bounded below, and `χ 0`, `χ 1` cutoffs adding up
to `1` with `χ 0 → 1` at `-∞` and `χ 1 → 1` at `+∞`. For free variables in subspaces `K i` of
`ker B`, a pair `(x, v)` is the initial value of a solution of `u' + B u = 0` with square-integrable
weighted difference `exp w • (u - χ 0 • v 0 - χ 1 • v 1)` exactly when `x = v 0 = v 1`: the
solution is the constant `x`. -/
theorem mem_weightedAsymptoticSolutions_const_iff (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hK : ∀ i, K i ≤ LinearMap.ker (B : E →ₗ[ℝ] E)) (hbdd : BddBelow (range w))
    (hsum : ∀ s, ∑ i, χ i s = 1) (hbot : Tendsto (χ 0) atBot (𝓝 1))
    (htop : Tendsto (χ 1) atTop (𝓝 1)) {q : E × Π i, K i} :
    q ∈ weightedAsymptoticSolutions (fun _ ↦ B) w K χ ↔
      q.1 = q.2 0 ∧ q.1 = q.2 1 := by
  have hBK (i : Fin 2) : B (q.2 i) = 0 := hK i (q.2 i).property
  have hχ (s : ℝ) : χ 0 s + χ 1 s = 1 := by simpa [Fin.sum_univ_two] using hsum s
  rw [mem_weightedAsymptoticSolutions]
  constructor
  · rintro ⟨u, hu0, hu, hmem⟩
    have huc : Continuous u := continuous_iff_continuousAt.2 fun s ↦ (hu s).continuousAt
    -- `B u` solves the same equation, and is square integrable since `exp w • B u` is. So it
    -- vanishes.
    have hBu : (fun s ↦ B (u s)) = 0 := by
      refine hB.eq_zero_of_hasDerivAt_of_memLp (fun s ↦ ?_) (memLp_of_memLp_exp_smul hbdd
        (B.continuous.comp huc).aestronglyMeasurable ?_)
      · have hd : HasDerivAt (fun s ↦ B (u s)) (B (-B (u s))) s :=
          B.hasFDerivAt.comp_hasDerivAt s (hu s)
        exact hd.congr_deriv (map_neg B _)
      · convert hmem.continuousLinearMap_comp B using 2 with s
        simp [hBK]
    -- So `u` is the constant `q.1`.
    have huq (s : ℝ) : u s = q.1 := hu0 ▸ is_const_of_deriv_eq_zero
      (fun t ↦ (hu t).differentiableAt) (fun t ↦ by simpa [congrFun hBu t] using (hu t).deriv) s 0
    -- The difference `q.1 - χ 0 • v 0 - χ 1 • v 1` has the limits `q.1 - v 0` at `-∞` and
    -- `q.1 - v 1` at `+∞`, which vanish.
    have hmem' : MemLp (fun s ↦ Real.exp (w s) • (q.1 - ∑ i, χ i s • (q.2 i : E))) 2 := by
      simpa only [huq] using hmem
    have hχ0top : Tendsto (χ 0) atTop (𝓝 0) := by
      simpa using (htop.const_sub 1).congr fun s ↦ by linarith [hχ s]
    have hχ1bot : Tendsto (χ 1) atBot (𝓝 0) := by
      simpa using (hbot.const_sub 1).congr fun s ↦ by linarith [hχ s]
    have hbot' := eq_zero_of_tendsto_of_memLp_exp_smul hbdd hmem' (l := atBot) (fun S hS ↦ by
        obtain ⟨a, ha⟩ := mem_atBot_sets.1 hS
        exact measure_mono_top (fun s hs ↦ ha s hs) Real.volume_Iic)
      (L := q.1 - (q.2 0 : E)) (by
        simpa [Fin.sum_univ_two] using tendsto_const_nhds.sub
          ((hbot.smul_const (q.2 0 : E)).add (hχ1bot.smul_const (q.2 1 : E))))
    have htop' := eq_zero_of_tendsto_of_memLp_exp_smul hbdd hmem' (l := atTop) (fun S hS ↦ by
        obtain ⟨a, ha⟩ := mem_atTop_sets.1 hS
        exact measure_mono_top (fun s hs ↦ ha s hs) Real.volume_Ici)
      (L := q.1 - (q.2 1 : E)) (by
        simpa [Fin.sum_univ_two] using tendsto_const_nhds.sub
          ((hχ0top.smul_const (q.2 0 : E)).add (htop.smul_const (q.2 1 : E))))
    exact ⟨sub_eq_zero.1 hbot', sub_eq_zero.1 htop'⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun _ ↦ q.1, rfl, fun s ↦ ?_, ?_⟩
    · simpa [h0, hBK] using hasDerivAt_const s q.1
    · convert (MemLp.zero : MemLp (0 : ℝ → E) 2 volume) using 1
      funext s
      rw [Fin.sum_univ_two, ← h0, ← h1, ← add_smul, ← Fin.sum_univ_two (χ · s), hsum, one_smul,
        sub_self, smul_zero, Pi.zero_apply]

namespace WeakDerivStep

variable {c : ℝ → ℝ} {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

section Kernel

variable [CompleteSpace E] [∀ i, FiniteDimensional ℝ (K i)]
  {hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) (.id ℝ E) (fun _ ↦ B) v) 2}

/-- **The kernel of the extended operator at a constant symmetric coefficient.** Let `B` be a
bounded symmetric operator, `w` a weight bounded below with continuous derivative `c`, and attach
free variables in subspaces `K 0` and `K 1` of `ker B` through `C¹` cutoffs `χ 0` and `χ 1` adding
up to `1`, with `χ 0 → 1` at `-∞` and `χ 1 → 1` at `+∞`. For the class `AL` of `B - c • id`, a pair
`(ξ, v)` lies in the kernel of the extended operator exactly when `ξ = 0` and `v 0 = v 1`: the
kernel consists of the constant solutions at the points of `K 0 ⊓ K 1`. -/
theorem mem_ker_coprod_endTailL_const_iff (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hK : ∀ i, K i ≤ LinearMap.ker (B : E →ₗ[ℝ] E)) (hw : ∀ s, HasDerivAt w (c s) s)
    (hc : Continuous c) (hbdd : BddBelow (range w)) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hsum : ∀ s, ∑ i, χ i s = 1) (hbot : Tendsto (χ 0) atBot (𝓝 1))
    (htop : Tendsto (χ 1) atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ B - c s • ContinuousLinearMap.id ℝ E)
    {q : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) ×
      Π i, K i} :
    q ∈ ((trajectoryOperator AL).coprod (endTailL w χ (.id ℝ E) (fun _ ↦ B) hmem)).ker ↔
      q.1 = 0 ∧ (q.2 0 : E) = q.2 1 := by
  have hBK (i : Fin 2) : B (q.2 i) = 0 := hK i (q.2 i).property
  constructor
  · intro hq
    set e := kerCoprodEndTailLEquiv (hmem := hmem) continuous_const hw hc hχ hAL
    set y := e ⟨q, hq⟩
    have hy2 : y.val.2 = q.2 := kerCoprodEndTailLEquiv_apply_snd _ _ _ _ _ _
    obtain ⟨hy0, hy1⟩ := (mem_weightedAsymptoticSolutions_const_iff hB hK hbdd hsum hbot htop).1
      y.property
    rw [hy2] at hy0 hy1
    refine ⟨?_, hy0.symm.trans hy1⟩
    -- The path of `q` is the weighted difference of the constant solution `y.1`, which is `0`.
    have hξ := coe_toZeroAtInfty_kerCoprodEndTailLEquiv_symm_apply (hmem := hmem) continuous_const
      hw hc hχ hAL y (u := fun _ ↦ y.val.1) rfl fun s ↦ by
        simpa [hy0, hBK] using hasDerivAt_const s _
    rw [LinearEquiv.symm_apply_apply] at hξ
    have hz : toZeroAtInfty ENNReal.ofNat_ne_top q.1 = 0 := by
      ext s
      have hξ' : ⇑(toZeroAtInfty ENNReal.ofNat_ne_top q.1) = _ := hξ
      rw [hξ', hy2]
      dsimp only
      rw [Fin.sum_univ_two, ← hy0, ← hy1,
        ← add_smul, ← Fin.sum_univ_two (χ · s), hsum, one_smul, sub_self, smul_zero,
        zero_apply]
    exact toZeroAtInfty_injective ENNReal.ofNat_ne_top (hz.trans (map_zero _).symm)
  · rintro ⟨h1, h2⟩
    obtain ⟨ξ, v⟩ := q
    dsimp only at h1 h2
    subst h1
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coprod_apply, map_zero,
      zero_add]
    exact endTailL_eq_zero_of_sum_eq_one hmem (fun i ↦ (hχ i).differentiable one_ne_zero) hsum
      (hBK 0) (Fin.forall_fin_two.2 ⟨rfl, h2.symm⟩)

/-- **The dimension of the kernel of the extended operator at a constant symmetric coefficient.**
Under the hypotheses of `TauCeti.WeakDerivStep.mem_ker_coprod_endTailL_const_iff`, the kernel of
the extended operator has the dimension of `K 0 ⊓ K 1`, the space of constant solutions. -/
theorem finrank_ker_coprod_endTailL_const (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hK : ∀ i, K i ≤ LinearMap.ker (B : E →ₗ[ℝ] E)) (hw : ∀ s, HasDerivAt w (c s) s)
    (hc : Continuous c) (hbdd : BddBelow (range w)) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hsum : ∀ s, ∑ i, χ i s = 1) (hbot : Tendsto (χ 0) atBot (𝓝 1))
    (htop : Tendsto (χ 1) atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ B - c s • ContinuousLinearMap.id ℝ E) :
    finrank ℝ ((trajectoryOperator AL).coprod (endTailL w χ (.id ℝ E) (fun _ ↦ B) hmem)).ker =
      finrank ℝ ↥(K 0 ⊓ K 1) := by
  have hle : ∀ i, K 0 ⊓ K 1 ≤ K i := Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩
  -- The constant solution at `x ∈ K 0 ⊓ K 1` is the zero path with the free variable `x` at both
  -- ends.
  set ℓ : ↥(K 0 ⊓ K 1) →ₗ[ℝ] WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) × Π i, K i :=
    LinearMap.inr ℝ _ _ ∘ₗ LinearMap.pi fun i ↦ Submodule.inclusion (hle i)
  have hℓ : Injective ℓ := fun x x' h ↦ Subtype.ext (by
    simpa [ℓ] using congrArg (fun q ↦ (q.2 0 : E)) h)
  have hrange : ((trajectoryOperator AL).coprod
      (endTailL w χ (.id ℝ E) (fun _ ↦ B) hmem)).ker = LinearMap.range ℓ := by
    ext q
    rw [mem_ker_coprod_endTailL_const_iff hB hK hw hc hbdd hχ hsum hbot htop hAL,
      LinearMap.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q.2 0, (q.2 0).property, h2 ▸ (q.2 1).property⟩, Prod.ext h1.symm ?_⟩
      funext i
      fin_cases i
      · exact Subtype.ext (by simp [ℓ])
      · exact Subtype.ext (by simpa [ℓ] using h2)
    · rintro ⟨x, rfl⟩
      simp [ℓ]
  rw [hrange, LinearMap.finrank_range_of_inj hℓ]

end Kernel

section Surjective

variable [FiniteDimensional ℝ E]
  {hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) (.id ℝ E) (fun _ ↦ B) v) 2}

/-- **When the extended operator at a constant symmetric coefficient is onto.** Let `B` be a
symmetric operator on a finite-dimensional real inner product space, and let the weight `w` have
continuous slope `c` tending to `δ⁻ < 0` at `-∞` and to `δ⁺ > 0` at `+∞`, below the spectral gaps
of `B` at `0`: `B` has no eigenvalue in `[δ⁻, 0)` or in `(0, δ⁺]`. Attach free variables in
subspaces `K 0` and `K 1` of `ker B` through `C¹` cutoffs `χ 0` and `χ 1` adding up to `1`, with
`χ 0 → 1` at `-∞` and `χ 1 → 1` at `+∞`. Then the extended operator is onto exactly when
`K 0 ⊔ K 1 = ker B`. Its index is `dim K 0 + dim K 1 - dim ker B` and its kernel has dimension
`dim (K 0 ⊓ K 1)`, so its cokernel has dimension `dim ker B - dim (K 0 ⊔ K 1)`. -/
theorem surjective_coprod_endTailL_const_iff (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hK : ∀ i, K i ≤ LinearMap.ker (B : E →ₗ[ℝ] E)) (hw : ∀ s, HasDerivAt w (c s) s)
    (hc : Continuous c) {δminus δplus : ℝ} (hcbot : Tendsto c atBot (𝓝 δminus))
    (hctop : Tendsto c atTop (𝓝 δplus)) (hδminus : δminus < 0) (hδplus : 0 < δplus)
    (hgapminus : ∀ μ ∈ Ico δminus 0, ¬Module.End.HasEigenvalue (B : E →ₗ[ℝ] E) μ)
    (hgapplus : ∀ μ ∈ Ioc 0 δplus, ¬Module.End.HasEigenvalue (B : E →ₗ[ℝ] E) μ)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hsum : ∀ s, ∑ i, χ i s = 1)
    (hbot : Tendsto (χ 0) atBot (𝓝 1)) (htop : Tendsto (χ 1) atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ B - c s • ContinuousLinearMap.id ℝ E) :
    Surjective ((trajectoryOperator AL).coprod (endTailL w χ (.id ℝ E) (fun _ ↦ B) hmem)) ↔
      K 0 ⊔ K 1 = LinearMap.ker (B : E →ₗ[ℝ] E) := by
  have hbdd : BddBelow (range w) := bddBelow_range_of_tendsto_deriv hδminus hδplus hw hcbot hctop
  set T := (trajectoryOperator (p := 2) AL).coprod (endTailL w χ (.id ℝ E) (fun _ ↦ B) hmem)
  have hD := isFredholm_trajectoryOperator_sub_smul_id continuous_const hB hB tendsto_const_nhds
    tendsto_const_nhds hc hcbot hctop (hgapminus δminus ⟨le_rfl, hδminus⟩)
    (hgapplus δplus ⟨hδplus, le_rfl⟩) AL hAL
  have hT : T.IsFredholm := hD.coprod_of_finiteDimensional _
  have := hT.finite_coker
  -- The index is `dim K 0 + dim K 1 - dim ker B`.
  have hindex : T.index = finrank ℝ (K 0) + finrank ℝ (K 1) -
      (finrank ℝ (LinearMap.ker (B : E →ₗ[ℝ] E)) : ℤ) := by
    rw [index_coprod_endTailL hD hmem,
      index_trajectoryOperator_sub_smul_id_eq_finrank_sub_finrank_sub_finrank_ker continuous_const
        hB hB tendsto_const_nhds tendsto_const_nhds hc (δminus := -δminus) (neg_pos.2 hδminus)
        hδplus (by rwa [neg_neg]) hctop (by rwa [neg_neg]) hgapplus AL hAL,
      Fin.sum_univ_two]
    ring
  have hker := finrank_ker_coprod_endTailL_const (hmem := hmem) hB hK hw hc hbdd hχ hsum hbot
    htop hAL
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K 0) (K 1)
  have hsup : K 0 ⊔ K 1 ≤ LinearMap.ker (B : E →ₗ[ℝ] E) := sup_le (hK 0) (hK 1)
  -- So the cokernel has dimension `dim ker B - dim (K 0 ⊔ K 1)`, and vanishes exactly when
  -- `K 0 ⊔ K 1 = ker B`.
  have h := T.index_eq_finrank_sub
  rw [hindex, hker] at h
  rw [← ContinuousLinearMap.coe_coe T, ← LinearMap.range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Module.finrank_zero_iff (R := ℝ)]
  constructor
  · intro h0
    rw [h0] at h
    exact Submodule.eq_of_le_of_finrank_eq hsup (by omega)
  · intro h01
    rw [h01] at hdim
    omega

/-- **The constant trajectory at a critical manifold is regular.** Let `B` be a symmetric operator
on a finite-dimensional real inner product space, such as the Hessian at a point of a critical
manifold of a Morse–Bott function, and let the weight `w` have continuous slope `c` tending to
`δ⁻ < 0` at `-∞` and to `δ⁺ > 0` at `+∞`, below the spectral gaps of `B` at `0`. With the free
variables `ker B` at both ends, attached through `C¹` cutoffs `χ 0` and `χ 1` adding up to `1`
with `χ 0 → 1` at `-∞` and `χ 1 → 1` at `+∞`, the extended operator is onto. -/
theorem surjective_coprod_endTailL_ker_const (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hw : ∀ s, HasDerivAt w (c s) s) (hc : Continuous c) {δminus δplus : ℝ}
    (hcbot : Tendsto c atBot (𝓝 δminus)) (hctop : Tendsto c atTop (𝓝 δplus))
    (hδminus : δminus < 0) (hδplus : 0 < δplus)
    (hgapminus : ∀ μ ∈ Ico δminus 0, ¬Module.End.HasEigenvalue (B : E →ₗ[ℝ] E) μ)
    (hgapplus : ∀ μ ∈ Ioc 0 δplus, ¬Module.End.HasEigenvalue (B : E →ₗ[ℝ] E) μ)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hsum : ∀ s, ∑ i, χ i s = 1)
    (hbot : Tendsto (χ 0) atBot (𝓝 1)) (htop : Tendsto (χ 1) atTop (𝓝 1))
    {hmem : ∀ i, ∀ v ∈ LinearMap.ker (B : E →ₗ[ℝ] E),
      MemLp (endTail w (χ i) (.id ℝ E) (fun _ ↦ B) v) 2}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ B - c s • ContinuousLinearMap.id ℝ E) :
    Surjective ((trajectoryOperator AL).coprod
      (endTailL (K := fun _ ↦ LinearMap.ker (B : E →ₗ[ℝ] E)) w χ (.id ℝ E) (fun _ ↦ B) hmem)) :=
  (surjective_coprod_endTailL_const_iff hB (fun _ ↦ le_rfl) hw hc hcbot hctop hδminus hδplus
    hgapminus hgapplus hχ hsum hbot htop hAL).2 (sup_idem _)

end Surjective

end WeakDerivStep

end TauCeti
