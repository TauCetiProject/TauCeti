/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Generator
public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.LpLaplacian
import TauCeti.Analysis.PDE.Regularity.Hessian.IntegrableLaplacian
import TauCeti.Analysis.PDE.Regularity.Hessian.Poisson
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ClosedGraph
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The domain of the heat generator is the Sobolev space `W^{2,p}`

Let `E` be a finite-dimensional real inner product space and `1 ≤ p < ∞`. The generator `A` of
the heat semigroup `e^{tΔ}` on `Lᵖ(E)` is the Laplacian in the sense of distributions, with domain
`{f ∈ Lᵖ : Δf ∈ Lᵖ}` (`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`). This file identifies
that domain with a Sobolev space for `1 < p < ∞`, for real-valued functions and componentwise for
functions with values in a finite-dimensional space:

* `TauCeti.mem_domain_heatSemigroup_of_wkp`: the value of an element of `W^{2,p}(E)` lies in the
  domain of `A`, for every `1 ≤ p < ∞`;
* `TauCeti.mem_domain_heatSemigroup_iff_exists_wkp`: `f` lies in the domain of `A` exactly when it
  is the value of an element of `W^{2,p}(E)`;
* `TauCeti.mem_domain_heatSemigroup_iff_memSobolev`: equivalently, `f` lies in the Bessel
  potential space `H^{2,p}(E)`; for `p = 2` the domain is `H²(E)`;
* `TauCeti.mem_domain_heatSemigroup_iff_forall_memSobolev`: for functions with values in a
  finite-dimensional space, `f` lies in the domain exactly when each of its components lies in
  `H^{2,p}(E)`;
* `TauCeti.generator_heatSemigroup_ae_eq_trace`: if `f` in the domain of `A` is almost everywhere
  the value of `w ∈ W^{2,p}(E)`, then `A f` is almost everywhere the trace `tr D²w` of the weak
  Hessian of `w`, for every `1 ≤ p < ∞`; for `1 < p < ∞` such a `w` exists for every `f` in the
  domain;
* `TauCeti.exists_memLp_mul_inv_norm_notMem_domain_heatSemigroup`: in `ℝ³`, for `1 ≤ p < 3` and
  any bounded, almost everywhere strongly measurable cutoff `χ` with bounded support that equals
  `1` near the origin, `u(x) = χ(x) / ‖x‖` lies in `Lᵖ` (for example in `L²` when `p = 2`) but not
  in the domain of `A`: near the origin `u` is `4π` times the Newtonian kernel, so its
  distributional Laplacian is `-4π δ₀` there, which is not a function
  (`TauCeti.notMem_domain_weakLaplacianLp_of_ae_eq_mul_newtonianKernel_sub`). Any such cutoff,
  for instance a smooth bump function at the origin, thus witnesses an element of `Lᵖ` outside the
  domain of `A`.
* `TauCeti.exists_mem_domain_heatSemigroup_not_exists_wkp_one`: at `p = 1`, once `dim E ≥ 2`, some
  `f` in the domain of `A` is not the value of any element of `W^{2,1}(E)`, so the domain is
  strictly larger than `W^{2,1}(E)`.

One inclusion holds because the distributional Laplacian of a `W^{2,p}` function is its weak
Laplacian (`TauCeti.Wkp.integral_laplacian_smul_value_eq_laplacianL`), an element of `Lᵖ`. The
other is the `W^{2,p}` regularity of solutions of Poisson's equation on the whole space,
`TauCeti.exists_wkp_two_value_ae_eq_of_integral_laplacian_mul_eq`, which rests on the
Calderón–Zygmund estimates and therefore needs `1 < p < ∞`. At `p = 1` the domain is strictly
larger than `W^{2,1}` once `dim E ≥ 2`. The generator is closed, so its domain with the graph norm
is a Banach space. If it lay in `W^{2,1}`, the closed graph theorem would give
`‖D²u‖₁ ≤ C (‖u‖₁ + ‖Δu‖₁)` on smooth compactly supported `u`. Dilating `u` removes `‖u‖₁`, and
the resulting estimate `‖D²u‖₁ ≤ C ‖Δu‖₁` fails at `p = 1`
(`TauCeti.not_exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_add_eLpNorm_laplacian_one`).

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter II, 2.12 (the diffusion semigroup and its generator).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TemperedDistribution TopologicalSpace Topology
open scoped ENNReal Laplacian Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{2,p}` lies in the domain of the heat generator.** For `1 ≤ p < ∞`, a real-valued
`f ∈ Lᵖ(E)` that is, almost everywhere, the value of an element of the Sobolev space `W^{2,p}(E)`
lies in the domain of the generator of the heat semigroup on `Lᵖ(E)`. -/
theorem mem_domain_heatSemigroup_of_wkp (hp_top : p ≠ ∞) {f : Lp ℝ p (volume : Measure E)}
    (w : Wkp (volume : Measure E) ⊤ p 2) (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[volume] f) :
    f ∈ (heatSemigroup hp_top).domain := by
  have hΔ := Wkp.memLp_value 0 (Wkp.laplacianL 0 w)
  rw [mem_domain_heatSemigroup_iff hp_top]
  refine ⟨hΔ.toLp _, fun φ ↦ ?_⟩
  calc ∫ x, Δ (φ : E → ℝ) x • f x = ∫ x, Δ (φ : E → ℝ) x • Wkp.value 2 w x :=
        integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx])
    _ = ∫ x, (φ : E → ℝ) x • Wkp.value 0 (Wkp.laplacianL 0 w) x :=
        Wkp.integral_laplacian_smul_value_eq_laplacianL 0 w φ
    _ = ∫ x, φ x • (hΔ.toLp _ : Lp ℝ p (volume : Measure E)) x :=
        integral_congr_ae (hΔ.coeFn_toLp.mono fun x hx ↦ by simp only [hx])

/-- **The domain of the heat generator is `W^{2,p}`.** For `1 < p < ∞`, a real-valued
`f ∈ Lᵖ(E)` lies in the domain of the generator of the heat semigroup on `Lᵖ(E)` if and only if it
is, almost everywhere, the value of an element of the Sobolev space `W^{2,p}(E)`. -/
theorem mem_domain_heatSemigroup_iff_exists_wkp (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : Lp ℝ p (volume : Measure E)} :
    f ∈ (heatSemigroup hp_top).domain ↔
      ∃ w : Wkp (volume : Measure E) ⊤ p 2, (Wkp.value 2 w : E → ℝ) =ᵐ[volume] f := by
  refine ⟨fun hf ↦ ?_, fun ⟨w, hw⟩ ↦ mem_domain_heatSemigroup_of_wkp hp_top w hw⟩
  obtain ⟨g, hg⟩ := (mem_domain_heatSemigroup_iff hp_top).1 hf
  obtain ⟨w, hw, -⟩ := exists_wkp_two_value_ae_eq_of_integral_laplacian_mul_eq hp hp_top
    (Lp.memLp f) (Lp.memLp g) fun φ hφ hc ↦ by
      have h := hg (TestFunction.mk φ hφ hc (by simp only [Opens.coe_top, Set.subset_univ]))
      rw [TestFunction.coe_mk] at h
      simpa only [smul_eq_mul] using h
  exact ⟨w, hw⟩

/-- **The domain of the heat generator is the Bessel potential space `H^{2,p}`.** For
`1 < p < ∞`, a real-valued `f ∈ Lᵖ(E)` lies in the domain of the generator of the heat semigroup on
`Lᵖ(E)` if and only if it lies in `H^{2,p}(E)`. For `p = 2` the domain is `H²(E)`. -/
theorem mem_domain_heatSemigroup_iff_memSobolev (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : Lp ℝ p (volume : Measure E)} :
    f ∈ (heatSemigroup hp_top).domain ↔
      MemSobolev 2 p (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
  rw [mem_domain_heatSemigroup_iff_exists_wkp hp hp_top,
    ← Lp.memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top 2 f, Nat.cast_ofNat]

/-- **The domain of the heat generator on vector-valued functions.** For `1 < p < ∞` and a
finite-dimensional `F`, a function `f ∈ Lᵖ(E; F)` lies in the domain of the generator of the heat
semigroup on `Lᵖ(E; F)` if and only if every component `ℓ ∘ f`, `ℓ ∈ F*`, lies in `H^{2,p}(E)`. -/
theorem mem_domain_heatSemigroup_iff_forall_memSobolev {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : Lp F p (volume : Measure E)} :
    f ∈ (heatSemigroup hp_top).domain ↔ ∀ ℓ : StrongDual ℝ F,
      MemSobolev 2 p (Lp.toTemperedDistribution ((Complex.ofRealCLM ∘L ℓ).compLp f)) := by
  rw [← Semigroups.StronglyContinuousSemigroup.generator_domain,
    generator_heatSemigroup_eq_weakLaplacianLp,
    mem_domain_weakLaplacianLp_iff_forall_strongDual]
  refine forall_congr' fun ℓ ↦ ?_
  rw [← generator_heatSemigroup_eq_weakLaplacianLp hp_top,
    Semigroups.StronglyContinuousSemigroup.generator_domain,
    mem_domain_heatSemigroup_iff_memSobolev hp hp_top, ContinuousLinearMap.compLpL_apply,
    ContinuousLinearMap.compLp_compLp]

/-- **The heat generator is the trace of the weak Hessian.** If `f` lies in the domain of the
generator `A` of the heat semigroup on `Lᵖ(E)` and is the value of `w ∈ W^{2,p}(E)`, then `A f` is
the trace `tr D²w` of the weak Hessian of `w` almost everywhere. -/
theorem generator_heatSemigroup_ae_eq_trace (hp_top : p ≠ ∞)
    (f : (heatSemigroup (E := E) (F := ℝ) hp_top).generator.domain)
    {w : Wkp (volume : Measure E) ⊤ p 2}
    (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[volume] (f : Lp ℝ p (volume : Measure E))) :
    ((heatSemigroup hp_top).generator f : E → ℝ) =ᵐ[volume]
      fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 w x) := by
  have hgraph : ((f : Lp ℝ p (volume : Measure E)), (heatSemigroup hp_top).generator f) ∈
      (weakLaplacianLp E ℝ p).graph := by
    rw [← generator_heatSemigroup_eq_weakLaplacianLp hp_top]
    exact LinearPMap.mem_graph _ f
  have hloc : LocallyIntegrableOn ((heatSemigroup hp_top).generator f : E → ℝ)
      ((⊤ : Opens E) : Set E) volume :=
    ((Lp.memLp _).locallyIntegrable (Fact.out : 1 ≤ p)).locallyIntegrableOn _
  have h := (Wkp.forall_integral_laplacian_smul_value_eq_iff w hloc).1 fun φ ↦
    (integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx])).trans
      ((mem_graph_weakLaplacianLp_iff.1 hgraph) φ)
  simpa only [Opens.coe_top, Measure.restrict_univ] using h.symm

/-- **A cutoff of `1 / ‖x‖` lies outside the domain of the heat generator.** In `ℝ³`, let
`1 ≤ p < 3`. For any bounded, almost everywhere strongly measurable cutoff `χ` with bounded
support that equals `1` near the origin, `u(x) = χ(x) / ‖x‖` lies in `Lᵖ(ℝ³)` (for example in
`L²(ℝ³)` when `p = 2`), but not in the domain of the generator of the heat semigroup on `Lᵖ(ℝ³)`:
near the origin `u` is `4π` times the Newtonian kernel `1 / (4π ‖x‖)`, so its distributional
Laplacian is `-4π δ₀` there, which is not a function. -/
theorem exists_memLp_mul_inv_norm_notMem_domain_heatSemigroup (hp_top : p ≠ ∞)
    (hp : p.toReal < 3) {χ : EuclideanSpace ℝ (Fin 3) → ℝ} (hχm : AEStronglyMeasurable χ volume)
    {M : ℝ} (hχM : ∀ x, ‖χ x‖ ≤ M) (hχs : Bornology.IsBounded (Function.support χ))
    (hχ1 : χ =ᶠ[𝓝 0] 1) :
    ∃ hu : MemLp (fun x ↦ χ x * ‖x‖⁻¹) p volume,
      hu.toLp _ ∉ (heatSemigroup (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) hp_top).domain := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ χ x * ‖x‖⁻¹) =
      fun x ↦ 4 * Real.pi * (χ x * newtonianKernel 3 (x - 0)) := by
    funext x
    rw [sub_zero, newtonianKernel_three]
    field_simp
  have hu : MemLp (fun x ↦ χ x * ‖x‖⁻¹) p volume := heq ▸
    (memLp_mul_newtonianKernel_sub hp_top (by norm_num; linarith) hχm hχM hχs 0).const_mul _
  refine ⟨hu, ?_⟩
  rw [← Semigroups.StronglyContinuousSemigroup.generator_domain,
    generator_heatSemigroup_eq_weakLaplacianLp hp_top]
  refine notMem_domain_weakLaplacianLp_of_ae_eq_mul_newtonianKernel_sub (by norm_num)
    (by norm_num) hχ1 (by positivity : 4 * Real.pi ≠ 0) ?_
  filter_upwards [hu.coeFn_toLp] with x hx hx1
  rw [hx, congrFun heq x, hx1, Pi.one_apply, one_mul]

/-- **At `p = 1` the domain of the heat generator is strictly larger than `W^{2,1}`.** Let `E` have
dimension at least two. Some real-valued `f ∈ L¹(E)` lies in the domain of the generator of the
heat semigroup on `L¹(E)`, that is, its distributional Laplacian lies in `L¹`, but is not almost
everywhere the value of any element of `W^{2,1}(E)`. So the inclusion
`TauCeti.mem_domain_heatSemigroup_of_wkp` is strict at `p = 1`, and the hypothesis `1 < p` of
`TauCeti.mem_domain_heatSemigroup_iff_exists_wkp` cannot be dropped.

If every element of the domain were the value of an element of `W^{2,1}(E)`, the closed graph
theorem on the domain with its graph norm
(`TauCeti.Wkp.exists_norm_le_of_forall_exists_value_ae_eq`) would give
`‖D²u‖₁ ≤ C (‖u‖₁ + ‖Δu‖₁)` for smooth compactly supported `u`, which
`TauCeti.not_exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_add_eLpNorm_laplacian_one` refutes. -/
theorem exists_mem_domain_heatSemigroup_not_exists_wkp_one (hE : 2 ≤ Module.finrank ℝ E) :
    ∃ f : Lp ℝ 1 (volume : Measure E), f ∈ (heatSemigroup ENNReal.one_ne_top).domain ∧
      ¬ ∃ w : Wkp (volume : Measure E) ⊤ 1 2, (Wkp.value 2 w : E → ℝ) =ᵐ[volume] f := by
  by_contra! h
  set S := heatSemigroup (E := E) (F := ℝ) ENNReal.one_ne_top
  set A := S.generator
  have : CompleteSpace A.graphSpace := S.isClosed_generator.completeSpace_graphSpace
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hae (f g : E → ℝ) :
      f =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] g ↔ f =ᵐ[volume] g := by
    rw [hμ]
  set R := LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 1 ((⊤ : Opens E) : Set E)
  have hR (f : Lp ℝ 1 (volume : Measure E)) : (R f : E → ℝ) =ᵐ[volume] f :=
    (hae _ _).1 (LpToLpRestrictCLM_coeFn ℝ ((⊤ : Opens E) : Set E) f)
  -- The closed graph theorem on the graph space of the generator.
  obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_forall_exists_value_ae_eq (k := 2) (R.comp A.graphFst)
    fun z ↦ by
      have hz : A.graphFst z ∈ S.domain := by
        rw [← S.generator_domain, A.graphFst_apply]
        exact A.fst_mem_domain_of_mem_graphSpace z.property
      obtain ⟨w, hw⟩ := h _ hz
      exact ⟨w, (hae _ _).2 (hw.trans (hR _).symm)⟩
  refine not_exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_add_eLpNorm_laplacian_one hE
    ⟨C.toNNReal, fun u hu hc ↦ ?_⟩
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hmu := hu.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 1) hc
  have hmΔ := hu₂.continuous_laplacian.memLp_of_hasCompactSupport (μ := volume) (p := 1)
    hc.laplacian
  have hf := mem_domain_heatSemigroup ENNReal.one_ne_top hu₂ hc hmu.coeFn_toLp
  let x : A.domain := ⟨hmu.toLp u, by rw [S.generator_domain]; exact hf⟩
  have hAx : A x = hmΔ.toLp (Δ u) :=
    generator_heatSemigroup ENNReal.one_ne_top hu₂ hc hmu.coeFn_toLp hmΔ.coeFn_toLp
  obtain ⟨w, hw, hwC⟩ := hC (A.toGraphSpace x)
  rw [ContinuousLinearMap.comp_apply, A.graphFst_toGraphSpace] at hw
  -- The Hessian of `u` is the weak Hessian of `w`, bounded by the norm of `w`.
  have hD := Wkp.eLpNorm_iteratedFDeriv_le_of_contDiffOn 2 w hu₂.contDiffOn
    (hw.trans ((hae _ _).2 ((hR _).trans hmu.coeFn_toLp))) 2 le_rfl
  rw [hμ] at hD
  have hx : ‖A.toGraphSpace x‖ ≤ (eLpNorm u 1 volume).toReal + (eLpNorm (Δ u) 1 volume).toReal := by
    refine (A.norm_toGraphSpace_le_norm_add_norm x).trans_eq ?_
    rw [hAx, Lp.norm_toLp, Lp.norm_toLp]
  calc eLpNorm (iteratedFDeriv ℝ 2 u) 1 volume ≤ ENNReal.ofReal ‖w‖ := by rwa [ofReal_norm]
    _ ≤ ENNReal.ofReal (C.toNNReal *
          ((eLpNorm u 1 volume).toReal + (eLpNorm (Δ u) 1 volume).toReal)) := by
      refine ENNReal.ofReal_le_ofReal (hwC.trans ?_)
      exact mul_le_mul (Real.le_coe_toNNReal C) hx (norm_nonneg _) (NNReal.coe_nonneg _)
    _ = C.toNNReal * (eLpNorm u 1 volume + eLpNorm (Δ u) 1 volume) := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_add ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmu.eLpNorm_ne_top,
        ENNReal.ofReal_toReal hmΔ.eLpNorm_ne_top, ENNReal.ofReal_coe_nnreal]

end TauCeti
