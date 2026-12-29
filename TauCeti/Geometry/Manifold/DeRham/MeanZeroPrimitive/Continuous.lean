/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
public import TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive.Estimate
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Chart

/-!
# The mean-zero primitive depends continuously on the form

Let `M` be a compact Hausdorff manifold modelled on a finite-dimensional space, with a finite
measure `μ` charging every nonempty open set, such as the Liouville measure of a symplectic form,
and let `S = TauCeti.meanZeroPrimitive I μ` send an exact one-form `α` to its primitive with mean
zero on every connected component of `M`. This file shows that `S` is continuous for the `C^∞`
topologies, in the following sense: if exact one-forms `α_p`, for `p` in a topological space,
have sections `f_p : M → T*M` depending continuously on `p` in the weak Whitney topology, then
their mean-zero primitives `S α_p` depend continuously on `p` in the weak Whitney topology of
`C^∞(M, ℝ)`
(`TauCeti.continuous_meanZeroPrimitive_of_continuous_manifoldWeakWhitney`).

Since `S` is linear, it is enough to bound `S (α_p - α_{p₀})` in each compact chart seminorm of
`C^∞(M, ℝ)`, which generate its weak Whitney topology
(`ContMDiffMap.withSeminorms_manifoldWeakWhitney`). Fix a finite chart atlas with compact
coordinate pieces whose interiors cover `M`. Every compact chart `C^k` seminorm is bounded by a
multiple of the `C^k` seminorm of the atlas
(`ContMDiffMap.exists_chartCkSeminorm_le_finiteAtlasSeminorm`), and the `C^(k+1)` atlas seminorm of
`S β` is bounded by a multiple of the size of the coordinate derivatives of `β` of order at most
`k` on the pieces (`TauCeti.exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le_mul`). Finally
the coordinate derivatives of `α_p` converge to those of `α_{p₀}`, uniformly on the pieces
(`TauCeti.SmoothForm.tendstoUniformlyOn_iteratedFDerivWithin_inChartAt`), so those of
`α_p - α_{p₀}` tend to zero. The topology on the forms is the one in which the Weinstein chart of
the diagonal reads symplectomorphisms near the identity as small closed one-forms, and `S α` is the
normalized Hamiltonian of the exact one-form `α`.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Mathematics and its
  Applications 400, Kluwer, 1997, Section 3.1 (normalized primitives and the flux homomorphism).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (Hamiltonian
  functions normalized to have mean zero, and the Weinstein chart of the diagonal).
-/

public section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff NNReal Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The coordinate derivatives of order `l` of `α_p - α_{p₀}` on a compact subset of a chart
target are eventually at most `δ`, when the sections of the forms `α_p` depend continuously on `p`
in the weak Whitney topology. -/
private theorem eventually_norm_iteratedFDerivWithin_inChartAt_sub_le {P : Type*}
    [TopologicalSpace P]
    {f : P → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hf : Continuous f)
    {α : P → exactForms I M 1}
    (hfα : ∀ p x, f p x = TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv (α p : SmoothForm I M ℝ 1) x)) (p₀ : P) (c : M)
    (K : TopologicalSpace.Compacts (extChartAt I c).target) (l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ l (RoughForm.inChartAt
          (((α p - α p₀ : exactForms I M 1) : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) c)
        (extChartAt I c).target z‖ ≤ δ := by
  have hu := SmoothForm.tendstoUniformlyOn_iteratedFDerivWithin_inChartAt hf
    (α := fun p ↦ (α p : SmoothForm I M ℝ 1)) hfα p₀ c (K.isCompact.image continuous_subtypeVal)
    (image_subset_iff.2 fun z _ ↦ z.property) l
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with p hp z hz
  have hcd (β : exactForms I M 1) : ContDiffWithinAt ℝ l
      (RoughForm.inChartAt ((β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) c)
      (extChartAt I c).target z :=
    have : IsManifold I (l + 1) M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
    ((RoughForm.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt _ z.property
      (mem_extChartAt_source _) (((β : SmoothForm I M ℝ 1).isSmoothForm.of_le
        ENat.LEInfty.out).contDiffWithinAt_inChartAt_self _)).mono
      (extChartAt_target_subset_range c))
  -- The coordinate derivative of the difference is the difference of the coordinate derivatives.
  rw [Submodule.coe_sub, Submodule.coe_sub, RoughForm.inChartAt_sub,
    iteratedFDerivWithin_sub_apply (hcd (α p)) (hcd (α p₀))
      (uniqueDiffOn_extChartAt_target _) z.property, ← dist_eq_norm, dist_comm]
  exact (hp z ⟨z, hz, rfl⟩).le

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **The mean-zero primitive depends continuously on the form.** On a compact Hausdorff manifold,
let `α_p`, for `p` in a topological space, be exact one-forms whose sections `f_p : M → T*M`
depend continuously on `p` in the weak Whitney topology. Then their primitives `S α_p` with mean
zero on every connected component depend continuously on `p` in the weak Whitney topology of
`C^∞(M, ℝ)`. -/
theorem continuous_meanZeroPrimitive_of_continuous_manifoldWeakWhitney {P : Type*}
    [TopologicalSpace P]
    {f : P → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hf : Continuous f)
    {α : P → exactForms I M 1}
    (hfα : ∀ p x, f p x = TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv (α p : SmoothForm I M ℝ 1) x)) :
    Continuous fun p ↦ meanZeroPrimitive I μ (α p) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- A finite atlas with compact pieces whose interiors cover `M`, and the estimate of `S` in it.
  obtain ⟨N, c, K, hK⟩ := exists_finite_compact_chart_cover (I := I) (M := M)
  obtain ⟨C, hC⟩ := exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le_mul I μ c K
    fun y ↦ (hK y).imp fun _ ⟨hy, h⟩ ↦ ⟨hy, interior_subset h⟩
  refine continuous_iff_continuousAt.2 fun p₀ ↦
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney.tendsto_nhds _ _).2 ?_
  rintro ⟨x, ⟨m, hm⟩, L⟩ ε hε
  have hk : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := ENat.LEInfty.out
  obtain ⟨C', hC'0, hC'⟩ :=
    ContMDiffMap.exists_chartCkSeminorm_le_finiteAtlasSeminorm (F := ℝ) hK x L (m + 1) hk
  have hδ' : 0 < ε / (C' * (C + 1)) := by positivity
  set δ : ℝ≥0 := (ε / (C' * (C + 1))).toNNReal
  have hδ_eq : (δ : ℝ) = ε / (C' * (C + 1)) := Real.coe_toNNReal _ hδ'.le
  have hδ : (0 : ℝ) < δ := hδ_eq ▸ hδ'
  -- With `δ (C' (C + 1)) = ε`, the bound `C' C δ` stays below `ε`.
  have hδε : C' * (C * δ) < ε := by
    have h : (δ : ℝ) * (C' * (C + 1)) = ε := by
      rw [hδ_eq, div_mul_cancel₀ ε (by positivity)]
    nlinarith [mul_pos hC'0 hδ]
  filter_upwards [eventually_all.2 fun i ↦
    (eventually_all_finset (Finset.range (m + 1))).2 fun l _ ↦
      eventually_norm_iteratedFDerivWithin_inChartAt_sub_le hf hfα p₀ (c i) (K i) l hδ] with p hp
  simp only [ContMDiffMap.chartSeminormFamily_apply]
  rw [← map_sub (meanZeroPrimitive I μ)]
  have hS := hC (α p - α p₀) δ m (fun i l hl z hz ↦ hp i l
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl)) z hz) hk
  calc ContMDiffMap.chartDerivativeSeminorm x L m hm (meanZeroPrimitive I μ (α p - α p₀))
      ≤ ContMDiffMap.chartCkSeminorm x L (m + 1) hk (meanZeroPrimitive I μ (α p - α p₀)) :=
        ContMDiffMap.chartDerivativeSeminorm_le_chartCkSeminorm x L hm hk (Nat.le_succ m) _
    _ ≤ C' * ContMDiffMap.finiteAtlasSeminorm c K (m + 1) hk
          (meanZeroPrimitive I μ (α p - α p₀)) := hC' _
    _ ≤ C' * (C * δ) := by gcongr
    _ < ε := hδε

end TauCeti
