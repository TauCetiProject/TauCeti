/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Variation
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Section.SequentialFamily
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Open conditions on the gradient, as the metric varies

Let `f` be a `C²` function on a compact boundaryless manifold `M`, and `P` a condition on vector
fields which is open along `C¹` families: for every family `v s` of vector fields, `s ∈ ℝ`, which
is jointly `C¹` on `ℝ × M`, the parameters `s` with `P (v s)` form an open set. Conditions on
finitely many trajectories on a compact time interval, and on their first derivatives, are often of
this kind. This file proves that the smooth metrics `g` for which the gradient of `f` satisfies `P`
then form an open set, already for the topology of `C¹` convergence of metrics
(`Bundle.ContMDiffRiemannianMetric.isOpen_setOf_mgradient_of_forall_isOpen`).

A `C¹` convergent sequence of sections of `Sym²(T*M)` has a subsequence on a jointly `C¹` family
of sections (`ContMDiffSection.isOpen_frameTopology_of_forall_isOpen`). Such a family need not
consist of metrics, nor of smooth sections. But positive definiteness is an open condition, so the
family can be reparametrized to be positive definite throughout without changing it near a given
parameter. The gradient `σ⁻¹ (df)` is then a jointly `C¹` family of vector fields, since inversion
is smooth.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isOpen_setOf_mgradient_of_forall_isOpen`: a condition on vector
  fields which is open along `C¹` families is an open condition on the metric, when imposed on the
  gradient of a fixed `C²` function.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, AMS, 1997, §4, for
  testing openness along curves.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {f : M → ℝ} {P : ((x : M) → TangentSpace I x) → Prop}

open TauCeti

/-- Let `P` be a condition on vector fields which is open along `C¹` families. Along a `C¹` family
of sections `σ` of `Sym²(T*M)`, which need not be smooth or positive, the condition that `σ` is
positive definite and the gradient `σ⁻¹ (df)` satisfies `P` is open. -/
private theorem isOpen_setOf_forall_pos_and_inverse_mvfderiv (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hP : ∀ v : ℝ → (x : M) → TangentSpace I x, ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) → IsOpen {s | P (v s)})
    {v : ℝ → (x : M) → symmetricBilinearMaps ℝ (TangentSpace I x) ℝ}
    (hv : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, symmetricBilinearMaps ℝ E ℝ)) 1
      (fun z : ℝ × M ↦ TotalSpace.mk' (symmetricBilinearMaps ℝ E ℝ)
        (E := fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) z.2 (v z.1 z.2))) :
    IsOpen {s | (∀ x ∈ univ, ∀ w : TangentSpace I x, w ≠ 0 →
        0 < (v s x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) w w) ∧
      P fun x ↦
        (v s x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).inverse (mvfderiv I f x)} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  refine isOpen_iff_mem_nhds.2 fun s₀ hs₀ ↦ ?_
  replace hv := TauCeti.Manifold.contMDiff_symmetricBilinearMaps_iff.1 hv
  -- Reparametrize the family so that every member is positive definite.
  have hO := isCompact_univ.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    (fun s x ↦ (v s x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) hv.continuous
  obtain ⟨θ, hθ, hθO, hθs⟩ :=
    exists_contDiff_timeMap_of_mem_interior (mem_interior_iff_mem_nhds.2 (hO.mem_nhds hs₀.1))
  have hdf := (hf.of_le (n := 2) (m := 1 + 1) (by norm_num)).contMDiff_totalSpaceMk_mvfderiv
  have hw := hv.comp (((hθ.contMDiff.of_le (n := ∞) (m := 1) (by simp)).comp
    contMDiff_fst).prodMk contMDiff_snd)
  -- The gradients form a `C¹` family.
  let u (s : ℝ) (x : M) : TangentSpace I x :=
    (v (θ s) x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).inverse (mvfderiv I f x)
  have hu := (ContMDiff.clm_bundle_inverse (b := Prod.snd)
    (ϕ := fun z : ℝ × M ↦
      (v (θ z.1) z.2 : TangentSpace I z.2 →L[ℝ] TangentSpace I z.2 →L[ℝ] ℝ))
    hw fun z ↦ ContinuousLinearMap.isInvertible_of_pos (hθO z.1 z.2 (mem_univ _))).clm_bundle_apply
      (hdf.comp contMDiff_snd)
  have hu₀ : P (u s₀) := by simpa only [u, hθs.self_of_nhds, id_eq] using hs₀.2
  filter_upwards [(hP u hu).mem_nhds hu₀, hθs, hO.mem_nhds hs₀.1] with s hs hss hsO
  exact ⟨hsO, by simpa only [u, mem_ofPred_eq, hss, id_eq] using hs⟩

/-- **Open conditions on the gradient are open conditions on the metric.** Let `f` be a `C²`
function on a compact boundaryless manifold, and `P` a condition on vector fields such that, for
every family `v` of vector fields indexed by `ℝ` that is jointly `C¹` on `ℝ × M`, the parameters
`s` with `P (v s)` form an open set. Then the smooth metrics for which the gradient of `f`
satisfies `P` form an open set in the chart `C^k` topology, for every `k ≥ 1`. -/
theorem isOpen_setOf_mgradient_of_forall_isOpen [I.Boundaryless] {k : ℕ∞} (hk : 1 ≤ k)
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hP : ∀ v : ℝ → (x : M) → TangentSpace I x, ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) → IsOpen {s | P (v s)}) :
    IsOpen[chartCkTopology k]
      {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
        letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
        P (Manifold.mgradient I f)} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- Compare the `C¹` topology of metrics with that of sections of `Sym²(T*M)`.
  let e (x₀ : M) := trivializationAt (symmetricBilinearMaps ℝ E ℝ)
    (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀
  let U (x₀ : M) : TopologicalSpace.Opens M := ⟨(e x₀).baseSet, (e x₀).open_baseSet⟩
  have hU (x₀ : M) : (U x₀ : Set M) ⊆ (e x₀).baseSet := subset_rfl
  have hcover (x : M) : ∃ i, x ∈ U i := ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  let Q (σ : (x : M) → symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) : Prop :=
    (∀ x ∈ univ, ∀ w : TangentSpace I x, w ≠ 0 →
        0 < (σ x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) w w) ∧
      P fun x ↦ (σ x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).inverse (mvfderiv I f x)
  have hQ := ContMDiffSection.isOpen_frameTopology_of_forall_isOpen (I := I) (k := 1) le_rfl e U
    hU hcover (P := Q) fun v hv ↦ isOpen_setOf_forall_pos_and_inverse_mvfderiv hf hP hv
  refine antitone_chartCkTopology hk _ ?_
  rw [chartCkTopology_eq_induced_ofLE 1 e U hU hcover, frameTopology_eq_induced_toSymmetricSection,
    induced_compose]
  refine ⟨_, hQ, ?_⟩
  ext g
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hgrad : (fun x ↦ (g.inner x).inverse (mvfderiv I f x)) = Manifold.mgradient I f :=
    funext fun x ↦ by
      have hx : g.toNondegenerateMetric x = g.inner x :=
        ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦
          g.toNondegenerateMetric_apply x v w
      rw [← g.inverse_mvfderiv_eq_mgradient f x, hx]
  -- Unfold, in one step, membership in the preimage under `toSymmetricSection ∘ ofLE`, the
  -- set-builder membership on both sides and the `letI` metric of the target set. Neither
  -- `rw [Set.mem_preimage]` nor `simp only [Set.mem_preimage]` finds the preimage in this goal, so
  -- the unfolding is done by `change`.
  change Q (g.ofLE _).toSymmetricSection ↔ P (Manifold.mgradient I f)
  simp only [Q, coe_toSymmetricSection_apply, ofLE_inner, hgrad]
  exact and_iff_right fun x _ ↦ g.pos x

end Bundle.ContMDiffRiemannianMetric
