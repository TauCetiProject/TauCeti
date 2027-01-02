/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Uniform tameness on compact windows of a manifold

Let `ω` be a nondegenerate two-form on a manifold `M` with finite-dimensional model space, such as
a closed symplectic manifold, and let `J(z, x)` be almost complex structures on the tangent spaces
of `M` depending on a parameter `z` in a topological space, such as a domain point `z ∈ ℝ × ℝ`
as in the Floer equation `(du - X_K)^{0,1} = 0`, or a pair of a family parameter and a domain
point. The convergence and energy estimates for Floer solutions in a manifold
measure tangent vectors through a `C¹` map `e : M → F` into a normed space, such as the Whitney
embedding of a closed manifold, and assume that the structures are *uniformly tame* through `e`:
there is one constant `c > 0` with

`c ‖d e v‖² ≤ ω(v, J(z, x) v)`

for every tangent vector `v` at `x`. This is the form of tameness taken by the manifold-target
theorems on the ends of Floer cylinders and pairs of pants
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_of_floer`)
and on convergence of solutions and of rescaled bubbles.

This file derives it from pointwise tameness: if the structures `J(z, x)`, read in the charts of
`M`, are continuous, and `J(z, x)` is tamed by `ω_x` for `z` in a compact set `D` and `x` in a
compact set `K`, then a single constant `c > 0` works on `D × K`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`). No
injectivity of `d e` is needed, and tameness is only assumed on `D × K`, not on a neighbourhood:
it is an open condition. The constant is found chart by chart. In the chart at a point `α` of `K`
the form `ω(·, J ·)` is a continuous family of bilinear forms on the model space
(`TauCeti.SmoothTwoForm.associatedBilinFormInChartAt`), positive at `α` and so, by continuity
and compactness of `D`, at least half its minimum at `α` on a neighbourhood of `α`
(`IsCompact.eventually_forall_mul_norm_sq_le`). So near `α` the energy form bounds the chart
coordinates of tangent vectors, needing tameness only at `α`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_mul_norm_chart_sq_le`), and `d e` is
bounded in the chart coordinates there. Compactness of `K` then needs finitely many charts
(`IsCompact.induction_on`).

For a jointly continuous family of structures
(`TauCeti.ContMDiffAlmostComplexStructureFamily`), continuity in the charts is automatic
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_family`), and
so it is for a single smooth almost complex structure (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt`).
For structures `J_t` periodic in `t`, the constant for one period serves every `t`
(`IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic`, in the same namespace,
and `IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd` when they are
read in the charts as a family over the strip, as the end structures of the Floer equation are),
and for smooth structures `J_t` which are jointly smooth in `t` and `x`, continuity in the charts
is automatic
(`IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt_of_periodic`).
The pushforwards through `e` of Hamiltonian vector fields which are continuous in the charts are
bounded over compact windows (in the namespace `TauCeti.SmoothTwoForm`,
`exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_continuousOn_inChartAt`).
Over a compact set of parameters and a compact set `Q ⊆ M`, such as `M` itself when it is compact,
the constant of uniform tameness at the points of `Q` comes with such a bound there for the
Hamiltonian vector fields of the two components of a perturbation datum, as the compactness theorems
for Floer solutions with values in `Q` take them
(`IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le`, in the same namespace).
Conversely, when `d e` is injective at `x`, uniform tameness through `e` at `x` implies tameness
(`TauCeti.SmoothTwoForm.IsNondegenerate.tames_of_mul_norm_sq_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 4.1,
  on the energy of curves for tame almost complex structures and its comparison with the norm of
  the derivative.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Metric Set Topology
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

namespace SmoothTwoForm

variable {ω : SmoothTwoForm I M} {P : Type*} [TopologicalSpace P]
  {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Coercivity in the chart near a point.** If the structures are continuous in the chart at a
point `α` and tamed by `ω_α` at every parameter `z` in a compact set `D`, there is `c > 0` such
that `c ‖ξ‖² ≤ ω(v, J(z, x) v)` for every `z ∈ D`, every `x` near `α` and every tangent vector `v`
at `x`, where `ξ` is the coordinate of `v` in the trivialization of the tangent bundle at `α`. -/
theorem IsNondegenerate.exists_pos_eventually_mul_norm_chart_sq_le (hω : ω.IsNondegenerate)
    {α : M} {D : Set P} (hD : IsCompact D)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α J) (D ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, (hω.symplecticFormAt α).Tames (J z α)) :
    ∃ c > 0, ∀ᶠ x in 𝓝 α, ∀ z ∈ D, ∀ v : TangentSpace I x,
      c * ‖(trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J z x v) := by
  set φ := extChartAt I α
  set T := trivializationAt E (TangentSpace I) α
  set y₀ := φ α
  set b := ω.associatedBilinFormInChartAt α J
  have hbc : ContinuousOn b (D ×ˢ φ.target) :=
    continuousOn_associatedBilinFormInChartAt (fun _ hp ↦ hp.2) hJ
  -- By tameness at `α` the form is coercive at `y₀`, with a constant `c₀`, and stays coercive with
  -- the constant `c₀ / 2` near `y₀`.
  obtain ⟨c₀, hc₀, hc₀b⟩ := hD.exists_pos_forall_mul_norm_sq_le (b := fun z ↦ b (z, y₀))
    (hbc.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
      ⟨hz, mem_extChartAt_target α⟩)
    fun z hz a ha ↦ by
      obtain ⟨v, rfl⟩ : ∃ v : TangentSpace I α, T.continuousLinearMapAt ℝ α v = a :=
        ⟨T.symmL ℝ α a, Trivialization.continuousLinearMapAt_symmL _
          (FiberBundle.mem_baseSet_trivializationAt' α) a⟩
      rw [ω.associatedBilinFormInChartAt_extChartAt J z (mem_extChartAt_source α), ←
        IsNondegenerate.symplecticFormAt_apply hω]
      exact hJt z hz v fun hv ↦ ha (by rw [hv, map_zero])
  have hφ : Tendsto φ (𝓝 α) (𝓝[φ.target] y₀) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt α,
      eventually_of_mem (extChartAt_source_mem_nhds α) fun _ hx ↦ φ.map_source hx⟩
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) α, hφ.eventually
    (hD.eventually_forall_mul_norm_sq_le hbc (mem_extChartAt_target α) (half_lt_self hc₀) hc₀b)]
    with x hxs hx z hz v
  have hlow := hx z hz (T.continuousLinearMapAt ℝ x v)
  rwa [ω.associatedBilinFormInChartAt_extChartAt J z hxs,
    ← IsNondegenerate.symplecticFormAt_apply hω] at hlow

/-- **Uniform tameness near a point.** If the structures are continuous in the chart at a point
`α` and tamed by `ω_α` at every parameter `z` in a compact set `D`, then they are uniformly tame
through a `C¹` map `e` on a neighbourhood of `α`. -/
theorem IsNondegenerate.exists_mem_nhds_forall_mul_norm_mvfderiv_sq_le (hω : ω.IsNondegenerate)
    {α : M} {D : Set P} (hD : IsCompact D)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α J) (D ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, (hω.symplecticFormAt α).Tames (J z α)) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ V ∈ 𝓝 α, ∃ c > 0, ∀ z ∈ D, ∀ x ∈ V, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v) := by
  obtain ⟨c₀, hc₀, hcoer⟩ := hω.exists_pos_eventually_mul_norm_chart_sq_le hD hJ hJt
  -- Near `α` the differential of `e` is bounded by `B` times the chart coordinates.
  obtain ⟨_, _, _, B, hB⟩ :=
    he.contMDiffOn.exists_isCompact_eventually_norm_mvfderiv_le_mul_norm (x := α)
  refine ⟨_, Filter.Eventually.and hB hcoer, c₀ / (2 * (B ^ 2 + 1)), by positivity,
    fun z hz x hx v ↦ ?_⟩
  set a := (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v
  -- Since `‖d e v‖ ≤ B ‖a‖`, the constant `c₀ / (2 (B² + 1))` works.
  have hq : c₀ / (2 * (B ^ 2 + 1)) * B ^ 2 ≤ c₀ / 2 :=
    (mul_comm _ _).trans_le (mul_le_half_of_le_div (sq_nonneg B) hc₀.le le_rfl)
  calc c₀ / (2 * (B ^ 2 + 1)) * ‖mvfderiv I e x v‖ ^ 2
      ≤ c₀ / (2 * (B ^ 2 + 1)) * B ^ 2 * ‖a‖ ^ 2 := by
        rw [mul_assoc, ← mul_pow]; gcongr; exact hx.1.2.2 v
    _ ≤ c₀ * ‖a‖ ^ 2 := by gcongr; linarith
    _ ≤ _ := hx.2 z hz v

/-- **Uniform tameness on compact windows of a manifold.** Let `ω` be a nondegenerate two-form on
`M`, let `D` be a compact set of parameters, such as domain points of `ℝ × ℝ`, let `K ⊆ M` be
compact, and let the structures `J(z, x)` be continuous in the chart at every point of `K` and
tamed by `ω_x` for `z ∈ D` and `x ∈ K`. For every `C¹` map
`e : M → F` into a normed space there is a constant `c > 0` with
`c ‖d e v‖² ≤ ω(v, J(z, x) v)` for every `z ∈ D`, `x ∈ K` and tangent vector `v` at `x`. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le (hω : ω.IsNondegenerate)
    {D : Set P} {K : Set M} (hD : IsCompact D) (hK : IsCompact K)
    (hJ : ∀ α ∈ K, ContinuousOn (Floer.almostComplexInChartAt I α J)
      (D ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ z ∈ D, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v) := by
  -- The local constants near the points of `K` combine, through finitely many of them, into one.
  refine hK.induction_on (p := fun S ↦ ∃ c > 0, ∀ z ∈ D, ∀ x ∈ S, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    ⟨1, one_pos, fun _ _ _ hx ↦ absurd hx (notMem_empty _)⟩
    (fun _ _ hst ⟨c, hc, h⟩ ↦ ⟨c, hc, fun z hz x hx ↦ h z hz x (hst hx)⟩)
    (fun _ _ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦ ⟨min c₁ c₂, lt_min hc₁ hc₂, fun z hz x hx v ↦ ?_⟩)
    fun α hα ↦ ?_
  · rcases hx with hx | hx
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h₁ z hz x hx v)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h₂ z hz x hx v)
  · obtain ⟨V, hV, hVt⟩ := hω.exists_mem_nhds_forall_mul_norm_mvfderiv_sq_le hD (hJ α hα)
      (fun z hz ↦ hJt z hz α hα) he
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hVt⟩

/-- **Uniform tameness of a continuous family on compact windows.** For a jointly continuous family
`J(z, x)` of almost complex structures over the domain `ℝ × ℝ`, tamed by the nondegenerate form
`ω` at the points of compact sets `D ⊆ ℝ × ℝ` and `K ⊆ M`, and a `C¹` map `e : M → F`, there is a
constant `c > 0` with `c ‖d e v‖² ≤ ω(v, J(z, x) v)` for `z ∈ D`, `x ∈ K`. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_family {n : ℕ∞}
    (hω : ω.IsNondegenerate) (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n)
    {D : Set (ℝ × ℝ)} {K : Set M} (hD : IsCompact D) (hK : IsCompact K)
    (hJt : ∀ z ∈ D, ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J.almostComplexStructureAt (z, x)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ z ∈ D, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J.almostComplexStructureAt (z, x) v) :=
  hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (J := fun z x ↦ J.almostComplexStructureAt (z, x))
    hD hK (fun α _ ↦ by
      rw [Floer.almostComplexInChartAt_eq_inChart J 0 α]
      refine (J.contDiffOn_inChart (0, α)).continuousOn.mono fun p hp ↦ ?_
      simpa only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
        PartialEquiv.refl_target, mem_prod, mem_univ, true_and] using hp.2) hJt he

/-- **Uniform tameness of a periodic family.** Let `J_t(x)` be almost complex structures on the
tangent spaces of `M`, of period `T > 0` in `t`, continuous in the chart at every point of a
compact set `K ⊆ M` for `t ∈ [0, T]`, and tamed by `ω_x` for `t ∈ [0, T]` and `x ∈ K`, such as the
structures `J_t` of the Floer equation for a Hamiltonian of period one in time. For every `C¹` map
`e : M → F` into a normed space there is a constant `c > 0` with `c ‖d e v‖² ≤ ω(v, J_t(x) v)` for
every `t`, `x ∈ K` and tangent vector `v` at `x`. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic
    (hω : ω.IsNondegenerate) {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {T : ℝ} (hT : 0 < T) (hJper : Function.Periodic J T) {K : Set M} (hK : IsCompact K)
    (hJ : ∀ α ∈ K, ContinuousOn (Floer.almostComplexInChartAt I α J)
      (Icc 0 T ×ˢ (extChartAt I α).target))
    (hJt : ∀ t ∈ Icc 0 T, ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ t, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v) := by
  -- The constant for the period window `[0, T]` serves every `t`, by periodicity.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le isCompact_Icc hK hJ hJt he
  refine ⟨c, hc, fun t x hx v ↦ ?_⟩
  obtain ⟨t₀, ht₀, hJt₀⟩ := hJper.exists_mem_Ico₀ hT t
  rw [hJt₀]
  exact hJc t₀ (Ico_subset_Icc_self ht₀) x hx v

/-- **Uniform tameness of a periodic family, read on the strip.** The form of
`IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic` taken by the end
structures of the Floer equation: the structures `J_t` of period `T > 0` are assumed continuous in
the chart at every point of `K` as the family `(s, t) ↦ J_t` over the strip `ℝ × ℝ`. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd
    (hω : ω.IsNondegenerate) {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {T : ℝ} (hT : 0 < T) (hJper : Function.Periodic J T) {K : Set M} (hK : IsCompact K)
    (hJ : ∀ α ∈ K, ContinuousOn (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t ∈ Icc 0 T, ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ t, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v) :=
  hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic hT hJper hK
    (fun α hα ↦ ((hJ α hα).comp (f := fun p : ℝ × E ↦ (((0 : ℝ), p.1), p.2))
      (s := Icc 0 T ×ˢ (extChartAt I α).target) (by fun_prop) fun _ hp ↦ ⟨mem_univ _, hp.2⟩).congr
        fun p _ ↦
          Floer.almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J z.2) (fun t ↦ (0, t)) p)
    hJt he

/-- **Uniform tameness of a periodic family of smooth structures.** Let `J_t` be smooth almost
complex structures on `M`, of period `T > 0` in `t`, tamed by `ω`, and jointly `Cⁿ` on `ℝ × M` as
endomorphisms of the tangent bundle, such as the end structures of the Floer equation. For every
compact set `K ⊆ M` and every `C¹` map `e : M → F` into a normed space there is a constant `c > 0`
with `c ‖d e v‖² ≤ ω(v, J_t(x) v)` for every `t`, `x ∈ K` and tangent vector `v` at `x`. -/
theorem
    IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt_of_periodic
    (hω : ω.IsNondegenerate) {J : ℝ → SmoothAlmostComplexStructure I M} {n : ℕ∞}
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J p.1).toEndomorphism p.2)))
    {T : ℝ} (hT : 0 < T) (hJper : Function.Periodic J T) (hJt : ∀ t, ω.Tames (J t))
    {K : Set M} (hK : IsCompact K) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ t, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v ((J t).almostComplexStructureAt x v) :=
  hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic hT
    (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJper t)) hK
    (fun α _ ↦ (Floer.contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ hJs.contMDiffAt) α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun t _ x _ ↦ hω.tames_iff.1 (hJt t) x) he

/-- **Uniform tameness of a smooth structure on a compact set.** For a smooth almost complex
structure `J₀` on `M`, tamed by the nondegenerate form `ω` at the points of a compact set `K ⊆ M`,
and a `C¹` map `e : M → F`, there is a constant `c > 0` with `c ‖d e v‖² ≤ ω(v, J₀ v)` for
`x ∈ K`. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M) {K : Set M}
    (hK : IsCompact K)
    (hJ₀ : ∀ x ∈ K, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v) := by
  obtain ⟨c, hc, h⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (D := ({0} : Set ℝ))
    (J := fun _ ↦ J₀.almostComplexStructureAt) isCompact_singleton hK
    (fun α _ ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α (n := 0)).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl)) (fun _ _ x hx ↦ hJ₀ x hx) he
  exact ⟨c, hc, fun x hx v ↦ h 0 rfl x hx v⟩

/-- **Bounded Hamiltonian vector fields on compact windows of a manifold.** Let `D` be a compact
set of parameters, such as domain points of `ℝ × ℝ`, let `S ⊆ M` be compact, and let the Hamiltonian
vector fields of `K(z)` be continuous on `D × (chart target)` in the chart at every point of `S`.
For every `C¹` map `e : M → F` into a normed space, the pushforwards `d e (X_{K(z)})` are bounded
uniformly in `z ∈ D` and in the point of `S`. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_continuousOn_inChartAt
    (ω : SmoothTwoForm I M) {K : P → M → ℝ} {D : Set P} {S : Set M} (hD : IsCompact D)
    (hS : IsCompact S)
    (hX : ∀ α ∈ S, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
      (D ×ˢ (extChartAt I α).target)) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ B, ∀ z ∈ D, ∀ x ∈ S, ‖mvfderiv I e x (ω.hamiltonianVectorField (K z) x)‖ ≤ B := by
  -- The local bounds near the points of `S` combine, through finitely many of them, into one.
  refine hS.induction_on (p := fun S ↦ ∃ B, ∀ z ∈ D, ∀ x ∈ S,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (K z) x)‖ ≤ B)
    ⟨0, fun _ _ _ hx ↦ absurd hx (notMem_empty _)⟩
    (fun _ _ hst ⟨B, h⟩ ↦ ⟨B, fun z hz x hx ↦ h z hz x (hst hx)⟩)
    (fun _ _ ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ↦ ⟨max B₁ B₂, fun z hz x hx ↦ hx.elim
      (fun hx ↦ (h₁ z hz x hx).trans (le_max_left _ _))
      fun hx ↦ (h₂ z hz x hx).trans (le_max_right _ _)⟩) fun α hα ↦ ?_
  -- Near `α` the points have chart coordinates in a compact set `L`, over which `d e` and, for
  -- `z ∈ D`, the vector fields are bounded in the chart.
  obtain ⟨L, hLt, hL, B, hB⟩ :=
    he.contMDiffOn.exists_isCompact_eventually_norm_mvfderiv_le_mul_norm (x := α)
  obtain ⟨C, hC⟩ := (hD.prod hL).exists_bound_of_continuousOn
    ((hX α hα).mono (prod_mono subset_rfl hLt))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hB, |B| * C, fun z hz x hx ↦ ?_⟩
  have hCx := hC (z, extChartAt I α x) ⟨hz, hx.2.1⟩
  rw [hamiltonianVectorFieldInChartAt_apply, (extChartAt I α).left_inv hx.1] at hCx
  calc _ ≤ B * _ := hx.2.2 _
    _ ≤ |B| * _ := mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _)
    _ ≤ |B| * C := mul_le_mul_of_nonneg_left hCx (abs_nonneg B)

/-- **Uniform tameness and bounded Hamiltonian vector fields on a compact set, from data in
charts.** Let `ω` be a nondegenerate two-form on a manifold `M`, let `Q ⊆ M` be compact, such as `M`
itself for a closed manifold, let `D` be a compact set of parameters, such as domain points of
`ℝ × ℝ`, and let the structures `J(z, x)` and the Hamiltonian vector fields of `K_s(z)` and `K_t(z)`
be continuous on `D × (chart target)` in the chart at every point of `Q`, with `J(z, x)` tamed by
`ω_x` for `z ∈ D` and `x ∈ Q`. For every `C¹` map `e : M → F` into a normed space there are
constants `c > 0` and `B` with `c ‖d e v‖² ≤ ω(v, J(z, x) v)` and with `‖d e (X_{K_s z})‖ ≤ B` and
`‖d e (X_{K_t z})‖ ≤ B` at every `z ∈ D` and `x ∈ Q`. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
    (hω : ω.IsNondegenerate) {Ks Kt : P → M → ℝ} {D : Set P} {Q : Set M} (hD : IsCompact D)
    (hQ : IsCompact Q)
    (hJ : ∀ α ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I α J)
      (D ×ˢ (extChartAt I α).target))
    (hXs : ∀ α ∈ Q, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (D ×ˢ (extChartAt I α).target))
    (hXt : ∀ α ∈ Q, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (D ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∃ B,
      (∀ z ∈ D, ∀ x ∈ Q, ∀ v,
        c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B := by
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le hD hQ hJ hJt he
  obtain ⟨Bs, hBs⟩ :=
    ω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_continuousOn_inChartAt hD hQ hXs he
  obtain ⟨Bt, hBt⟩ :=
    ω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_continuousOn_inChartAt hD hQ hXt he
  exact ⟨c, hc, max Bs Bt, hJc, fun z hz x hx ↦
    ⟨(hBs z hz x hx).trans (le_max_left _ _), (hBt z hz x hx).trans (le_max_right _ _)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Conversely, a structure `J` on `T_x M` with `c ‖d e v‖² ≤ ω(v, J v)` for some `c > 0`, where
`d e` is injective at `x`, is tamed by `ω_x`. -/
theorem IsNondegenerate.tames_of_mul_norm_sq_le (hω : ω.IsNondegenerate) {x : M}
    (hde : Function.Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    {J : AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J v)) :
    (hω.symplecticFormAt x).Tames J := fun v hv ↦
  (mul_pos hc (pow_pos (norm_pos_iff.2 fun h ↦ hv (hde (h.trans (map_zero _).symm))) 2)).trans_le
    (hJc v)

end SmoothTwoForm

end TauCeti
