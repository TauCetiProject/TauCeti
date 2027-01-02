/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Cutting off a differential form that is regular on an open set

Let `φ` be a differential form on a finite-dimensional Hausdorff σ-compact manifold, which is a
`C^n` section of the bundle of forms at every point of an open set `U`, and let `K ⊆ U` be closed.
Multiplying `φ` by a smooth function equal to one near `K` and to zero near the complement of `U`
gives a globally `C^n` form that agrees with `φ` near `K` and vanishes near the complement of `U`
(`TauCeti.RoughForm.exists_isSmoothForm_eventuallyEq_nhdsSet`).

This applies for instance to a form only defined, or only regular, away from a closed set, such
as the logarithmic derivative `dlog u` of a function `u` away from its zeros.

In the same way a smooth form `α` on an open subset `U` of a finite-dimensional Hausdorff
manifold, not necessarily σ-compact, agrees near any point of `U` with the restriction to `U` of
a smooth form on the whole manifold
(`TauCeti.SmoothForm.exists_eventually_mpullback_subtype_val_eq`): extend `α` by zero after
multiplying it by a smooth function equal to one near the point and supported in `U`. This lets
statements about forms that are local near a point be transported from an open subset to the
ambient manifold.

Cutting off the expression of a smooth form `α` in the chart at a point `x₀` gives a smooth
function `G` on the manifold, vanishing where `α` does, which bounds `α` near `x₀`:
`‖α_x(v)‖ ≤ ‖G x‖ ∏ᵢ ‖ξᵢ‖` for the coordinates `ξᵢ` of the vectors `vᵢ` in the trivialization of the
tangent bundle at `x₀` (`TauCeti.SmoothForm.exists_contMDiff_forall_norm_apply_le`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 2 (smooth bump
  functions).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.RoughForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ}

/-- **Cutting off a form.** A form `φ` which is a `C^n` section at every point of an open set `U`
agrees near a closed set `K ⊆ U` with a globally `C^n` form vanishing near the complement of
`U`. -/
theorem exists_isSmoothForm_eventuallyEq_nhdsSet {n : ℕ∞} {φ : RoughForm I M F k}
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hφ : ∀ x ∈ U, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    ∃ ψ : RoughForm I M F k, IsSmoothForm I n ψ ∧ (∀ᶠ x in 𝓝ˢ K, ψ x = φ x) ∧
      ∀ᶠ x in 𝓝ˢ Uᶜ, ψ x = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨b, hb0, hb1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hU.isClosed_compl hK
    (disjoint_compl_left_iff_subset.mpr hKU) (n := ⊤)
  refine ⟨fun x ↦ b x • φ x, ?_, hb1.mono fun x hx ↦ by simp [hx],
    hb0.mono fun x hx ↦ by simp [hx]⟩
  rw [isSmoothForm_def]
  intro x
  by_cases hx : x ∈ U
  · exact (b.contMDiff.of_le (mod_cast le_top) x).smul_section (hφ x hx)
  · refine ((IsSmoothForm.zero (I := I) (M := M) (F := F) (k := k) n).contMDiff x)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(nhds_le_nhdsSet (show x ∈ Uᶜ from hx)) hb0] with y hy
    simp only [hy, zero_smul, Pi.zero_apply]

end TauCeti.RoughForm

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

open TopologicalSpace in
/-- **A form on an open subset is locally the restriction of a global form.** A smooth form `α`
on an open subset `U` agrees near any point `x` of `U` with the restriction to `U` of some smooth
form on `M`. -/
theorem exists_eventually_mpullback_subtype_val_eq {U : Opens M} (α : SmoothForm I U F k)
    (x : U) :
    ∃ ψ : SmoothForm I M F k, ∀ᶠ y in 𝓝 x,
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ψ).val y = α.val y := by
  classical
  -- A cutoff `χ` equal to one near `x` and supported in `U`.
  obtain ⟨χ, hχ, hχ1, -, hχU, -⟩ :=
    (isCompact_singleton (x := (x : M))).exists_contMDiff_one_nhds_tsupport_subset I U.isOpen
      (singleton_subset_iff.2 x.property)
  -- The form `χ α`, extended by zero outside `U`.
  set φ : RoughForm I M F k := fun y ↦ if hy : y ∈ U then χ y • α.val ⟨y, hy⟩ else 0
  have hφU : TauCeti.mpullback I I (Subtype.val : U → M) φ = fun y : U ↦ χ y • α.val y := by
    funext y
    rw [mpullback_subtype_val_apply]
    simp [φ, y.property]
  have hφ : IsSmoothForm I ∞ φ := by
    rw [isSmoothForm_def]
    intro y
    by_cases hy : y ∈ U
    · -- On `U`, the restriction of `φ` to `U` is the smooth form `χ α`.
      refine ((isLocalDiffeomorph_subtype_val (n := ⊤) (⟨y, hy⟩ : U)).contMDiffAt_mpullback_form_iff
        le_top).1 ?_
      rw [hφU]
      exact ((α.isSmoothForm.fun_smul (hχ.comp contMDiff_subtypeVal)).contMDiff) _
    · -- Off `U`, the cutoff vanishes near `y`, and so does `φ`.
      refine ((IsSmoothForm.zero (I := I) (M := M) (F := F) (k := k) ∞).contMDiff y)
        |>.congr_of_eventuallyEq ?_
      have hyχ : y ∉ tsupport χ := fun h ↦ hy (hχU h)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hyχ] with z hz
      -- Where `z ∈ U`, `φ z = χ z • α z` with `χ z = 0`.
      have hφz : φ z = 0 :=
        dite_eq_right_iff.2 fun _ ↦ smul_eq_zero_of_left (by simpa using hz) _
      rw [hφz, Pi.zero_apply]
  refine ⟨⟨φ, hφ.mem_smoothBundleForms⟩, ?_⟩
  -- Near `x`, the cutoff is one.
  have hx1 : ∀ᶠ y : U in 𝓝 x, χ y = 1 := continuous_subtypeVal.continuousAt.eventually
    (hχ1.filter_mono (nhds_le_nhdsSet (mem_singleton _)))
  filter_upwards [hx1] with y hy
  simp only [SmoothForm.coe_mpullback, hφU, hy, one_smul]

/-- **A form is bounded near a point by its cut-off chart expression.** Near `x₀`, the values of a
smooth form `α` are bounded by a smooth function `G` on `M` which vanishes where `α` does: the
expression of `α` in the chart at `x₀`, cut off by a bump function. The bound is
`‖α_x(v)‖ ≤ ‖G x‖ ∏ᵢ ‖ξᵢ‖`, where `ξᵢ` is the coordinate of `vᵢ` in the trivialization of the
tangent bundle at `x₀`. -/
theorem exists_contMDiff_forall_norm_apply_le (α : SmoothForm I M F k) (x₀ : M) :
    ∃ G : M → E [⋀^Fin k]→L[ℝ] F, ContMDiff I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) ∞ G ∧
      (∀ x, α.val x = 0 → G x = 0) ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : Fin k → TangentSpace I x,
        ‖α.val x v‖ ≤
          ‖G x‖ *
            ∏ i, ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x (v i)‖ := by
  set φ := extChartAt I x₀
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  refine ⟨fun x ↦ χ x • RoughForm.inChartAt α.val x₀ (φ x), ?_, fun x hx ↦ ?_, ?_⟩
  · -- On the chart source, the chart expression of `α` is its coordinate in the trivialization of
    -- the bundle of forms at `x₀`.
    have h := ((trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) x₀).contMDiffOn_section_iff
        (chartAt H x₀).open_source (trivializationAt_differentialForm_baseSet x₀).ge).1
          α.isSmoothForm.contMDiff.contMDiffOn
    refine χ.contMDiff_smul (h.congr fun x hx ↦ ?_)
    rw [← extChartAt_source (I := I)] at hx
    rw [RoughForm.inChartAt_eq_trivializationAt α.val x₀ (φ.map_source hx), φ.left_inv hx]
  · by_cases hxs : x ∈ φ.source
    · have h : RoughForm.inChartAt α.val x₀ (φ x) = 0 := by
        ext w
        rw [RoughForm.inChartAt_apply, φ.left_inv hxs, hx, FunLike.coe_zero,
          FunLike.coe_zero, Pi.zero_apply, Pi.zero_apply]
      simp only [h, smul_zero]
    · have h : χ x = 0 := Function.notMem_support.1 fun h ↦ hxs <| by
        rw [extChartAt_source]; exact χ.support_subset_source h
      simp only [h, zero_smul]
  · filter_upwards [extChartAt_source_mem_nhds (I := I) x₀, χ.eventuallyEq_one] with x hxs hχ v
    have hv : α.val x v = RoughForm.inChartAt α.val x₀ (φ x)
        fun i ↦ (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x (v i) := by
      rw [RoughForm.apply_eq_inChartAt_mvfderiv α.val hxs,
        TangentBundle.continuousLinearMapAt_trivializationAt
          (by rwa [← extChartAt_source (I := I)])]
      -- The sides differ only in reading the fibre `TangentSpace 𝓘(ℝ, E) (φ x)` as `E`, the
      -- identification behind `TangentBundle.continuousLinearMapAt_trivializationAt`.
      rfl
    rw [hχ, Pi.one_apply, one_smul, hv]
    exact ContinuousAlternatingMap.le_opNorm _ _

end TauCeti.SmoothForm
