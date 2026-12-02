/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.Geometry.Manifold.PartitionOfUnity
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
      have hφz : φ z = 0 := by
        by_cases hzU : z ∈ U
        · simp only [φ, hzU, ↓reduceDIte, hz, Pi.zero_apply, zero_smul]
          -- The zero of the coefficient space at `z`, read as the value of the zero form.
          rfl
        · simp [φ, hzU]
      rw [hφz]
      -- The value of the zero form at `z` is zero; the fibres differ only by dependent typing.
      rfl
  refine ⟨⟨φ, hφ.mem_smoothBundleForms⟩, ?_⟩
  -- Near `x`, the cutoff is one.
  have hx1 : ∀ᶠ y : U in 𝓝 x, χ y = 1 := continuous_subtypeVal.continuousAt.eventually
    (hχ1.filter_mono (nhds_le_nhdsSet (mem_singleton _)))
  filter_upwards [hx1] with y hy
  simp only [SmoothForm.coe_mpullback, hφU, hy, one_smul]

end TauCeti.SmoothForm
