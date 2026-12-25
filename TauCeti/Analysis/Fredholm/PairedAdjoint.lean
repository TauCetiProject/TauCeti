/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.LinearAlgebra.LinearMap.PairedAdjoint

/-!
# Splittings from operators adjoint for a pairing

Let `S : X → Y` and `S' : Y → Z` be operators between normed spaces that are adjoint for a pairing
`βY` of `Y` with itself and a pairing `βZ` of `Z` with `X`, that is `βZ (S' y) x = βY y (S x)`. The
model is a differential operator `S` of order one between Sobolev spaces, `H^{s+1} → H^s`, and its
formal adjoint `S' : H^s → H^{s-1}`, with the pairings that extend the `L²` inner products. Here
`X ≠ Z`, and `ι : X → Z` is the inclusion.

Assume that `βY` is anisotropic, `βY y y ≠ 0` for `y ≠ 0`, that `βZ (ι x) x ≠ 0` for `x ≠ 0`, and
that `S' ∘ S` is Fredholm of index zero. The algebraic consequences, the complement
`Z = range (S' ∘ S) ⊕ ι (ker S)` and the solvability criterion, are
`LinearMap.isCompl_range_comp_map_ker_of_index_eq_zero` and
`LinearMap.mem_range_comp_iff_of_index_eq_zero`. If moreover `Y` is a Banach space and `βY` is
continuous, then `Y = range S ⊕ ker S'` as a topological direct sum
(`ContinuousLinearMap.isTopCompl_range_ker_of_index_eq_zero`).

No regularity theory for `S' ∘ S` is used, so the statement applies to operators with rough
coefficients.
-/

public section

open Module

namespace ContinuousLinearMap

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {S : X →L[𝕜] Y} {S' : Y →L[𝕜] Z}

/-- **The splitting `Y = range S ⊕ ker S'`.** Let `S : X → Y` and `S' : Y → Z` be adjoint for a
pairing `βZ` and a continuous anisotropic pairing `βY` of the Banach space `Y`, and let `ι : X → Z`
satisfy `βZ (ι x) x ≠ 0` for `x ≠ 0`. If `S' ∘ S` is Fredholm of index zero, then `Y` is the
topological direct sum of the range of `S` and the kernel of `S'`. -/
theorem isTopCompl_range_ker_of_index_eq_zero [CompleteSpace Y] {βY : Y →L[𝕜] Y →L[𝕜] 𝕜}
    {βZ : Z →ₗ[𝕜] X →ₗ[𝕜] 𝕜} {ι : X →ₗ[𝕜] Z} (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) (hι : ∀ x, βZ (ι x) x = 0 → x = 0)
    (hF : (S'.comp S).IsFredholm) (hi : (S'.comp S).index = 0) : S.range.IsTopCompl S'.ker := by
  have hadj' (y : Y) (x : X) : βZ (S' y) x = βY.toLinearMap₁₂ y (S x) := hadj y x
  -- Pass to the underlying linear maps.
  have := hF.finite_coker
  have hfin : FiniteDimensional 𝕜 (Z ⧸ (S'.comp S).range) := inferInstance
  rw [toLinearMap_comp] at hfin
  rw [index_def, toLinearMap_comp] at hi
  -- `S' w = 0` makes `w` pair to zero with `S x`.
  have horth (x : X) {w : Y} (hw : w ∈ S'.ker) : βY w (S x) = 0 := by
    rw [← hadj, ← coe_coe S', LinearMap.mem_ker.1 hw, map_zero, LinearMap.zero_apply]
  have hc : IsCompl S.range S'.ker := by
    refine ⟨LinearMap.disjoint_range_ker_of_pairing hadj' hY, Submodule.map_eq_range_iff.1
      (le_antisymm LinearMap.map_le_range ?_)⟩
    rintro _ ⟨y, rfl⟩
    -- `S' y` pairs to zero with `ker S`, so it lies in the range of `S' ∘ S`.
    obtain ⟨u, hu⟩ := (LinearMap.mem_range_comp_iff_of_index_eq_zero (S := (S : X →ₗ[𝕜] Y))
      (S' := (S' : Y →ₗ[𝕜] Z)) (z := S' y) hadj' hY hι hi).2 fun x hx ↦ by
        rw [hadj, ← coe_coe S, LinearMap.mem_ker.1 hx, map_zero]
    exact ⟨S u, ⟨u, rfl⟩, hu⟩
  -- The range of `S` is the annihilator of `ker S'` for `βY`.
  have hrange : (S.range : Set Y) = ⋂ w : S'.ker, {y | βY w y = 0} := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩ w
      exact horth x w.property
    · obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
      obtain ⟨x, rfl⟩ := hv
      have hw0 : w = 0 := hY w (by simpa [horth x hw] using hy ⟨w, hw⟩)
      exact ⟨x, by simp [hw0]⟩
  refine Submodule.isTopCompl_iff_isCompl_isClosed.2 ⟨hc, ?_, S'.isClosed_ker⟩
  rw [hrange]
  exact isClosed_iInter fun w ↦
    isClosed_eq (βY (w : Y)).continuous continuous_const

end ContinuousLinearMap
