/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Splittings from operators adjoint for a pairing

Let `S : X → Y` and `S' : Y → Z` be operators between normed spaces that are adjoint for a pairing
`βY` of `Y` with itself and a pairing `βZ` of `Z` with `X`, that is `βZ (S' y) x = βY y (S x)`. The
model is a differential operator `S` of order one between Sobolev spaces, `H^{s+1} → H^s`, and its
formal adjoint `S' : H^s → H^{s-1}`, with the pairings that extend the `L²` inner products. Here
`X ≠ Z`, and `ι : X → Z` is the inclusion.

Assume that `βY` is anisotropic, `βY y y ≠ 0` for `y ≠ 0`, and that `βZ (ι x) x ≠ 0` for `x ≠ 0`.
Then `S' ∘ S` has the kernel of `S`. If moreover `S' ∘ S` is Fredholm of index zero, then

* `Z = range (S' ∘ S) ⊕ ι (ker S)`
  (`ContinuousLinearMap.isCompl_range_comp_map_ker_of_index_eq_zero`), and `S' ∘ S u = z` is
  solvable exactly when `βZ z x = 0` for every `x ∈ ker S`
  (`ContinuousLinearMap.mem_range_comp_iff_of_index_eq_zero`);
* `Y = range S ⊕ ker S'` as a topological direct sum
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

section Kernel

variable {βY : Y →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {βZ : Z →ₗ[𝕜] X →ₗ[𝕜] 𝕜}

/-- If `S` and `S'` are adjoint for a pairing `βZ` and an anisotropic pairing `βY`, the range of `S`
meets the kernel of `S'` trivially: `S' (S x) = 0` gives `βY (S x) (S x) = 0`. -/
theorem disjoint_range_ker_of_pairing (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) : Disjoint S.range S'.ker := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ hx
  have hx' : S' (S x) = 0 := hx
  exact hY _ ((hadj (S x) x).symm.trans (by simp [hx']))

/-- If `S` and `S'` are adjoint for a pairing `βZ` and an anisotropic pairing `βY`, then `S' ∘ S`
has the kernel of `S`. -/
theorem ker_comp_eq_ker_of_pairing (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) : (S'.comp S).ker = S.ker :=
  LinearMap.ker_comp_eq_ker_of_disjoint (disjoint_range_ker_of_pairing hadj hY)

variable {ι : X →ₗ[𝕜] Z}

/-- **The cokernel of `S' ∘ S`.** Let `S` and `S'` be adjoint for a pairing `βZ` and an anisotropic
pairing `βY`, and let `ι : X → Z` satisfy `βZ (ι x) x ≠ 0` for `x ≠ 0`. If `S' ∘ S` is Fredholm of
index zero, the image of `ker S` in `Z` is a complement of its range. -/
theorem isCompl_range_comp_map_ker_of_index_eq_zero (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) (hι : ∀ x, βZ (ι x) x = 0 → x = 0)
    (hF : (S'.comp S).IsFredholm) (hi : (S'.comp S).index = 0) :
    IsCompl (S'.comp S).range (S.ker.map ι) := by
  have := hF.finite_coker
  have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun x hx ↦
    hι x (by simp [hx])
  refine (Submodule.isCompl_of_disjoint_of_finrank_le ?_ ?_).symm
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨v, hv⟩
    have hx' : S x = 0 := hx
    have h : βZ (S' (S v)) x = 0 := by rw [hadj, hx', map_zero]
    have hv' : S' (S v) = ι x := hv
    rw [hι x (hv' ▸ h), map_zero]
  · rw [← (S.ker.equivMapOfInjective ι hinj).finrank_eq]
    rw [index_eq_finrank_sub, ker_comp_eq_ker_of_pairing hadj hY] at hi
    omega

/-- **The solvability criterion.** Under the hypotheses of
`ContinuousLinearMap.isCompl_range_comp_map_ker_of_index_eq_zero`, the equation `S' (S u) = z` has a
solution exactly when `z` pairs to zero with the kernel of `S`. -/
theorem mem_range_comp_iff_of_index_eq_zero (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) (hι : ∀ x, βZ (ι x) x = 0 → x = 0)
    (hF : (S'.comp S).IsFredholm) (hi : (S'.comp S).index = 0) {z : Z} :
    z ∈ (S'.comp S).range ↔ ∀ x ∈ S.ker, βZ z x = 0 := by
  have hrange (v : X) {x : X} (hx : x ∈ S.ker) : βZ (S' (S v)) x = 0 := by
    have hx' : S x = 0 := hx
    rw [hadj, hx', map_zero]
  refine ⟨fun ⟨v, hv⟩ x hx ↦ hv ▸ hrange v hx, fun hz ↦ ?_⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_range_comp_map_ker_of_index_eq_zero hadj hY hι hF hi).sup_eq_top ▸
      Submodule.mem_top (x := z))
  have hx0 : x = 0 := hι x <| by
    have h := hz x hx
    rwa [map_add, LinearMap.add_apply, show βZ ((S'.comp S).toLinearMap v) x = 0 from hrange v hx,
      zero_add] at h
  exact ⟨v, by rw [hx0, map_zero, add_zero]⟩

end Kernel

/-- **The splitting `Y = range S ⊕ ker S'`.** Let `S : X → Y` and `S' : Y → Z` be adjoint for a
pairing `βZ` and a continuous symmetric anisotropic pairing `βY` of the Banach space `Y`, and let
`ι : X → Z` satisfy `βZ (ι x) x ≠ 0` for `x ≠ 0`. If `S' ∘ S` is Fredholm of index zero, then `Y` is
the topological direct sum of the range of `S` and the kernel of `S'`. -/
theorem isTopCompl_range_ker_of_index_eq_zero [CompleteSpace Y] {βY : Y →L[𝕜] Y →L[𝕜] 𝕜}
    {βZ : Z →ₗ[𝕜] X →ₗ[𝕜] 𝕜} {ι : X →ₗ[𝕜] Z} (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hsymm : ∀ y w, βY y w = βY w y) (hY : ∀ y, βY y y = 0 → y = 0)
    (hι : ∀ x, βZ (ι x) x = 0 → x = 0) (hF : (S'.comp S).IsFredholm)
    (hi : (S'.comp S).index = 0) : S.range.IsTopCompl S'.ker := by
  have hadj' (y : Y) (x : X) : βZ (S' y) x = βY.toLinearMap₁₂ y (S x) := hadj y x
  have hc : IsCompl S.range S'.ker := by
    refine ⟨disjoint_range_ker_of_pairing hadj' hY, Submodule.map_eq_range_iff.1
      (le_antisymm LinearMap.map_le_range ?_)⟩
    rintro _ ⟨y, rfl⟩
    -- `S' y` pairs to zero with `ker S`, so it lies in the range of `S' ∘ S`.
    obtain ⟨u, hu⟩ := (mem_range_comp_iff_of_index_eq_zero (z := S' y) hadj' hY hι hF hi).2
      fun x hx ↦ by
        have hx' : S x = 0 := hx
        rw [hadj, hx', map_zero]
    exact ⟨S u, ⟨u, rfl⟩, hu⟩
  -- The range of `S` is the annihilator of `ker S'` for `βY`.
  have hrange : (S.range : Set Y) = ⋂ w : S'.ker, {y | βY y w = 0} := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩ w
      have hw : S' w = 0 := w.property
      exact (hsymm _ _).trans ((hadj w x).symm.trans (by simp [hw]))
    · obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
      obtain ⟨x, rfl⟩ := hv
      have hw' : S' w = 0 := hw
      have h0 : βY (S x) w = 0 := (hsymm _ _).trans ((hadj w x).symm.trans (by simp [hw']))
      have hw0 : w = 0 := hY w (by simpa [h0] using hy ⟨w, hw⟩)
      exact ⟨x, by simp [hw0]⟩
  refine Submodule.isTopCompl_iff_isCompl_isClosed.2 ⟨hc, ?_, S'.isClosed_ker⟩
  rw [hrange]
  exact isClosed_iInter fun w ↦
    isClosed_eq ((βY.flip (w : Y)).continuous) continuous_const

end ContinuousLinearMap
