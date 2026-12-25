/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Alternating forms on orthonormal frames

The operator norm of an alternating map on a real inner product space
can be tested on orthonormal frames. For real-valued forms this identifies the native norm
with comass, the supremum of the absolute values on those frames. The formula includes
degree zero. On a finite-dimensional space, degrees greater than the dimension give an
empty set, its real supremum is zero, and every alternating form vanishes.

The bound criterion works for maps into any normed space, over `ℝ` or `ℂ` (any `RCLike`
field); over `ℂ` the frames are unitary. Restriction to the span of an independent frame reduces
it to the top-degree norm formula in an orthonormal basis; dependent frames give zero. No
additional norm on alternating forms is introduced.

Two orthonormal frames `τ` and `τ'` of the same `k`-plane differ by an orthogonal change of frame,
whose matrix is the overlap matrix `(⟪τ i, τ' j⟫)`: every alternating map takes the value
`det (⟪τ i, τ' j⟫) • f τ` on `τ'` (`AlternatingMap.map_eq_det_inner_smul_of_mem_span`), and this
determinant is `±1` (`Orthonormal.det_inner_eq_one_or_eq_neg_one`). Its sign
`TauCeti.frameSign τ τ'` is therefore the factor by which alternating maps change
(`AlternatingMap.map_eq_frameSign_smul_of_mem_span`). This is how the two orientations of a plane
enter the integration of forms over oriented rectifiable sets.

In an orthonormal basis `t, e₁, …, eₖ` indexed by `Option ι`, a two-form satisfies
`f(t, u) = ⟪∑ᵢ conj (f(t, eᵢ)) eᵢ, u⟫` (`AlternatingMap.apply_vecCons_eq_inner_sum`), so
`∑ᵢ conj (f(t, eᵢ)) eᵢ` is the metric dual of the contraction `u ↦ f(t, u)`. Dually, expanding the
first argument of a real alternating map in an orthonormal basis `(eⱼ)` gives
`∑ⱼ ⟪eⱼ, y⟫ α(eⱼ, r) = α(y, r)` (`OrthonormalBasis.sum_inner_smul_apply_vecCons`).

## References

* H. Federer, *Geometric Measure Theory*, §1.8.1.
* R. Harvey and H. B. Lawson, *Calibrated geometries*, §II.3.
-/

public section

open Module Set

namespace ContinuousAlternatingMap

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- A nonnegative bound for an alternating map on all orthonormal frames is a bound for
its operator norm, even when the degree exceeds the dimension. Over `ℂ` the frames are unitary:
orthonormal for the Hermitian inner product. -/
theorem opNorm_le_iff_le_orthonormal {ω : E [⋀^Fin k]→L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    ‖ω‖ ≤ C ↔ ∀ v : Fin k → E, Orthonormal 𝕜 v → ‖ω v‖ ≤ C := by
  classical
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ω.opNorm_le_bound hC fun v ↦ ?_⟩
  · have hnorm : ‖ω v‖ ≤ ‖ω‖ := by simpa [hv.norm_eq_one] using ω.le_opNorm v
    exact hnorm.trans h
  · by_cases hv : LinearIndependent 𝕜 v
    swap
    · have hzero : ω v = 0 := by
        simpa only [coe_toAlternatingMap] using ω.toAlternatingMap.map_linearDependent v hv
      rw [hzero, norm_zero]
      positivity
    let W := Submodule.span 𝕜 (range v)
    have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (finite_range v)
    let w : Fin k → W := fun i ↦ ⟨v i, Submodule.subset_span (mem_range_self i)⟩
    let b : OrthonormalBasis (Fin k) 𝕜 W := (stdOrthonormalBasis 𝕜 W).reindex
      (finCongr (by simpa using finrank_span_eq_card hv))
    let ψ := ω.compContinuousLinearMap W.subtypeL
    have hb : Orthonormal 𝕜 (fun i ↦ (b i : E)) :=
      b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have hψ : ‖ψ‖ ≤ C := by
      rw [ψ.norm_eq_norm_apply_orthonormalBasis b]
      exact h _ hb
    simpa [ψ, w, Function.comp_def] using
      (ψ.le_opNorm w).trans (mul_le_mul_of_nonneg_right hψ (Finset.prod_nonneg fun i _ ↦
        norm_nonneg (w i)))

end RCLike

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The operator norm is the supremum of the norms of the values on orthonormal frames.
For a degree greater than the dimension the set is empty and both sides are zero. -/
theorem norm_eq_sSup_norm_orthonormal (ω : E [⋀^Fin k]→L[ℝ] F) :
    ‖ω‖ = sSup {r | ∃ v : Fin k → E, Orthonormal ℝ v ∧ r = ‖ω v‖} := by
  let S := {r | ∃ v : Fin k → E, Orthonormal ℝ v ∧ r = ‖ω v‖}
  have hbound (v : Fin k → E) (hv : Orthonormal ℝ v) : ‖ω v‖ ≤ ‖ω‖ :=
    (opNorm_le_iff_le_orthonormal (norm_nonneg ω)).1 le_rfl v hv
  have hbounded : BddAbove S := ⟨‖ω‖, by rintro _ ⟨v, hv, rfl⟩; exact hbound v hv⟩
  by_cases hS : S.Nonempty
  · have hnonneg : 0 ≤ sSup S := by
      obtain ⟨r, v, hv, rfl⟩ := hS
      exact (norm_nonneg _).trans (le_csSup hbounded ⟨v, hv, rfl⟩)
    exact le_antisymm
      ((opNorm_le_iff_le_orthonormal hnonneg).2 fun v hv ↦
        le_csSup hbounded ⟨v, hv, rfl⟩)
      (csSup_le hS (by rintro _ ⟨v, hv, rfl⟩; exact hbound v hv))
  · have hzero : ‖ω‖ = 0 := le_antisymm
      ((opNorm_le_iff_le_orthonormal (C := 0) le_rfl).2 fun v hv ↦
        False.elim (hS ⟨‖ω v‖, v, hv, rfl⟩)) (norm_nonneg ω)
    have hempty : {r | ∃ v : Fin k → E, Orthonormal ℝ v ∧ r = ‖ω v‖} = ∅ :=
      not_nonempty_iff_eq_empty.mp hS
    rw [hempty, Real.sSup_empty]
    exact hzero

/-- **Comass equals the native operator norm**: the norm of a real alternating form is
the supremum of its absolute values on orthonormal frames, in every degree. -/
theorem norm_eq_sSup_abs_orthonormal (ω : E [⋀^Fin k]→L[ℝ] ℝ) :
    ‖ω‖ = sSup {r | ∃ v : Fin k → E, Orthonormal ℝ v ∧ r = |ω v|} := by
  simpa only [Real.norm_eq_abs] using ω.norm_eq_sSup_norm_orthonormal

end ContinuousAlternatingMap

namespace TauCeti

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The sign `±1` of the change of frame from `τ` to `τ'`, read off from the determinant of the
overlap matrix `(⟪τ i, τ' j⟫)`. For two orthonormal frames of the same subspace this determinant is
`±1` (`Orthonormal.det_inner_eq_one_or_eq_neg_one`), so it is the sign itself, and alternating maps
change by it (`AlternatingMap.map_eq_frameSign_smul_of_mem_span`). -/
noncomputable def frameSign (τ τ' : ι → E) : ℤ :=
  if 0 ≤ (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫).det then 1 else -1

/-- `TauCeti.frameSign` is `1` when the overlap determinant is nonnegative and `-1` otherwise. -/
theorem frameSign_def (τ τ' : ι → E) :
    frameSign τ τ' = if 0 ≤ (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫).det then 1 else -1 :=
  (rfl)

/-- The sign of a change of frame has absolute value one. -/
theorem abs_frameSign (τ τ' : ι → E) : |frameSign τ τ'| = 1 := by
  by_cases h : 0 ≤ (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫).det <;> simp [frameSign, h]

end TauCeti

namespace AlternatingMap

section

open scoped RealInnerProductSpace

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup N]
  [Module ℝ N] {k : ℕ}

/-- **Change of orthonormal frame.** If `τ` is an orthonormal family and every vector of `τ'` lies
in its span, an alternating map takes on `τ'` the value `det (⟪τ i, τ' j⟫) • f τ`. For two
orthonormal frames of the same plane the determinant is `±1`
(`Orthonormal.det_inner_eq_one_or_eq_neg_one`). -/
theorem map_eq_det_inner_smul_of_mem_span (f : E [⋀^Fin k]→ₗ[ℝ] N) {τ τ' : Fin k → E}
    (hτ : Orthonormal ℝ τ) (h : ∀ j, τ' j ∈ Submodule.span ℝ (range τ)) :
    f τ' = (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫).det • f τ := by
  conv_lhs => rw [show τ' = fun j ↦ ∑ i, ⟪τ i, τ' j⟫ • τ i from
    funext fun j ↦ (hτ.sum_inner_smul_eq_of_mem_span (h j)).symm]
  simpa using f.map_sum_smul (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫) τ

/-- **Change of orthonormal frame by a sign.** If `τ` and `τ'` are orthonormal frames and every
vector of `τ'` lies in the span of `τ`, an alternating map takes on `τ'` the value
`TauCeti.frameSign τ τ' • f τ`. -/
theorem map_eq_frameSign_smul_of_mem_span (f : E [⋀^Fin k]→ₗ[ℝ] N) {τ τ' : Fin k → E}
    (hτ : Orthonormal ℝ τ) (hτ' : Orthonormal ℝ τ')
    (h : ∀ j, τ' j ∈ Submodule.span ℝ (range τ)) : f τ' = TauCeti.frameSign τ τ' • f τ := by
  rw [f.map_eq_det_inner_smul_of_mem_span hτ h]
  rcases hτ.det_inner_eq_one_or_eq_neg_one hτ' h with hd | hd <;>
    simp [TauCeti.frameSign, hd]

end

open scoped ComplexConjugate InnerProductSpace in
/-- **The metric dual of the contraction of a two-form.** In an orthonormal basis
`t = b none, eᵢ = b (some i)`, the functional `u ↦ f(t, u)` of a two-form `f` is the inner
product with `∑ᵢ conj (f(t, eᵢ)) eᵢ`; the coefficient `f(t, t)` of `t` vanishes by alternation. -/
theorem apply_vecCons_eq_inner_sum {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (f : E [⋀^Fin 2]→ₗ[𝕜] 𝕜)
    (b : OrthonormalBasis (Option ι) 𝕜 E) (u : E) :
    f ![b none, u] = ⟪∑ i, conj (f ![b none, b (some i)]) • b (some i), u⟫_𝕜 := by
  let L := f.toMultilinearMap.toLinearMap ![b none, 0] 1
  have hL (w : E) : L w = f ![b none, w] := by
    rw [MultilinearMap.toLinearMap_apply]
    exact congrArg f (by ext i; fin_cases i <;> rfl)
  have htt : f ![b none, b none] = 0 :=
    f.map_eq_zero_of_eq ![b none, b none] (i := 0) (j := 1) rfl (by decide)
  rw [← hL u]
  conv_lhs => rw [← b.sum_repr' u]
  simp_rw [map_sum, map_smul, Fintype.sum_option]
  simp [hL, htt, sum_inner, inner_smul_left, mul_comm]

end AlternatingMap

namespace OrthonormalBasis

open scoped RealInnerProductSpace

/-- **Expanding the first vector in an orthonormal basis**: for a continuous alternating map `α`
and an orthonormal basis `(eⱼ)`, `∑ⱼ ⟪eⱼ, y⟫ α(eⱼ, r) = α(y, r)`. -/
theorem sum_inner_smul_apply_vecCons {E ι F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis ι ℝ E) {k : ℕ} (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (y : E)
    (r : Fin k → E) :
    ∑ j, ⟪b j, y⟫ • α (Matrix.vecCons (b j) r) = α (Matrix.vecCons y r) := by
  have h := congrArg (fun z ↦ α.curryLeft z r) (b.sum_repr' y)
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply] at h
  exact h

end OrthonormalBasis
