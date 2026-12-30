/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport
public import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective

/-!
# Orienting surjective operators by a kernel vector

A surjective Fredholm operator `T` with one-dimensional kernel has its determinant line identified
with the kernel (`LinearMap.kerEquivDetLine`), so a nonzero vector of the kernel orients it. This
file proves that this is continuous: if the operators of a family are surjective with
one-dimensional kernels, then vectors `ξ x` of the kernels on which one bounded functional is
positive give a coherent family of elements of the determinant lines
(`TauCeti.isDetLineCoherentWithinAt_kerEquivDetLine`).

The functional `l` gives a kernel chart near `x₀`: the operator `(T x, l)` is invertible as soon as
`l` does not vanish on the kernel of `T x`, and in this chart the element given by `ξ x` is
`l (ξ x)` times a fixed element.

For a rigid trajectory of an elliptic problem invariant under translation, the kernel of the
linearized operator is spanned by the infinitesimal translation. Comparing the orientation given by
that vector with a chosen continuous orientation gives the sign of the trajectory.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

open Filter Set Topology Module TensorProduct

namespace TauCeti

open ContinuousLinearMap

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace X]

/-- A surjective operator with one-dimensional kernel, paired with a functional that does not
vanish at a kernel vector, is invertible. The operator is stabilized by the zero space, so that the
pair is a kernel chart. -/
private theorem isInvertible_prod_coprod_of_apply_ne_zero {T : E →L[ℝ] F}
    (hT : Function.Surjective T) (h1 : finrank ℝ T.ker = 1) {ξ : T.ker} {l : E →L[ℝ] ℝ}
    (hl : l ξ ≠ 0) :
    ((T.coprod (0 : PUnit.{1} →L[ℝ] F)).prod (l ∘L fst ℝ E PUnit.{1})).IsInvertible := by
  have hξ : ξ ≠ 0 := by rintro rfl; simp at hl
  let A := (T.coprod (0 : PUnit.{1} →L[ℝ] F)).prod (l ∘L fst ℝ E PUnit.{1})
  have hA (x : E × PUnit.{1}) : A x = (T x.1, l x.1) := by simp [A]
  refine ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_)
    (LinearMap.range_eq_top.2 fun y ↦ ?_), ContinuousLinearEquiv.coe_ofBijective A _ _⟩
  · have hx' := (hA x).symm.trans hx
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ξ hξ).1 h1 ⟨x.1, congrArg Prod.fst hx'⟩
    have hc' : c • (ξ : E) = x.1 := congrArg Subtype.val hc
    have h2 : l x.1 = 0 := congrArg Prod.snd hx'
    rw [← hc', map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hl] at h2
    exact Prod.ext (by rw [← hc', h2, zero_smul]; rfl) (Subsingleton.elim _ _)
  · obtain ⟨x, hx⟩ := hT y.1
    refine ⟨(x + ((y.2 - l x) / l ξ) • (ξ : E), 0), (hA _).trans (Prod.ext ?_ ?_)⟩
    · simp [hx]
    · simp [hl]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The kernel chart of `TauCeti.isInvertible_prod_coprod_of_apply_ne_zero` reads the orientation
given by the kernel vector `ξ` as `l ξ` times a fixed element. -/
private theorem detLineChartEquiv_kerEquivDetLine {T : E →L[ℝ] F}
    (hT : Function.Surjective T) (h1 : finrank ℝ T.ker = 1) (ξ : T.ker) {l : E →L[ℝ] ℝ}
    (h : ((T.coprod (0 : PUnit.{1} →L[ℝ] F)).prod (l ∘L fst ℝ E PUnit.{1})).IsInvertible) :
    detLineChartEquiv T 0 (l ∘L fst ℝ E PUnit.{1}) h (LinearMap.kerEquivDetLine hT h1 ξ) =
      l ξ • (detLineEquivOfFinrankEqOne (finrank_self ℝ) 1 ⊗ₜ
        (detLineEquivOfFinrankEqZero
          (finrank_zero_of_subsingleton (R := ℝ) (M := PUnit.{1}))).toLinearMap) := by
  have hΛ : finrank ℝ PUnit.{1} = 0 := finrank_zero_of_subsingleton
  have := Module.finite_of_finrank_pos (h1 ▸ one_pos)
  have hs := surjective_of_isInvertible_prod h
  have h1' : finrank ℝ (T.coprod (0 : PUnit.{1} →L[ℝ] F)).ker = 1 :=
    (finrank_ker_coprod_of_finrank_eq_zero T 0 hΛ).trans h1
  rw [LinearMap.kerEquivDetLine_apply,
    detLineEquivOfSurjective_symm_eq_detLineStabilizationEquiv_of_finrank_eq_zero hs hΛ h1
      (fun _ ↦ ξ) (coe_detLineEquivOfFinrankEqOne h1 ξ)
      (coe_detLineEquivOfFinrankEqOne h1' (kerCoprodHom T 0 ξ)),
    detLineChartEquiv_detLineStabilizationEquiv, LinearEquiv.rTensor_tmul,
    detLineCongr_detLineEquivOfFinrankEqOne h1' (finrank_self ℝ), TensorProduct.smul_tmul',
    ← map_smul, smul_eq_mul, mul_one]
  congr 2
  simp

/-- **Kernel vectors orient coherently.** Let the operators `T x` be surjective with one-dimensional
kernels, continuous in `x` at `x₀` within `s`, and let `ξ x` be a vector of the kernel of `T x`. If
one bounded functional `l` is positive at `ξ x₀` and at `ξ x` for `x ∈ s` near `x₀`, then the
elements of the determinant lines given by the vectors `ξ x` (`LinearMap.kerEquivDetLine`) are
coherent at `x₀` within `s`. The vectors `ξ x` themselves need not depend continuously on `x`. -/
theorem isDetLineCoherentWithinAt_kerEquivDetLine {T : X → E →L[ℝ] F} {s : Set X} {x₀ : X}
    (hT : ContinuousWithinAt T s x₀) (hsurj : ∀ x, Function.Surjective (T x))
    (h1 : ∀ x, finrank ℝ (T x).ker = 1) {ξ : ∀ x, (T x).ker} {l : E →L[ℝ] ℝ}
    (hl₀ : 0 < l (ξ x₀)) (hl : ∀ᶠ x in 𝓝[s] x₀, 0 < l (ξ x)) :
    IsDetLineCoherentWithinAt T
      (fun x ↦ LinearMap.kerEquivDetLine (hsurj x) (h1 x) (ξ x)) s x₀ := by
  have hF : (T x₀).IsFredholm := (isFredholm_iff_finite_ker_coker _).2
    ⟨Module.finite_of_finrank_pos (h1 x₀ ▸ one_pos), by
      rw [LinearMap.range_eq_top.2 (hsurj x₀)]; infer_instance⟩
  have hξ₀ : ξ x₀ ≠ 0 := fun h ↦ hl₀.ne' (by rw [h]; exact map_zero l)
  have hv₀ : LinearMap.kerEquivDetLine (hsurj x₀) (h1 x₀) (ξ x₀) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 hξ₀
  refine isDetLineCoherentWithinAt_of_eventually_sameRay (D₂ := (0 : PUnit.{1} →L[ℝ] F))
    (q := l ∘L fst ℝ E PUnit.{1}) hT hF hv₀
    (isInvertible_prod_coprod_of_apply_ne_zero (hsurj x₀) (h1 x₀) hl₀.ne') ?_
  filter_upwards [hl] with x hx
  refine ⟨isInvertible_prod_coprod_of_apply_ne_zero (hsurj x) (h1 x) hx.ne', ?_⟩
  rw [detLineChartEquiv_kerEquivDetLine, detLineChartEquiv_kerEquivDetLine]
  exact (SameRay.rfl.pos_smul_left hx).pos_smul_right hl₀

end TauCeti
