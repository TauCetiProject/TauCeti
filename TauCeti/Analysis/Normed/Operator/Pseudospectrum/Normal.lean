/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Normed.Operator.Pseudospectrum.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.CStarAlgebra.Spectrum.Perturbation
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Pseudospectra of normal operators

On a complex Hilbert space the `ε`-pseudospectrum of every operator contains the open
`ε`-neighbourhood of its spectrum (`ContinuousLinearMap.iUnion_ball_subset_pseudospectrum`). This
file shows that normality is exactly the case of equality.

* `ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_of_isStarNormal`: the `ε`-pseudospectrum of
  a normal operator on a complex Hilbert space is the open `ε`-neighbourhood of its spectrum. A
  point of the pseudospectrum is in the spectrum of a perturbation `T + Δ` with `‖Δ‖ < ε`, and the
  spectrum of a perturbed normal element moves by at most `‖Δ‖`
  (`TauCeti.exists_mem_spectrum_norm_sub_le_of_isStarNormal`).
* `ContinuousLinearMap.isStarNormal_of_pseudospectrum_subset_iUnion_ball`: conversely, on a
  finite-dimensional complex inner product space, an operator whose `ε`-pseudospectrum lies in the
  `ε`-neighbourhood of its spectrum for every `ε > 0` is normal.
* `ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_iff_isStarNormal` and
  `Matrix.pseudospectrum_toEuclideanCLM_eq_iUnion_ball_iff_isStarNormal`: the resulting
  characterization of normal operators and of normal matrices acting on Euclidean space.

For the converse, the hypothesis gives, at an eigenvalue `λ` and a point `z = λ + t` with `t > 0`
smaller than half the distance from `λ` to the rest of the spectrum, the lower bound
`t ‖u‖ ≤ ‖z u - T u‖` for every vector `u`. Testing it on `u = x + s y` with `x` a
`λ`-eigenvector and `s` real gives a quadratic inequality in `s` with no constant term, whose
linear coefficient, a multiple of the real part of `⟪x, (T - λ) y⟫`, must therefore vanish;
rotating `y` by a complex phase shows that `⟪x, (T - λ) y⟫ = 0`. Hence every `λ`-eigenvector of
`T` is a `conj λ`-eigenvector of `T⋆`, so `T` has no Jordan chains of length two and its
eigenvectors span the space; on each eigenvector `T⋆ T` and `T T⋆` both act as `|λ|²`.

The converse needs finite dimension: the unilateral shift `S` on `ℓ²` is not normal, but its
spectrum is the closed unit disc and `‖(z - S)⁻¹‖ = 1 / (‖z‖ - 1)` outside it, so its
pseudospectra are the neighbourhoods of its spectrum.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices
  and Operators*, Princeton University Press, 2005, Theorem 2.2, (2.17) and the converse, p. 19.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Pseudospectra of normal operators.** The `ε`-pseudospectrum of a normal operator on a
complex Hilbert space is the open `ε`-neighbourhood of its spectrum. -/
theorem pseudospectrum_eq_iUnion_ball_of_isStarNormal [CompleteSpace E] (T : E →L[ℂ] E)
    [IsStarNormal T] (ε : ℝ) :
    T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (T.iUnion_ball_subset_pseudospectrum ε)
  obtain ⟨Δ, hΔ, hz⟩ := (T.mem_pseudospectrum_iff_exists_mem_spectrum_add ε z).1 hz
  obtain ⟨μ, hμ, hzμ⟩ := TauCeti.exists_mem_spectrum_norm_sub_le_of_isStarNormal hz
  exact Set.mem_biUnion hμ (by rw [Metric.mem_ball, dist_eq_norm]; exact hzμ.trans_lt hΔ)

/-- If `t > 0` and `t ‖x + s y‖ ≤ ‖t (x + s y) - s w‖` for every real `s`, then `x` and `w` are
orthogonal in the real sense: `re ⟪x, w⟫ = 0`. Expanding the square gives
`0 ≤ (‖w‖² - 2 t re ⟪y, w⟫) s² - 2 t re ⟪x, w⟫ s` for every `s`, a quadratic inequality with no
constant term, so the linear coefficient vanishes. -/
private theorem re_inner_eq_zero_of_forall_le {x y w : E} {t : ℝ} (ht : 0 < t)
    (h : ∀ s : ℝ, t * ‖x + (s : ℂ) • y‖ ≤ ‖(t : ℂ) • (x + (s : ℂ) • y) - (s : ℂ) • w‖) :
    RCLike.re ⟪x, w⟫_ℂ = 0 := by
  have hq : ∀ s : ℝ, 0 ≤ (‖w‖ ^ 2 - 2 * t * RCLike.re ⟪y, w⟫_ℂ) * (s * s) +
      (-2 * t * RCLike.re ⟪x, w⟫_ℂ) * s + 0 := by
    intro s
    have hs := h s
    have hsq := pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _)) hs 2
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht] at hsq
    simp only [inner_smul_left, inner_smul_right, inner_add_left, Complex.conj_ofReal] at hsq
    have hre : RCLike.re ((s : ℂ) * ((t : ℂ) * (⟪x, w⟫_ℂ + (s : ℂ) * ⟪y, w⟫_ℂ))) =
        t * s * (RCLike.re ⟪x, w⟫_ℂ + s * RCLike.re ⟪y, w⟫_ℂ) := by
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      ring
    rw [hre] at hsq
    nlinarith [sq_abs s, sq_nonneg s]
  have hd := discrim_le_zero hq
  rw [discrim, mul_zero, sub_zero] at hd
  have : (-2 * t * RCLike.re ⟪x, w⟫_ℂ) = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    (le_antisymm hd (sq_nonneg _))
  simpa [ht.ne'] using this

variable [FiniteDimensional ℂ E]

/-- If every `ε`-pseudospectrum of `T` lies in the `ε`-neighbourhood of the spectrum, then for each
`λ` there is `t > 0` with `t ‖u‖ ≤ ‖(λ + t) u - T u‖` for every vector `u`: half the radius of a
disc about `λ` that meets the spectrum at most in `λ` will do. -/
private theorem exists_pos_forall_mul_norm_le {T : E →L[ℂ] E}
    (h : ∀ ε > 0, T.pseudospectrum ε ⊆ ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) (lam : ℂ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : E, t * ‖u‖ ≤ ‖(lam + t) • u - T u‖ := by
  -- A ball about `lam` meeting the spectrum at most in `lam`.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((T.finite_spectrum ℂ).sdiff (t := {lam})).isClosed.isOpen_compl lam (by simp)
  refine ⟨r / 2, by positivity, fun u ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hlt
  have hz : lam + ((r / 2 : ℝ) : ℂ) ∈ T.pseudospectrum (r / 2) :=
    mem_pseudospectrum_iff_exists_ne_zero.2 (.inr ⟨u, hu, by linarith⟩)
  obtain ⟨μ, hμ, hzμ⟩ := Set.mem_iUnion₂.1 (h _ (by positivity) hz)
  rw [Metric.mem_ball] at hzμ
  have hzl : dist (lam + ((r / 2 : ℝ) : ℂ)) lam = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hμl : μ ≠ lam := by
    rintro rfl
    exact hzμ.ne hzl
  refine hball ?_ ⟨hμ, hμl⟩
  rw [Metric.mem_ball]
  calc dist μ lam ≤ dist μ (lam + ((r / 2 : ℝ) : ℂ)) + dist (lam + ((r / 2 : ℝ) : ℂ)) lam :=
        dist_triangle _ _ _
    _ < r / 2 + r / 2 := by rw [dist_comm, hzl]; gcongr
    _ = r := add_halves r

/-- If every `ε`-pseudospectrum of `T` lies in the `ε`-neighbourhood of the spectrum, then every
`λ`-eigenvector `x` of `T` is orthogonal to the range of `T - λ`. -/
private theorem inner_apply_sub_smul_eq_zero {T : E →L[ℂ] E}
    (h : ∀ ε > 0, T.pseudospectrum ε ⊆ ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) {lam : ℂ} {x : E}
    (hx : T x = lam • x) (y : E) : ⟪x, T y - lam • y⟫_ℂ = 0 := by
  obtain ⟨t, ht, hlow⟩ := exists_pos_forall_mul_norm_le h lam
  have hre (y : E) : RCLike.re ⟪x, T y - lam • y⟫_ℂ = 0 := by
    refine re_inner_eq_zero_of_forall_le (y := y) ht fun s ↦ ?_
    convert hlow (x + (s : ℂ) • y) using 2
    rw [map_add, map_smul, hx]
    module
  -- Rotate `y` by the conjugate of the inner product to see its modulus.
  set c := ⟪x, T y - lam • y⟫_ℂ
  have hc := hre ((starRingEnd ℂ) c • y)
  rw [map_smul, smul_comm lam, ← smul_sub, inner_smul_right, RCLike.conj_mul] at hc
  have hc' : ‖c‖ ^ 2 = 0 := by simpa [← Complex.ofReal_pow] using hc
  simpa using hc'

/-- If every `ε`-pseudospectrum of `T` lies in the `ε`-neighbourhood of the spectrum, then every
`λ`-eigenvector of `T` is a `conj λ`-eigenvector of its adjoint. -/
private theorem adjoint_apply_eq_of_apply_eq [CompleteSpace E] {T : E →L[ℂ] E}
    (h : ∀ ε > 0, T.pseudospectrum ε ⊆ ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) {lam : ℂ} {x : E}
    (hx : T x = lam • x) : adjoint T x = (starRingEnd ℂ) lam • x := by
  refine ext_inner_right ℂ fun v ↦ ?_
  have := inner_apply_sub_smul_eq_zero h hx v
  rw [inner_sub_right, inner_smul_right, sub_eq_zero] at this
  rw [adjoint_inner_left, inner_smul_left, RCLike.conj_conj, this]

/-- **Normality from pseudospectra.** On a finite-dimensional complex inner product space, an
operator whose `ε`-pseudospectrum lies in the open `ε`-neighbourhood of its spectrum for every
`ε > 0` is normal. -/
theorem isStarNormal_of_pseudospectrum_subset_iUnion_ball [CompleteSpace E] (T : E →L[ℂ] E)
    (h : ∀ ε > 0, T.pseudospectrum ε ⊆ ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) : IsStarNormal T := by
  set f : Module.End ℂ E := (T : E →ₗ[ℂ] E)
  -- `T` has no Jordan chains of length two, so its eigenvectors span `E`.
  have hsemi (lam : ℂ) : f.maxGenEigenspace lam = f.eigenspace lam := by
    have hker : LinearMap.ker ((f - lam • 1) ^ 2) = LinearMap.ker (f - lam • 1) := by
      refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
      · have hv2 : (f - lam • 1) ((f - lam • 1) v) = 0 := by simpa [sq] using hv
        have hv' : T (T v - lam • v) = lam • (T v - lam • v) := by
          rw [← sub_eq_zero, ← hv2]
          simp [f]
        have := inner_apply_sub_smul_eq_zero h hv' v
        rw [inner_self_eq_zero] at this
        simpa [f] using this
      · simp_all [sq]
    rw [Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero,
      Module.End.maxGenEigenspace_zero_eq_ker_of_ker_sq_eq _ hker, Module.End.eigenspace_def]
  have htop : ⨆ lam, f.eigenspace lam = ⊤ := by
    simpa [hsemi] using f.iSup_maxGenEigenspace_eq_top
  -- On a `λ`-eigenvector both `T⋆ T` and `T T⋆` act as `|λ|²`.
  have hle : ⨆ lam, f.eigenspace lam ≤
      LinearMap.eqLocus ((star T * T : E →L[ℂ] E) : E →ₗ[ℂ] E) (T * star T : E →L[ℂ] E) := by
    refine iSup_le fun lam x hx ↦ ?_
    replace hx : T x = lam • x := by simpa [f] using Module.End.mem_eigenspace_iff.1 hx
    rw [LinearMap.mem_eqLocus]
    simp only [coe_coe, star_eq_adjoint, mul_apply_eq_comp]
    rw [hx, map_smul, adjoint_apply_eq_of_apply_eq h hx, map_smul, hx, smul_comm]
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ ⨆ lam, f.eigenspace lam := by
    rw [htop]
    exact Submodule.mem_top
  simpa only [coe_coe] using LinearMap.mem_eqLocus.1 (hle hv)

/-- **Normality is equality.** On a finite-dimensional complex inner product space, the
`ε`-pseudospectra of an operator are the open `ε`-neighbourhoods of its spectrum for every
`ε > 0` exactly when the operator is normal. -/
theorem pseudospectrum_eq_iUnion_ball_iff_isStarNormal [CompleteSpace E] (T : E →L[ℂ] E) :
    (∀ ε > 0, T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) ↔ IsStarNormal T :=
  ⟨fun h ↦ T.isStarNormal_of_pseudospectrum_subset_iUnion_ball fun ε hε ↦ (h ε hε).subset,
    fun _ ε _ ↦ T.pseudospectrum_eq_iUnion_ball_of_isStarNormal ε⟩

end ContinuousLinearMap

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Normality is equality**, for matrices: the `ε`-pseudospectra of a complex square matrix
acting on Euclidean space are the open `ε`-neighbourhoods of its spectrum for every `ε > 0`
exactly when the matrix is normal. -/
theorem pseudospectrum_toEuclideanCLM_eq_iUnion_ball_iff_isStarNormal (A : Matrix ι ι ℂ) :
    (∀ ε > 0, (toEuclideanCLM (𝕜 := ℂ) A).pseudospectrum ε =
      ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε) ↔ IsStarNormal A := by
  rw [← AlgEquiv.spectrum_eq (toEuclideanCLM (n := ι) (𝕜 := ℂ)) A,
    ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_iff_isStarNormal]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  simpa using IsStarNormal.map (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (toEuclideanCLM (𝕜 := ℂ) A)

end Matrix
