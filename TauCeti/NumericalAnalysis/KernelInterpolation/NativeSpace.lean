/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.NumericalAnalysis.KernelInterpolation.Interpolant

/-!
# Kernel interpolation in the native space

Let `K : X → X → ℝ` be a positive semidefinite kernel with native space `H = hK.KolmogorovSpace`,
whose elements are functions on `X` and whose kernel sections are `k_a = hK.kolmogorovFeature a`,
so that `⟪k_a, f⟫ = f a`. For centres `x : Fin N → X` let `S` be the closed span of the kernel
sections `k_{xⱼ}`. With an invertible Gram matrix, the orthogonal projection of `f ∈ H` onto `S`
is the kernel interpolant of the data `(f(xⱼ))ⱼ` and the power function is the distance of `k_z`
from `S`; the pointwise error of interpolation is at most `P(z) ‖f‖`.
The minimum-norm results also allow complex kernels and arbitrary centre indices.

## Main results

* `Matrix.PosSemidef.starProjection_apply_eq_kernelInterpolant`: the projection of `f` onto `S`,
  as a function, is the kernel interpolant of `(f(xⱼ))ⱼ`.
* `Matrix.PosSemidef.powerFunction_eq_norm_sub_starProjection`: `P(z) = ‖k_z - Π k_z‖`.
* `Matrix.PosSemidef.abs_apply_sub_kernelInterpolant_le`: `|f(z) - s(z)| ≤ P(z) ‖f‖` for
  `s = kernelInterpolant K x (fun j ↦ f (x j))`. For a singular Gram matrix,
  `s = 0` and it can fail to match the samples.
* `TauCeti.abs_sub_kernelInterpolant_le`: the three statements together, for a positive definite
  Gram matrix.
* `Matrix.PosSemidef.norm_starProjection_le_of_forall_apply_eq` and
  `Matrix.PosSemidef.eq_starProjection_of_forall_apply_eq_of_norm_le` (in
  `TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov`): among all `g ∈ H` that agree with `f`
  at the centres, the projection of `f` onto `S` has the least norm, uniquely.

## References

* Prior formalization: [lean-NASC](https://github.com/bjbraams/lean-NASC), by B. Braams,
  `lean-NASC`, `NASC/SplinesAndKernels/PositiveDefiniteKernels.lean`
  (`abs_kernelInterpolation_error_le`). The Cauchy–Schwarz step of the error bound follows the
  statement formalized there, with AI assistance (Claude).
* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics 17, Cambridge University Press, 2004: Lemma 11.3, p. 174; Theorem 11.4, p. 176.
-/

public section

noncomputable section

open Matrix Set
open scoped InnerProductSpace ComplexOrder

namespace TauCeti

variable {X : Type*} {N : ℕ} {K : X → X → ℝ}

/-- **The interpolant is an orthogonal projection** (Wendland, Lemma 11.3). In the native space
of a positive semidefinite kernel with invertible Gram matrix at the centres, the orthogonal
projection of `f` onto the closed span of the kernel sections at the centres is, as a function,
the kernel interpolant of the data `(f(xⱼ))ⱼ`. -/
theorem _root_.Matrix.PosSemidef.starProjection_apply_eq_kernelInterpolant
    (hK : Matrix.PosSemidef K) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (f : hK.KolmogorovSpace) (w : X) :
    ((Submodule.span ℝ (range fun j ↦
      hK.kolmogorovFeature (x j))).topologicalClosure.starProjection f : hK.KolmogorovSpace) w =
        kernelInterpolant K x (fun j ↦ f (x j)) w := by
  set S := (Submodule.span ℝ (range fun j ↦ hK.kolmogorovFeature (x j))).topologicalClosure
  have hfin : FiniteDimensional ℝ
      (Submodule.span ℝ (range fun j ↦ hK.kolmogorovFeature (x j))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hmem : S.starProjection f ∈
      Submodule.span ℝ (range fun j ↦ hK.kolmogorovFeature (x j)) := by
    have hcl := (Submodule.isClosed_of_finiteDimensional (Submodule.span ℝ
      (range fun j ↦ hK.kolmogorovFeature (x j)))).submodule_topologicalClosure_eq
    exact hcl.le (S.starProjection_apply_mem f)
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hval : ∀ v : X, (S.starProjection f : hK.KolmogorovSpace) v = ∑ j, β j * K v (x j) := by
    intro v
    rw [← hK.inner_kolmogorovFeature_left v (S.starProjection f), ← hβ, inner_sum]
    simp [inner_smul_right]
  have hcenter : ∀ i, ∑ j, β j * K (x i) (x j) = f (x i) := by
    intro i
    rw [← hval]
    exact hK.starProjection_apply_center x f i
  rw [hval w]
  exact congrFun (eq_kernelInterpolant_of_forall_sum_eq K x hA hcenter) w

/-- **The power function is a distance in the native space** (Wendland, Theorem 11.4). For a
positive semidefinite kernel with invertible Gram matrix at the centres, `P(z)` is the distance
of the kernel section at `z` from the closed span of the kernel sections at the centres. -/
theorem _root_.Matrix.PosSemidef.powerFunction_eq_norm_sub_starProjection
    (hK : Matrix.PosSemidef K) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (z : X) :
    powerFunction K x z = ‖hK.kolmogorovFeature z -
      (Submodule.span ℝ (range fun j ↦
        hK.kolmogorovFeature (x j))).topologicalClosure.starProjection
          (hK.kolmogorovFeature z)‖ := by
  have hs : ∀ a b, K a b = K b a := fun a b ↦ (hK.isHermitian.isSymm.apply a b).symm
  rw [powerFunction_def, powerQuadraticForm_cardinalFunction K x z fun j ↦ hs _ _,
    ← kernelInterpolant_eq_sum_cardinalFunction K x (isSymm_gramMatrix fun i j ↦ hs _ _) _ z
      fun j ↦ hs _ _]
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (norm_nonneg _))
  set S := (Submodule.span ℝ (range fun j ↦ hK.kolmogorovFeature (x j))).topologicalClosure
  calc
    K z z - kernelInterpolant K x (fun j ↦ K (x j) z) z =
        K z z - (S.starProjection (hK.kolmogorovFeature z) : hK.KolmogorovSpace) z := by
      rw [hK.starProjection_apply_eq_kernelInterpolant x hA]
      simp
    _ = ‖hK.kolmogorovFeature z‖ ^ 2 - ‖S.starProjection (hK.kolmogorovFeature z)‖ ^ 2 := by
      rw [S.norm_sq_starProjection_eq_inner, real_inner_comm,
        hK.inner_kolmogorovFeature_left]
      simp
    _ = ‖hK.kolmogorovFeature z - S.starProjection (hK.kolmogorovFeature z)‖ ^ 2 := by
      have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection (hK.kolmogorovFeature z) S
      rw [Submodule.starProjection_orthogonal_val] at hp
      linarith

/-- **The error bound of kernel interpolation** (Wendland, Theorem 11.4). For a positive
semidefinite kernel and `f` in the native space, the function
`s = kernelInterpolant K x (fun j ↦ f (x j))` satisfies `|f(z) - s(z)| ≤ P(z) ‖f‖`.
For a singular Gram matrix `s = 0`, which can fail to match the samples, and
`P(z) = √(K(z, z))`; the bound is the Cauchy–Schwarz inequality for `f(z) = ⟪k_z, f⟫`. -/
theorem _root_.Matrix.PosSemidef.abs_apply_sub_kernelInterpolant_le
    (hK : Matrix.PosSemidef K) (x : Fin N → X) (z : X)
    (f : hK.KolmogorovSpace) :
    |f z - kernelInterpolant K x (fun j ↦ f (x j)) z| ≤ powerFunction K x z * ‖f‖ := by
  by_cases hA : IsUnit (gramMatrix K x).det
  · set S := (Submodule.span ℝ (range fun j ↦ hK.kolmogorovFeature (x j))).topologicalClosure
    have h := norm_inner_le_norm (𝕜 := ℝ) (hK.kolmogorovFeature z -
      S.starProjection (hK.kolmogorovFeature z)) f
    rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right] at h
    simpa only [S, hK.inner_kolmogorovFeature_left,
      hK.starProjection_apply_eq_kernelInterpolant x hA,
      ← hK.powerFunction_eq_norm_sub_starProjection x hA, Real.norm_eq_abs] using h
  · rw [powerFunction_eq_sqrt_of_not_isUnit_det K x hA,
      kernelInterpolant_eq_zero_of_not_isUnit_det K x hA, Pi.zero_apply, sub_zero,
      ← hK.inner_kolmogorovFeature_left]
    simpa only [hK.norm_kolmogorovFeature, RCLike.re_to_real] using
      abs_real_inner_le_norm (hK.kolmogorovFeature z) f

/-- (Wendland, Lemma 11.3 and Theorem 11.4 (without derivatives)) In the native space
`hK.KolmogorovSpace` of `K`, the interpolant of `f` is the orthogonal projection of `f` onto the
span of the kernel sections at the centres, `P(z)` is the distance of the kernel section at `z`
from that span, and `|f(z) - s_{f,X}(z)| ≤ P(z) ‖f‖`. -/
theorem abs_sub_kernelInterpolant_le (K : X → X → ℝ) (hK : Matrix.PosSemidef K)
    {N : ℕ} (x : Fin N → X) (hA : (gramMatrix K x).PosDef) (z : X) :
    let S : Submodule ℝ hK.KolmogorovSpace :=
      (Submodule.span ℝ (range fun j ↦ hK.kolmogorovFeature (x j))).topologicalClosure
    (∀ f : hK.KolmogorovSpace, ∀ w,
      (S.starProjection f : hK.KolmogorovSpace) w = kernelInterpolant K x (fun j ↦ f (x j)) w) ∧
    powerFunction K x z =
      ‖hK.kolmogorovFeature z - S.starProjection (hK.kolmogorovFeature z)‖ ∧
    ∀ f : hK.KolmogorovSpace,
      |f z - kernelInterpolant K x (fun j ↦ f (x j)) z| ≤ powerFunction K x z * ‖f‖ :=
  have hu : IsUnit (gramMatrix K x).det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  ⟨hK.starProjection_apply_eq_kernelInterpolant x hu,
    hK.powerFunction_eq_norm_sub_starProjection x hu z,
    hK.abs_apply_sub_kernelInterpolant_le x z⟩

end TauCeti
