/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.NumericalAnalysis.KernelInterpolation.Interpolant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Kernel interpolation in the native space

Let `K : X → X → ℝ` be a positive semidefinite kernel with native space `H = hK.KolmogorovSpace`,
whose elements are functions on `X` and whose kernel sections are `k_a = hK.kolmogorovFeature a`,
so that `⟪k_a, f⟫ = f a`. For centres `x : Fin N → X` let `S` be the closed span of the kernel
sections `k_{xⱼ}`. With an invertible Gram matrix, the orthogonal projection of `f ∈ H` onto `S`
is the kernel interpolant of the data `(f(xⱼ))ⱼ` and the power function is the distance of `k_z`
from `S`; the pointwise error of interpolation is at most `P(z) ‖f‖`.

## Main results

* `Submodule.norm_inner_sub_inner_starProjection_le`: in an inner product space,
  `‖⟪v, f⟫ - ⟪v, Π f⟫‖ ≤ ‖v - Π v‖ ‖f‖` for the orthogonal projection `Π` onto a subspace.
* `Submodule.norm_sub_starProjection_sq`: `‖v - Π v‖² = ‖v‖² - re ⟪Π v, v⟫`.
* `TauCeti.starProjection_apply_eq_kernelInterpolant`: the projection of `f` onto `S`, as a
  function, is the kernel interpolant of `(f(xⱼ))ⱼ`.
* `TauCeti.powerFunction_eq_norm_sub_starProjection`: `P(z) = ‖k_z - Π k_z‖`.
* `TauCeti.abs_apply_sub_kernelInterpolant_le`: `|f(z) - s(z)| ≤ P(z) ‖f‖` for the interpolant
  `s` of `(f(xⱼ))ⱼ`.
* `TauCeti.abs_sub_kernelInterpolant_le`: the three statements together, for a positive definite
  Gram matrix.
* `TauCeti.norm_starProjection_le_of_forall_apply_eq` and
  `TauCeti.eq_starProjection_of_forall_apply_eq_of_norm_le`: among all `g ∈ H` that agree with
  `f` at the centres, the projection of `f` onto `S` has the least norm, uniquely.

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
open scoped InnerProductSpace

section Projection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For the orthogonal projection `Π` onto a subspace, the pairings of `v` with `f` and with
`Π f` differ by at most `‖v - Π v‖ ‖f‖`. -/
theorem Submodule.norm_inner_sub_inner_starProjection_le (S : Submodule 𝕜 E)
    [S.HasOrthogonalProjection] (v f : E) :
    ‖⟪v, f⟫_𝕜 - ⟪v, S.starProjection f⟫_𝕜‖ ≤ ‖v - S.starProjection v‖ * ‖f‖ := by
  rw [← Submodule.inner_starProjection_left_eq_right, ← inner_sub_left]
  exact norm_inner_le_norm _ _

/-- The squared distance of `v` from its orthogonal projection `Π v` onto a subspace is
`‖v‖² - re ⟪Π v, v⟫`. -/
theorem Submodule.norm_sub_starProjection_sq (S : Submodule 𝕜 E) [S.HasOrthogonalProjection]
    (v : E) :
    ‖v - S.starProjection v‖ ^ 2 = ‖v‖ ^ 2 - RCLike.re ⟪S.starProjection v, v⟫_𝕜 := by
  have h0 := S.starProjection_inner_eq_zero v _ (S.starProjection_apply_mem v)
  calc ‖v - S.starProjection v‖ ^ 2
      = RCLike.re ⟪v - S.starProjection v, v - S.starProjection v⟫_𝕜 :=
        (inner_self_eq_norm_sq _).symm
    _ = RCLike.re ⟪v - S.starProjection v, v⟫_𝕜 := by rw [inner_sub_right, h0, sub_zero]
    _ = ‖v‖ ^ 2 - RCLike.re ⟪S.starProjection v, v⟫_𝕜 := by
        rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]

end Projection

namespace TauCeti

variable {X : Type*} {N : ℕ} {K : X → X → ℝ}

/-- For a kernel that is symmetric on the entries involving `z`, the value of the quadratic form
`Q_z` at the cardinal functions is `K(z, z) - ∑ⱼ K(xⱼ, z) u_j*(z)`. For a singular Gram matrix
the cardinal functions are `0` and both sides are `K(z, z)`. -/
theorem powerQuadraticForm_cardinalFunction (K : X → X → ℝ) (x : Fin N → X) (z : X)
    (hz : ∀ j, K z (x j) = K (x j) z) :
    powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) =
      K z z - ∑ j, K (x j) z * cardinalFunction K x j z := by
  by_cases hA : IsUnit (gramMatrix K x).det
  · have h : ∑ j, cardinalFunction K x j z * K (x j) z =
        ∑ j, K (x j) z * cardinalFunction K x j z :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [powerQuadraticForm_eq_sub_add_dotProduct, gramMatrix_mulVec_cardinalFunction K x hA]
    simp only [dotProduct, hz, h]
    ring
  · simp [powerQuadraticForm_def, cardinalFunction_def, nonsing_inv_apply_not_isUnit _ hA]

/-- **The interpolant is an orthogonal projection** (Wendland, Lemma 11.3). In the native space
of a positive semidefinite kernel with invertible Gram matrix at the centres, the orthogonal
projection of `f` onto the closed span of the kernel sections at the centres is, as a function,
the kernel interpolant of the data `(f(xⱼ))ⱼ`. -/
theorem starProjection_apply_eq_kernelInterpolant (hK : Matrix.PosSemidef K) (x : Fin N → X)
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
    have hi : hK.kolmogorovFeature (x i) ∈ S :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hval, ← hK.inner_kolmogorovFeature_left (x i) (S.starProjection f),
      ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hi,
      hK.inner_kolmogorovFeature_left]
  rw [hval w]
  exact congrFun (eq_kernelInterpolant_of_forall_sum_eq K x hA hcenter) w

/-- **The power function is a distance in the native space** (Wendland, Theorem 11.4). For a
positive semidefinite kernel with invertible Gram matrix at the centres, `P(z)` is the distance
of the kernel section at `z` from the closed span of the kernel sections at the centres. -/
theorem powerFunction_eq_norm_sub_starProjection (hK : Matrix.PosSemidef K) (x : Fin N → X)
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
  rw [Submodule.norm_sub_starProjection_sq, hK.norm_kolmogorovFeature_sq, real_inner_comm,
    hK.inner_kolmogorovFeature_left, starProjection_apply_eq_kernelInterpolant hK x hA]
  simp only [Matrix.PosSemidef.kolmogorovFeature_apply, RCLike.re_to_real]

/-- **The error bound of kernel interpolation** (Wendland, Theorem 11.4). For a positive
semidefinite kernel and `f` in the native space, the kernel interpolant `s` of the data
`(f(xⱼ))ⱼ` satisfies `|f(z) - s(z)| ≤ P(z) ‖f‖`. For a singular Gram matrix `s = 0` and
`P(z) = √(K(z, z))`, and the bound is the Cauchy–Schwarz inequality for `f(z) = ⟪k_z, f⟫`. -/
theorem abs_apply_sub_kernelInterpolant_le (hK : Matrix.PosSemidef K) (x : Fin N → X) (z : X)
    (f : hK.KolmogorovSpace) :
    |f z - kernelInterpolant K x (fun j ↦ f (x j)) z| ≤ powerFunction K x z * ‖f‖ := by
  by_cases hA : IsUnit (gramMatrix K x).det
  · rw [powerFunction_eq_norm_sub_starProjection hK x hA,
      ← starProjection_apply_eq_kernelInterpolant hK x hA, ← hK.inner_kolmogorovFeature_left z f,
      ← hK.inner_kolmogorovFeature_left z (Submodule.starProjection _ f), ← Real.norm_eq_abs]
    exact Submodule.norm_inner_sub_inner_starProjection_le _ _ _
  · have hinv := nonsing_inv_apply_not_isUnit _ hA
    have hP : powerFunction K x z = ‖hK.kolmogorovFeature z‖ := by
      rw [hK.norm_kolmogorovFeature, powerFunction_def]
      simp [powerQuadraticForm_def, cardinalFunction_def, hinv]
    have hs : kernelInterpolant K x (fun j ↦ f (x j)) z = 0 := by
      simp [kernelInterpolant_def, hinv]
    rw [hP, hs, sub_zero, ← hK.inner_kolmogorovFeature_left]
    exact abs_real_inner_le_norm _ _

/-- (Wendland, Lemma 11.3 and Theorem 11.4 with `α = 0`) In the native space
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
  ⟨starProjection_apply_eq_kernelInterpolant hK x hu,
    powerFunction_eq_norm_sub_starProjection hK x hu z,
    abs_apply_sub_kernelInterpolant_le hK x z⟩

/-! ### The interpolant has the least norm -/

section MinimalNorm

variable {ι : Type*}

/-- Two elements of the native space that agree at the centres have the same orthogonal
projection onto the closed span of the kernel sections at the centres. -/
theorem starProjection_eq_of_forall_apply_eq (hK : Matrix.PosSemidef K) (x : ι → X)
    {f g : hK.KolmogorovSpace} (h : ∀ j, g (x j) = f (x j)) :
    (Submodule.span ℝ (range fun j ↦
        hK.kolmogorovFeature (x j))).topologicalClosure.starProjection g =
      (Submodule.span ℝ (range fun j ↦
        hK.kolmogorovFeature (x j))).topologicalClosure.starProjection f := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    rw [inner_sub_right, hK.inner_kolmogorovFeature_left, hK.inner_kolmogorovFeature_left, h j,
      sub_self]
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- **The interpolant has the least norm.** Among the elements `g` of the native space that
agree with `f` at the centres, the orthogonal projection of `f` onto the closed span of the
kernel sections at the centres has the least norm. -/
theorem norm_starProjection_le_of_forall_apply_eq (hK : Matrix.PosSemidef K) (x : ι → X)
    {f g : hK.KolmogorovSpace} (h : ∀ j, g (x j) = f (x j)) :
    ‖(Submodule.span ℝ (range fun j ↦
      hK.kolmogorovFeature (x j))).topologicalClosure.starProjection f‖ ≤ ‖g‖ := by
  rw [← starProjection_eq_of_forall_apply_eq hK x h]
  exact Submodule.norm_starProjection_apply_le _ g

/-- **The minimal-norm interpolant is unique.** An element `g` of the native space that agrees
with `f` at the centres and whose norm is at most that of the orthogonal projection of `f` onto
the closed span of the kernel sections at the centres is that projection. -/
theorem eq_starProjection_of_forall_apply_eq_of_norm_le (hK : Matrix.PosSemidef K) (x : ι → X)
    {f g : hK.KolmogorovSpace} (h : ∀ j, g (x j) = f (x j))
    (hn : ‖g‖ ≤ ‖(Submodule.span ℝ (range fun j ↦
      hK.kolmogorovFeature (x j))).topologicalClosure.starProjection f‖) :
    g = (Submodule.span ℝ (range fun j ↦
      hK.kolmogorovFeature (x j))).topologicalClosure.starProjection f := by
  rw [← starProjection_eq_of_forall_apply_eq hK x h] at hn ⊢
  exact (Submodule.starProjection_eq_self_iff.2 ((Submodule.mem_iff_norm_starProjection _ g).2
    (le_antisymm (Submodule.norm_starProjection_apply_le _ g) hn))).symm

end MinimalNorm

end TauCeti
