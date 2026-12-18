/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Derivatives of coordinates on finite `L^p` products

The derivative of a coordinate of a function into a finite `L^p` product is the corresponding
coordinate of its derivative (`DifferentiableAt.fderiv_piLp_apply`); likewise for curves
(`HasDerivWithinAt.piLp_apply`). For a function on a product `G × H`, the derivative in the second
variable of a coordinate is that coordinate of the joint derivative in the directions `(0, v)`
(`DifferentiableAt.fderiv_slice_snd_piLp_apply`).
Directional derivatives of a coordinate of a `C^n` map are `C^m` whenever `m + 1 ≤ n`
(`ContDiffAt.fderiv_piLp_apply`).

Freezing all but one coordinate of a scalar function on `PiLp 2 E` gives a function on
that factor. At a differentiability point, its derivative norm equals the norm of the
corresponding coordinate of the full gradient. The squared coordinate norms therefore add
up to the squared norm of the full derivative, as required in product energy estimates.

Conversely, a function `f` on a factor `E i`, precomposed with the coordinate projection
`PiLp.proj p E i`, has a derivative of the same operator norm as `f`
(`PiLp.norm_fderiv_comp_proj`). The derivative of `f ∘ PiLp.proj p E i` at `x` is
`(fderiv f (x i)).comp (PiLp.proj p E i)`; the projection has norm at most one, and the inclusion
`PiLp.single p i` preserves norms, so neither side bounds the other strictly. When `f` is not
differentiable at `x i`, neither is `f ∘ PiLp.proj p E i` at `x`, since `f` is its restriction to
the affine coordinate slice through `x` obtained by varying the `i`-th coordinate, and both
derivatives are zero. This lifts the derivative energy of a test function on a factor to the
product unchanged.

On Euclidean space, the second derivative of a function read through the coordinates
`WithLp.ofLp`, along two directions, is the second derivative of the function on `ι → ℝ` along
the coordinates of these directions (`TauCeti.iteratedFDeriv_two_comp_ofLp_apply`).
-/

public section

noncomputable section

open InnerProductSpace

section Coordinate

variable {𝕜 ι H : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜] [Finite ι]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)] {p : ENNReal} [Fact (1 ≤ p)] {f : H → PiLp p E} {y : H}

/-- The partial derivatives of a coordinate of a function into a finite `L^p` product, at a
point where the function is differentiable, are the coordinates of its partial derivatives. -/
theorem DifferentiableAt.fderiv_piLp_apply (hf : DifferentiableAt 𝕜 f y) (i : ι) (v : H) :
    fderiv 𝕜 (fun x ↦ f x i) y v = fderiv 𝕜 f y v i := by
  rw [(hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp p).1
    hf.hasFDerivAt.hasFDerivWithinAt i)).fderiv]
  rfl

/-- A coordinate of a curve in a finite `L^p` product has the corresponding coordinate of the
velocity as derivative. The factors are indexed by `Fin n`: stating `HasDerivWithinAt` needs
`ContinuousSMul 𝕜 (PiLp p F)`, which Mathlib provides only for a `Fintype` index, and a
`Fintype` hypothesis used only through this `Prop`-valued instance is rejected by the
`unusedFintypeInType` linter. -/
theorem HasDerivWithinAt.piLp_apply {n : ℕ} {F : Fin n → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] {c : 𝕜 → PiLp p F} {c' : PiLp p F} {s : Set 𝕜} {t : 𝕜}
    (hc : HasDerivWithinAt c c' s t) (i : Fin n) :
    HasDerivWithinAt (fun t ↦ c t i) (c' i) s t :=
  (PiLp.hasFDerivAt_apply (𝕜 := 𝕜) p (c t) i).comp_hasDerivWithinAt t hc

end Coordinate

/-- Directional derivatives of a coordinate of a `C^n` function into a finite `L^p` product are
`C^m` whenever `m + 1 ≤ n`. -/
theorem ContDiffAt.fderiv_piLp_apply {𝕜 ι H : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] {p : ENNReal} [Fact (1 ≤ p)] {f : H → PiLp p E} {y : H}
    {m n : WithTop ℕ∞} (hf : ContDiffAt 𝕜 n f y) (hmn : m + 1 ≤ n) (i : ι) (v : H) :
    ContDiffAt 𝕜 m (fun x ↦ fderiv 𝕜 (fun z ↦ f z i) x v) y :=
  (((contDiffAt_piLp p).1 hf i).fderiv_right hmn).clm_apply contDiffAt_const

section Slice

variable {𝕜 ι G H : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜] [Finite ι]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ENNReal} [Fact (1 ≤ p)]

/-- The partial derivatives in the second variable of a coordinate of a function on a product
into a finite `L^p` product, at a point where the function is differentiable, are the coordinates
of its joint derivative in the directions `(0, v)`. -/
theorem DifferentiableAt.fderiv_slice_snd_piLp_apply {f : G × H → PiLp p E} {q : G × H}
    (hf : DifferentiableAt 𝕜 f q) (i : ι) (v : H) :
    fderiv 𝕜 (fun y ↦ f (q.1, y) i) q.2 v = fderiv 𝕜 f q (0, v) i := by
  -- The slice lemma needs the normed structure on `PiLp p E`, which uses a `Fintype` index.
  have := Fintype.ofFinite ι
  rw [hf.hasFDerivAt_slice_snd.differentiableAt.fderiv_piLp_apply,
    hf.hasFDerivAt_slice_snd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

end Slice

namespace PiLp

section Proj

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ENNReal} [Fact (1 ≤ p)]

/-- Precomposing a function on a factor `E i` of a finite `L^p` product with the coordinate
projection `PiLp.proj p E i` preserves the norm of its derivative at every point. -/
theorem norm_fderiv_comp_proj (i : ι) (f : E i → F) (x : PiLp p E) :
    ‖fderiv 𝕜 (fun y : PiLp p E ↦ f ((PiLp.proj p E i : PiLp p E →L[𝕜] E i) y)) x‖ =
      ‖fderiv 𝕜 f (x i)‖ := by
  classical
  set q := (PiLp.proj p E i : PiLp p E →L[𝕜] E i)
  by_cases hf : ¬DifferentiableAt 𝕜 f (x i)
  · -- `f` is `f ∘ q` on the coordinate slice `y ↦ toLp (update x i y)`, which contains `x`.
    have hg : ¬DifferentiableAt 𝕜 (fun y ↦ f (q y)) x := by
      intro hg
      have hg' : DifferentiableAt 𝕜 (fun y ↦ f (q y))
          (WithLp.toLp p (Function.update (WithLp.ofLp x) i (x i))) := by
        simpa using hg
      have hu := ((PiLp.hasFDerivAt_toLp (𝕜 := 𝕜) p _).comp (x i)
        (hasFDerivAt_update (𝕜 := 𝕜) (WithLp.ofLp x) (x i))).differentiableAt
      refine hf ((hg'.comp (x i) hu).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_))
      simp [q]
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg,
      norm_zero, norm_zero]
  rw [not_not] at hf
  have hderiv : fderiv 𝕜 (fun y : PiLp p E ↦ f (q y)) x = (fderiv 𝕜 f (x i)).comp q := by
    simpa only [Function.comp_def] using (hf.hasFDerivAt.comp x q.hasFDerivAt).fderiv
  rw [hderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    exact ((fderiv 𝕜 f (x i)).le_opNorm (q y)).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hle := ((fderiv 𝕜 f (x i)).comp q).le_opNorm (PiLp.single p i y)
    simpa only [ContinuousLinearMap.comp_apply, q, PiLp.proj_apply,
      PiLp.ofLp_single, Pi.single_eq_same, PiLp.norm_single] using hle

end Proj

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- The derivative norm of a coordinate slice equals the norm of that coordinate of the
gradient of the original function, at any point where the original function is differentiable. -/
theorem norm_fderiv_update (f : PiLp 2 E → ℝ) (x : ∀ i, E i) (i : ι) (y : E i)
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (Function.update x i y))) :
    ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y‖ =
      ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖ := by
  have hcomp := hf.hasFDerivAt.comp y
    ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (Function.update x i y)).comp y
      (hasFDerivAt_update (𝕜 := ℝ) x y))
  simp only [Function.comp_def] at hcomp
  have heq : fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y =
      toDual ℝ (E i) (gradient f (WithLp.toLp 2 (Function.update x i y)) i) := by
    rw [hcomp.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.coe_symm_continuousLinearEquiv]
    have hsingle : (ContinuousLinearMap.pi
        (Pi.single i (ContinuousLinearMap.id ℝ (E i))) :
        E i →L[ℝ] (∀ j, E j)) v = Pi.single i v := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [ContinuousLinearMap.pi_apply, Pi.single_eq_of_ne hj]
    rw [hsingle, PiLp.toLp_single, ← inner_gradient_left]
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [PiLp.single_eq_of_ne 2 hj, inner_zero_right]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [heq, LinearIsometryEquiv.norm_map]

end PiLp

namespace TauCeti

section

variable {ι : Type*} [DecidableEq ι]

/-- The symmetric derivative without the factor of one half. -/
def symmetricDerivative (ξ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) +
    fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)

/-- Components of the symmetric derivative. -/
theorem symmetricDerivative_apply (ξ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i j : ι) :
    symmetricDerivative ξ x i j =
      fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1) :=
  (rfl)

/-- A twice continuously differentiable field has a C¹ symmetric derivative. -/
theorem contDiffAt_symmetricDerivative [Fintype ι]
    {ξ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hξ : ContDiffAt ℝ 2 ξ x) (i j : ι) :
    ContDiffAt ℝ 1 (fun y ↦ symmetricDerivative ξ y i j) x := by
  have hD (k l : ι) := hξ.fderiv_piLp_apply (m := 1) (by norm_num) k (EuclideanSpace.single l 1)
  exact (hD j i).add (hD i j)

end

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative of a function on Euclidean space, read through the coordinates
`WithLp.ofLp`, along two directions `v` and `w` is the second derivative of the function on
`ι → ℝ` along `v.ofLp` and `w.ofLp`. No differentiability is needed. -/
theorem iteratedFDeriv_two_comp_ofLp_apply (f : (ι → ℝ) → F) (x v w : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) x ![v, w] =
      fderiv ℝ (fderiv ℝ f) x.ofLp v.ofLp w.ofLp := by
  have h := ContinuousLinearEquiv.iteratedFDeriv_comp_right
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)) f x 2
  rw [PiLp.coe_continuousLinearEquiv, Function.comp_def] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  simp [PiLp.coe_continuousLinearEquiv]

end TauCeti
