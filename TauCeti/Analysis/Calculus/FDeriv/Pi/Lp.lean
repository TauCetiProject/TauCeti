/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Derivatives of coordinates on finite `L^p` products

The derivative of a coordinate of a function into a finite `L^p` product is the corresponding
coordinate of its derivative (`DifferentiableAt.fderiv_piLp_apply`); likewise for curves
(`HasDerivWithinAt.piLp_apply`).

Freezing all but one coordinate of a scalar function on `PiLp 2 E` gives a function on
that factor. At a differentiability point, its derivative norm equals the norm of the
corresponding coordinate of the full gradient. The squared coordinate norms therefore add
up to the squared norm of the full derivative, as required in product energy estimates.

On Euclidean space, the second partial derivatives along the standard basis of a function read
through the coordinates `WithLp.ofLp` are those of the function on `ι → ℝ`
(`EuclideanSpace.iteratedFDeriv_two_comp_ofLp_apply_single`).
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

namespace PiLp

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

namespace EuclideanSpace

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second partial derivatives along the standard basis of a function on Euclidean space,
read through the coordinates `WithLp.ofLp`, are the second partial derivatives of the function on
`ι → ℝ` along `Pi.single`. No differentiability is needed. -/
theorem iteratedFDeriv_two_comp_ofLp_apply_single (f : (ι → ℝ) → F) (x : EuclideanSpace ℝ ι)
    (i j : ι) :
    iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      fderiv ℝ (fderiv ℝ f) x.ofLp (Pi.single i 1) (Pi.single j 1) := by
  have h := ContinuousLinearEquiv.iteratedFDeriv_comp_right
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)) f x 2
  rw [PiLp.coe_continuousLinearEquiv] at h
  -- The function is the composite `f ∘ WithLp.ofLp`, by the definition of composition.
  rw [show (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) = f ∘ WithLp.ofLp from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  -- `PiLp.continuousLinearEquiv` is `WithLp.ofLp`, which sends `EuclideanSpace.single i 1` to
  -- `Pi.single i 1` by definition (`PiLp.ofLp_single`).
  rfl

end EuclideanSpace
