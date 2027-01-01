/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# The Ricci tensor in a moving frame

For a frame `s` of the tangent bundle on an open set and a torsion-free connection, write
`∇_{sᵢ} sⱼ = ∑ₗ Γᵢⱼˡ sₗ`, and let `τₖ = ∑ᵢ Γᵢₖⁱ` be the trace of `w ↦ ∇_w sₖ`. Then

`Ric(sⱼ, sₖ) = ∑ᵢ sᵢ(Γⱼₖⁱ) - sⱼ(τₖ) + ∑ᵢ τᵢ Γⱼₖⁱ - ∑ᵢₗ Γᵢⱼˡ Γₗₖⁱ`.

The structure coefficients of the frame do not occur, since the absence of torsion expresses them by
the `Γᵢⱼˡ`. In a coordinate frame this is the usual formula in Christoffel symbols.

## Main results

* `IsLocalFrameOn.ricciTensor_apply_eq`: the formula above.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 7
  (curvature in local frames).
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold

namespace IsLocalFrameOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {s : ι → Π x : M, TangentSpace I x} {u : Set M}
  (hs : IsLocalFrameOn I E ∞ s u) (hu : IsOpen u)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞] {x : M}

local notation "Γ" => fun i j l y ↦ hs.coeff l y (cov (s j) y (s i y))

include hu in
/-- **The Ricci tensor in a moving frame**: for a torsion-free connection with
`∇_{sᵢ} sⱼ = ∑ₗ Γᵢⱼˡ sₗ` and `τₖ = ∑ᵢ Γᵢₖⁱ`,
`Ric(sⱼ, sₖ) = ∑ᵢ sᵢ(Γⱼₖⁱ) - sⱼ(τₖ) + ∑ᵢ τᵢ Γⱼₖⁱ - ∑ᵢₗ Γᵢⱼˡ Γₗₖⁱ`. -/
theorem ricciTensor_apply_eq (ht : cov.IsTorsionFree) (hx : x ∈ u) (j k : ι) :
    cov.ricciTensor x (s j x) (s k x) =
      ∑ i, mvfderiv I (Γ j k i) x (s i x) - mvfderiv I (fun y ↦ ∑ i, Γ i k i y) x (s j x) +
        ∑ i, (∑ l, Γ l i l x) * Γ j k i x - ∑ i, ∑ l, Γ i j l x * Γ l k i x := by
  have hsx (i : ι) : MDiffAt (T% (s i)) x :=
    (hs.contMDiffAt hu hx i).mdifferentiableAt (by simp)
  have : ContMDiffCovariantDerivative cov 1 :=
    ContMDiffCovariantDerivative.of_le_of_contMDiffVectorBundle (n := ⊤) (cov := cov) ‹_› (by simp)
  have : ContMDiffCovariantDerivativeOn E 1 cov.toFun u :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen hu
  have hΓ (i l m : ι) : MDiffAt (Γ i l m) x := by
    have hc : CMDiff[u] 1 (T% (fun y ↦ cov (s l) y (s i y))) :=
      ContMDiffOn.clm_bundle_apply (ContMDiffCovariantDerivativeOn.contMDiff
        ((hs.contMDiffOn l).of_le (by simp))) ((hs.contMDiffOn i).of_le (by simp))
    exact ((hs.contMDiffOn_coeff hu (by simp) hc m).contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt
      one_ne_zero
  -- The coefficients of `∇_{[sᵢ, sⱼ]} sₖ`, with `[sᵢ, sⱼ] = ∇_{sᵢ} sⱼ - ∇_{sⱼ} sᵢ`.
  have hbr (i : ι) : hs.coeff i x (cov (s k) x (mlieBracket I (s i) (s j) x)) =
      ∑ m, (Γ i j m x - Γ j i m x) * Γ m k i x := by
    rw [← (CovariantDerivative.isTorsionFree_iff cov).mp ht (hsx i) (hsx j), map_sub,
      hs.coeff_sum_eq (fun y ↦ cov (s j) y (s i y)) hx,
      hs.coeff_sum_eq (fun y ↦ cov (s i) y (s j y)) hx]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    have : IsManifold I (2 + 1) M := .of_le (n := ∞) (by simp)
    TangentBundle.contMDiffVectorBundle
  have hR (i : ι) : hs.coeff i x (cov.curvatureTensor x (s i x) (s j x) (s k x)) =
      mvfderiv I (Γ j k i) x (s i x) - mvfderiv I (Γ i k i) x (s j x) +
        ∑ m, (Γ j k m x * Γ i m i x - Γ i k m x * Γ j m i x) -
          ∑ m, (Γ i j m x - Γ j i m x) * Γ m k i x := by
    rw [cov.curvatureTensor_apply_of_contMDiffOn x hu hx (hs.contMDiffOn i) (hs.contMDiffOn j)
      (hs.contMDiffOn k), ← hbr]
    exact hs.coeff_curvatureOperator (by simp) hu cov hx ((hs.contMDiffOn i).of_le (by simp))
      ((hs.contMDiffOn j).of_le (by simp)) k i
  have htr : mvfderiv I (fun y ↦ ∑ i, Γ i k i y) x (s j x) =
      ∑ i, mvfderiv I (Γ i k i) x (s j x) := by
    rw [TauCeti.mvfderiv_fun_sum fun i _ ↦ hΓ i k i, _root_.sum_apply]
  -- The first quadratic term of the curvature gives `∑ᵢ τᵢ Γⱼₖⁱ`. The second one cancels against
  -- the part of the bracket term with `∇_{sⱼ} sᵢ`.
  have hτ : ∑ i, ∑ m, Γ j k m x * Γ i m i x = ∑ i, ∑ l, Γ l i l x * Γ j k i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hcancel : ∑ i, ∑ m, Γ i k m x * Γ j m i x = ∑ i, ∑ m, Γ j i m x * Γ m k i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [ricciTensor_apply, hs.trace_eq_sum_coeff hx]
  simp only [LinearMap.flip_apply, hR, htr, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_mul]
  linear_combination hτ - hcancel

end IsLocalFrameOn
