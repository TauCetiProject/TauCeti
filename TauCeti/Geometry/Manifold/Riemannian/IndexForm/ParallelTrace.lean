/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Trace of the index form in a parallel frame

For a parallel orthonormal frame along a curve, scaling each field by the
same scalar cutoff makes the sum of diagonal index integrands the cutoff
derivative energy times dimension minus the cutoff square times Ricci curvature.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.47.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {γ : ℝ → M} {t : ℝ} {ι : Type*} [Fintype ι]

/-- At a point where the fields form a parallel orthonormal basis, the sum of the
scaled index integrands is the frame size times the squared cutoff derivative
minus the squared cutoff times the Ricci curvature of the velocity. -/
theorem sum_indexFormIntegrand_smul_of_parallel
    {P : ι → ∀ s, TangentSpace I (γ s)} (b : OrthonormalBasis ι ℝ (TangentSpace I (γ t)))
    (hb : ∀ i, b i = P i t)
    (hP : ∀ i, MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun s ↦ TotalSpace.mk' E (γ s) (P i s)) t)
    (hparallel : ∀ i, alongCurve (leviCivitaConnection I M) γ (P i) t = 0)
    {f : ℝ → ℝ} {δ : ℝ} (hf : HasDerivAt f δ t) :
    (∑ i, indexFormIntegrand I γ (fun s ↦ f s • P i s) (fun s ↦ f s • P i s) t) =
      (Fintype.card ι : ℝ) * δ ^ 2 -
        f t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
  let R := (leviCivitaConnection I M).curvatureTensor (γ t)
  let v := curveVelocity I γ t
  have hterm (i : ι) :
      indexFormIntegrand I γ (fun s ↦ f s • P i s) (fun s ↦ f s • P i s) t =
        δ ^ 2 - f t ^ 2 * inner ℝ (R (b i) v v) (b i) := by
    rw [indexFormIntegrand_smul_of_parallel hf (hP i) (hparallel i), ← hb i]
    simp [R, v, b.norm_eq_one]
  have htrace : (∑ i, inner ℝ (R (b i) v v) (b i)) =
      (leviCivitaConnection I M).ricciTensor (γ t) v v := by
    rw [ricciTensor_eq_sum_inner _ _ b]
    exact Finset.sum_congr rfl (fun i _ ↦ real_inner_comm _ _)
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, htrace, v]

end TauCeti.Manifold
