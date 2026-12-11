/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Trace of the index form in a parallel frame

For a parallel orthonormal frame along a curve, scaling each field by the
same scalar cutoff makes the sum of diagonal index integrands the cutoff
derivative energy times dimension minus the cutoff square times Ricci curvature.
Integration gives the trace of the index forms on either orientation of a
parameter interval.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.47.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology intervalIntegral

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

/-- The trace of the index form on a parallel orthonormal frame scaled by a scalar function
is the integrated derivative energy of the multiplier counted once per frame vector,
minus the weighted radial Ricci term. The frame lifts and the multiplier are `C¹` on the closed
interval, and the frame is parallel and orthonormal on its interior. -/
theorem sum_indexForm_smul_parallel_eq_integral_ricci
    {P : ι → ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hP : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun s ↦ TotalSpace.mk' E (γ s) (P i s)) (uIcc a b))
    (hparallel : ∀ i t, t ∈ uIoo a b → alongCurve (leviCivitaConnection I M) γ (P i) t = 0)
    (hbasis : ∀ t ∈ uIoo a b,
      ∃ d : OrthonormalBasis ι ℝ (TangentSpace I (γ t)), ∀ i, d i = P i t)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (uIcc a b)) :
    (∑ i, indexForm I γ (fun t ↦ φ t • P i t) (fun t ↦ φ t • P i t) a b) =
      ∫ t in a..b, (Fintype.card ι : ℝ) * deriv φ t ^ 2 -
        φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
  classical
  have hV (i : ι) : ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (φ t • P i t)) (uIcc a b) :=
    hφ.contMDiffOn.smul_totalSpace (hP i)
  simp only [indexForm_def]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr_uIoo
    intro t ht
    have ht' := uIoo_subset_uIcc_self ht
    have hnhds : uIcc a b ∈ 𝓝 t := mem_of_superset
      (isOpen_Ioo.mem_nhds ht) uIoo_subset_uIcc_self
    have hφt := ((hφ t ht').contDiffAt hnhds).differentiableAt one_ne_zero
    obtain ⟨d, hd⟩ := hbasis t ht
    exact sum_indexFormIntegrand_smul_of_parallel d hd
      (fun i ↦ ((hP i t ht').contMDiffAt hnhds).mdifferentiableAt one_ne_zero)
      (fun i ↦ hparallel i t ht) hφt.hasDerivAt
  · exact fun i _ ↦ intervalIntegrable_indexFormIntegrand (hV i) (hV i)

end TauCeti.Manifold
