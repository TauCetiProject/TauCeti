/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion.Integral
public import TauCeti.Analysis.PDE.Parabolic.Eigenmode
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Forced parabolic solutions in an eigenbasis

When a coercive symmetric energy form and the adjoint evolution operator have a common
basis of modes, the weak solution has explicit exponential coefficients at every pivot time
and almost every form-space time (`HasWeakLineDerivOn.hasSum_forced_eigenbasis`). The finite
expansions converge uniformly in the pivot norm and in the integrated squared form norm
(`HasWeakLineDerivOn.tendstoUniformlyOn_and_tendsto_integral_norm_sq_forced_eigenbasis`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B A : V →L[ℝ] StrongDual ℝ V} {J : V →L[ℝ] H}
  {ι : Type*} {e : HilbertBasis ι ℝ H} {z : ι → V} {κ μ : ι → ℝ}

/-- Expanding a weak forced parabolic solution in a common eigenbasis gives the scalar
exponential formula. The expansion converges in the pivot space at every time of the closed
interval and in the form space at almost every time of its interior. -/
theorem HasWeakLineDerivOn.hasSum_forced_eigenbasis
    (hB : IsCoercive B) (hsymm : ∀ v w, B v w = B w v) (hJ : Function.Injective J)
    (hval : ∀ i, J (z i) = e i)
    (heig : ∀ i v, B (z i) v = κ i * ⟪J (z i), J v⟫_ℝ)
    (hmode : ∀ i v, A v (z i) = μ i * ⟪J v, J (z i)⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → V}
    {u' f : ℝ → StrongDual ℝ V}
    {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    (∀ t ∈ Icc a b, HasSum (fun i ↦ c t i • e i) (w t)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasSum (fun i ↦ c t i • z i) (u t) := by
  dsimp only
  have hc (t : ℝ) (ht : t ∈ Icc a b) (i : ι) :
      ⟪e i, w t⟫_ℝ = Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
        ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i) := by
    simpa only [hval, real_inner_comm (w t), real_inner_comm (w a)] using
      h.inner_eq_exp_mul_add_integral_of_eigenmode hw hae heq (hmode i) (hf i)
        (left_mem_Icc.2 hab) ht
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simpa only [e.repr_apply_apply, hc t ht] using e.hasSum_repr (w t)
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simpa only [ht, hc t (Ioo_subset_Icc_self ht')] using
      hB.hasSum_inner_smul hsymm hJ hval heig (u t)

/-- Finite spectral sums from the forced coefficient formula converge uniformly in pivot
norm on the closed interval and in the time `L²` norm of the form space. -/
theorem HasWeakLineDerivOn.tendstoUniformlyOn_and_tendsto_integral_norm_sq_forced_eigenbasis
    (hB : IsCoercive B) (hsymm : ∀ v w, B v w = B w v) (hJ : Function.Injective J)
    (hval : ∀ i, J (z i) = e i)
    (heig : ∀ i v, B (z i) v = κ i * ⟪J (z i), J v⟫_ℝ)
    (hmode : ∀ i v, A v (z i) = μ i * ⟪J v, J (z i)⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → V}
    {u' f : ℝ → StrongDual ℝ V}
    {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n, c t i • e i) w atTop (Icc a b) ∧
      Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) atTop (𝓝 0) := by
  classical
  intro c
  have hs := (HasWeakLineDerivOn.hasSum_forced_eigenbasis hB hsymm hJ hval heig hmode
    hab h hf hw hae heq).1
  have hc (t : ℝ) (ht : t ∈ Icc a b) (i : ι) : c t i = ⟪e i, w t⟫_ℝ :=
    (e.orthonormal.inner_eq_of_hasSum (hs t ht) i).symm
  have hQ : TendstoUniformlyOn (fun n t ↦ e.projection (K n) (w t)) w atTop (Icc a b) :=
    e.tendstoUniformlyOn_projection_comp hK isCompact_Icc hw
  refine ⟨hQ.congr (.of_forall fun n t ht ↦ by simp only [e.projection_eq_sum, hc t ht]), ?_⟩
  let p := fun n (t : ℝ) ↦ ∑ i ∈ K n, ⟪e i, J (u t)⟫_ℝ • z i
  have hp (n : ℕ) : (fun t ↦ ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) =ᵐ[
      volume.restrict (Ioo a b)] fun t ↦ ‖p n t - u t‖ ^ 2 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simp only [p, ht, hc t (Ioo_subset_Icc_self ht')]
  have hInt (n : ℕ) : (∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) =
      ∫ t in Ioo a b, ‖p n t - u t‖ ^ 2 := integral_congr_ae (hp n)
  simp only [hInt]
  exact hB.tendsto_integral_norm_sq_sum_inner_smul_sub hsymm hJ hval heig hu hK

end TauCeti
