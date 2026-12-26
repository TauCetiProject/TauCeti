/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion.Integral
public import TauCeti.Analysis.PDE.Parabolic.Eigenmode

/-!
# Forced parabolic solutions in an eigenbasis

The variation-of-constants coefficient `ScalarLinear.spectralMode` gives each pivot coefficient of a
weak solution (`HasWeakLineDerivOn.inner_eq_spectralMode`) and its expansion at every
pivot time (`HasWeakLineDerivOn.hasSum_pivot_forced_eigenbasis`). When a
coercive symmetric energy form has the same modes, it also gives the form-space expansion at
almost every time (`HasWeakLineDerivOn.ae_hasSum_form_forced_eigenbasis`). The finite expansions
converge uniformly in the pivot norm
(`HasWeakLineDerivOn.tendstoUniformlyOn_forced_eigenbasis`) and in the integrated squared form
norm (`HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_forced_eigenbasis`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} {e : HilbertBasis ι ℝ H} {z : ι → V} {μ : ι → ℝ}

section Pivot

variable [NormedSpace ℝ V] {A : V →L[ℝ] StrongDual ℝ V} {J : V →L[ℝ] H}

/-- At every time of the closed interval the pivot representative is the sum of the forced
eigenbasis expansion. Only the adjoint mode identity is needed for the evolution form. -/
theorem HasWeakLineDerivOn.hasSum_pivot_forced_eigenbasis
    (hval : ∀ i, J (z i) = e i)
    (hmode : ∀ i v, A v (z i) = μ i * ⟪J v, J (z i)⟫_ℝ)
    {a b : ℝ} {u : ℝ → V} {u' f : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasSum (fun i ↦
        ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • e i) (w t) := by
  have hc i : ⟪e i, w t⟫_ℝ =
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t := by
    simpa only [hval] using h.inner_eq_spectralMode (hmode i) (hf i) hw hae heq t ht
  simpa only [e.repr_apply_apply, hc] using e.hasSum_repr (w t)

/-- The finite sums of the forced eigenbasis expansion converge uniformly in the pivot norm on
the closed time interval. The form space need only be a normed real vector space. -/
theorem HasWeakLineDerivOn.tendstoUniformlyOn_forced_eigenbasis
    (hval : ∀ i, J (z i) = e i)
    (hmode : ∀ i v, A v (z i) = μ i * ⟪J v, J (z i)⟫_ℝ)
    {a b : ℝ} {u : ℝ → V} {u' f : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {α : Type*} {l : Filter α} {K : α → Finset ι} (hK : Tendsto K l atTop) :
    TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n,
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • e i)
      w l (Icc a b) := by
  classical
  have hc (t : ℝ) (ht : t ∈ Icc a b) (i : ι) : ⟪e i, w t⟫_ℝ =
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t := by
    simpa only [hval] using h.inner_eq_spectralMode (hmode i) (hf i) hw hae heq t ht
  exact (e.tendstoUniformlyOn_projection_comp hK isCompact_Icc hw).congr
    (.of_forall fun n t ht ↦ by simp only [e.projection_eq_sum, ← hc t ht])

end Pivot

variable [NormedSpace ℝ V] [CompleteSpace V]
  {B A : V →L[ℝ] StrongDual ℝ V} {J : V →L[ℝ] H} {κ : ι → ℝ}

/-- At almost every interior time the forced eigenbasis series converges to the weak
solution in the form space. -/
theorem HasWeakLineDerivOn.ae_hasSum_form_forced_eigenbasis
    {a b : ℝ} {u : ℝ → V}
    {u' f : ℝ → StrongDual ℝ V}
    {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hB : IsCoercive B) (hsymm : ∀ v w, B v w = B w v) (hJ : Function.Injective J)
    (hval : ∀ i, J (z i) = e i)
    (heig : ∀ i v, B (z i) v = κ i * ⟪J (z i), J v⟫_ℝ)
    (hmode : ∀ i v, A v (z i) = μ i * ⟪J v, J (z i)⟫_ℝ)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      HasSum (fun i ↦
        ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • z i) (u t) := by
  have hc (t : ℝ) (ht : t ∈ Icc a b) (i : ι) : ⟪e i, w t⟫_ℝ =
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t := by
    simpa only [hval] using h.inner_eq_spectralMode (hmode i) (hf i) hw hae heq t ht
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  simpa only [ht, hc t (Ioo_subset_Icc_self ht')] using
    hB.hasSum_inner_smul hsymm hJ hval heig (u t)

/-- The finite sums of the forced eigenbasis expansion converge in the time `L²` norm of the
form space when the form-space solution is square integrable. -/
theorem HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_forced_eigenbasis
    {a b : ℝ} {u : ℝ → V}
    {u' f : ℝ → StrongDual ℝ V}
    {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ J.gelfandDual (J (u t))) u' 1)
    (hB : IsCoercive B) (hsymm : ∀ v w, B v w = B w v) (hJ : Function.Injective J)
    (hval : ∀ i, J (z i) = e i)
    (heig : ∀ i v, B (z i) v = κ i * ⟪J (z i), J v⟫_ℝ)
    (hmode : ∀ i v, A v (z i) = μ i * ⟪J v, J (z i)⟫_ℝ)
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ J (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + A (u t) = f t)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n,
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • z i) - u t‖ ^ 2)
      atTop (𝓝 0) := by
  classical
  refine (hB.tendsto_integral_norm_sub_sq_sum_inner_smul hsymm hJ hval heig hu hK).congr fun n ↦ ?_
  apply integral_congr_ae
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have hc i : ⟪e i, w t⟫_ℝ =
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t := by
    simpa only [hval] using
      h.inner_eq_spectralMode (hmode i) (hf i) hw hae heq t (Ioo_subset_Icc_self ht')
  simp only [ht, hc]

end TauCeti
