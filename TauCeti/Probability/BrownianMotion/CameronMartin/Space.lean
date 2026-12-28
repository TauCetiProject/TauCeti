/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Probability.BrownianMotion.CameronMartin
public import TauCeti.Probability.BrownianMotion.Integral.Isonormal
import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# The Cameron–Martin space of Brownian motion as a reproducing kernel space

The covariance of Brownian motion on `[0, T]` is `min s t`. This file identifies the Hilbert space
of functions on `[0, T]` whose reproducing kernel is `min s t`: it consists of the Cameron–Martin
shifts, that is of the functions `h` with `h 0 = 0` that are absolutely continuous with a square
integrable derivative, and its squared norm is `∫₀ᵀ (h')²`.

`TauCeti.Probability.CameronMartinSpace T` is a concrete model. An element is given by its velocity
in `L²(0, T]`, and its value at `t` is the integral of the velocity up to `t`. Mathlib's
`RKHS.equiv` identifies it with every other reproducing kernel Hilbert space on `[0, T]` with the
kernel `min s t` (`TauCeti.Probability.kernel_eq_kernel_cameronMartinSpace`), so the results about
functions and norms are stated for all such spaces.

The isonormal coordinate of Brownian motion is the continuous linear map from this space to `L²(P)`
that sends the kernel vector at `t` to `B t`. It is the deterministic Wiener integral of the
derivative, `h ↦ ∫₀ᵀ h' dB`.

## Main definitions

* `TauCeti.Probability.CameronMartinSpace`: the Cameron–Martin space on `[0, T]`, with its
  `RKHS` instance.
* `TauCeti.Probability.CameronMartinSpace.velocity`: the linear isometry onto `L²(0, T]` that sends
  a function to its velocity.

## Main results

* `TauCeti.Probability.CameronMartinSpace.kernel_apply_one`: the reproducing kernel is `min s t`.
* `TauCeti.Probability.exists_rkhs_forall_apply_eq_iff`: a function on `[0, T]` belongs to a
  reproducing kernel Hilbert space with kernel `min s t` if and only if it vanishes at `0`, is
  absolutely continuous on `[0, T]` and has a square integrable derivative there.
* `TauCeti.Probability.IsCameronMartinShift.inner_eq_integral` and
  `TauCeti.Probability.norm_sq_eq_integral_deriv_sq`: in such a space the inner product is the
  integral of the product of the velocities, and the squared norm is `∫₀ᵀ (h')²`.
* `ProbabilityTheory.IsPreBrownianReal.exists_linearIsometry_kerFun_eq_toL2` and
  `ProbabilityTheory.IsPreBrownianReal.apply_eq_wienerIntegral`: for a pre-Brownian motion the
  isonormal coordinate exists, is an isonormal Gaussian process and an isometry, and it is the
  Wiener integral of the velocity.

## References

* M. Hairer, *An Introduction to Stochastic PDEs*, §4.2 and Exercise 4.29.
* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Chapter VIII, §2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {T : ℝ≥0}

/-! ### The space -/

/-- The **Cameron–Martin space** of Brownian motion on `[0, T]`. An element is a function on
`[0, T]` of the form `t ↦ ∫₀ᵗ u` with a velocity `u` in `L²(0, T]`, and its norm is the `L²` norm of
`u`. It is represented by the velocity; the functions are given by the `RKHS` instance. -/
def CameronMartinSpace (T : ℝ≥0) : Type := Lp ℝ 2 (timeMeasure T)

namespace CameronMartinSpace

instance : NormedAddCommGroup (CameronMartinSpace T) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 (timeMeasure T)))

instance : InnerProductSpace ℝ (CameronMartinSpace T) :=
  inferInstanceAs (InnerProductSpace ℝ (Lp ℝ 2 (timeMeasure T)))

instance : CompleteSpace (CameronMartinSpace T) :=
  inferInstanceAs (CompleteSpace (Lp ℝ 2 (timeMeasure T)))

/-- The linear isometry from the Cameron–Martin space onto `L²(0, T]` that sends a function to its
velocity. -/
def velocity (T : ℝ≥0) : CameronMartinSpace T ≃ₗᵢ[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearIsometryEquiv.refl ℝ _

/-- The Cameron–Martin space is a reproducing kernel Hilbert space of functions on `[0, T]`: the
value at `t` is the inner product of the velocity with the indicator of `(0, t]`. -/
instance : RKHS ℝ (CameronMartinSpace T) (Iic T) ℝ where
  coeCLM := ContinuousLinearMap.pi fun t ↦
    (innerSL ℝ (indicatorConstLp 2 (measurableSet_Iic (a := (t : ℝ≥0)))
      (measure_ne_top (timeMeasure T) _) (1 : ℝ))) ∘L
        (velocity T).toContinuousLinearEquiv.toContinuousLinearMap
  coeCLM_injective f g hfg := by
    -- The values determine the velocity: it is the velocity of a Cameron–Martin shift.
    have hshift (f : CameronMartinSpace T) : IsCameronMartinShift T
        (fun t ↦ ⟪indicatorConstLp 2 (measurableSet_Iic (a := t))
          (measure_ne_top (timeMeasure T) _) (1 : ℝ), velocity T f⟫) (velocity T f) :=
      ⟨Lp.stronglyMeasurable _, Lp.memLp _, fun t ht ↦ by
        rw [inner_indicatorConstLp_Iic_timeMeasure, min_eq_left ht]⟩
    refine (velocity T).injective (Lp.ext ((hshift f).ae_eq ((hshift g).congr ?_
      (Lp.stronglyMeasurable _) .rfl)))
    exact fun t ht ↦ (congrFun hfg ⟨t, ht⟩).symm

/-- The value at `t` is the inner product of the indicator of `(0, t]` with the velocity. This is
the definition of the `RKHS` instance. -/
private theorem apply_eq_inner_velocity (f : CameronMartinSpace T) (t : Iic T) :
    f t = ⟪indicatorConstLp 2 (measurableSet_Iic (a := (t : ℝ≥0)))
      (measure_ne_top (timeMeasure T) _) (1 : ℝ), velocity T f⟫ :=
  rfl

/-- An element of the Cameron–Martin space is the integral of its velocity. -/
theorem coe_apply (f : CameronMartinSpace T) (t : Iic T) :
    f t = ∫ s, velocity T f s ∂timeMeasure t := by
  rw [apply_eq_inner_velocity, inner_indicatorConstLp_Iic_timeMeasure,
    min_eq_left (mem_Iic.1 t.property)]

/-- The velocity of the kernel vector at `t` is the indicator of `(0, t]`. -/
@[simp]
theorem velocity_kerFun (t : Iic T) :
    velocity T (RKHS.kerFun (CameronMartinSpace T) t 1) =
      indicatorConstLp 2 (measurableSet_Iic (a := (t : ℝ≥0)))
        (measure_ne_top (timeMeasure T) _) 1 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  obtain ⟨f, rfl⟩ := (velocity T).surjective g
  rw [LinearIsometryEquiv.inner_map_map, RKHS.kerFun_one_inner, apply_eq_inner_velocity]

/-- The reproducing kernel of the Cameron–Martin space is the covariance `min s t` of Brownian
motion. -/
@[simp]
theorem kernel_apply_one (s t : Iic T) :
    RKHS.kernel (CameronMartinSpace T) s t 1 = min (s : ℝ≥0) (t : ℝ≥0) := by
  rw [← RKHS.inner_kerFun_one_kerFun_one, ← (velocity T).inner_map_map]
  simp only [velocity_kerFun, inner_indicatorConstLp_Iic_indicatorConstLp_Iic_timeMeasure,
    min_assoc, min_eq_left (mem_Iic.1 t.property), NNReal.coe_min, RCLike.ofReal_real_eq_id, id_eq]

/-- An element of the Cameron–Martin space is a Cameron–Martin shift with its velocity. -/
theorem isCameronMartinShift {h : ℝ≥0 → ℝ} {f : CameronMartinSpace T}
    (hf : ∀ t : Iic T, f t = h t) : IsCameronMartinShift T h (velocity T f) :=
  ⟨Lp.stronglyMeasurable _, Lp.memLp _, fun t ht ↦ by rw [← hf ⟨t, ht⟩, coe_apply]⟩

/-- The element of the Cameron–Martin space whose velocity is that of a Cameron–Martin shift `h`
takes the values of `h`. -/
theorem velocity_symm_toLp_apply {h u : ℝ≥0 → ℝ} (hh : IsCameronMartinShift T h u) (t : Iic T) :
    (velocity T).symm (hh.memLp.toLp u) t = h t := by
  rw [apply_eq_inner_velocity, LinearIsometryEquiv.apply_symm_apply, hh.inner_toLp,
    min_eq_left (mem_Iic.1 t.property)]

end CameronMartinSpace

/-! ### Reproducing kernel spaces with the Brownian covariance -/

section Kernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Iic T) ℝ] {h k u v : ℝ≥0 → ℝ} {f g : H}

/-- A reproducing kernel Hilbert space on `[0, T]` with kernel `min s t` has the kernel of the
Cameron–Martin space. Hence `RKHS.equiv` is an isometry between the two that preserves the values of
the functions. -/
theorem kernel_eq_kernel_cameronMartinSpace
    (hH : ∀ s t : Iic T, RKHS.kernel H s t 1 = min (s : ℝ≥0) (t : ℝ≥0)) :
    RKHS.kernel H = RKHS.kernel (CameronMartinSpace T) := by
  ext s t
  rw [hH, CameronMartinSpace.kernel_apply_one]

/-- The function of an element of `H` is a Cameron–Martin shift, with the velocity of the
corresponding element of the Cameron–Martin space. -/
private theorem isCameronMartinShift_velocity_equiv
    (hH : RKHS.kernel H = RKHS.kernel (CameronMartinSpace T)) (hf : ∀ t : Iic T, f t = h t) :
    IsCameronMartinShift T h (CameronMartinSpace.velocity T (RKHS.equiv hH f)) :=
  CameronMartinSpace.isCameronMartinShift fun t ↦ by rw [RKHS.coe_equiv, hf]

/-- In a reproducing kernel Hilbert space with kernel `min s t`, the inner product of two functions
is the integral of the product of their velocities. -/
theorem IsCameronMartinShift.inner_eq_integral (hh : IsCameronMartinShift T h u)
    (hk : IsCameronMartinShift T k v)
    (hH : ∀ s t : Iic T, RKHS.kernel H s t 1 = min (s : ℝ≥0) (t : ℝ≥0))
    (hf : ∀ t : Iic T, f t = h t) (hg : ∀ t : Iic T, g t = k t) :
    ⟪f, g⟫ = ∫ s, u s * v s ∂timeMeasure T := by
  have hK := kernel_eq_kernel_cameronMartinSpace hH
  rw [← (RKHS.equiv hK).inner_map_map, ← (CameronMartinSpace.velocity T).inner_map_map,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(isCameronMartinShift_velocity_equiv hK hf).ae_eq hh,
    (isCameronMartinShift_velocity_equiv hK hg).ae_eq hk] with s hs hs'
  simp [hs, hs', mul_comm]

/-- **The functions with Brownian covariance kernel.** Let `H` be a reproducing kernel Hilbert space
on `[0, T]` with kernel `min s t`. A function `h` belongs to `H` if and only if `h 0 = 0`, `h` is
absolutely continuous on `[0, T]` and its derivative is square integrable there. -/
theorem exists_rkhs_forall_apply_eq_iff
    (hH : ∀ s t : Iic T, RKHS.kernel H s t 1 = min (s : ℝ≥0) (t : ℝ≥0)) :
    (∃ f : H, ∀ t : Iic T, f t = h t) ↔
      h 0 = 0 ∧ AbsolutelyContinuousOnInterval (fun r : ℝ ↦ h r.toNNReal) 0 T ∧
        MemLp (fun s : ℝ≥0 ↦ deriv (fun r : ℝ ↦ h r.toNNReal) s) 2 (timeMeasure T) := by
  rw [← exists_isCameronMartinShift_iff]
  have hK := kernel_eq_kernel_cameronMartinSpace hH
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨_, isCameronMartinShift_velocity_equiv hK hf⟩, fun ⟨u, hh⟩ ↦
    ⟨(RKHS.equiv hK).symm ((CameronMartinSpace.velocity T).symm (hh.memLp.toLp u)), fun t ↦ ?_⟩⟩
  rw [← CameronMartinSpace.velocity_symm_toLp_apply hh t, ← RKHS.coe_equiv hK,
    LinearIsometryEquiv.apply_symm_apply]

/-- In a reproducing kernel Hilbert space with kernel `min s t`, the squared norm of a function `h`
is `∫₀ᵀ (h')²`. -/
theorem norm_sq_eq_integral_deriv_sq
    (hH : ∀ s t : Iic T, RKHS.kernel H s t 1 = min (s : ℝ≥0) (t : ℝ≥0))
    (hf : ∀ t : Iic T, f t = h t) :
    ‖f‖ ^ 2 = ∫ r in (0 : ℝ)..T, deriv (fun r : ℝ ↦ h r.toNNReal) r ^ 2 := by
  obtain ⟨h0, hac, hL⟩ := (exists_rkhs_forall_apply_eq_iff hH).1 ⟨f, hf⟩
  have hh := isCameronMartinShift_deriv h0 hac hL
  rw [← real_inner_self_eq_norm_sq, hh.inner_eq_integral hh hH hf hf,
    ← integral_coe_timeMeasure T fun r ↦ deriv (fun r : ℝ ↦ h r.toNNReal) r ^ 2]
  simp only [sq]

end Kernel

end TauCeti.Probability

/-! ### The isonormal coordinate -/

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Iic T) ℝ]

/-- **The isonormal coordinate is the Wiener integral.** Let `H` be a reproducing kernel Hilbert
space on `[0, T]` with kernel `min s t`, and let `A : H → L²(P)` be a continuous linear map that
sends the kernel vector at `t` to `B t` for every `t`. If `f` in `H` is a Cameron–Martin shift with
velocity `u`, then `A f` is the Wiener integral `∫₀ᵀ u dB`. -/
theorem apply_eq_wienerIntegral (hB : IsPreBrownianReal B P)
    (hH : ∀ s t : Iic T, RKHS.kernel H s t 1 = min (s : ℝ≥0) (t : ℝ≥0))
    {A : H →L[ℝ] Lp ℝ 2 P} (hA : ∀ t : Iic T, A (RKHS.kerFun H t 1) = hB.toL2 t)
    {h u : ℝ≥0 → ℝ} (hh : IsCameronMartinShift T h u) {f : H} (hf : ∀ t : Iic T, f t = h t) :
    A f = hB.wienerIntegral T (hh.memLp.toLp u) := by
  have hK := kernel_eq_kernel_cameronMartinSpace hH
  set e := (RKHS.equiv hK).trans (CameronMartinSpace.velocity T) with he
  have hL := hB.eq_wienerIntegral T
    (A ∘L e.symm.toContinuousLinearEquiv.toContinuousLinearMap) fun t ht ↦ by
      rw [← hA ⟨t, ht⟩, ← CameronMartinSpace.velocity_kerFun ⟨t, ht⟩, ← RKHS.equiv_kerFun hK]
      simp [he]
  have hu : e f = hh.memLp.toLp u :=
    Lp.ext (((isCameronMartinShift_velocity_equiv hK hf).ae_eq hh).trans
      hh.memLp.coeFn_toLp.symm)
  rw [← hu]
  simpa using congrArg (fun L ↦ L (e f)) hL

/-- **The isonormal coordinate exists.** For a reproducing kernel Hilbert space `H` on `[0, T]` with
kernel `min s t`, there is a linear isometry `A : H → L²(P)` that is an isonormal Gaussian process
on `H` and sends the kernel vector at `t` to `B t` for every `t`. -/
theorem exists_linearIsometry_kerFun_eq_toL2 (hB : IsPreBrownianReal B P)
    (hH : ∀ s t : Iic T, RKHS.kernel H s t 1 = min (s : ℝ≥0) (t : ℝ≥0)) :
    ∃ A : H →ₗᵢ[ℝ] Lp ℝ 2 P, TauCeti.IsIsonormal (fun f ↦ ⇑(A f)) P ∧
      ∀ t : Iic T, A (RKHS.kerFun H t 1) = hB.toL2 t := by
  let e := ((RKHS.equiv (kernel_eq_kernel_cameronMartinSpace hH)).trans
    (CameronMartinSpace.velocity T)).toLinearIsometry
  refine ⟨(hB.wienerIntegral T).comp e, (hB.isIsonormal_wienerIntegral T).comp_linearIsometry e,
    fun t ↦ ?_⟩
  simp [e, RKHS.equiv_kerFun, wienerIntegral_indicatorConstLp_Iic,
    min_eq_left (mem_Iic.1 t.property)]

end ProbabilityTheory.IsPreBrownianReal
