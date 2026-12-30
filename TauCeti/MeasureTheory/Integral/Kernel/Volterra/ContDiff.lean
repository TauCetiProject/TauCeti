/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.Volterra.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Uncurry
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Smooth Volterra kernels

Let `D = {(t, s) | 0 ≤ s ≤ t ≤ T}` be the triangle on which a Volterra kernel lives. This file
shows that the operations on Volterra kernels preserve smoothness on `D`, up to its boundary.

The Volterra product `∫ₛᵗ A(t, v) B(v, s) dv` of two kernels of class `Cⁿ` on `D` is of class `Cⁿ`
on `D`, because the substitution `v = s + θ (t - s)` turns it into `t - s` times an integral over
the fixed interval `[0, 1]`.

The resolvent kernel `R` of a kernel `K` of class `Cⁿ` on `D` is of class `Cⁿ` on `D`. In the
interior of `D` the two resolvent equations `R = K + K ⋆ R` and `R = K + R ⋆ K` give

`∂ₜ R(t, s) = ∂ₜ K(t, s) + K(t, t) R(t, s) + ∫ₛᵗ ∂ₜ K(t, v) R(v, s) dv`,
`∂ₛ R(t, s) = ∂ₛ K(t, s) - R(t, s) K(s, s) + ∫ₛᵗ R(t, v) ∂ₛ K(v, s) dv`,

where the right sides contain no derivative of `R`, so smoothness follows by induction on the
order. As `D` is compact, the derivatives of `R` up to order `n` are bounded on `D`. Such bounds,
uniform in both variables, are what error estimates for numerical methods for the Volterra
equation need, since the error is expressed through `R`.

## Main results

* `TauCeti.hasDerivAt_integral_volterra_mul`: Leibniz's rule for `t ↦ ∫ₐᵗ K(t, s) y(s) ds`.
* `ContDiffOn.integral_volterra_mul_volterra`: the Volterra product of `Cⁿ` kernels is `Cⁿ`.
* `ContDiffOn.of_volterra_resolvent_eq`: the resolvent kernel of a `Cⁿ` kernel is `Cⁿ`.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Theorem 2.1.2, p. 56, with the resolvent
  equations (2.1.9), p. 55.
-/

public section

open Set MeasureTheory
open scoped Topology

namespace TauCeti

variable {T : ℝ} {K : ℝ → ℝ → ℝ}

/-- **Leibniz's rule for a Volterra integral.** Let `K` and `d` be continuous on the triangle
`0 ≤ s ≤ t ≤ T`, and let `0 ≤ a < t < T`. If `v ↦ K v s` has derivative `d (v, s)` for
`a < s < v < T` and `y` is continuous on `[a, T]`, then `r ↦ ∫ₐʳ K(r, s) y(s) ds` has derivative
`K(t, t) y(t) + ∫ₐᵗ d(t, s) y(s) ds` at `t`. -/
theorem hasDerivAt_integral_volterra_mul {d : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {a t : ℝ}
    (hD : ∀ s > a, ∀ v ∈ Ioo s T, HasDerivAt (fun r ↦ K r s) (d (v, s)) v)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hd : ContinuousOn d (volterraTriangle T)) (ha : 0 ≤ a) (hy : ContinuousOn y (Icc a T))
    (ht : t ∈ Ioo a T) :
    HasDerivAt (fun r ↦ ∫ s in a..r, K r s * y s) (K t t * y t + ∫ s in a..t, d (t, s) * y s)
      t := by
  -- Translate the triangle with vertex `(a, a)` to the one with vertex `(0, 0)`.
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (a + p.1, a + p.2)) (volterraTriangle (T - a))
      (volterraTriangle T) := fun p hp ↦ by
    simp only [mem_volterraTriangle] at hp ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have hmy : MapsTo (fun s ↦ a + s) (Icc 0 (T - a)) (Icc a T) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK' : ContinuousOn (Function.uncurry fun r s ↦ K (a + r) (a + s))
      (volterraTriangle (T - a)) := hK.comp (by fun_prop) hmaps
  have hd' : ContinuousOn (fun p : ℝ × ℝ ↦ d (a + p.1, a + p.2)) (volterraTriangle (T - a)) :=
    hd.comp (by fun_prop) hmaps
  have hy' : ContinuousOn (fun s ↦ y (a + s)) (Icc 0 (T - a)) := hy.comp (by fun_prop) hmy
  set q : ℝ → ℝ := fun v ↦ K (a + v) (a + v) * y (a + v) +
    ∫ s in (0 : ℝ)..v, d (a + v, a + s) * y (a + s)
  have hq : ContinuousOn q (Icc 0 (T - a)) := by
    refine ContinuousOn.add (ContinuousOn.mul ?_ hy') ?_
    · exact hK'.comp (f := fun v : ℝ ↦ (v, v)) (by fun_prop) fun v hv ↦
        mem_volterraTriangle.2 ⟨hv.1, le_rfl, hv.2⟩
    · exact contDiffOn_zero.1 (ContDiffOn.integral_volterra_mul (m := 0)
        (K := fun v s ↦ d (a + v, a + s)) (contDiffOn_zero.2 hd') (contDiffOn_zero.2 hy'))
  have hprim (r : ℝ) (hr : r ∈ Icc a T) :
      ∫ s in a..r, K r s * y s = ∫ v in (0 : ℝ)..(r - a), q v := by
    have h := integral_volterra_eq_primitive (T := T - a) (K := fun r s ↦ K (a + r) (a + s))
      (d := fun p ↦ d (a + p.1, a + p.2)) (y := fun s ↦ y (a + s)) (t := r - a)
      (fun s hs v hv ↦ (hD (a + s) (by linarith) (a + v)
        ⟨by linarith [hv.1], by linarith [hv.2]⟩).comp_const_add a v) hK' hd' hy'
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [← h]
    simp only [add_sub_cancel]
    rw [intervalIntegral.integral_comp_add_left (fun s ↦ K r s * y s)]
    simp
  have hta : t - a ∈ Ioo 0 (T - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnhds := Icc_mem_nhds hta.1 hta.2
  have hF : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, q v) (q (t - a)) (t - a) :=
    intervalIntegral.integral_hasDerivAt_right
      ((hq.mono (Icc_subset_Icc_right hta.2.le)).intervalIntegrable_of_Icc hta.1.le)
      (hq.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo _ hta)
      (hq.continuousAt hnhds)
  have h := (hF.comp_sub_const t a).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hprim)
  refine h.congr_deriv ?_
  simp only [q, add_sub_cancel]
  rw [intervalIntegral.integral_comp_add_left (fun s ↦ d (t, s) * y s)]
  simp

/-- On an empty or one-point Volterra triangle every function is smooth. -/
private theorem contDiffOn_volterraTriangle_of_nonpos {F : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hT : T ≤ 0) : ContDiffOn ℝ n F (volterraTriangle T) := by
  rintro ⟨t, s⟩ hp
  refine contDiffWithinAt_singleton.mono fun q hq ↦ ?_
  simp only [mem_volterraTriangle] at hp hq
  exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)

/-- **The Volterra product of smooth kernels.** If `A` and `B` are of class `Cⁿ` on the triangle
`0 ≤ s ≤ t ≤ T`, then so is `(t, s) ↦ ∫ₛᵗ A(t, v) B(v, s) dv`. -/
theorem _root_.ContDiffOn.integral_volterra_mul_volterra {n : ℕ∞} {A B : ℝ → ℝ → ℝ}
    (hA : ContDiffOn ℝ n (Function.uncurry A) (volterraTriangle T))
    (hB : ContDiffOn ℝ n (Function.uncurry B) (volterraTriangle T)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ v in p.2..p.1, A p.1 v * B v p.2) (volterraTriangle T) := by
  rcases le_or_gt T 0 with hT | hT
  · exact contDiffOn_volterraTriangle_of_nonpos hT
  have hD := uniqueDiffOn_volterraTriangle hT.ne'
  -- Rescale `[s, t]` to `[0, 1]`.
  have hmem (q : (ℝ × ℝ) × ℝ) (hq : q ∈ volterraTriangle T ×ˢ Icc (0 : ℝ) 1) :
      (q.1.1, q.1.2 + q.2 * (q.1.1 - q.1.2)) ∈ volterraTriangle T ∧
        (q.1.2 + q.2 * (q.1.1 - q.1.2), q.1.2) ∈ volterraTriangle T := by
    obtain ⟨h0, hst, htT⟩ := mem_volterraTriangle.1 hq.1
    have h1 := mul_nonneg hq.2.1 (sub_nonneg.2 hst)
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 hst) hq.2.2
    simp only [mem_volterraTriangle]
    exact ⟨⟨by linarith, by linarith, htT⟩, h0, by linarith, by linarith⟩
  have hF : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 - q.1.2) *
      (A q.1.1 (q.1.2 + q.2 * (q.1.1 - q.1.2)) * B (q.1.2 + q.2 * (q.1.1 - q.1.2)) q.1.2))
      (volterraTriangle T ×ˢ Icc (0 : ℝ) 1) := by
    refine (by fun_prop : ContDiff ℝ n fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 - q.1.2).contDiffOn.mul
      (ContDiffOn.mul ?_ ?_)
    · exact hA.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2 * (q.1.1 - q.1.2)))
        (by fun_prop) fun q hq ↦ (hmem q hq).1
    · exact hB.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2 + q.2 * (q.1.1 - q.1.2), q.1.2))
        (by fun_prop) fun q hq ↦ (hmem q hq).2
  refine ((convex_volterraTriangle T).contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (g := fun _ ↦ (1 : ℝ)) (integrable_const 1)
    continuous_subtypeVal hD (hD.prod (uniqueDiffOn_Icc zero_lt_one)) hF
    fun p hp τ ↦ ⟨hp, τ.property⟩).congr fun p _ ↦ ?_
  simp only [one_smul]
  rw [integral_const_mul]
  exact intervalIntegral_eq_smul_integral_unitInterval (fun v ↦ A p.1 v * B v p.2) p.2 p.1

/-- One step of the induction for `ContDiffOn.of_volterra_resolvent_eq`: if `K` is `Cⁿ⁺¹` and its
resolvent kernel `R` is `Cⁿ`, then the partial derivative of `R` in the first variable exists in
the open triangle and extends to a `Cⁿ` function on the closed one. -/
private theorem exists_contDiffOn_hasDerivAt_of_volterra_resolvent_eq (hT : 0 < T) {n : ℕ}
    {R : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ (n + 1) (Function.uncurry K) (volterraTriangle T))
    (hR : ContDiffOn ℝ n (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T,
      R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2) :
    ∃ D : ℝ → ℝ → ℝ, ContDiffOn ℝ n (Function.uncurry D) (volterraTriangle T) ∧
      ∀ s > 0, ∀ t ∈ Ioo s T, HasDerivAt (R · s) (D t s) t := by
  obtain ⟨K', hK', hKd⟩ := ((contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (uniqueDiffOn_volterraTriangle hT.ne')).1 hK).2
  let d (t s : ℝ) := K' (t, s) (1, 0)
  have hd : ContDiffOn ℝ n (Function.uncurry d) (volterraTriangle T) :=
    hK'.clm_apply contDiffOn_const
  have hKt (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : t ∈ Ioo s T) : HasDerivAt (K · s) (d t s) t := by
    simpa only [Function.comp_def, Function.uncurry_def] using
      (hKd (t, s) (mem_volterraTriangle.2 ⟨hs.le, ht.1.le, ht.2.le⟩)).comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun _ hr ↦
          mem_volterraTriangle.2 ⟨hs.le, hr.1, hr.2⟩)
  have hKn : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T) := hK.of_le le_self_add
  have hdiag : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ K p.1 p.1) (volterraTriangle T) :=
    hKn.comp (f := fun p : ℝ × ℝ ↦ (p.1, p.1)) (by fun_prop)
      fun p hp ↦ by
        obtain ⟨h0, hst, htT⟩ := mem_volterraTriangle.1 hp
        exact mem_volterraTriangle.2 ⟨h0.trans hst, le_rfl, htT⟩
  refine ⟨fun t s ↦ d t s + (K t t * R t s + ∫ v in s..t, d t v * R v s),
    hd.add ((hdiag.mul hR).add (hd.integral_volterra_mul_volterra (n := n) hR)),
    fun s hs t ht ↦ ?_⟩
  have hRs : ContinuousOn (R · s) (Icc s T) :=
    hR.continuousOn.comp (f := fun v : ℝ ↦ (v, s)) (by fun_prop) fun v hv ↦
      mem_volterraTriangle.2 ⟨hs.le, hv.1, hv.2⟩
  exact ((hKt s hs t ht).add (hasDerivAt_integral_volterra_mul (d := Function.uncurry d)
    (fun σ hσ ↦ hKt σ (hs.trans hσ)) hKn.continuousOn hd.continuousOn hs.le hRs
      ht)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
      hRK (r, s) (mem_volterraTriangle.2 ⟨hs.le, hr.1, hr.2⟩))

/-- **Smoothness of the resolvent kernel.** Let `K` be of class `Cⁿ` on the triangle
`0 ≤ s ≤ t ≤ T`, and let `R` be continuous there and satisfy the resolvent equation
`R(t, s) = K(t, s) + ∫ₛᵗ K(t, v) R(v, s) dv`. Then `R` is of class `Cⁿ` on the triangle. -/
theorem _root_.ContDiffOn.of_volterra_resolvent_eq {n : ℕ∞} {R : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T,
      R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2) :
    ContDiffOn ℝ n (Function.uncurry R) (volterraTriangle T) := by
  rcases le_or_gt T 0 with hT | hT
  · exact contDiffOn_volterraTriangle_of_nonpos hT
  rw [contDiffOn_iff_forall_nat_le]
  intro m hm
  replace hK : ContDiffOn ℝ m (Function.uncurry K) (volterraTriangle T) :=
    hK.of_le (by exact_mod_cast hm)
  clear hm
  induction m with
  | zero => exact contDiffOn_zero.2 hR
  | succ m ih =>
    have hRm := ih (hK.of_le (by exact_mod_cast Nat.le_succ m))
    rw [Nat.cast_succ] at hK ⊢
    obtain ⟨D₁, hD₁, hRt⟩ := exists_contDiffOn_hasDerivAt_of_volterra_resolvent_eq hT hK hRm hRK
    -- The reflection `(t, s) ↦ (T - s, T - t)` of the triangle exchanges the two variables and
    -- the two resolvent equations, so the partial derivative in `s` is the first case again.
    have hrefl : MapsTo (fun p : ℝ × ℝ ↦ (T - p.2, T - p.1)) (volterraTriangle T)
        (volterraTriangle T) := fun p hp ↦ by
      simp only [mem_volterraTriangle] at hp ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    have hsmooth {k : ℕ∞} {F : ℝ → ℝ → ℝ}
        (hF : ContDiffOn ℝ k (Function.uncurry F) (volterraTriangle T)) :
        ContDiffOn ℝ k (Function.uncurry fun t s ↦ F (T - s) (T - t)) (volterraTriangle T) :=
      hF.comp (f := fun p : ℝ × ℝ ↦ (T - p.2, T - p.1)) (by fun_prop) hrefl
    obtain ⟨D₂, hD₂, hRs⟩ := exists_contDiffOn_hasDerivAt_of_volterra_resolvent_eq hT
      (K := fun t s ↦ K (T - s) (T - t)) (R := fun t s ↦ R (T - s) (T - t))
      (hsmooth (k := m + 1) hK) (hsmooth hRm) fun p hp ↦ by
        rw [volterra_resolvent_eq_integral_mul hK.continuousOn hR hRK (hrefl hp),
          ← intervalIntegral.integral_comp_sub_left
            (fun v ↦ R (T - p.2) v * K v (T - p.1)) T]
        simp only [mul_comm]
    refine (convex_volterraTriangle T).contDiffOn_uncurry_succ_of_hasDerivAt_of_hasFDerivAt
      (n := m) (interior_volterraTriangle_nonempty hT) hR (g' := D₁)
      (Dg := fun t s ↦ ContinuousLinearMap.toSpanSingleton ℝ (-D₂ (T - s) (T - t)))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) hD₁
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).contDiff.comp_contDiffOn (hsmooth hD₂).neg)
    all_goals obtain ⟨h0, hst, htT⟩ := mem_interior_volterraTriangle.1 hp
    · exact hRt p.2 h0 p.1 ⟨hst, htT⟩
    · have h := (hRs (T - p.1) (by linarith) (T - p.2)
        ⟨by linarith, by linarith⟩).comp_const_sub T p.2
      simpa only [sub_sub_cancel] using h.hasFDerivAt

end TauCeti
