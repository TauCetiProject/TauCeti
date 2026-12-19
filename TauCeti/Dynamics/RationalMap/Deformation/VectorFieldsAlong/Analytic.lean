/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Dynamics.RationalMap.Deformation.VectorFieldsAlong.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Holomorphic vector fields along a rational map, as functions

The space `T_f = {N / Q² : deg N ≤ 2 d}` of holomorphic vector fields along a rational function
`f = P / Q` (`RatFunc.vectorFieldsAlong`) is defined algebraically. This file connects it with the
analytic objects it describes.

* **Families.** If `P_t` and `Q_t` are polynomials of degree at most `d = deg f` whose
  coefficients are differentiable in `t`, with `P_{t₀} = P` and `Q_{t₀} = Q`, then
  `t ↦ P_t(z) / Q_t(z)` has derivative `W(z)` at `t₀` for an element `W ∈ T_f`, namely
  `W = (P' Q - P Q') / Q²`, where `P'` and `Q'` are the polynomials whose coefficients are the
  derivatives at `t₀` of those of `P_t` and `Q_t`; and every element of `T_f` is the derivative
  at `t = 0` of a family `(P + t a) / (Q + t b)` with `deg a ≤ d` and `deg b ≤ d`.
* **Characterization.** Over `ℂ`, a function `w` holomorphic on `ℂ ∖ f⁻¹(∞)` is the restriction
  of an element of `T_f` if and only if `w = O(f²)` near each pole of `f` in `ℂ`, and, near `∞`,
  `w = O(1)` when `f(∞) ≠ ∞` (that is, `deg P ≤ deg Q`) and `w = O(f²)` when `f(∞) = ∞`. These
  are the conditions for `z ↦ w(z) ∂/∂ζ` at `ζ = f(z)` to be a holomorphic section of the
  pullback by `f` of the tangent bundle of the Riemann sphere, read in the chart `1 / ζ` at `∞` of
  the target.

The characterization is how holomorphy of a vector field along `f` is recognized: given such a
`w`, the function `Q² w` has removable singularities at the poles of `f` and grows at most like
`|z| ^ (2 d)`, so it is a polynomial of degree at most `2 d` by Liouville's theorem
(`Differentiable.exists_eq_polynomial_eval_of_isBigO_pow`).

## Main results

* `RatFunc.exists_mem_vectorFieldsAlong_forall_hasDerivAt`: the derivative of a family of rational
  functions of degree at most `d` is an element of `T_f`.
* `RatFunc.exists_forall_hasDerivAt_of_mem_vectorFieldsAlong`: every element of `T_f` is such a
  derivative.
* `RatFunc.exists_mem_vectorFieldsAlong_eq_eval_iff`: the characterization of the functions on
  `ℂ ∖ f⁻¹(∞)` that are restrictions of elements of `T_f`.

## References

* C. T. McMullen, *Riemann Surfaces, Dynamics and Geometry*, course notes, Harvard University,
  §5.10.
-/

public section

open Filter Polynomial Set Topology
open Asymptotics Bornology

namespace RatFunc

section Families

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Where `Q` does not vanish, the fraction `N / Q²` evaluates to `N(z) / Q(z)²`. -/
private theorem eval_algebraMap_div_sq {N Q : 𝕜[X]} {z : 𝕜} (hz : Q.eval z ≠ 0) :
    (algebraMap 𝕜[X] (RatFunc 𝕜) N / algebraMap 𝕜[X] (RatFunc 𝕜) (Q ^ 2)).eval (RingHom.id 𝕜) z =
      N.eval z / Q.eval z ^ 2 := by
  rw [RingHom.eval_algebraMap_div_algebraMap _ (by simpa [eval₂_id] using hz)]
  simp [eval₂_id]

/-- **Families of rational maps.** Let `p s` and `q s` be polynomials of degree at most
`d = max (deg (p t)) (deg (q t))` for `s` near `t`, whose coefficients have derivatives at `t`
given by the coefficients of `p'` and `q'`, with `p t` and `q t` coprime and `q t ≠ 0`. Then the
derivative at `t` of `s ↦ (p s)(z) / (q s)(z)` is the value at `z` of an element of `T_f` for
`f = p t / q t`, namely of `(p' (q t) - (p t) q') / (q t)²`. -/
theorem exists_mem_vectorFieldsAlong_forall_hasDerivAt {p q : 𝕜 → 𝕜[X]} {p' q' : 𝕜[X]} {t : 𝕜}
    (hpq : IsCoprime (p t) (q t)) (hq₀ : q t ≠ 0)
    (hpd : ∀ᶠ s in 𝓝 t, (p s).natDegree ≤ max (p t).natDegree (q t).natDegree)
    (hqd : ∀ᶠ s in 𝓝 t, (q s).natDegree ≤ max (p t).natDegree (q t).natDegree)
    (hp : ∀ i, HasDerivAt (fun s ↦ (p s).coeff i) (p'.coeff i) t)
    (hq : ∀ i, HasDerivAt (fun s ↦ (q s).coeff i) (q'.coeff i) t) :
    ∃ W ∈ (algebraMap 𝕜[X] (RatFunc 𝕜) (p t) /
        algebraMap 𝕜[X] (RatFunc 𝕜) (q t)).vectorFieldsAlong,
      ∀ z, (q t).eval z ≠ 0 →
        HasDerivAt (fun s ↦ (p s).eval z / (q s).eval z) (W.eval (RingHom.id 𝕜) z) t := by
  refine ⟨_, (mem_vectorFieldsAlong_div_iff_exists_mul_sub_mul hpq hq₀).2
    ⟨p', q', natDegree_le_of_hasDerivAt_coeff hpd hp, natDegree_le_of_hasDerivAt_coeff hqd hq,
      rfl⟩, fun z hz ↦ ?_⟩
  rw [eval_algebraMap_div_sq hz]
  convert (hasDerivAt_eval_of_hasDerivAt_coeff hpd hp z).div
    (hasDerivAt_eval_of_hasDerivAt_coeff hqd hq z) hz using 1
  simp

/-- **Every vector field along `f` is the derivative of a family.** For `f = P / Q` with `P` and
`Q` coprime and `Q ≠ 0`, every `W ∈ T_f` is the derivative at `t = 0` of the family
`(P + t a) / (Q + t b)` for some `a` and `b` of degree at most `max (deg P) (deg Q)`. -/
theorem exists_forall_hasDerivAt_of_mem_vectorFieldsAlong {P Q : 𝕜[X]} (hPQ : IsCoprime P Q)
    (hQ : Q ≠ 0) {W : RatFunc 𝕜}
    (hW : W ∈ (algebraMap 𝕜[X] (RatFunc 𝕜) P / algebraMap 𝕜[X] (RatFunc 𝕜) Q).vectorFieldsAlong) :
    ∃ a b : 𝕜[X], a.natDegree ≤ max P.natDegree Q.natDegree ∧
      b.natDegree ≤ max P.natDegree Q.natDegree ∧ ∀ z, Q.eval z ≠ 0 →
        HasDerivAt (fun t ↦ (P + Polynomial.C t * a).eval z / (Q + Polynomial.C t * b).eval z)
          (W.eval (RingHom.id 𝕜) z) 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_vectorFieldsAlong_div_iff_exists_mul_sub_mul hPQ hQ).1 hW
  refine ⟨a, b, ha, hb, fun z hz ↦ ?_⟩
  have hline (R S : 𝕜[X]) :
      HasDerivAt (fun t : 𝕜 ↦ (R + Polynomial.C t * S).eval z) (S.eval z) 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (S.eval z)).const_add (R.eval z)
  rw [eval_algebraMap_div_sq hz]
  convert (hline P a).div (hline Q b) (by simpa using hz) using 1
  simp

end Families

section Characterization

variable {P Q : ℂ[X]}

/-- The restriction of an element `N / Q²` of `T_f` satisfies the growth conditions. -/
private theorem isBigO_of_eqOn_div {N : ℂ[X]} (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hN : N.natDegree ≤ 2 * max P.natDegree Q.natDegree) {w : ℂ → ℂ}
    (hw : ∀ z, Q.eval z ≠ 0 → w z = N.eval z / Q.eval z ^ 2) :
    (∀ z₀, Q.eval z₀ = 0 → w =O[𝓝[≠] z₀] fun z ↦ (P.eval z / Q.eval z) ^ 2) ∧
      (P.natDegree ≤ Q.natDegree → w =O[cobounded ℂ] fun _ ↦ (1 : ℂ)) ∧
      (Q.natDegree < P.natDegree → w =O[cobounded ℂ] fun z ↦ (P.eval z / Q.eval z) ^ 2) := by
  -- Where `P` and `Q` do not vanish, `w = (N / P²) (P / Q)²`.
  have hsplit (z : ℂ) (hPz : P.eval z ≠ 0) (hQz : Q.eval z ≠ 0) :
      w z = N.eval z / P.eval z ^ 2 * (P.eval z / Q.eval z) ^ 2 := by
    rw [hw z hQz]
    field_simp
  refine ⟨fun z₀ hz₀ ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Near a pole, `P` does not vanish, and `N / P²` is continuous.
    have hP₀ : P.eval z₀ ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hPQ
      have := congrArg (Polynomial.eval z₀) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hz₀, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact right_ne_zero_of_mul_eq_one this
    have hcont : ContinuousAt (fun z ↦ N.eval z / P.eval z ^ 2) z₀ :=
      N.continuous.continuousAt.div (P.continuous.pow 2).continuousAt (pow_ne_zero 2 hP₀)
    refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ |>.mul
      (isBigO_refl (fun z ↦ (P.eval z / Q.eval z) ^ 2) _)).congr' ?_
      (Eventually.of_forall fun z ↦ one_mul _)
    filter_upwards [(eventually_eval_ne_zero_codiscrete hQ).filter_mono (nhdsNE_le_codiscrete z₀),
      nhdsWithin_le_nhds (P.continuous.continuousAt.eventually_ne hP₀)] with z hQz hPz
    exact (hsplit z hPz hQz).symm
  · -- If `deg P ≤ deg Q`, then `deg N ≤ 2 deg Q = deg Q²`, so `N / Q²` is bounded.
    have hNQ : N.degree ≤ (Q ^ 2).degree := by
      rw [degree_eq_natDegree (pow_ne_zero 2 hQ), natDegree_pow, ← max_eq_right h]
      exact degree_le_of_natDegree_le hN
    refine ((div_isBoundedUnder_of_isBigO (isBigO_cobounded_of_degree_le hNQ)).isBigO_one ℂ).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [(eventually_eval_ne_zero_cofinite hQ).filter_mono (Bornology.le_cofinite _)]
      with z hQz
    simp [hw z hQz]
  · -- If `deg Q < deg P`, then `deg N ≤ 2 deg P = deg P²`, so `N / P²` is bounded, and
    -- `w = (N / P²) (P / Q)²`.
    have hP : P ≠ 0 := ne_zero_of_natDegree_gt h
    have hNP : N.degree ≤ (P ^ 2).degree := by
      rw [degree_eq_natDegree (pow_ne_zero 2 hP), natDegree_pow, ← max_eq_left h.le]
      exact degree_le_of_natDegree_le hN
    refine (((div_isBoundedUnder_of_isBigO (isBigO_cobounded_of_degree_le hNP)).isBigO_one ℂ).mul
      (isBigO_refl (fun z ↦ (P.eval z / Q.eval z) ^ 2) _)).congr' ?_
      (Eventually.of_forall fun z ↦ one_mul _)
    filter_upwards [(eventually_eval_ne_zero_cofinite hQ).filter_mono (Bornology.le_cofinite _),
      (eventually_eval_ne_zero_cofinite hP).filter_mono (Bornology.le_cofinite _)] with z hQz hPz
    simp only [eval_pow]
    exact (hsplit z hPz hQz).symm

/-- **Removable singularities at the zeros of a polynomial.** A function holomorphic where `Q`
does not vanish, and bounded near each zero of `Q`, agrees there with an entire function. -/
private theorem exists_differentiable_eq_of_isBigO (hQ : Q ≠ 0) {M : ℂ → ℂ}
    (hMd : DifferentiableOn ℂ M {z | Q.eval z ≠ 0})
    (hMb : ∀ c, Q.eval c = 0 → M =O[𝓝[≠] c] fun _ ↦ (1 : ℂ)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, Q.eval z ≠ 0 → G z = M z := by
  have hopen : IsOpen {z | Q.eval z ≠ 0} := isOpen_ne_fun Q.continuous continuous_const
  -- Fill in the zeros of `Q` by the limits of `M`.
  set G : ℂ → ℂ := fun z ↦ if Q.eval z = 0 then limUnder (𝓝[≠] z) M else M z
  have hGd (z : ℂ) (hz : Q.eval z ≠ 0) : DifferentiableAt ℂ G z :=
    (hMd.differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq <|
      eventually_of_mem (hopen.mem_nhds hz) fun _ hy ↦ ite_eq_right hy
  refine ⟨G, fun c ↦ ?_, fun z hz ↦ ite_eq_right hz⟩
  by_cases hc : Q.eval c = 0
  · have hQne := (eventually_eval_ne_zero_codiscrete hQ).filter_mono (nhdsNE_le_codiscrete c)
    have htend := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
      (hQne.mono fun z hz ↦ hMd.differentiableAt (hopen.mem_nhds hz))
      (((hMb c hc).sub (isBigO_const_one ℂ (M c) _)).isBoundedUnder_le)
    have hcont : ContinuousAt G c := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show G c = _ from ite_eq_left hc]
      exact htend.congr' (hQne.mono fun z hz ↦ (ite_eq_right hz).symm)
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (hQne.mono hGd) hcont).differentiableAt
  · exact hGd c hc

/-- A function holomorphic off the poles of `f` satisfying the growth conditions is
`N / Q²` there, for a polynomial `N` of degree at most `2 d`. -/
private theorem exists_eqOn_div_of_isBigO (hQ : Q ≠ 0) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w {z | Q.eval z ≠ 0})
    (hpole : ∀ z₀, Q.eval z₀ = 0 → w =O[𝓝[≠] z₀] fun z ↦ (P.eval z / Q.eval z) ^ 2)
    (hinf₁ : P.natDegree ≤ Q.natDegree → w =O[cobounded ℂ] fun _ ↦ (1 : ℂ))
    (hinf₂ : Q.natDegree < P.natDegree → w =O[cobounded ℂ] fun z ↦ (P.eval z / Q.eval z) ^ 2) :
    ∃ N : ℂ[X], N.natDegree ≤ 2 * max P.natDegree Q.natDegree ∧
      ∀ z, Q.eval z ≠ 0 → w z = N.eval z / Q.eval z ^ 2 := by
  -- Near a zero of `Q`, `Q² w = O(Q² (P / Q)²) = O(P²)` is bounded, so `Q² w` extends to an
  -- entire function `G`.
  obtain ⟨G, hGd, hGM⟩ := exists_differentiable_eq_of_isBigO (M := fun z ↦ Q.eval z ^ 2 * w z) hQ
    ((Q.differentiable.pow 2).differentiableOn.mul hw) fun c hc ↦ by
      refine ((isBigO_refl (fun z ↦ Q.eval z ^ 2) _).mul (hpole c hc)).trans ?_
      refine ((P.continuous.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        |>.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
      filter_upwards [(eventually_eval_ne_zero_codiscrete hQ).filter_mono (nhdsNE_le_codiscrete c)]
        with z hz
      simp only [Pi.pow_apply]
      field_simp
  -- `G` grows at most like `|z| ^ (2 d)`, so it is a polynomial of degree at most `2 d`.
  have hGO : G =O[cobounded ℂ] (· ^ (2 * max P.natDegree Q.natDegree)) := by
    refine IsBigO.congr' ?_
      (((eventually_eval_ne_zero_cofinite hQ).filter_mono (Bornology.le_cofinite _)).mono
        fun z hz ↦ (hGM z hz).symm) EventuallyEq.rfl
    rcases le_or_gt P.natDegree Q.natDegree with h | h
    · rw [max_eq_right h]
      refine ((isBigO_refl (fun z ↦ Q.eval z ^ 2) _).mul (hinf₁ h)).trans ?_
      exact (Q.isBigO_cobounded_pow_natDegree.pow 2).congr (fun z ↦ by simp)
        (fun z ↦ by ring)
    · rw [max_eq_left h.le]
      refine ((isBigO_refl (fun z ↦ Q.eval z ^ 2) _).mul (hinf₂ h)).trans ?_
      refine ((P.isBigO_cobounded_pow_natDegree.pow 2).congr' ?_
        (Eventually.of_forall fun z ↦ by ring))
      filter_upwards [(eventually_eval_ne_zero_cofinite hQ).filter_mono (Bornology.le_cofinite _)]
        with z hz
      field_simp
  obtain ⟨N, hN, hGN⟩ := hGd.exists_eq_polynomial_eval_of_isBigO_pow hGO
  refine ⟨N, hN, fun z hz ↦ ?_⟩
  rw [← congrFun hGN z, hGM z hz]
  field_simp

/-- **Characterization of the holomorphic vector fields along `f`.** Let `f = P / Q` with `P` and
`Q` coprime and `Q ≠ 0`. A function `w` holomorphic on `ℂ ∖ f⁻¹(∞) = {z | Q(z) ≠ 0}` is the
restriction of an element of `T_f` if and only if `w = O(f²)` near each pole of `f` in `ℂ`, and,
near `∞`, `w = O(1)` when `deg P ≤ deg Q` (that is, `f(∞) ≠ ∞`) and `w = O(f²)` when
`deg Q < deg P` (that is, `f(∞) = ∞`). -/
theorem exists_mem_vectorFieldsAlong_eq_eval_iff (hPQ : IsCoprime P Q) (hQ : Q ≠ 0) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w {z | Q.eval z ≠ 0}) :
    (∃ W ∈ (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).vectorFieldsAlong,
        ∀ z, Q.eval z ≠ 0 → w z = W.eval (RingHom.id ℂ) z) ↔
      (∀ z₀, Q.eval z₀ = 0 → w =O[𝓝[≠] z₀] fun z ↦ (P.eval z / Q.eval z) ^ 2) ∧
        (P.natDegree ≤ Q.natDegree → w =O[cobounded ℂ] fun _ ↦ (1 : ℂ)) ∧
        (Q.natDegree < P.natDegree → w =O[cobounded ℂ] fun z ↦ (P.eval z / Q.eval z) ^ 2) := by
  simp_rw [mem_vectorFieldsAlong_div_iff hPQ hQ]
  constructor
  · rintro ⟨_, ⟨N, hN, rfl⟩, hwW⟩
    exact isBigO_of_eqOn_div hPQ hQ hN fun z hz ↦ (hwW z hz).trans (eval_algebraMap_div_sq hz)
  · rintro ⟨hpole, hinf₁, hinf₂⟩
    obtain ⟨N, hN, hwN⟩ := exists_eqOn_div_of_isBigO hQ hw hpole hinf₁ hinf₂
    exact ⟨_, ⟨N, hN, rfl⟩, fun z hz ↦ (hwN z hz).trans (eval_algebraMap_div_sq hz).symm⟩

end Characterization

end RatFunc
