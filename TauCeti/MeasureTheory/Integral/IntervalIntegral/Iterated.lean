/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Data.List.Shuffle
public import TauCeti.Topology.Order.ProjIcc

/-!
# Iterated integrals on an interval and the shuffle product

Fix an alphabet `ι` and, for each letter `c`, a kernel `κ c : ℝ → ℝ`. For `a < b`, the
*iterated integral* of a word `w = c₁ c₂ ⋯ c_n` from `a` to `b` is
```text
I_{a,b}(c₁ ⋯ c_n) = ∫_{b > t₁ > t₂ > ⋯ > t_n > a} κ_{c₁}(t₁) κ_{c₂}(t₂) ⋯ κ_{c_n}(t_n) dt,
```
defined recursively by `I_{a,b}([]) = 1` and `I_{a,b}(c :: u) = ∫_a^b κ_c(t) I_{a,t}(u) dt`: the
first letter carries the outermost integral and the largest integration variable. Up to reversing
the word, these are Chen's iterated integrals of the one-forms `κ_c(t) dt` along the segment from
`a` to `b`; Chen puts the first form at the smallest integration variable. With the kernels `1/t`
and `1/(1 - t)` on `(0, 1)` they give the integral representation of multiple zeta values and
multiple polylogarithms.

When the kernels are continuous on an open interval `s` containing `a`, each `b ↦ I_{a,b}(w)` is
continuous on `s`, and `b ↦ I_{a,b}(c :: u)` has derivative `κ_c(b) I_{a,b}(u)` there. The main
result is the *shuffle product formula*: for kernels continuous on `[[a, b]]`,
```text
I_{a,b}(u) · I_{a,b}(v) = ∑_{w ∈ u sh v} I_{a,b}(w),
```
the shuffles counted with multiplicity (`List.shuffles`). Geometrically, the product of two
simplices is cut into simplices, one for each interleaving of the two orders of integration
variables; the proof here instead differentiates both sides in `b` and inducts on the words, after
extending the kernels continuously from `[[a, b]]` to `ℝ`.

A double integral over a product of two segments whose integrand `(t - s) F(s) G(t)` separates
after expanding `t - s` is a determinant of moments:
```text
∫_u^v ∫_{u'}^{v'} (t - s) F(s) G(t) dt ds = (∫ F) (∫ t G) - (∫ s F) (∫ G).
```

## Main definitions

* `TauCeti.iteratedIntegral κ a b w`: the iterated integral `I_{a,b}(w)` of the word `w`.

## Main statements

* `TauCeti.continuousOn_iteratedIntegral`, `TauCeti.hasDerivAt_iteratedIntegral_cons`: regularity
  and the derivative in the upper endpoint, for kernels continuous on an open interval.
* `TauCeti.iteratedIntegral_congr`: the iterated integrals from `a` to `b` only depend on the
  kernels on `[[a, b]]`.
* `TauCeti.iteratedIntegral_nonneg`: nonnegative kernels give nonnegative iterated integrals.
* `TauCeti.iteratedIntegral_mul`: the shuffle product formula.
* `TauCeti.integral_integral_sub_mul_mul`: the double integral of `(t - s) F(s) G(t)` over a
  product of two segments is the determinant of the first two moments of `F` and `G`.

## References

* K.-T. Chen, *Iterated path integrals*, Bull. Amer. Math. Soc. 83 (1977), 831–879, §1.
* R. Ree, *Lie elements and an algebra associated with shuffles*, Ann. of Math. 68 (1958),
  210–220.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {ι : Type*} {κ : ι → ℝ → ℝ} {s : Set ℝ} {a b : ℝ}

/-- The iterated integral `I_{a,b}(w)` of a word `w` for the kernels `κ`, defined by
`I_{a,b}([]) = 1` and `I_{a,b}(c :: u) = ∫_a^b κ_c(t) I_{a,t}(u) dt`. For `a < b` it is the
integral of `κ_{c₁}(t₁) ⋯ κ_{c_n}(t_n)` over the simplex `b > t₁ > ⋯ > t_n > a`; the first letter
carries the largest integration variable. -/
def iteratedIntegral (κ : ι → ℝ → ℝ) (a b : ℝ) : List ι → ℝ
  | [] => 1
  | c :: u => ∫ t in a..b, κ c t * iteratedIntegral κ a t u

@[simp]
theorem iteratedIntegral_nil (κ : ι → ℝ → ℝ) (a b : ℝ) : iteratedIntegral κ a b [] = 1 := by
  simp [iteratedIntegral]

theorem iteratedIntegral_cons (κ : ι → ℝ → ℝ) (a b : ℝ) (c : ι) (u : List ι) :
    iteratedIntegral κ a b (c :: u) = ∫ t in a..b, κ c t * iteratedIntegral κ a t u := by
  simp [iteratedIntegral]

/-- An iterated integral of a nonempty word over a degenerate interval vanishes. -/
@[simp]
theorem iteratedIntegral_self_cons (κ : ι → ℝ → ℝ) (a : ℝ) (c : ι) (u : List ι) :
    iteratedIntegral κ a a (c :: u) = 0 := by
  simp [iteratedIntegral_cons]

theorem iteratedIntegral_singleton (κ : ι → ℝ → ℝ) (a b : ℝ) (c : ι) :
    iteratedIntegral κ a b [c] = ∫ t in a..b, κ c t := by
  simp [iteratedIntegral_cons]

/-- The iterated integrals from `a` to `b` only depend on the values of the kernels on
`[[a, b]]`. -/
theorem iteratedIntegral_congr {κ' : ι → ℝ → ℝ} (h : ∀ c, EqOn (κ c) (κ' c) (uIcc a b))
    (w : List ι) : iteratedIntegral κ a b w = iteratedIntegral κ' a b w := by
  induction w generalizing b with
  | nil => simp
  | cons c u ih =>
    simp only [iteratedIntegral_cons]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [h c ht, ih fun c' ↦ (h c').mono (uIcc_subset_uIcc_left ht)]

/-- Nonnegative kernels give nonnegative iterated integrals over `[a, b]`. -/
theorem iteratedIntegral_nonneg (hab : a ≤ b) (hκ : ∀ c, ∀ t ∈ Icc a b, 0 ≤ κ c t)
    (w : List ι) : 0 ≤ iteratedIntegral κ a b w := by
  induction w generalizing b with
  | nil => simp
  | cons c u ih =>
    rw [iteratedIntegral_cons]
    exact intervalIntegral.integral_nonneg hab fun t ht ↦ mul_nonneg (hκ c t ht)
      (ih ht.1 fun c' t' ht' ↦ hκ c' t' ⟨ht'.1, ht'.2.trans ht.2⟩)

/-- The derivative of `b ↦ I_{a,b}(c :: u)` on `s`, given the continuity of `b ↦ I_{a,b}(u)`. -/
private theorem hasDerivAt_iteratedIntegral_cons_of_continuousOn (hs : IsOpen s)
    (hs' : s.OrdConnected) (hκ : ∀ c, ContinuousOn (κ c) s) (ha : a ∈ s) (hb : b ∈ s) (c : ι)
    {u : List ι} (hu : ContinuousOn (fun b ↦ iteratedIntegral κ a b u) s) :
    HasDerivAt (fun b ↦ iteratedIntegral κ a b (c :: u))
      (κ c b * iteratedIntegral κ a b u) b := by
  have hf := (hκ c).mul hu
  simp only [iteratedIntegral_cons]
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hs'.uIcc_subset ha hb)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hs b hb) (hf.continuousAt (hs.mem_nhds hb))

/-- For kernels continuous on an open interval `s` containing `a`, the iterated integral of a
word is continuous in its upper endpoint on `s`. -/
theorem continuousOn_iteratedIntegral (hs : IsOpen s) (hs' : s.OrdConnected)
    (hκ : ∀ c, ContinuousOn (κ c) s) (ha : a ∈ s) (w : List ι) :
    ContinuousOn (fun b ↦ iteratedIntegral κ a b w) s := by
  induction w with
  | nil => simpa using continuousOn_const
  | cons c u ih =>
    exact fun b hb ↦ (hasDerivAt_iteratedIntegral_cons_of_continuousOn hs hs' hκ ha hb c ih)
      |>.continuousAt.continuousWithinAt

/-- For kernels continuous on an open interval `s` containing `a`, the derivative of
`b ↦ I_{a,b}(c :: u)` at `b ∈ s` is `κ_c(b) I_{a,b}(u)`. -/
theorem hasDerivAt_iteratedIntegral_cons (hs : IsOpen s) (hs' : s.OrdConnected)
    (hκ : ∀ c, ContinuousOn (κ c) s) (ha : a ∈ s) (hb : b ∈ s) (c : ι) (u : List ι) :
    HasDerivAt (fun b ↦ iteratedIntegral κ a b (c :: u))
      (κ c b * iteratedIntegral κ a b u) b :=
  hasDerivAt_iteratedIntegral_cons_of_continuousOn hs hs' hκ ha hb c
    (continuousOn_iteratedIntegral hs hs' hκ ha u)

/-- For continuous kernels, the iterated integral of a word is continuous in its upper
endpoint. -/
private theorem continuous_iteratedIntegral (hκ : ∀ c, Continuous (κ c)) (w : List ι) :
    Continuous fun b ↦ iteratedIntegral κ a b w :=
  continuousOn_univ.1 <| continuousOn_iteratedIntegral isOpen_univ ordConnected_univ
    (fun c ↦ (hκ c).continuousOn) (mem_univ a) w

/-- Prepending a letter `c` to every word of a list `L` and summing the iterated integrals is
integrating `κ_c(t)` against the sum of the iterated integrals of the words of `L`. -/
private theorem sum_map_iteratedIntegral_cons (hκ : ∀ c, Continuous (κ c)) (c : ι)
    (L : List (List ι)) :
    (L.map fun w ↦ iteratedIntegral κ a b (c :: w)).sum =
      ∫ t in a..b, κ c t * (L.map fun w ↦ iteratedIntegral κ a t w).sum := by
  have hcont := continuous_iteratedIntegral (a := a) hκ
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, ih, iteratedIntegral_cons, ← intervalIntegral.integral_add]
    · simp only [List.map_cons, List.sum_cons, mul_add]
    · exact ((hκ c).mul (hcont w)).intervalIntegrable _ _
    · exact ((hκ c).mul (continuous_list_sum L fun w _ ↦ hcont w)).intervalIntegrable _ _

/-- The shuffle product formula for continuous kernels. -/
private theorem iteratedIntegral_mul_of_continuous (hκ : ∀ c, Continuous (κ c)) (u v : List ι) :
    iteratedIntegral κ a b u * iteratedIntegral κ a b v =
      ((List.shuffles u v).map (iteratedIntegral κ a b)).sum := by
  induction u generalizing v b with
  | nil => simp
  | cons x u ih₁ =>
  induction v generalizing b with
  | nil => simp
  | cons y v ih₂ =>
    have hcont := continuous_iteratedIntegral (a := a) hκ
    have hderiv (c : ι) (w : List ι) (t : ℝ) :=
      hasDerivAt_iteratedIntegral_cons isOpen_univ ordConnected_univ (fun c ↦ (hκ c).continuousOn)
        (mem_univ a) (mem_univ t) c w
    have hIx := ((hκ x).mul ((hcont u).mul (hcont (y :: v)))).intervalIntegrable
      (μ := MeasureTheory.volume) a b
    have hIy := ((hκ y).mul ((hcont (x :: u)).mul (hcont v))).intervalIntegrable
      (μ := MeasureTheory.volume) a b
    -- The left side vanishes at `b = a`, so it is the integral of its derivative, computed by the
    -- product rule. The right side is a sum of integrals against `κ_x` and `κ_y`, and the
    -- integrands agree with those of the left side by the induction hypotheses.
    have hprod : iteratedIntegral κ a b (x :: u) * iteratedIntegral κ a b (y :: v) =
        ∫ t in a..b, (κ x t * (iteratedIntegral κ a t u * iteratedIntegral κ a t (y :: v)) +
          κ y t * (iteratedIntegral κ a t (x :: u) * iteratedIntegral κ a t v)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ iteratedIntegral κ a t (x :: u) * iteratedIntegral κ a t (y :: v))]
      · simp
      · intro t _
        convert (hderiv x u t).mul (hderiv y v t) using 1
        ring
      · exact hIx.add hIy
    simp only [List.shuffles_cons_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [hprod, intervalIntegral.integral_add, sum_map_iteratedIntegral_cons hκ,
      sum_map_iteratedIntegral_cons hκ]
    · congr 1 <;> refine intervalIntegral.integral_congr fun t _ ↦ ?_
      · rw [ih₁ (y :: v)]
      · rw [ih₂]
    · exact hIx
    · exact hIy

/-- The *shuffle product formula*: for kernels continuous on `[[a, b]]`, the product of the
iterated integrals of two words is the sum of the iterated integrals of their shuffles, counted
with multiplicity. -/
theorem iteratedIntegral_mul (hκ : ∀ c, ContinuousOn (κ c) (uIcc a b)) (u v : List ι) :
    iteratedIntegral κ a b u * iteratedIntegral κ a b v =
      ((List.shuffles u v).map (iteratedIntegral κ a b)).sum := by
  -- Composing with the projection onto `[[a, b]]` extends the kernels continuously to `ℝ`
  -- without changing the iterated integrals.
  -- `uIcc a b` is by definition `Icc (a ⊓ b) (a ⊔ b)`, the codomain of `projIcc`.
  have huIcc : uIcc a b = Icc (a ⊓ b) (a ⊔ b) := rfl
  let κ' c t := κ c (projIcc (a ⊓ b) (a ⊔ b) inf_le_sup t)
  have hκ' : iteratedIntegral κ a b = iteratedIntegral κ' a b :=
    funext <| iteratedIntegral_congr fun c t ht ↦ by
      rw [huIcc] at ht
      simp [κ', projIcc_of_mem _ ht]
  rw [hκ']
  exact iteratedIntegral_mul_of_continuous (fun c ↦ (huIcc ▸ hκ c).comp_projIcc inf_le_sup) u v

/-- The double integral `∫ᵤᵛ ∫ᵤ'ᵛ' (t - s) F(s) G(t) dt ds` is the determinant
`(∫ᵤᵛ F) (∫ᵤ'ᵛ' t G) - (∫ᵤᵛ s F) (∫ᵤ'ᵛ' G)` of the first two moments of `F` on `[u, v]` and of `G`
on `[u', v']`. -/
theorem integral_integral_sub_mul_mul {𝕜 : Type*} [RCLike 𝕜] {μ ν : MeasureTheory.Measure ℝ}
    {F G : ℝ → 𝕜} {u v u' v' : ℝ} (hF : IntervalIntegrable F μ u v)
    (hF₁ : IntervalIntegrable (fun s ↦ (s : 𝕜) * F s) μ u v) (hG : IntervalIntegrable G ν u' v')
    (hG₁ : IntervalIntegrable (fun t ↦ (t : 𝕜) * G t) ν u' v') :
    ∫ s in u..v, ∫ t in u'..v', ((t : 𝕜) - s) * F s * G t ∂ν ∂μ =
      (∫ s in u..v, F s ∂μ) * (∫ t in u'..v', (t : 𝕜) * G t ∂ν) -
        (∫ s in u..v, (s : 𝕜) * F s ∂μ) * ∫ t in u'..v', G t ∂ν := by
  have hinner (s : ℝ) : ∫ t in u'..v', ((t : 𝕜) - s) * F s * G t ∂ν =
      F s * (∫ t in u'..v', (t : 𝕜) * G t ∂ν) - (s : 𝕜) * F s * ∫ t in u'..v', G t ∂ν := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hG₁.const_mul _) (hG.const_mul _)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (hF.mul_const _) (hF₁.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

end TauCeti
