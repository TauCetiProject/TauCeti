/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Continuity

/-!
# Images of weakly parameter-dependent symbols under operations on symbols

Many operations of the pseudodifferential calculus, such as changes of coordinates, changes of frame
and compositions with a fixed symbol, are given by continuous linear maps `T : S^μ → S^{s(μ)}`
between the Fréchet spaces of symbols, one for each order `μ`, which agree on symbols of lower
order. This file applies such an operation to a weakly parameter-dependent symbol `a(x, ξ, r)`
(`TauCeti.WeakParameterSymbol`) at each value of the reciprocal spectral parameter `r ∈ R`. The
result `T(a(r))` is again weakly parameter-dependent, with the same anisotropy
(`TauCeti.WeakParameterSymbol.symbolMap`), and its parameter derivatives are the images of those
of `a`:

`∂_r^j (T(a(r))) = T(∂_r^j a(r))`.

No formula for `T` is needed, so this covers operations defined through oscillatory integrals or
through the uniqueness of the symbol of an operator.

## The argument

The parameter derivatives of `a` are bounded families of symbols, of orders `m + d j`, and `T` maps
bounded families to bounded families
(`TauCeti.WeakParameterSymbol.exists_forall_seminorm_apply_iteratedDerivSymbol_le`). What has to be
shown is that `T` commutes with `∂_r`. As a function of `r` with values in the symbols of order `m`,
`a` need not be differentiable, since `∂_r a` has order `m + d`. In the symbols of the higher order
`M = m + 2 |d|` it is: by the Taylor estimates
`TauCeti.WeakParameterSymbol.exists_norm_mixedDeriv_eval_sub_sub_le` every seminorm of
`a(r) - a(r₀) - (r - r₀) ∂_r a(r₀)` is `O(‖r - r₀‖²)`. The operation in order `M` agrees with the
operations in the orders `m` and `m + d`, and is continuous, so the values of `T(a(r))` are
differentiable in `r` with derivative the values of `T(∂_r a(r))`.

## Main definitions and results

* `TauCeti.WeakParameterSymbol.hasDerivAt_clm_inclusion_eval`: in the symbols of order `m + 2 |d|`,
  a weakly parameter-dependent symbol is differentiable in the parameter under every continuous
  linear map to a normed space.
* `TauCeti.WeakParameterSymbol.symbolMap`: the image of a weakly parameter-dependent symbol, as a
  `ℂ`-linear map.
* `TauCeti.WeakParameterSymbol.eval_symbolMap`,
  `TauCeti.WeakParameterSymbol.iteratedDerivSymbol_symbolMap`: its values and its parameter
  derivatives are the images of those of the symbol.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.symbolMap`: asymptotic sums are preserved.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W V' W' : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {d d' m m' : ℝ}

/-- In every seminorm of the symbols of an order `M ≥ m, m + d, m + 2 d`, the values `a(·, ·, r)`
agree with their first-order Taylor polynomials at `r₀ ∈ R` up to a multiple of the square of the
increment. -/
private theorem exists_eventually_seminorm_eval_sub_sub_le (a : WeakParameterSymbol n R V W d m)
    {M : ℝ} (h₀ : m ≤ M) (h₁ : m + d * (1 : ℕ) ≤ M) (h₂ : m + 2 * d ≤ M) {r₀ : ℂ} (hr₀ : r₀ ∈ R)
    (K : TopologicalSpace.Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝 r₀,
      Symbol.seminorm K α β (Symbol.inclusion h₀ (a.eval r) - Symbol.inclusion h₀ (a.eval r₀) -
        (r - r₀) • Symbol.inclusion h₁ (a.iteratedDerivSymbol 1 hr₀)) ≤ C * ‖r - r₀‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := a.exists_norm_mixedDeriv_eval_sub_sub_le α β K.isCompact
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 R.isOpen r₀ hr₀
  refine ⟨C, ?_⟩
  filter_upwards [ball_mem_nhds r₀ hδ] with r hr
  refine Symbol.seminorm_le_bound K α β _ (by positivity) fun x hx ξ ↦ ?_
  have h := hC x hx ξ r₀ r hr₀
    (((convex_ball r₀ δ).segment_subset (mem_ball_self hδ) hr).trans hball)
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((m + 2 * d - β.length) / 2) ≤
      (1 + ‖ξ‖ ^ 2) ^ ((M - β.length) / 2) := rpow_weight_le_rpow_weight ξ (by linarith)
  calc _ = _ := by
        rw [← Symbol.mixedDerivCLM_apply, map_sub, map_sub, map_smul]
        simp only [Symbol.mixedDerivCLM_apply, Symbol.coefficient_inclusion]
    _ ≤ _ := h
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((M - β.length) / 2) * ‖r - r₀‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Differentiability in the parameter.** Viewed as a symbol of an order `M ≥ m, m + d, m + 2 d`,
the value `a(·, ·, r)` is complex differentiable in `r ∈ R` under every continuous linear map `Λ`
to a normed space, and its derivative is the symbol `∂_r a(·, ·, r)`. The order `m` itself is not
enough, since `∂_r a` has order `m + d`. -/
theorem hasDerivAt_clm_inclusion_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : WeakParameterSymbol n R V W d m) {M : ℝ} (h₀ : m ≤ M) (h₁ : m + d * (1 : ℕ) ≤ M)
    (h₂ : m + 2 * d ≤ M) (Λ : Symbol n V W M →L[ℂ] E) {r₀ : ℂ} (hr₀ : r₀ ∈ R) :
    HasDerivAt (fun r ↦ Λ (Symbol.inclusion h₀ (a.eval r)))
      (Λ (Symbol.inclusion h₁ (a.iteratedDerivSymbol 1 hr₀))) r₀ := by
  obtain ⟨s, C, hC, h⟩ := Symbol.exists_le_sum_seminorm_of_continuous
    ((normSeminorm ℂ E).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  choose D hD using fun i : TopologicalSpace.Compacts (CoordinateSpace n) × List (Fin n) ×
    List (Fin n) ↦ a.exists_eventually_seminorm_eval_sub_sub_le h₀ h₁ h₂ hr₀ i.1 i.2.1 i.2.2
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun r ↦ ‖r - r₀‖ ^ 2)
    (.of_bound (C * ∑ i ∈ s, D i) ?_) ?_
  · filter_upwards [(eventually_all_finset s).2 fun i _ ↦ hD i] with r hr
    rw [← map_sub, ← map_smul, ← map_sub, Real.norm_of_nonneg (by positivity), mul_assoc,
      Finset.sum_mul]
    exact (h _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr) hC)
  · exact Asymptotics.isLittleO_norm_left.1 (by
      simpa using Asymptotics.isLittleO_pow_sub_sub r₀ (one_lt_two))

variable {s : ℝ → ℝ} (T : ∀ μ, Symbol n V W μ →L[ℂ] Symbol n V' W' (s μ))
  (hT : ∀ ⦃μ μ' : ℝ⦄ (h : μ ≤ μ') (b : Symbol n V W μ),
    (T μ' (Symbol.inclusion h b)).coefficient = (T μ b).coefficient)

include hT in
/-- The operation commutes with the parameter derivative: the value at a point `p` of `T(a(r))` is
complex differentiable in `r ∈ R`, with derivative the value at `p` of `T(∂_r a(r))`. -/
private theorem hasDerivAt_coefficient_apply_eval (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) {r₀ : ℂ} (hr₀ : r₀ ∈ R) :
    HasDerivAt (fun r ↦ (T m (a.eval r)).coefficient p)
      ((T (m + d) ((parameterDeriv a).eval r₀)).coefficient p) r₀ := by
  -- In the order `m + 2 |d|` the operation applies to both `a(r)` and `∂_r a(r₀)`.
  have h := a.hasDerivAt_clm_inclusion_eval (M := m + 2 * |d|) (by linarith [abs_nonneg d])
    (by push_cast; linarith [abs_nonneg d, le_abs_self d]) (by linarith [le_abs_self d])
    ((Symbol.mixedDerivCLM n V' W' _ [] [] p.1 p.2).comp (T _)) hr₀
  simpa [mixedDeriv_nil_nil, hT, eval_eq_toSymbol _ hr₀] using h

include hT in
private theorem iteratedDeriv_coefficient_apply_eval (a : WeakParameterSymbol n R V W d m) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) {r : ℂ} (hr : r ∈ R) :
    iteratedDeriv j (fun r ↦ (T m (a.eval r)).coefficient p) r =
      (T (m + d * j) (a.iteratedDerivSymbol j hr)).coefficient p := by
  induction j generalizing m a with
  | zero =>
    rw [iteratedDeriv_zero, ← hT (by simp : m ≤ m + d * (0 : ℕ))]
    congr 3
    exact Symbol.ext (funext fun p ↦ by simp)
  | succ j ih =>
    have hderiv : deriv (fun r ↦ (T m (a.eval r)).coefficient p) =ᶠ[𝓝 r]
        fun r ↦ (T (m + d) ((parameterDeriv a).eval r)).coefficient p := by
      filter_upwards [R.isOpen.mem_nhds hr] with z hz
      exact (hasDerivAt_coefficient_apply_eval T hT a p hz).deriv
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, ih, iteratedDerivSymbol_parameterDeriv, hT]

include hT in
private theorem contDiffOn_coefficient_apply_eval (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ContDiffOn ℂ ∞ (fun r ↦ (T m (a.eval r)).coefficient p) R := by
  refine contDiffOn_infty.2 fun N ↦ ?_
  induction N generalizing m a with
  | zero =>
    exact contDiffOn_zero.2 fun r hr ↦
      (hasDerivAt_coefficient_apply_eval T hT a p hr).continuousAt.continuousWithinAt
  | succ N ih =>
    push_cast
    exact (contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).2
      ⟨fun r hr ↦ (hasDerivAt_coefficient_apply_eval T hT a p hr).differentiableAt
        |>.differentiableWithinAt, by simp, (ih (parameterDeriv a)).congr fun r hr ↦
          (hasDerivAt_coefficient_apply_eval T hT a p hr).deriv⟩

variable (hs : ∀ j : ℕ, s (m + d * j) ≤ s m + d * j)

/-- **The image of a weakly parameter-dependent symbol under an operation on symbols.** The
operation is a family of continuous linear maps `T : S^μ → S^{s(μ)}`, one for each order `μ`, which
agree on symbols of lower order, and which on the orders `m + d j` of the parameter derivatives
raise the order by no more than on `m`. The image of `a` has the value `T(a(r))` at `r ∈ R`
(`TauCeti.WeakParameterSymbol.eval_symbolMap`), the frequency order `s(m)` and the same
anisotropy. -/
def symbolMap : WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R V' W' d (s m) where
  toFun a := ofIteratedDerivSymbol (fun p r ↦ (T m (a.eval r)).coefficient p)
    (contDiffOn_coefficient_apply_eval T hT a) (fun p r hr ↦ by simp [a.eval_of_notMem hr])
    (fun j r hr ↦ Symbol.inclusion (hs j) (T _ (a.iteratedDerivSymbol j hr)))
    (fun j r hr p ↦ by simp [iteratedDeriv_coefficient_apply_eval T hT a j p hr])
    (fun j K α β ↦ (a.exists_forall_seminorm_apply_iteratedDerivSymbol_le j (T _) K α β).imp
      fun C hC r hr ↦ (Symbol.seminorm_inclusion_le _ K α β _).trans (hC r hr))
  map_add' a b := WeakParameterSymbol.ext (funext fun p ↦ funext fun r ↦ by simp)
  map_smul' c a := WeakParameterSymbol.ext (funext fun p ↦ funext fun r ↦ by simp)

@[simp]
theorem coefficient_symbolMap (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (symbolMap T hT hs a).coefficient p r = (T m (a.eval r)).coefficient p := by
  simp [symbolMap]

/-- The value of the image at any parameter is the image of the value. -/
@[simp]
theorem eval_symbolMap (a : WeakParameterSymbol n R V W d m) (r : ℂ) :
    (symbolMap T hT hs a).eval r = T m (a.eval r) :=
  Symbol.ext (funext fun p ↦ by simp)

@[simp]
theorem toSymbol_symbolMap (a : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R) :
    (symbolMap T hT hs a).toSymbol hr = T m (a.toSymbol hr) := by
  rw [← eval_eq_toSymbol, eval_symbolMap, eval_eq_toSymbol a hr]

/-- The `j`-th parameter derivative of the image is the image of the `j`-th parameter
derivative. -/
@[simp]
theorem iteratedDerivSymbol_symbolMap (a : WeakParameterSymbol n R V W d m) (j : ℕ) {r : ℂ}
    (hr : r ∈ R) :
    (symbolMap T hT hs a).iteratedDerivSymbol j hr =
      Symbol.inclusion (hs j) (T _ (a.iteratedDerivSymbol j hr)) :=
  iteratedDerivSymbol_ofIteratedDerivSymbol ..

/-- The image of a parameter-independent symbol is parameter-independent. -/
@[simp]
theorem symbolMap_ofSymbol (b : Symbol n V W m) :
    symbolMap T hT hs (ofSymbol b : WeakParameterSymbol n R V W d m) = ofSymbol (T m b) :=
  ext_of_mem fun p r hr ↦ by simp [hr]

/-- The image does not depend on the orders to which the symbol is assigned. -/
theorem coefficient_symbolMap_congr {hs : ∀ j : ℕ, s (m + d * j) ≤ s m + d * j}
    {hs' : ∀ j : ℕ, s (m' + d' * j) ≤ s m' + d' * j} {a : WeakParameterSymbol n R V W d m}
    {b : WeakParameterSymbol n R V W d' m'} (h : a.coefficient = b.coefficient) :
    (symbolMap T hT hs a).coefficient = (symbolMap T hT hs' b).coefficient := by
  funext p r
  have hab : Symbol.inclusion (le_max_left m m') (a.eval r) =
      Symbol.inclusion (le_max_right m m') (b.eval r) :=
    Symbol.ext (funext fun p ↦ by simp [h])
  rw [coefficient_symbolMap, coefficient_symbolMap, ← hT (le_max_left m m'), hab, hT]

/-- **The image of an asymptotic sum** is the asymptotic sum of the images: if `b ∼ ∑ₖ aₖ`, then
`T(b) ∼ ∑ₖ T(aₖ)`. -/
theorem IsAsymptoticSum.symbolMap {m : ℕ → ℝ} (hs : ∀ k j : ℕ, s (m k + d * j) ≤ s (m k) + d * j)
    {b : WeakParameterSymbol n R V W d (m 0)} {a : ∀ k, WeakParameterSymbol n R V W d (m k)}
    (h : b.IsAsymptoticSum a) :
    IsAsymptoticSum (m := fun k ↦ s (m k)) (WeakParameterSymbol.symbolMap T hT (hs 0) b)
      fun k ↦ WeakParameterSymbol.symbolMap T hT (hs k) (a k) := by
  refine isAsymptoticSum_iff.2 fun N ↦ ?_
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 h N
  refine ⟨WeakParameterSymbol.symbolMap T hT (hs N) c, funext fun p ↦ funext fun r ↦ ?_⟩
  -- Compare `b`, the `aₖ` with `k < N` and the remainder `c` at a common order `μ`.
  set μ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one m
  have hμ {k : ℕ} (hk : k ≤ N) : m k ≤ μ := Finset.le_sup' m (Finset.mem_range_succ_iff.2 hk)
  have key : Symbol.inclusion (hμ N.zero_le) (b.eval r) -
      ∑ k : Fin N, Symbol.inclusion (hμ k.isLt.le) ((a k).eval r) =
        Symbol.inclusion (hμ le_rfl) (c.eval r) :=
    Symbol.ext <| funext fun q ↦ by
      simp [← congrFun (congrFun hc q) r, Finset.sum_range]
  simpa [hT, Finset.sum_range] using congrArg (fun e ↦ (T μ e).coefficient p) key

end WeakParameterSymbol

end TauCeti
