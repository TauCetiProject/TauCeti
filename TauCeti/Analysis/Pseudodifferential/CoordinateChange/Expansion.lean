/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Expansion
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Basic

/-!
# The complete expansion of a symbol under a change of coordinates

Let `κ` be a smooth homeomorphism of `ℝⁿ`, `a` a symbol of order `m` vanishing at positions
outside a compact set `K` and `ψ` a smooth compactly supported cutoff, such that `Dκ` is invertible
on the support of `ψ` and the averaged derivative `hadamardFactor κ y x` of `κ` on the segment from
`y` to `x` is invertible whenever `κ x ∈ K` and `y` lies in the support of `ψ` (the hypotheses of
`TauCeti.Symbol.exists_quantizeSchwartzValue_comp_eq`). The transported operator
`u ↦ Op(a) ((ψ u) ∘ κ⁻¹) ∘ κ` is `Op(b)` for a symbol `b` of order `m`. This file
gives the complete asymptotic expansion of `b`, with terms depending only on `a`, `κ` and `ψ`:

`b ∼ ∑ₖ Tₖ(a)`, `Tₖ(a)(x, ξ) = ((-i)ᵏ / k!) ∑_{|α| = k} ∂_y^α ∂_ξ^α c(x, y, ξ) |_{y = x}`,

where `c` is the Kuranishi amplitude
`c(x, y, ξ) = ψ(y) |det Dκ(y)| |det N(x, y)| a(κ x, N(x, y) ξ)` (`TauCeti.kuranishiCoefficient`),
`N(x, y) = (Φ(x, y)⁻¹)*` for the averaged derivative `Φ(x, y)` of `κ` on the segment from `y` to
`x` (`hadamardFactor κ y x`), and the sum runs over the words `α` of coordinate indices of length
`k` (`TauCeti.kuranishiTerm`). That is: each `Tₖ(a)` is a symbol of order `m - k` and `b` is their
asymptotic sum in the sense of `TauCeti.Symbol.IsAsymptoticSum`, so for every `N`,
`b - ∑_{k < N} Tₖ(a)` is a symbol of order `m - N`
(`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq`).
The leading term is the pullback of `a` by the cotangent map of `κ`,
`T₀(a)(x, ξ) = ψ(x) a(κ x, (Dκ(x)*)⁻¹ ξ)` (`TauCeti.kuranishiTerm_zero`).

This is the coordinate transformation law of full symbols (Hörmander, Theorem 18.1.17). The
symbol `b` is the left symbol of an amplitude `g(x, y) a(κ x, M(x, y) ξ)` built by Kuranishi's
trick (`TauCeti.Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq`), whose expansion is the
amplitude expansion `b ∼ ∑ₖ leftTerm k` (`TauCeti.Amplitude.isAsymptoticSum_leftSymbol`). The
data `M` and `g` involve choices of cutoffs, but the amplitude agrees with the Kuranishi amplitude
near every point `(x, x, ξ)` of the diagonal, and the `k`-th term of the amplitude expansion only
involves derivatives at the diagonal (`TauCeti.Amplitude.coefficient_leftTerm`), which only see
the amplitude near the diagonal (`Filter.EventuallyEq.iteratedFDerivAlong`). So the terms of the
expansion are those of the Kuranishi amplitude, whatever the choices.

## Main definitions

* `TauCeti.kuranishiTerm κ ψ f k`: the term `Tₖ` of order `m - k` of the expansion.

## Main results

* `TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq`:
  the transported operator is `Op(b)` with `b ∼ ∑ₖ Tₖ(a)`, the `Tₖ(a)` being symbols of order
  `m - k`.
* `TauCeti.kuranishiTerm_zero`: the leading term is `ψ(x) a(κ x, (Dκ(x)*)⁻¹ ξ)`.
* `Filter.EventuallyEq.kuranishiTerm_eq`, `TauCeti.kuranishiTerm_eq_zero_of_notMem_tsupport`: the
  term at `x` only depends on the Kuranishi amplitude near `(x, x, ξ)`, and vanishes off the
  support of `ψ`.
* `TauCeti.kuranishiTerm_sum`: the terms are additive in the cutoff `ψ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.17 and its proof.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Filter
open scoped ContDiff SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- **The term of order `m - k` of the expansion of a symbol under a change of coordinates.** For
the change of coordinates `z = κ x` with cutoff `ψ`, it is

`Tₖ(f)(x, ξ) = ((-i)ᵏ / k!) ∑_{|α| = k} ∂_y^α ∂_ξ^α c(x, y, ξ) |_{y = x}`,

where `c = TauCeti.kuranishiCoefficient κ ψ f` is the Kuranishi amplitude of `f` and the sum runs
over the words `α` of coordinate indices of length `k`. This is the formula of the `k`-th term of
the expansion of the left symbol of an amplitude (`TauCeti.Amplitude.coefficient_leftTerm`),
applied to `c`. -/
def kuranishiTerm (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((-Complex.I) ^ k / k.factorial) • ∑ w : Fin k → Fin n,
    iteratedFDerivAlong ℝ (amplitudeDirections [] (List.ofFn w) (List.ofFn w))
      (kuranishiCoefficient κ ψ f) (p.1, p.1, p.2)

theorem kuranishiTerm_apply (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (k : ℕ) (x ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ f k (x, ξ) = ((-Complex.I) ^ k / k.factorial) • ∑ w : Fin k → Fin n,
      iteratedFDerivAlong ℝ (amplitudeDirections [] (List.ofFn w) (List.ofFn w))
        (kuranishiCoefficient κ ψ f) (x, x, ξ) :=
  (rfl)

/-- The terms of a change of coordinates at `x` only depend on the Kuranishi amplitude near
`(x, x, ξ)`. -/
theorem _root_.Filter.EventuallyEq.kuranishiTerm_eq {κ₁ κ₂ : CoordinateSpace n → CoordinateSpace n}
    {ψ₁ ψ₂ : CoordinateSpace n → ℝ} {f₁ f₂ : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    {x ξ : CoordinateSpace n}
    (h : kuranishiCoefficient κ₁ ψ₁ f₁ =ᶠ[𝓝 (x, x, ξ)] kuranishiCoefficient κ₂ ψ₂ f₂) (k : ℕ) :
    kuranishiTerm κ₁ ψ₁ f₁ k (x, ξ) = kuranishiTerm κ₂ ψ₂ f₂ k (x, ξ) := by
  rw [kuranishiTerm_apply, kuranishiTerm_apply]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ (h.iteratedFDerivAlong _).eq_of_nhds

/-- **The leading term of a change of coordinates is the pullback by the cotangent map.** Where
`Dκ(x)` is invertible, `T₀(f)(x, ξ) = ψ(x) f(κ x, (Dκ(x)*)⁻¹ ξ)`. -/
theorem kuranishiTerm_zero (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) {x : CoordinateSpace n}
    (hx : IsUnit (fderiv ℝ κ x)) (ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ f 0 (x, ξ) =
      ψ x • f (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) := by
  rw [kuranishiTerm_apply, Fintype.sum_unique]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, List.ofFn_zero,
    amplitudeDirections_def, List.map_nil, List.nil_append, iteratedFDerivAlong_nil,
    kuranishiCoefficient_apply, hadamardFactor_self, ← abs_mul,
    ContinuousLinearMap.det_mul_det_adjoint_ringInverse hx, abs_one, mul_one]

/-- **The terms of a change of coordinates are supported in the support of the cutoff.** Outside
the support of `ψ`, every term `Tₖ(f)` vanishes. -/
theorem kuranishiTerm_eq_zero_of_notMem_tsupport (κ : CoordinateSpace n → CoordinateSpace n)
    {ψ : CoordinateSpace n → ℝ} (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (k : ℕ) {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) (ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ f k (x, ξ) = 0 := by
  -- Near `(x, x, ξ)` the cutoff `ψ(y)` vanishes, hence so does the Kuranishi amplitude.
  have h : kuranishiCoefficient κ ψ f =ᶠ[𝓝 (x, x, ξ)] 0 := by
    filter_upwards [((continuous_fst.comp continuous_snd).tendsto (x, x, ξ)).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hx)] with ⟨x', y, η⟩ hp
    simp [show ψ y = 0 from hp]
  simp [kuranishiTerm_apply, iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero h]

/-- **The terms of a change of coordinates are additive in the cutoff**, when the Kuranishi
amplitudes of the pieces are smooth (as they are for a smooth `κ` all of whose Hadamard factors are
invertible, `TauCeti.contDiff_kuranishiCoefficient`). -/
theorem kuranishiTerm_sum (κ : CoordinateSpace n → CoordinateSpace n) {ι : Type*} (s : Finset ι)
    {ψ : ι → CoordinateSpace n → ℝ} {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hψf : ∀ i ∈ s, ContDiff ℝ ∞ (kuranishiCoefficient κ (ψ i) f)) (k : ℕ) :
    kuranishiTerm κ (∑ i ∈ s, ψ i) f k = ∑ i ∈ s, kuranishiTerm κ (ψ i) f k := by
  have hsum : kuranishiCoefficient κ (∑ i ∈ s, ψ i) f = ∑ i ∈ s, kuranishiCoefficient κ (ψ i) f :=
    funext fun ⟨x', y, η⟩ ↦ by
      simp [kuranishiCoefficient_apply, Finset.sum_apply, Finset.sum_mul, Finset.sum_smul]
  funext ⟨x, ξ⟩
  simp only [kuranishiTerm_apply, hsum, iteratedFDerivAlong_sum s hψf _ (by simp),
    Finset.sum_apply]
  rw [Finset.sum_comm, Finset.smul_sum]

variable [CompleteSpace W]

/-- **The complete expansion of a symbol under a change of coordinates.** Let `κ` be a smooth
homeomorphism of `ℝⁿ`, `a` a symbol of order `m` vanishing at positions outside a compact set `K`,
and `ψ` a smooth compactly supported cutoff such that `Dκ` is invertible on the support of `ψ`.
Suppose the averaged derivative `hadamardFactor κ y x` of `κ` on the segment from `y` to `x` is
invertible whenever `κ x ∈ K` and `y` lies in the support of `ψ`. Then the transported operator
`u ↦ Op(a) ((ψ u) ∘ κ⁻¹) ∘ κ` is `Op(b)` for a symbol `b` of order `m` with

`b ∼ ∑ₖ Tₖ(a)` (`TauCeti.Symbol.IsAsymptoticSum`),

where `Tₖ(a) = TauCeti.kuranishiTerm κ ψ a.coefficient k` is a symbol `t k` of order `m - k`
computed from the Kuranishi amplitude of `a` alone, and
`T₀(a)(x, ξ) = ψ(x) a(κ x, (Dκ(x)*)⁻¹ ξ)` (`TauCeti.kuranishiTerm_zero`). In particular `b` is
determined by `a`, `κ` and `ψ` modulo smoothing symbols
(`TauCeti.Symbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`). -/
theorem Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq {m : ℝ}
    (a : Symbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ κ y))
    (hΦ : ∀ x, κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x)) :
    ∃ (b : Symbol n V W m) (t : ∀ k : ℕ, Symbol n V W (m - k)),
      (∀ k, (t k).coefficient = kuranishiTerm κ ψ a.coefficient k) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b) t ∧
      ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ y) = ψ y • u y) → ∀ x,
        quantizeSchwartzValue a.coefficient v (κ x) = quantizeSchwartzValue b.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, -, -, hloc, hop⟩ :=
    a.exists_amplitude_quantizeSchwartzValue_comp_eq hK haK κ hκ hψ hψc hκ' hΦ
  have hc := a.hasProperInputSupport_compAmplitude hκ hM hg hgc hgM
  -- The terms of the amplitude expansion are the Kuranishi terms, since the amplitude is the
  -- Kuranishi amplitude near the diagonal.
  have hterm (k : ℕ) (x ξ : CoordinateSpace n) :
      ((a.compAmplitude hκ hM hg hgc hgM).leftTerm k).coefficient (x, ξ) =
        kuranishiTerm κ ψ a.coefficient k (x, ξ) := by
    rw [Amplitude.coefficient_leftTerm, kuranishiTerm_apply]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ ((hloc x ξ).iteratedFDerivAlong _).eq_of_nhds
  exact ⟨_, _, fun k ↦ funext fun p ↦ hterm k p.1 p.2, Amplitude.isAsymptoticSum_leftSymbol hc,
    hop⟩

end TauCeti
