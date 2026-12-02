/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered

/-!
# The `H^s` wave front set by elliptic test operators

A distribution `T` on `ℝⁿ` is microlocally `H^s` at `(x₀, ξ₀)` when, after localization near `x₀`,
its Fourier transform weighted by `⟨ξ⟩ ^ s` is square integrable on an open cone around `ξ₀`
(`Distribution.IsMicrolocallySobolevAt`); the other covectors form the `H^s` wave front set
`WF_s(T)` (`Distribution.sobolevWaveFrontSet`). This file compares this Fourier-decay definition
with the definition by elliptic test operators, for properly supported test operators of every real
order `m`. For a scalar symbol `c` of order `m` whose quantization has kernel supported near the
diagonal (`TauCeti.Symbol.HasNearDiagonalKernel`), acting on all distributions
(`TauCeti.Symbol.quantizeDistribution`):

`(x₀, ξ₀) ∉ WF_s(T)` if and only if some such `c`, not characteristic at `(x₀, ξ₀)`, has
`WF_{s - m}(Op(c) T) = ∅`

(`TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution`), and so

`WF_s(T) = ⋂ {Char(c) | c of order m, WF_{s - m}(Op(c) T) = ∅}`

(`TauCeti.Symbol.sobolevWaveFrontSet_eq_iInter_characteristicSet`). An empty `H^{s - m}` wave front
set means that `Op(c) T` lies in `H^{s - m}_loc(ℝⁿ)`, that is `φ Op(c) T ∈ H^{s - m}` for every
test function `φ`
(`TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered`). For `m = 0`
these are the `H^s` analogues of the smooth statements
`TauCeti.Symbol.notMem_waveFrontSet_iff_exists_quantizeDistribution` and
`TauCeti.Symbol.waveFrontSet_eq_iInter_characteristicSet`; for `m = s` they give the classical
description of `WF_s(T)` by operators `c` of order `s` with `Op(c) T ∈ L²_loc`.

## Proof

If `Op(c) T` is microlocally `H^{s - m}` at a point where `c` is elliptic, then `T` is microlocally
`H^s` there, by microlocal Sobolev elliptic regularity
(`Distribution.IsMicrolocallySobolevAt.of_quantizeDistribution`).

Conversely, let `T` be microlocally `H^s` at `(x₀, ξ₀)`, with `ξ₀ ≠ 0` (at the zero frequency a
smoothing test operator does,
`TauCeti.Symbol.exists_hasNearDiagonalKernel_and_waveFrontSet_quantizeDistribution_eq_empty`). The
cutoff and the open cone `Γ` witnessing this witness it at every nearby `(x, ξ)` with `ξ ∈ Γ`, on a
region `U × Γ`. The test-operator construction shared with the smooth case gives a properly
supported `c` of order `m`, not characteristic at `(x₀, ξ₀)`, with `WF(Op(c) T) ⊆ U × Γ`
(`TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_subset`):
a microlocal cutoff of order `0` at `(x₀, ξ₀)` times the Bessel weight `⟨ξ / 2π⟩ ^ m`, with its
kernel cut off near the diagonal. A covector of `WF_{s - m}(Op(c) T)` lies in `WF_s(T)` by the
order shift (`TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_subset`), and in `U × Γ`.
Since `T` is microlocally `H^s` on `U × Γ`, there is no such covector: `WF_{s - m}(Op(c) T) = ∅`.

## Main results

* `Symbol.exists_notMem_characteristicSet_and_sobolevWaveFrontSet_quantizeDistribution_eq_empty`:
  if `(x₀, ξ₀) ∉ WF_s(T)`, then for every order `m` some properly supported `c` of order `m`, not
  characteristic at `(x₀, ξ₀)`, has `WF_{s - m}(Op(c) T) = ∅`.
* `TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution`: the
  characterization of the complement of `WF_s(T)` by elliptic test operators of order `m`.
* `TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered`: the same with
  `Op(c) T ∈ H^{s - m}_loc` stated through cutoffs.
* `TauCeti.Symbol.sobolevWaveFrontSet_eq_iInter_characteristicSet`: `WF_s(T)` is the intersection
  of the characteristic sets of the test operators `c` of order `m` with `WF_{s - m}(Op(c) T) = ∅`.

## References

* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set, its definition by operators of order `s` mapping into `L²_loc`,
  and its behaviour under pseudodifferential operators).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008, Lecture I,
  §7 (microlocal parametrices and the wave front set as the intersection of the characteristic
  sets of the test operators).
-/

public section

noncomputable section

open Distribution Set Metric TopologicalSpace TemperedDistribution
open scoped Distributions Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ}

/-- **Elliptic test operators of order `m` detect `H^s` regular covectors.** If a distribution `T`
on `ℝⁿ` is microlocally `H^s` at `(x₀, ξ₀)`, then for every real order `m` and every `ε > 0` there
is a symbol `c` of order `m` whose quantization has kernel supported within distance `ε` of the
diagonal, not characteristic at `(x₀, ξ₀)`, such that `Op(c) T` has empty `H^{s - m}` wave front
set. -/
theorem exists_notMem_characteristicSet_and_sobolevWaveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.sobolevWaveFrontSet s) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n ℂ ℂ m) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).sobolevWaveFrontSet (s - m) = ∅ := by
  -- At the zero frequency every symbol is noncharacteristic, and a smoothing symbol will do.
  rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
  · obtain ⟨c, hc, hWF⟩ :=
      exists_hasNearDiagonalKernel_and_waveFrontSet_quantizeDistribution_eq_empty m hε
    exact ⟨c, hc, fun h ↦ (mem_characteristicSet_iff.1 h).1 rfl,
      subset_empty_iff.1 (hWF T ▸ sobolevWaveFrontSet_subset_waveFrontSet _ _)⟩
  -- The witnesses of microlocal `H^s` regularity at `(x₀, ξ₀)`, a cutoff `φ` and an open cone
  -- `Γ`, witness it at every `(x, η)` with `φ x ≠ 0` and `η ∈ Γ`, and a test operator of order `m`
  -- lives there.
  obtain ⟨φ, hφ, Γ, hΓ, hξ₀Γ, hcone, hdecay⟩ := isMicrolocallySobolevAt_iff.1
    (not_not.1 fun h ↦ hT (mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hξ₀, h⟩))
  obtain ⟨c, hc, hchar, hcWF⟩ :=
    exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_subset
      ((isOpen_ne_fun φ.continuous continuous_const).mem_nhds hφ) hΓ hξ₀Γ hcone m hε
  refine ⟨c, hc, hchar, eq_empty_iff_forall_notMem.2 fun ⟨x, ξ⟩ hp ↦ ?_⟩
  -- A covector of `WF_{s - m}(Op(c) T)` lies in `WF_s(T)`, and in the region where `T` is
  -- microlocally `H^s`.
  obtain ⟨-, -, hns⟩ :=
    mem_sobolevWaveFrontSet_iff.1 (sobolevWaveFrontSet_quantizeDistribution_subset hc s T hp)
  obtain ⟨hx, hξ⟩ := hcWF T (sobolevWaveFrontSet_subset_waveFrontSet _ _ hp)
  exact hns (isMicrolocallySobolevAt_iff.2 ⟨φ, hx, Γ, hΓ, hξ, hcone, hdecay⟩)

/-- **The `H^s` wave front set by elliptic test operators.** For a distribution `T` on `ℝⁿ` and
real numbers `s` and `m`, the covector `(x₀, ξ₀)` lies outside `WF_s(T)` if and only if some symbol
`c` of order `m` whose quantization has kernel supported near the diagonal, not characteristic at
`(x₀, ξ₀)`, gives `Op(c) T` empty `H^{s - m}` wave front set. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (s m : ℝ) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.sobolevWaveFrontSet s ↔
      ∃ (c : Symbol n ℂ ℂ m) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧
          (quantizeDistribution hc T).sobolevWaveFrontSet (s - m) = ∅ := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, R, hc, hchar, hWF⟩ hp ↦ ?_⟩
  · obtain ⟨c, hc, h⟩ :=
      exists_notMem_characteristicSet_and_sobolevWaveFrontSet_quantizeDistribution_eq_empty T hT m
        one_pos
    exact ⟨c, 1, hc, h⟩
  -- `c` is elliptic on a conic neighbourhood of `(x₀, ξ₀)`, where `Op(c) T` is `H^{s - m}`.
  obtain ⟨-, hξ₀, hns⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  obtain ⟨U, hU, Γ, hΓ, hξ₀Γ, hcone, R', hell⟩ :=
    not_not.1 (not_and.1 (mem_characteristicSet_iff.not.1 hchar) hξ₀)
  have hOp : (quantizeDistribution hc T).IsMicrolocallySobolevAt (s - m) x₀ ξ₀ :=
    not_not.1 fun h ↦ (hWF ▸ mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hξ₀, h⟩ : (x₀, ξ₀) ∈ ∅)
  exact hns (sub_add_cancel s m ▸
    IsMicrolocallySobolevAt.of_quantizeDistribution hc hU hΓ hcone hξ₀Γ hell hOp)

/-- **The `H^s` wave front set by test operators mapping into `H^{s - m}_loc`.** For a distribution
`T` on `ℝⁿ` and real numbers `s` and `m`, the covector `(x₀, ξ₀)` lies outside `WF_s(T)` if and
only if some symbol `c` of order `m` whose quantization has kernel supported near the diagonal, not
characteristic at `(x₀, ξ₀)`, maps `T` into `H^{s - m}_loc`: `φ Op(c) T ∈ H^{s - m}` for every test
function `φ`. For `m = s` this is the description of `WF_s(T)` by the operators of order `s`
mapping `T` into `L²_loc`. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (s m : ℝ) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.sobolevWaveFrontSet s ↔
      ∃ (c : Symbol n ℂ ℂ m) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧ ∀ φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
          MemSobolev (s - m) 2 ((quantizeDistribution hc T).cutoffTempered φ) := by
  simp only [notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution T s m,
    ← sobolevSingularSupport_eq_empty_iff_sobolevWaveFrontSet_eq_empty,
    sobolevSingularSupport_eq_empty_iff_forall_memSobolev_cutoffTempered]

/-- **The `H^s` wave front set as an intersection of characteristic sets.** For a distribution `T`
on `ℝⁿ` and real numbers `s` and `m`, `WF_s(T)` is the intersection of the characteristic sets of
the symbols `c` of order `m` whose quantization has kernel supported near the diagonal and for which
`Op(c) T` has empty `H^{s - m}` wave front set. -/
theorem sobolevWaveFrontSet_eq_iInter_characteristicSet
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (s m : ℝ) :
    T.sobolevWaveFrontSet s = ⋂ (c : Symbol n ℂ ℂ m) (R : ℝ) (hc : c.HasNearDiagonalKernel R)
      (_ : (quantizeDistribution hc T).sobolevWaveFrontSet (s - m) = ∅), c.characteristicSet := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp c R hc hWF ↦ ?_, fun h ↦ by_contra fun hp ↦ ?_⟩
  · by_contra hchar
    exact (notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution T s m).2
      ⟨c, R, hc, hchar, hWF⟩ hp
  · obtain ⟨c, R, hc, hchar, hWF⟩ :=
      (notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution T s m).1 hp
    exact hchar (h c R hc hWF)

end Symbol

end TauCeti
