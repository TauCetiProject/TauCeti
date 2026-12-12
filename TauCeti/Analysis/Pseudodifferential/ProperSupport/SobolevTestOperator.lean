/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Pseudodifferential.MicrolocalCutoff

/-!
# The `H^s` wave front set by elliptic test operators

A distribution `T` on `ℝⁿ` is microlocally `H^s` at `(x₀, ξ₀)` when, after localization near `x₀`,
its Fourier transform weighted by `⟨ξ⟩ ^ s` is square integrable on an open cone around `ξ₀`
(`Distribution.IsMicrolocallySobolevAt`); the other covectors form the `H^s` wave front set
`WF_s(T)` (`Distribution.sobolevWaveFrontSet`). For a distribution with values in a
finite-dimensional complex inner product space `V`, `WF_s(T)` is the union of the `H^s` wave front
sets of its components (`Distribution.vectorSobolevWaveFrontSet`). This file compares this
Fourier-decay definition with the definition by elliptic test operators, for properly supported
test operators of every real order `m`. For a symbol `c` of order `m` with values in
`V →L[ℂ] V` whose quantization has kernel supported near the diagonal
(`TauCeti.Symbol.HasNearDiagonalKernel`), acting on all `V`-valued distributions
(`TauCeti.Symbol.quantizeDistribution`):

`(x₀, ξ₀) ∉ WF_s(T)` if and only if some such `c`, not characteristic at `(x₀, ξ₀)`, has
`WF_{s - m}(Op(c) T) = ∅`

(`TauCeti.Symbol.notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution`), and so

`WF_s(T) = ⋂ {Char(c) | c of order m, WF_{s - m}(Op(c) T) = ∅}`

(`TauCeti.Symbol.vectorSobolevWaveFrontSet_eq_iInter_characteristicSet`). An empty `H^{s - m}`
wave front set means that `Op(c) T` lies in `H^{s - m}_loc(ℝⁿ; V)`, that is
`φ (ℓ ∘ Op(c) T) ∈ H^{s - m}` for every test function `φ` and every component `ℓ`
(`TauCeti.Symbol.notMem_vectorSobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered`). For
`m = 0` these are the `H^s` analogues of the smooth statements
`TauCeti.Symbol.notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution` and
`TauCeti.Symbol.vectorWaveFrontSet_eq_iInter_characteristicSet`; for `m = s` they give the
classical description of `WF_s(T)` by operators `c` of order `s` with `Op(c) T ∈ L²_loc`. The
scalar statements are the case `V = ℂ`
(`TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution`,
`TauCeti.Symbol.sobolevWaveFrontSet_eq_iInter_characteristicSet`). In a local frame, systems are
how properly supported operators between vector bundles act on distributional sections in a chart.

The test operator does not depend on `T`: for every order `m`, every neighbourhood `U` of `x₀` and
every open cone `Γ` containing `ξ₀`, some such `c` of order `m`, not characteristic at `(x₀, ξ₀)`,
has `WF(Op(c) T) ⊆ U × Γ` for every `V`-valued distribution `T`
(`exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_subset`, in the
namespace `TauCeti.Symbol`).

## Proof

If `Op(c) T` is microlocally `H^{s - m}` at a point where `c` is not characteristic, then `T` is
microlocally `H^s` there, by microlocal Sobolev elliptic regularity of systems
(`TauCeti.Symbol.vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`).

Conversely, let `T` be microlocally `H^s` at `(x₀, ξ₀)`. At the zero frequency a smoothing test
operator does
(`exists_hasNearDiagonalKernel_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`, in the
namespace `TauCeti.Symbol`).
For `ξ₀ ≠ 0`, `T` is microlocally `H^s` on a region `U × Γ`, for an open neighbourhood `U` of
`x₀` and an open cone `Γ` containing `ξ₀`
(`Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet`). The test symbol `c` is
a microlocal cutoff `c₀` of order `0`, the identity near `(x₀, ξ₀)` and living in a conic
neighbourhood of it inside `U × Γ`, times the Bessel weight `⟨ξ / 2π⟩ ^ m`, with its kernel cut off
near the diagonal. Cutting off changes it by a smoothing symbol, so `c` is not characteristic at
`(x₀, ξ₀)`, and `WF(Op(c) T) ⊆ U × Γ` since the symbol vanishes outside a closed conic set inside
`U × Γ` (`TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub`).
A covector of `WF_{s - m}(Op(c) T)` lies in `WF_s(T)` by the order shift
(`TauCeti.Symbol.vectorSobolevWaveFrontSet_quantizeDistribution_subset`), and in `U × Γ`. Since `T`
is microlocally `H^s` on `U × Γ`, there is no such covector: `WF_{s - m}(Op(c) T) = ∅`.

## Main results

* `exists_hasNearDiagonalKernel_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`, in the
  namespace `TauCeti.Symbol`: a properly supported test symbol of any order mapping every
  distribution to a smooth one.
* `exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_subset`, in the
  namespace `TauCeti.Symbol`: a properly supported test symbol of any order, not characteristic
  at `(x₀, ξ₀)`, whose output has its wave front set in a given conic neighbourhood `U × Γ` of
  `(x₀, ξ₀)`.
* `exists_notMem_characteristicSet_and_vectorSobolevWaveFrontSet_quantizeDistribution_eq_empty`,
  in the namespace `TauCeti.Symbol`: if `(x₀, ξ₀) ∉ WF_s(T)`, then for every order `m` some
  properly supported `c` of order `m`, not characteristic at `(x₀, ξ₀)`, has
  `WF_{s - m}(Op(c) T) = ∅`.
* `TauCeti.Symbol.notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution`: the
  characterization of the complement of `WF_s(T)` by elliptic test operators of order `m`.
* `TauCeti.Symbol.notMem_vectorSobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered`: the
  same with `Op(c) T ∈ H^{s - m}_loc` stated through cutoffs of its components.
* `TauCeti.Symbol.vectorSobolevWaveFrontSet_eq_iInter_characteristicSet`: `WF_s(T)` is the
  intersection of the characteristic sets of the test operators `c` of order `m` with
  `WF_{s - m}(Op(c) T) = ∅`.
* `TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_quantizeDistribution`,
  `TauCeti.Symbol.notMem_sobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered`,
  `TauCeti.Symbol.sobolevWaveFrontSet_eq_iInter_characteristicSet`: the scalar statements.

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

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W]

/-! ### Test symbols of every order -/

/-- **A smoothing test operator.** For every real order `m` and every `ε > 0` there is a symbol `c`
of order `m` with values in `V →L[ℂ] W` whose quantization has kernel supported within distance `ε`
of the diagonal such that `Op(c) T` has empty wave front set for every `V`-valued distribution `T`
on `ℝⁿ`. Every symbol is noncharacteristic at the zero frequency, so this is the test operator at
the covectors `(x₀, 0)`. -/
theorem exists_hasNearDiagonalKernel_and_vectorWaveFrontSet_quantizeDistribution_eq_empty
    (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n V W m) (hc : c.HasNearDiagonalKernel ε),
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V),
        (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  obtain ⟨c, hc0, hc⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel (0 : Symbol n V W m) hε
  refine ⟨c, hc, fun T ↦ subset_empty_iff.1 ?_⟩
  simpa using vectorWaveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub hc hc0
    isClosed_empty isClosed_empty (by simp) (fun _ _ ↦ by simp) T

/-- **Elliptic test operators microlocalized in a conic neighbourhood.** Let `U` be a neighbourhood
of `x₀` and `Γ` an open cone containing `ξ₀`. For every real order `m` and every `ε > 0` there is a
symbol `c` of order `m` with values in `V →L[ℂ] V` whose quantization has kernel supported within
distance `ε` of the diagonal, not characteristic at `(x₀, ξ₀)`, such that `WF(Op(c) T) ⊆ U × Γ` for
every `V`-valued distribution `T` on `ℝⁿ`. The symbol is the Bessel weight `⟨ξ / 2π⟩ ^ m` times a
microlocal cutoff `c₀` of order `0` living in a small conic neighbourhood of `(x₀, ξ₀)` and equal to
the identity near it, with its kernel then cut off near the diagonal. -/
theorem exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_subset
    {x₀ ξ₀ : CoordinateSpace n} {U Γ : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x₀) (hΓ : IsOpen Γ)
    (hξ₀Γ : ξ₀ ∈ Γ) (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n V V m) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V),
        (quantizeDistribution hc T).vectorWaveFrontSet ⊆ U ×ˢ Γ := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  -- A closed cone `F` with `Γ' ⊆ F` and `F \ {0} ⊆ Γ`, and a cutoff `c₀` of order `0` living in
  -- `ball x₀ (δ / 2) × Γ'` which is the identity near `(x₀, ξ₀)`.
  obtain ⟨F, Γ', hF, hFcone, hFΓ, hΓ', hξ₀Γ', hcone', hΓ'F⟩ :=
    hΓ.exists_isOpen_cone_subset_isClosed_cone hcone hξ₀Γ
  obtain ⟨c₀, -, hc₀0, U', Γ'', hU', hx₀U', hΓ'', hξ₀Γ'', hcone'', R', hc₀1⟩ :=
    exists_microlocalCutoff_of_mem (V := V) isOpen_ball (mem_ball_self (half_pos hδ)) hΓ'
      hξ₀Γ' hcone' 0
  -- The symbol `b = ⟨ξ / 2π⟩ ^ m c₀` of order `m`, and a properly supported `c` differing from `b`
  -- by a smoothing symbol.
  set b : Symbol n V V m := inclusion (add_zero m).le ((besselPotential m).comp c₀)
  have hb (p : CoordinateSpace n × CoordinateSpace n) : b.coefficient p =
      (besselPotential m : Symbol n V V m).coefficient p ∘L c₀.coefficient p := by
    rw [coefficient_inclusion, coefficient_comp]
  obtain ⟨c, hcs, hc⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel b hε
  refine ⟨c, hc, ?_, fun T ⟨x, ξ⟩ hp ↦ ?_⟩
  · -- Where `c₀` is the identity, `b` is the Bessel weight, which is elliptic.
    rw [characteristicSet_eq_of_isSmoothing_sub hcs]
    exact notMem_characteristicSet_of_coefficient_eq
      (isUniformlyEllipticAbove_besselPotential m 0).isEllipticAbove (hU'.mem_nhds hx₀U') hΓ''
      hξ₀Γ'' hcone'' fun x hx ξ hξ hR ↦ by rw [hb, hc₀1 x hx ξ hξ hR, ContinuousLinearMap.comp_id]
  -- `b` vanishes outside `closedBall x₀ (δ / 2) × F`, and the nonzero elements of `F` lie in `Γ`.
  obtain ⟨hx, hξ⟩ := vectorWaveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub hc hcs
    isClosed_closedBall hF hFcone (fun q hq ↦ by
      rw [hb, hc₀0 q fun hq' ↦ hq ⟨ball_subset_closedBall hq'.1, hΓ'F hq'.2.1⟩,
        ContinuousLinearMap.comp_zero]) T hp
  exact ⟨hδU (closedBall_subset_ball (half_lt_self hδ) hx),
    hFΓ ξ hξ (vectorWaveFrontSet_subset _ hp).2⟩

/-! ### The `H^s` wave front set of a system -/

/-- **Elliptic test operators of order `m` detect `H^s` regular covectors of systems.** If a
`V`-valued distribution `T` on `ℝⁿ` is microlocally `H^s` at `(x₀, ξ₀)`, then for every real order
`m` and every `ε > 0` there is a symbol `c` of order `m` with values in `V →L[ℂ] V` whose
quantization has kernel supported within distance `ε` of the diagonal, not characteristic at
`(x₀, ξ₀)`, such that `Op(c) T` has empty `H^{s - m}` wave front set. -/
theorem exists_notMem_characteristicSet_and_vectorSobolevWaveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.vectorSobolevWaveFrontSet s) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n V V m) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).vectorSobolevWaveFrontSet (s - m) = ∅ := by
  -- At the zero frequency every symbol is noncharacteristic, and a smoothing symbol will do.
  rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
  · obtain ⟨c, hc, hWF⟩ :=
      exists_hasNearDiagonalKernel_and_vectorWaveFrontSet_quantizeDistribution_eq_empty (n := n)
        (V := V) (W := V) m hε
    exact ⟨c, hc, fun h ↦ (mem_characteristicSet_iff.1 h).1 rfl,
      subset_empty_iff.1 (hWF T ▸ vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet _ _)⟩
  -- `T` is microlocally `H^s` on a region `U × Γ`, and a test operator of order `m` lives there.
  obtain ⟨U, Γ, hU, hx₀, -, hΓ, hξ₀Γ, hcone, hUΓ⟩ :=
    exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet trivial hξ₀ hT
  obtain ⟨c, hc, hchar, hcWF⟩ :=
    exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_subset (V := V)
      (hU.mem_nhds hx₀) hΓ hξ₀Γ hcone m hε
  refine ⟨c, hc, hchar, eq_empty_iff_forall_notMem.2 fun ⟨x, ξ⟩ hp ↦ ?_⟩
  -- A covector of `WF_{s - m}(Op(c) T)` lies in `WF_s(T)`, and in the region where `T` is
  -- microlocally `H^s`.
  obtain ⟨hx, hξ⟩ := hcWF T (vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet _ _ hp)
  exact hUΓ x hx ξ hξ (vectorSobolevWaveFrontSet_quantizeDistribution_subset hc s T hp)

/-- **The `H^s` wave front set of a system by elliptic test operators.** For a `V`-valued
distribution `T` on `ℝⁿ` and real numbers `s` and `m`, the covector `(x₀, ξ₀)` lies outside
`WF_s(T)` if and only if some symbol `c` of order `m` with values in `V →L[ℂ] V`, whose
quantization has kernel supported near the diagonal and which is not characteristic at `(x₀, ξ₀)`,
gives `Op(c) T` empty `H^{s - m}` wave front set. -/
theorem notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (s m : ℝ) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.vectorSobolevWaveFrontSet s ↔
      ∃ (c : Symbol n V V m) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧
          (quantizeDistribution hc T).vectorSobolevWaveFrontSet (s - m) = ∅ := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, R, hc, hchar, hWF⟩ hp ↦ ?_⟩
  · obtain ⟨c, hc, h⟩ :=
      exists_notMem_characteristicSet_and_vectorSobolevWaveFrontSet_quantizeDistribution_eq_empty
        T hT m one_pos
    exact ⟨c, 1, hc, h⟩
  -- Microlocal Sobolev elliptic regularity: `WF_s(T) ⊆ WF_{s - m}(Op(c) T) ∪ Char(c)`.
  rw [← sub_add_cancel s m] at hp
  simpa [hWF, hchar] using
    vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet hc (s - m) T hp

/-- **The `H^s` wave front set of a system by test operators mapping into `H^{s - m}_loc`.** For a
`V`-valued distribution `T` on `ℝⁿ` and real numbers `s` and `m`, the covector `(x₀, ξ₀)` lies
outside `WF_s(T)` if and only if some symbol `c` of order `m` with values in `V →L[ℂ] V`, whose
quantization has kernel supported near the diagonal and which is not characteristic at `(x₀, ξ₀)`,
maps `T` into `H^{s - m}_loc`: `φ (ℓ ∘ Op(c) T) ∈ H^{s - m}` for every test function `φ` and every
component `ℓ`. -/
theorem notMem_vectorSobolevWaveFrontSet_iff_exists_memSobolev_cutoffTempered
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (s m : ℝ) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.vectorSobolevWaveFrontSet s ↔
      ∃ (c : Symbol n V V m) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧ ∀ (ℓ : V →L[ℂ] ℂ)
          (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)), MemSobolev (s - m) 2
            ((mapCLM (ℓ.restrictScalars ℝ) (quantizeDistribution hc T)).cutoffTempered φ) := by
  simp only [notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution T s m,
    vectorSobolevWaveFrontSet_eq_empty_iff,
    ← sobolevSingularSupport_eq_empty_iff_sobolevWaveFrontSet_eq_empty,
    sobolevSingularSupport_eq_empty_iff_forall_memSobolev_cutoffTempered]

/-- **The `H^s` wave front set of a system as an intersection of characteristic sets.** For a
`V`-valued distribution `T` on `ℝⁿ` and real numbers `s` and `m`, `WF_s(T)` is the intersection of
the characteristic sets of the symbols `c` of order `m` with values in `V →L[ℂ] V` whose
quantization has kernel supported near the diagonal and for which `Op(c) T` has empty `H^{s - m}`
wave front set. -/
theorem vectorSobolevWaveFrontSet_eq_iInter_characteristicSet
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (s m : ℝ) :
    T.vectorSobolevWaveFrontSet s = ⋂ (c : Symbol n V V m) (R : ℝ)
      (hc : c.HasNearDiagonalKernel R)
      (_ : (quantizeDistribution hc T).vectorSobolevWaveFrontSet (s - m) = ∅),
        c.characteristicSet := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp c R hc hWF ↦ ?_, fun h ↦ by_contra fun hp ↦ ?_⟩
  · by_contra hchar
    exact (notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution T s m).2
      ⟨c, R, hc, hchar, hWF⟩ hp
  · obtain ⟨c, R, hc, hchar, hWF⟩ :=
      (notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution T s m).1 hp
    exact hchar (h c R hc hWF)

/-! ### Scalar distributions -/

/-- **Elliptic test operators of order `m` detect `H^s` regular covectors.** If a distribution `T`
on `ℝⁿ` is microlocally `H^s` at `(x₀, ξ₀)`, then for every real order `m` and every `ε > 0` there
is a symbol `c` of order `m` whose quantization has kernel supported within distance `ε` of the
diagonal, not characteristic at `(x₀, ξ₀)`, such that `Op(c) T` has empty `H^{s - m}` wave front
set. This is the case `V = ℂ` of the statement for systems. -/
theorem exists_notMem_characteristicSet_and_sobolevWaveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.sobolevWaveFrontSet s) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n ℂ ℂ m) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).sobolevWaveFrontSet (s - m) = ∅ := by
  simpa only [vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet] using
    exists_notMem_characteristicSet_and_vectorSobolevWaveFrontSet_quantizeDistribution_eq_empty T
      (by rwa [vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet]) m hε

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
  simpa only [vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet] using
    notMem_vectorSobolevWaveFrontSet_iff_exists_quantizeDistribution T s m (x₀ := x₀) (ξ₀ := ξ₀)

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
  simpa only [vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet] using
    vectorSobolevWaveFrontSet_eq_iInter_characteristicSet T s m

end Symbol

end TauCeti
