/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import Mathlib.Analysis.Asymptotics.Completion
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Paths with square-integrable defect accumulate at chords

Let `X : ℝ → V → V` be a continuous time-dependent vector field on a real normed space, and let
`L₀` and `L₁` be closed subsets of `V`. A *chord* from `L₀` to `L₁` is a solution
`x : [0, 1] → V` of `x' = X(t, x)` with `x(0) ∈ L₀` and `x(1) ∈ L₁`. Let `u : ℝ × ℝ → V` be `C¹`
on the half-plane `s > a`, whose paths `t ↦ u(s, t)`, `t ∈ [0, 1]`, run from `L₀` to `L₁` and stay
in a compact set `K`. Measure how far the path at `s` is from solving `x' = X(t, x)` by the
defect `∂_t u(s, t) - X(t, u(s, t))` of `TauCeti.sliceDefect`. If the square of its norm has
finite integral over the half-strip `(a, ∞) × [0, 1]`, then there are a chord `x` in `K` and times
`s_n → ∞` along which the paths `t ↦ u(s_n, t)` converge to `x` uniformly on `[0, 1]`
(`TauCeti.exists_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top`). Reflecting
`(s, t) ↦ (-s, t)` gives the same statement on a half-strip `s < a` as `s → -∞`
(`TauCeti.exists_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_Iio_ne_top`).

The main step holds for a sequence of maps `u n`, each `C¹` on its own half-plane `s > a n`, with
paths at times `s_n` whose `L²` defects tend to `0`: a subsequence of these paths converges
uniformly on `[0, 1]` to a chord
(`TauCeti.exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral`). This is the form
needed along the necks of a sequence of Floer strips.

These are the chord counterparts of the results of `TauCeti.Analysis.ODE.PeriodicOrbitLimit` for
periodic loops, and their proofs follow the same plan. By the Cauchy–Schwarz inequality the paths
with squared defect integral at most `1` share the modulus of continuity `B h + √h`, where `B`
bounds `X` on `[0, 1] × K` (`TauCeti.dist_le_mul_add_sqrt_of_integral_norm_sq_sliceDefect_le_one`),
so the Arzelà–Ascoli theorem on `[0, 1]`
(`TauCeti.exists_tendstoUniformlyOn_Icc_subseq_of_modulus`) gives a subsequence converging
uniformly on `[0, 1]`. The integral equation `x(t) - x(0) = ∫₀ᵗ X(τ, x(τ)) dτ` passes to the limit
(`TauCeti.sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map`), and the end points of the
limit lie in `L₀` and `L₁` because these sets are closed. Since only the values of `u` on the strip
`t ∈ [0, 1]` enter the conclusions, the map `u` may be any `C¹` extension of a map given on the
half-strip.

The statements are the asymptotic step for Floer strips with Lagrangian boundary conditions: for a
solution of `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` with `u(s, 0) ∈ L₀` and `u(s, 1) ∈ L₁`, the defect
is `J ∂_s u`, whose square integral is controlled by the energy, so finite-energy strips accumulate
at Hamiltonian chords at their ends.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988),
  the convergence of finite-energy strips at their ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, the corresponding argument for periodic orbits.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : ℝ → V → V} {u : ℝ × ℝ → V} {a : ℝ} {K L₀ L₁ : Set V}

/-- **Paths with small defect converge to chords.** Let `X` be a continuous time-dependent vector
field, `L₀` and `L₁` closed sets, and let `u n` be `C¹` on the half-planes `s > a n`. Let
`s_n > a n` be times at which the paths `t ↦ u n (s_n, t)`, `t ∈ [0, 1]`, run from `L₀` to `L₁` and
lie in a compact set `K`. If the `L²` norm of the defect `∂_t u n - X(t, u n)` over the path of
`u n` at `s_n` tends to `0`, then a subsequence of the paths converges uniformly on `[0, 1]` to a
solution `x` of `x' = X(t, x)` on `[0, 1]` in `K`, with `x(0) ∈ L₀` and `x(1) ∈ L₁`. The maps may be
one map `u`, as at the end of a single half-strip, or a sequence of maps, as along the necks of a
sequence of Floer strips. -/
theorem exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral {u : ℕ → ℝ × ℝ → V}
    {a : ℕ → ℝ} (hu : ∀ n, ContDiffOn ℝ 1 (u n) (Ioi (a n) ×ˢ univ))
    (hX : Continuous (uncurry X)) {φ : ℕ → ℝ} (hφa : ∀ n, a n < φ n) (hK : IsCompact K)
    (huK : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, u n (φ n, t) ∈ K) (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    (hu₀ : ∀ n, u n (φ n, 0) ∈ L₀) (hu₁ : ∀ n, u n (φ n, 1) ∈ L₁)
    (hφ : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u n) (φ n, t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun n t ↦ u (ψ n) (φ (ψ n), t)) x atTop (Icc 0 1) := by
  -- A bound for `X` on `[0, 1] × K`.
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hX.continuousOn
  -- Pass to the tail of the sequence on which the squared defect integral is at most `1`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually (gt_mem_nhds zero_lt_one))
  set y : ℕ → ℝ → V := fun n t ↦ u (N + n) (φ (N + n), t)
  -- The paths share the modulus of continuity `h ↦ B h + √h` on `[0, 1]`.
  have hmod : ∀ n, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, t₁ ≤ t₂ →
      dist (y n t₂) (y n t₁) ≤ B * (t₂ - t₁) + √(t₂ - t₁) := fun n _ ht₁ _ ht₂ ht ↦
    dist_le_mul_add_sqrt_of_integral_norm_sq_sliceDefect_le_one (hu _) hX (hφa (N + n))
      (fun t ht ↦ hB (t, _) ⟨ht, huK _ t ht⟩) (hN _ (Nat.le_add_right N n)).le ht₁ ht₂ ht
  have hρ : Tendsto (fun h : ℝ ↦ B * h + √h) (𝓝 0) (𝓝 0) := by
    have hb : Continuous fun h : ℝ ↦ B * h + √h :=
      (continuous_const.mul continuous_id).add Real.continuous_sqrt
    simpa using hb.tendsto 0
  obtain ⟨ψ', hψ', x, hxcont, hux'⟩ :=
    exists_tendstoUniformlyOn_Icc_subseq_of_modulus hK (fun n ↦ huK (N + n)) hρ hmod
  set ψ : ℕ → ℕ := fun n ↦ N + ψ' n
  have hψ : StrictMono ψ := fun m n h ↦ Nat.add_lt_add_left (hψ' h) N
  have hux : TendstoUniformlyOn (fun n t ↦ u (ψ n) (φ (ψ n), t)) x atTop (Icc 0 1) := hux'
  have hdef : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u (ψ n)) (φ (ψ n), t)‖ ^ 2)
      atTop (𝓝 0) :=
    hφ.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ N) hψ'.tendsto_atTop)
  -- The limit stays in the closed sets `K`, `L₀` and `L₁`.
  have hlim {S : Set V} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (huS : ∀ n, u n (φ n, t) ∈ S) : x t ∈ S :=
    hS.mem_of_tendsto (hux.tendsto_at ht) (Eventually.of_forall fun n ↦ huS (ψ n))
  have hxK : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K := fun t ht ↦
    hlim hK.isClosed ht fun n ↦ huK n t ht
  -- In the completion `ι : V → V̂`, the limit solves the integral equation on `[0, 1]`, hence
  -- `(ι ∘ x)' = ι (X(t, x))` within `[0, 1]`; as `ι` is isometric, `x' = X(t, x)` within `[0, 1]`.
  set ι : V →L[ℝ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ι (x t) - ι (x 0) = ∫ τ in (0 : ℝ)..t, ι (X τ (x τ)) :=
    fun t ht ↦ sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map ι
      (fun n ↦ hu (ψ n)) hX (fun n ↦ hφa (ψ n)) hK (fun n ↦ huK (ψ n)) hdef
      (fun t ht ↦ hux.tendsto_at ht) ht
  have hY : ContinuousOn (fun τ ↦ ι (X τ (x τ))) (Icc 0 1) :=
    ι.continuous.comp_continuousOn (hX.comp_continuousOn (continuousOn_id.prodMk hxcont))
  refine ⟨ψ, hψ, x, hlim hL₀ ⟨le_rfl, zero_le_one⟩ hu₀, hlim hL₁ ⟨zero_le_one, le_rfl⟩ hu₁, hxK,
    fun t ht ↦ ?_, hux⟩
  have h : HasDerivWithinAt (fun τ ↦ ι (x τ)) (ι (X t (x t))) (Icc 0 1) t :=
    ((intervalIntegral.hasDerivWithinAt_integral hY ⟨le_rfl, zero_le_one⟩ ht).const_add
      (ι (x 0))).congr_of_mem (fun τ hτ ↦ by rw [← hint τ hτ, add_sub_cancel]) ht
  rw [hasDerivWithinAt_iff_isLittleO] at h ⊢
  rw [← Asymptotics.isLittleO_completion_left]
  simpa [ι, UniformSpace.Completion.coe_sub] using h

/-- **Finite-defect half-strips accumulate at chords.** Let `X` be a continuous time-dependent
vector field, `L₀` and `L₁` closed sets, and let `u` be `C¹` on the half-plane `s > a`, whose paths
`t ↦ u(s, t)`, `t ∈ [0, 1]`, run from `L₀` to `L₁` and lie in a compact set `K`. If the squared
defect `‖∂_t u - X(t, u)‖²` has finite integral over the half-strip `(a, ∞) × [0, 1]`, then there
are a solution `x` of `x' = X(t, x)` on `[0, 1]` in `K` with `x(0) ∈ L₀` and `x(1) ∈ L₁`, and times
`s_n → ∞`, `s_n > a`, along which the paths `t ↦ u(s_n, t)` converge to `x` uniformly on
`[0, 1]`. -/
theorem exists_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, a < s → u (s, 0) ∈ L₀) (hu₁ : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
        TendstoUniformlyOn (fun n t ↦ u (φ n, t)) x atTop (Icc 0 1) := by
  obtain ⟨φ, hφa, hφ, hdef⟩ := exists_tendsto_integral_norm_sq_sliceDefect hu hX hfin
  obtain ⟨ψ, hψ, x, hx₀, hx₁, hxK, hx, hux⟩ :=
    exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral (u := fun _ ↦ u)
      (a := fun _ ↦ a) (fun _ ↦ hu) hX hφa hK (fun n ↦ huK (φ n) (hφa n)) hL₀ hL₁
      (fun n ↦ hu₀ (φ n) (hφa n)) (fun n ↦ hu₁ (φ n) (hφa n)) hdef
  exact ⟨x, hx₀, hx₁, hxK, hx, φ ∘ ψ, fun n ↦ hφa (ψ n), hφ.comp hψ.tendsto_atTop, hux⟩

/-- **Finite-defect half-strips accumulate at chords, at the negative end.** Let `X` be a
continuous time-dependent vector field, `L₀` and `L₁` closed sets, and let `u` be `C¹` on the
half-plane `s < a`, whose paths `t ↦ u(s, t)`, `t ∈ [0, 1]`, run from `L₀` to `L₁` and lie in a
compact set `K`. If the squared defect has finite integral over the half-strip
`(-∞, a) × [0, 1]`, then there are a solution `x` of `x' = X(t, x)` on `[0, 1]` in `K` with
`x(0) ∈ L₀` and `x(1) ∈ L₁`, and times `s_n → -∞`, `s_n < a`, along which the paths
`t ↦ u(s_n, t)` converge to `x` uniformly on `[0, 1]`. -/
theorem exists_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_Iio_ne_top
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, s < a → u (s, 0) ∈ L₀) (hu₁ : ∀ s, s < a → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, φ n < a) ∧ Tendsto φ atTop atBot ∧
        TendstoUniformlyOn (fun n t ↦ u (φ n, t)) x atTop (Icc 0 1) := by
  -- Apply the statement at the positive end to the reflected map `(s, t) ↦ u(-s, t)`.
  have hneg (s : ℝ) (hs : -a < s) : -s < a := by linarith
  obtain ⟨x, hx₀, hx₁, hxK, hx, φ, hφa, hφ, hux⟩ :=
    exists_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top (u := fun w ↦ u (-w.1, w.2))
      (a := -a) (by simpa using contDiffOn_comp_neg_fst hu) hX hK
      (fun s hs ↦ huK (-s) (hneg s hs)) hL₀ hL₁ (fun s hs ↦ hu₀ (-s) (hneg s hs))
      (fun s hs ↦ hu₁ (-s) (hneg s hs)) (by rwa [setLIntegral_norm_sq_sliceDefect_comp_neg_fst])
  exact ⟨x, hx₀, hx₁, hxK, hx, fun n ↦ -φ n, fun n ↦ hneg (φ n) (hφa n),
    tendsto_neg_atTop_atBot.comp hφ, hux⟩

end TauCeti
