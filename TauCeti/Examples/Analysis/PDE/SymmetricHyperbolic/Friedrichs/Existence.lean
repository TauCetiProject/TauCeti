/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Existence
public import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Transport
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Basic
import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Scheme

/-!
# Checks for existence with `A⁰ = 1`

Checks of the existence theory for transport `∂ₜu + ∂ₓu = 0` (`transportSystem 1`: `A¹ = 1`,
`B = 0`, `F = 0`) and the mesh ratio `μ = 1`, so `k = h`:

* The scheme is exact at grid points: the iterates are the translates `u^m(j) = u⁰(j − m)`
  (`friedrichsIter_transport_apply`, by `friedrichsStep_laxFriedrichs_of_mul_eq`), so for the
  samples of `u₀` they are the values `u₀(h j − m h)` of the exact solution
  (`friedrichsIter_transport_samples`).
* For Lipschitz `u₀` the space-time interpolants are within `4 K h` of the exact solution
  (`norm_timeInterp_transport_sub_le`), so they converge to it uniformly
  (`tendstoUniformlyOn_timeInterp_transport`). Hence every subsequential uniform limit, as
  produced by the compactness theorem `exists_strictMono_tendstoUniformlyOn_friedrichsIter`, equals
  the translate `u₀(x − t)` (`eq_transportSolution_of_tendstoUniformlyOn`); no uniqueness theorem
  is needed.
* The numerical propagation distance `(T + 1)/μ` dominates the true one `|a| (T + 1)` under the
  CFL condition `μ |a| ≤ 1` (`abs_mul_add_one_le_div`). The support radius of the interpolants in
  the compactness theorem is `R + 3 + (T + 1)/μ` in each coordinate; the additive `3` accounts for
  the lattice cells at the edge of the support.

The coefficients below are the samples of `transportSystem 1` (`transportSystem_A`,
`transportSystem_B`): `a = 1 • 1`, `b = 0`, and the sources are the samples `g = 0` of `F = 0`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.SymmetricHyperbolic.Examples

open LatticeGrid LatticeGrid.Examples

/-- **Exactness of the scheme for transport.** With `A¹ = 1`, `B = 0`, `F = 0` and `k = h`, the
iterates of Friedrichs' scheme are the translates `u^m(j) = u⁰(j − m)`. -/
theorem friedrichsIter_transport_apply {h : ℝ} (hh : h ≠ 0) (v₀ : State 1 1) (m : ℕ)
    (j : Fin 1 → ℤ) :
    friedrichsIter h h (fun _ _ _ ↦ (1 : ℝ) • 1) 0 0 v₀ m j = v₀ (j - m) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [friedrichsIter_succ, Pi.zero_apply, Pi.zero_apply,
      friedrichsStep_laxFriedrichs_of_mul_eq (by field_simp), ih]
    congr 1
    push_cast
    abel

variable {u₀ : ℝ → Fin 1 → ℝ} {R : ℝ}
  (hf : ∀ x : EuclideanSpace ℝ (Fin 1), u₀ (x 0) ≠ 0 → ∀ i, |x i| ≤ R)

/-- At the grid points the iterates started from the samples of `u₀` are the values
`u₀(h j − m h)` of the exact solution of transport. -/
theorem friedrichsIter_transport_samples {h : ℝ} (hh : 0 < h) (m : ℕ) (j : Fin 1 → ℤ) :
    friedrichsIter h h (fun _ _ _ ↦ (1 : ℝ) • 1) 0 0
      (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) m j =
      transportSolution 1 u₀ (m * h) (gridPoint h j) := by
  rw [friedrichsIter_transport_apply hh.ne', Finsupp.ofSupportFinite_coe, transportSolution_apply]
  simp only [comp_apply, gridPoint_apply, Pi.sub_apply, Pi.natCast_apply, Int.cast_sub,
    Int.cast_natCast]
  ring_nf

/-- **The interpolants approximate the exact solution.** For `u₀` Lipschitz with constant `K`
and `0 ≤ t ≤ T`, the space-time interpolant of the iterates is within `4 K h` of `u₀(x − t)`. -/
theorem norm_timeInterp_transport_sub_le {K : ℝ≥0} (hu₀ : LipschitzWith K u₀) {h T t : ℝ}
    (hh : 0 < h) (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖timeInterp h h ⌈T / h⌉₊ (fun m ↦ ⇑(friedrichsIter h h (fun _ _ _ ↦ (1 : ℝ) • 1) 0 0
        (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) m)) t x -
      transportSolution 1 u₀ t x‖ ≤ 4 * K * h := by
  have hlip (a b : ℝ) : ‖u₀ a - u₀ b‖ ≤ K * |a - b| := by
    simpa [dist_eq_norm, Real.dist_eq] using hu₀.dist_le_mul a b
  set V : ℕ → (Fin 1 → ℤ) → Fin 1 → ℝ := fun m ↦ ⇑(friedrichsIter h h
    (fun _ _ _ ↦ (1 : ℝ) • 1) 0 0 (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf))
    m)
  have hv (m : ℕ) (j : Fin 1 → ℤ) : V m j = u₀ (h * j 0 - m * h) := by
    simpa [V] using friedrichsIter_transport_samples hf hh m j
  set m := ⌊t / h⌋₊
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i ↦ h * interpIndex h x i
  have hm1 : (m : ℝ) * h ≤ t := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ht.1 hh.le))
  have hm2 : t < (m + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (t / h))
  have hTM : T ≤ ⌈T / h⌉₊ * h := le_ceil_div_mul hh
  have hy : |x 0 - y 0| ≤ h := by
    have h1 := interpIndex_add_interpFrac h x 0
    have h2 := interpFrac_nonneg h x 0
    have h3 := interpFrac_lt_one h x 0
    field_simp at h1
    simp only [y]
    rw [abs_le]
    constructor <;> nlinarith
  have hU := norm_timeInterp_sub_le (v := V) (L := K) (M := K) hh hh
    (fun m' _ i j ↦ by
      rw [hv, hv, Subsingleton.elim i 0]
      simpa [mul_add, abs_of_pos hh] using hlip (h * j 0 + h - m' * h) (h * j 0 - m' * h))
    (fun m' _ j ↦ by
      rw [hv, hv]
      simpa [add_mul, abs_of_pos hh] using hlip (h * j 0 - (m' * h + h)) (h * j 0 - m' * h))
    ⟨by positivity, hm1.trans (ht.2.trans hTM)⟩ ⟨ht.1, ht.2.trans hTM⟩ x y
  have hnode : m ≤ ⌈T / h⌉₊ := by
    exact_mod_cast (le_div_iff₀ hh).2 (hm1.trans ht.2) |>.trans (Nat.le_ceil _)
  rw [timeInterp_natCast_mul h hh hnode, interp_toLp_mul hh.ne', hv] at hU
  have hu := hlip (h * interpIndex h x 0 - m * h) (x 0 - t)
  calc _ ≤ ‖timeInterp h h ⌈T / h⌉₊ _ t x - u₀ (h * interpIndex h x 0 - m * h)‖ +
        ‖u₀ (h * interpIndex h x 0 - m * h) - u₀ (x 0 - t)‖ := by
        rw [transportSolution_apply, one_mul]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (K * |t - m * h| + K * |x 0 - y 0|) +
        K * |(h * interpIndex h x 0 - m * h) - (x 0 - t)| := by
        simpa using add_le_add hU hu
    _ ≤ 4 * K * h := by
        have hK : (0 : ℝ) ≤ K := K.property
        have h4 : |(h * interpIndex h x 0 - m * h) - (x 0 - t)| ≤ 2 * h := by
          simp only [y] at hy
          rw [abs_le] at hy ⊢
          constructor <;> linarith [hy.1, hy.2]
        rw [abs_of_nonneg (by linarith : 0 ≤ t - m * h)]
        nlinarith [mul_le_mul_of_nonneg_left hy hK, mul_le_mul_of_nonneg_left h4 hK]

/-- **Convergence to the exact solution.** For meshes `h_l → 0` and Lipschitz `u₀`, the
space-time interpolants of the scheme converge uniformly on `[0, T] × ℝ` to `u₀(x − t)`. -/
theorem tendstoUniformlyOn_timeInterp_transport {K : ℝ≥0} (hu₀ : LipschitzWith K u₀)
    {h : ℕ → ℝ} (hh : ∀ l, 0 < h l) (hh0 : Tendsto h atTop (𝓝 0)) (T : ℝ) :
    TendstoUniformlyOn (fun l (p : ℝ × EuclideanSpace ℝ (Fin 1)) ↦
      timeInterp (h l) (h l) ⌈T / h l⌉₊ (fun m ↦ ⇑(friedrichsIter (h l) (h l)
        (fun _ _ _ ↦ (1 : ℝ) • 1) 0 0
        (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint (hh l) hf)) m)) p.1 p.2)
      (uncurry (transportSolution 1 u₀)) atTop (Icc 0 T ×ˢ univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hh0).2 (ε / (4 * K + 1)) (by positivity)] with l hl p hp
  rw [dist_eq_norm, norm_sub_rev]
  have := (lt_div_iff₀ (by positivity)).1 hl
  calc _ ≤ 4 * K * h l := norm_timeInterp_transport_sub_le hf hu₀ (hh l) hp.1 p.2
    _ < ε := by nlinarith [hh l]

/-- **The limit is the translate.** For Lipschitz `u₀` vanishing outside `[−R, R]`, every uniform
limit along a subsequence `φ → ∞` of the space-time interpolants (as the compactness theorem
produces, with `φ` strictly monotone) equals the translated profile `u₀(x − t)` on `[0, T] × ℝ`.
For `C¹` data this translate is the classical solution of transport. -/
theorem eq_transportSolution_of_tendstoUniformlyOn {K : ℝ≥0} (hu₀ : LipschitzWith K u₀)
    {h : ℕ → ℝ} (hh : ∀ l, 0 < h l) (hh0 : Tendsto h atTop (𝓝 0)) {T : ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {u : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    (hu : TendstoUniformlyOn (fun l (p : ℝ × EuclideanSpace ℝ (Fin 1)) ↦
      timeInterp (h (φ l)) (h (φ l)) ⌈T / h (φ l)⌉₊ (fun m ↦ ⇑(friedrichsIter (h (φ l)) (h (φ l))
        (fun _ _ _ ↦ (1 : ℝ) • 1) 0 0
        (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint (hh (φ l)) hf)) m)) p.1 p.2)
      (uncurry u) atTop (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : EuclideanSpace ℝ (Fin 1)) :
    u t x = transportSolution 1 u₀ t x :=
  tendsto_nhds_unique (hu.tendsto_at (x := (t, x)) ⟨ht, mem_univ _⟩)
    (((tendstoUniformlyOn_timeInterp_transport hf hu₀ hh hh0 T).tendsto_at
      ⟨ht, mem_univ _⟩).comp hφ)

/-- **Propagation distances.** Under the CFL condition `μ |a| ≤ 1` the numerical propagation
distance `(T + 1)/μ` dominates the true one `|a| (T + 1)` of transport with speed `a`, so
`R + |a| (T + 1) ≤ R + (T + 1)/μ`. -/
theorem abs_mul_add_one_le_div {a μ T : ℝ} (hμ : 0 < μ) (hcfl : μ * |a| ≤ 1) (hT : 0 ≤ T + 1) :
    R + |a| * (T + 1) ≤ R + (T + 1) / μ := by
  rw [add_le_add_iff_left, le_div_iff₀ hμ]
  nlinarith

end TauCeti.SymmetricHyperbolic.Examples
