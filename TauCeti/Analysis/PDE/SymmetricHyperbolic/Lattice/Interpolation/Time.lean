/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Lipschitz
public import TauCeti.MeasureTheory.Function.CurveAction.Polygonal
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Space-time interpolation of a sequence of grid functions

For lattice functions `v 0, …, v N`, a mesh `h` and a time step `k`, `timeInterp h k N v` is the
polygonal interpolation `TauCeti.polygonalInterpolation 0 k N` of the points
`m ↦ interp h (v m) x`, where each `interp h (v m)` is multilinear on each spatial cell. For
`k > 0` it equals `interp h (v m)` at the time `m k`, `m ≤ N` (`timeInterp_natCast_mul`), and
is affine in `t` between two such times (`timeInterp_eq_of_mem_Icc`); at `t = 0` it is
`interp h (v 0)` (`timeInterp_apply_zero`). Before `0` and after `N k` it decays to `0` within
one step (`timeInterp_eq_of_le`, `timeInterp_eq_of_natCast_mul_le`). It is linear in the
sequence `v` (`timeInterp_zero`, `timeInterp_add`, `timeInterp_neg`, `timeInterp_sub`,
`timeInterp_smul`, `map_timeInterp`), and jointly continuous in `(t, x)`
(`continuous_uncurry_timeInterp`). Its increment over `q` cells in the direction `eᵢ` is
`h ∑_{l < q}` of the space-time interpolant of the forward difference quotients `D₊ᵢ v m`
(`timeInterp_add_natCast_mul_smul_single_sub`).
Through it the iterates of a difference scheme become functions on `[0, N k] × ℝⁿ`.

Bounds on the values, on the forward differences in space and on the increments in time make the
interpolant bounded and Lipschitz in `(t, x)` (`norm_timeInterp_le`, `norm_timeInterp_sub_le`),
and it vanishes outside a box when the grid functions do (`timeInterp_eq_zero_of_lt_abs`). For a
sequence of meshes with uniform such bounds and `N k ≥ T`, Arzelà–Ascoli gives a subsequence
along which the interpolants converge uniformly on `[0, T] × ℝⁿ`
(`exists_strictMono_tendstoUniformlyOn_timeInterp`).

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Filter Function Set Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n : ℕ}

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The space-time interpolant `U(t, x)` of the time levels `v 0, …, v N` with mesh `h` in
space and time step `k`: the polygonal interpolation in `t` of the interpolants `interp h (v m)`,
which are multilinear on each spatial cell. For `k > 0` it passes through `interp h (v m)` at the
times `m k`, `m ≤ N` (`timeInterp_natCast_mul`), and is affine in `t` between two such times. -/
noncomputable def timeInterp (h k : ℝ) (N : ℕ) (v : ℕ → (Fin n → ℤ) → E) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  polygonalInterpolation 0 k N (fun m ↦ interp h (v m) x) t

/-- The defining formula of the space-time interpolant. -/
theorem timeInterp_def (h k : ℝ) (N : ℕ) (v : ℕ → (Fin n → ℤ) → E) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N v t x = polygonalInterpolation 0 k N (fun m ↦ interp h (v m) x) t := by
  rw [timeInterp]

/-- At the time `m k`, for `m ≤ N`, the space-time interpolant is the interpolant of `v m`. -/
@[simp]
theorem timeInterp_natCast_mul (h : ℝ) {k : ℝ} (hk : 0 < k) {N m : ℕ} (hm : m ≤ N)
    (v : ℕ → (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N v (m * k) x = interp h (v m) x := by
  simpa [timeInterp_def] using
    polygonalInterpolation_apply_grid (a := 0) (fun m ↦ interp h (v m) x) hk hm

/-- At the time `0` the space-time interpolant is the interpolant of the initial level `v 0`. -/
@[simp]
theorem timeInterp_apply_zero (h : ℝ) {k : ℝ} (hk : 0 < k) (N : ℕ) (v : ℕ → (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) : timeInterp h k N v 0 x = interp h (v 0) x := by
  simpa only [Nat.cast_zero, zero_mul] using timeInterp_natCast_mul h hk N.zero_le v x

/-- **The affine formula on a time step.** On `[m k, (m + 1) k]`, for `m < N`, the space-time
interpolant is the affine segment from the interpolant of `v m` to that of `v (m + 1)`. -/
theorem timeInterp_eq_of_mem_Icc (h : ℝ) {k : ℝ} (hk : 0 < k) {N m : ℕ} (hm : m < N)
    (v : ℕ → (Fin n → ℤ) → E) {t : ℝ} (ht : t ∈ Icc (m * k) ((m + 1) * k))
    (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N v t x =
      interp h (v m) x + ((t - m * k) / k) • (interp h (v (m + 1)) x - interp h (v m) x) := by
  simpa [timeInterp_def] using
    polygonalInterpolation_eq_of_mem_Icc (a := 0) (fun m ↦ interp h (v m) x) hk hm
      (by simpa using ht)

/-- **Before the initial time.** For `t ≤ 0` the space-time interpolant is the interpolant of
`v 0` scaled by `max 0 (1 - |t| / k)`, which decreases from `1` at `0` to `0` at `-k`. -/
theorem timeInterp_eq_of_le (h : ℝ) {k : ℝ} (hk : 0 < k) (N : ℕ) (v : ℕ → (Fin n → ℤ) → E)
    {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N v t x = max 0 (1 - |t| / k) • interp h (v 0) x := by
  simpa only [timeInterp_def, sub_zero] using
    polygonalInterpolation_eq_of_le (N := N) (fun m ↦ interp h (v m) x) hk ht

/-- **After the final time.** For `t ≥ N k` the space-time interpolant is the interpolant of
`v N` scaled by `max 0 (1 - |t - N k| / k)`, which decreases from `1` at `N k` to `0` at
`(N + 1) k`. -/
theorem timeInterp_eq_of_natCast_mul_le (h : ℝ) {k : ℝ} (hk : 0 < k) {N : ℕ}
    (v : ℕ → (Fin n → ℤ) → E) {t : ℝ} (ht : N * k ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N v t x = max 0 (1 - |t - N * k| / k) • interp h (v N) x := by
  simpa only [timeInterp_def, zero_add] using
    polygonalInterpolation_eq_of_add_mul_le (a := 0) (fun m ↦ interp h (v m) x) hk
      (by rwa [zero_add])

/-- A linear map commutes with the space-time interpolant. -/
@[simp]
theorem map_timeInterp {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (L : E →ₗ[ℝ] E') (h k : ℝ)
    (N : ℕ) (v : ℕ → (Fin n → ℤ) → E) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    L (timeInterp h k N v t x) = timeInterp h k N (fun m j ↦ L (v m j)) t x := by
  simp only [timeInterp_def, map_polygonalInterpolation, map_interp]

/-- The space-time interpolant of the zero sequence is zero. -/
@[simp]
theorem timeInterp_zero (h k : ℝ) (N : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N (0 : ℕ → (Fin n → ℤ) → E) t x = 0 := by
  rw [timeInterp_def, ← polygonalInterpolation_zero (E := E) 0 k N t]
  congr 1 with m
  simp

/-- The space-time interpolant of a sum of sequences is the sum of their interpolants. -/
@[simp]
theorem timeInterp_add (h k : ℝ) (N : ℕ) (v w : ℕ → (Fin n → ℤ) → E) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N (v + w) t x = timeInterp h k N v t x + timeInterp h k N w t x := by
  rw [timeInterp_def, timeInterp_def, timeInterp_def, ← polygonalInterpolation_add]
  congr 1 with m
  simp

/-- The space-time interpolant of the negated sequence is the negated interpolant. -/
@[simp]
theorem timeInterp_neg (h k : ℝ) (N : ℕ) (v : ℕ → (Fin n → ℤ) → E) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : timeInterp h k N (-v) t x = -timeInterp h k N v t x := by
  rw [timeInterp_def, timeInterp_def, ← polygonalInterpolation_neg]
  congr 1 with m
  simp

/-- The space-time interpolant of a difference of sequences is the difference of their
interpolants. -/
@[simp]
theorem timeInterp_sub (h k : ℝ) (N : ℕ) (v w : ℕ → (Fin n → ℤ) → E) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k N (v - w) t x = timeInterp h k N v t x - timeInterp h k N w t x := by
  rw [timeInterp_def, timeInterp_def, timeInterp_def, ← polygonalInterpolation_sub]
  congr 1 with m
  simp

/-- The space-time interpolant of a sequence scaled by `c` is the interpolant scaled by `c`. -/
@[simp]
theorem timeInterp_smul (h k : ℝ) (N : ℕ) (c : ℝ) (v : ℕ → (Fin n → ℤ) → E) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : timeInterp h k N (c • v) t x = c • timeInterp h k N v t x := by
  rw [timeInterp_def, timeInterp_def, ← polygonalInterpolation_smul]
  congr 1 with m
  simp

/-- **Support**: if every lattice cell meeting the support of one of the grid functions lies in
the box `|xᵢ| ≤ R`, that is `h (|jᵢ| + 1) ≤ R` on the supports, then the space-time interpolant
vanishes outside that box, at every time. -/
theorem timeInterp_eq_zero_of_lt_abs {h k R : ℝ} (hh : 0 < h) {N : ℕ} {v : ℕ → (Fin n → ℤ) → E}
    (hv : ∀ m ≤ N, ∀ j ∈ support (v m), ∀ i, h * (|j i| + 1) ≤ R) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hx : R < |x i|) :
    timeInterp h k N v t x = 0 := by
  have hJ (m : ℕ) (hm : m ≤ N) : ∀ j ∈ support (v m), ∀ l, |j l| ≤ ⌊R / h⌋ - 1 := by
    intro j hj l
    have h1 : ((|j l| + 1 : ℤ) : ℝ) ≤ R / h := by
      rw [le_div_iff₀' hh]
      simpa using hv m hm j hj l
    have := Int.le_floor.2 h1
    omega
  have hxJ : h * ((⌊R / h⌋ - 1 : ℤ) + 1) < |x i| := by
    have := (le_div_iff₀ hh).1 (Int.floor_le (R / h))
    push_cast
    linarith
  rw [timeInterp_def, polygonalInterpolation_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [interp_eq_zero_of_lt_abs hh (hJ m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))) hxJ,
    smul_zero]

/-- **Continuity.** The space-time interpolant of any sequence of lattice functions is jointly
continuous in `(t, x)`, for every mesh and time step. -/
theorem continuous_uncurry_timeInterp [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (h k : ℝ) (N : ℕ) (v : ℕ → (Fin n → ℤ) → E) :
    Continuous (uncurry (timeInterp h k N v)) := by
  have hv : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ fun m ↦ interp h (v m) x :=
    continuous_pi fun m ↦ continuous_interp h (v m)
  exact ((continuous_polygonalInterpolation 0 k N).comp
    ((hv.comp continuous_snd).prodMk continuous_fst)).congr
      fun p ↦ (timeInterp_def h k N v p.1 p.2).symm

/-- **Shift identity in space and time.**
`U(t, x + q h eᵢ) − U(t, x) = h ∑_{l < q} Wᵢ(t, x + l h eᵢ)` for the space-time interpolant `U` of
`v m` and the space-time interpolant `Wᵢ` of `D₊ᵢ (v m)`. -/
theorem timeInterp_add_natCast_mul_smul_single_sub (h k : ℝ) (M : ℕ)
    (v : ℕ → (Fin n → ℤ) → E) (i : Fin n) (q : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k M v t (x + (q * h) • EuclideanSpace.single i 1) - timeInterp h k M v t x =
      h • ∑ l ∈ Finset.range q, timeInterp h k M (fun m ↦ fwdQuotFun h (Pi.single i 1) (v m)) t
        (x + (l * h) • EuclideanSpace.single i 1) := by
  simp only [timeInterp_def, polygonalInterpolation_def, ← Finset.sum_sub_distrib, ← smul_sub,
    interp_add_natCast_mul_smul_single_sub, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end Module

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {h k C L M : ℝ} {N : ℕ}
  {v : ℕ → (Fin n → ℤ) → E}

/-- **Bound**: the space-time interpolant is bounded by any bound on the grid functions. -/
theorem norm_timeInterp_le (hk : 0 < k) (hC : ∀ m ≤ N, ∀ j, ‖v m j‖ ≤ C) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖timeInterp h k N v t x‖ ≤ C := by
  rw [timeInterp_def]
  exact norm_polygonalInterpolation_le hk (fun m hm ↦ norm_interp_le h (hC m hm) x) t

/-- **Lipschitz bound in space and time**: if the forward differences of the grid functions are
bounded by `L h` and their increments by `M k`, then on `[0, N k] × ℝⁿ`
`‖U(t, x) − U(s, y)‖ ≤ M |t − s| + L Σᵢ |xᵢ − yᵢ|`. -/
theorem norm_timeInterp_sub_le (hh : 0 < h) (hk : 0 < k)
    (hL : ∀ m ≤ N, ∀ i j, ‖v m (j + Pi.single i 1) - v m j‖ ≤ L * h)
    (hM : ∀ m < N, ∀ j, ‖v (m + 1) j - v m j‖ ≤ M * k) {s t : ℝ}
    (hs : s ∈ Icc 0 (N * k)) (ht : t ∈ Icc 0 (N * k)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖timeInterp h k N v t x - timeInterp h k N v s y‖ ≤ M * |t - s| + L * ∑ i, |x i - y i| := by
  have hx : ‖timeInterp h k N v t x - timeInterp h k N v t y‖ ≤ L * ∑ i, |x i - y i| := by
    rw [timeInterp_def, timeInterp_def, ← polygonalInterpolation_sub]
    refine norm_polygonalInterpolation_le hk (fun m hm ↦ ?_) t
    -- `norm_interp_sub_le` needs a normed group: pass to the separation quotient of `E`.
    have := norm_interp_sub_le h (v := fun j ↦ SeparationQuotient.mk (v m j))
      (fun i j ↦ by simpa [← SeparationQuotient.mk_sub] using hL m hm i j) x y
    have hmk (z : EuclideanSpace ℝ (Fin n)) : interp h (fun j ↦ SeparationQuotient.mk (v m j)) z =
        SeparationQuotient.mk (interp h (v m) z) := by
      simpa only [ContinuousLinearMap.coe_coe, SeparationQuotient.mkCLM_apply] using
        (map_interp (SeparationQuotient.mkCLM ℝ E).toLinearMap h (v m) z).symm
    rw [hmk, hmk] at this
    simpa [← SeparationQuotient.mk_sub, abs_of_pos hh, hh.ne'] using this
  have ht' : ‖timeInterp h k N v t y - timeInterp h k N v s y‖ ≤ M * |t - s| := by
    rw [timeInterp_def, timeInterp_def]
    refine (norm_polygonalInterpolation_sub_le (L := M * k) (fun m hm ↦ ?_)
      (by rwa [zero_add]) (by rwa [zero_add])).trans_eq ?_
    · rw [← interp_sub]
      exact norm_interp_le h (hM m hm) y
    · rw [mul_div_cancel_right₀ _ hk.ne']
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (timeInterp h k N v t y) _
    _ ≤ _ := add_le_add hx ht'
    _ = _ := add_comm _ _

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h k T L M : ℝ} {N : ℕ}
  {v : ℕ → (Fin n → ℤ) → E}

/-- With the time projected onto `[0, T] ⊆ [0, N k]`, the space-time interpolant is Lipschitz on
`ℝ × ℝⁿ`, with a constant depending only on the bounds `L` and `M`. -/
private theorem lipschitzWith_timeInterp_projIcc (hT : 0 ≤ T) (hTN : T ≤ N * k) (hh : 0 < h)
    (hk : 0 < k) (hL : ∀ m ≤ N, ∀ i j, ‖v m (j + Pi.single i 1) - v m j‖ ≤ L * h)
    (hM : ∀ m < N, ∀ j, ‖v (m + 1) j - v m j‖ ≤ M * k) :
    LipschitzWith (max M 0 + √n * |L|).toNNReal
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ timeInterp h k N v (projIcc 0 T hT p.1) p.2 := by
  have hc (s : ℝ) : (projIcc 0 T hT s : ℝ) ∈ Icc 0 (N * k) :=
    Icc_subset_Icc_right hTN (projIcc 0 T hT s).property
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal']
  refine (norm_timeInterp_sub_le hh hk hL hM (hc q.1) (hc p.1) p.2 q.2).trans ?_
  have hd := Prod.dist_eq (x := p) (y := q)
  have h1 : |(projIcc 0 T hT p.1 : ℝ) - projIcc 0 T hT q.1| ≤ dist p q :=
    (abs_projIcc_sub_projIcc hT).trans (by rw [← Real.dist_eq, hd]; exact le_max_left _ _)
  have h2 : ∑ i, |p.2 i - q.2 i| ≤ √n * dist p q := by
    have := PiLp.sum_norm_le_sqrt_card_mul_norm (p.2 - q.2)
    simp only [PiLp.sub_apply, Fintype.card_fin, ← dist_eq_norm] at this
    exact this.trans (by gcongr; rw [hd]; exact le_max_right _ _)
  have h0 := mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg
    ((projIcc 0 T hT p.1 : ℝ) - projIcc 0 T hT q.1))
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self L)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (p.2 i - q.2 i))
  nlinarith [mul_le_mul_of_nonneg_left h1 (le_max_right M 0),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg L),
    mul_le_mul_of_nonneg_right (le_max_left (max M 0 + √n * |L|) 0) (dist_nonneg (x := p) (y := q))]

/-- **Arzelà–Ascoli for space-time interpolants.** Let `h l, k l > 0` be meshes and time steps
and `N l` numbers of steps with `N l * k l ≥ T`, and let the grid functions `v l m`, `m ≤ N l`,
satisfy, uniformly in `l`, the hypotheses of `norm_timeInterp_le`, `norm_timeInterp_sub_le` and
`timeInterp_eq_zero_of_lt_abs`, with values in a finite-dimensional space. Then along a
subsequence the space-time interpolants converge uniformly on `[0, T] × ℝⁿ` to a function
continuous there and vanishing outside the box `|xᵢ| ≤ R`. -/
theorem exists_strictMono_tendstoUniformlyOn_timeInterp [FiniteDimensional ℝ E] {h k : ℕ → ℝ}
    {N : ℕ → ℕ} (hh : ∀ l, 0 < h l) (hk : ∀ l, 0 < k l) (hN : ∀ l, T ≤ N l * k l)
    {v : ℕ → ℕ → (Fin n → ℤ) → E} {R : ℝ} (hC : ∀ l, ∀ m ≤ N l, ∀ j, ‖v l m j‖ ≤ C)
    (hL : ∀ l, ∀ m ≤ N l, ∀ i j, ‖v l m (j + Pi.single i 1) - v l m j‖ ≤ L * h l)
    (hM : ∀ l, ∀ m < N l, ∀ j, ‖v l (m + 1) j - v l m j‖ ≤ M * k l)
    (hR : ∀ l, ∀ m ≤ N l, ∀ j ∈ support (v l m), ∀ i, h l * (|j i| + 1) ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → EuclideanSpace ℝ (Fin n) → E,
      ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) ∧ (∀ t x i, R < |x i| → w t x = 0) ∧
      TendstoUniformlyOn (fun l p ↦ timeInterp (h (φ l)) (k (φ l)) (N (φ l)) (v (φ l)) p.1 p.2)
        (uncurry w) atTop (Icc 0 T ×ˢ univ) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨id, strictMono_id, 0, by simp [Icc_eq_empty_of_lt hT, tendstoUniformlyOn_empty]⟩
  set G : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → E :=
    fun l p ↦ timeInterp (h l) (k l) (N l) (v l) (projIcc 0 T hT p.1) p.2
  have hequi : EquicontinuousOn G univ :=
    (LipschitzOnWith.uniformEquicontinuousOn G _ fun l ↦ (lipschitzWith_timeInterp_projIcc hT
      (hN l) (hh l) (hk l) (hL l) (hM l)).lipschitzOnWith).equicontinuousOn
  obtain ⟨φ, hφ, g, hgc, hconv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    isOpen_univ hequi fun p _ ↦ ⟨_, isCompact_closedBall 0 C, fun l ↦
      mem_closedBall_zero_iff.2 (norm_timeInterp_le (hk l) (hC l) _ p.2)⟩
  have hz (l : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) (i : Fin n) (hp : R < |p.2 i|) :
      G l p = 0 :=
    timeInterp_eq_zero_of_lt_abs (hh l) (hR l) _ hp
  have hg0 (p : ℝ × EuclideanSpace ℝ (Fin n)) (i : Fin n) (hp : R < |p.2 i|) : g p = 0 :=
    tendsto_nhds_unique (hconv.tendsto_at (mem_univ p))
      (tendsto_const_nhds.congr fun l ↦ (hz _ p i hp).symm)
  have hKc :
      IsCompact (Icc 0 T ×ˢ (WithLp.toLp 2 '' Metric.closedBall (0 : Fin n → ℝ) (max R 0))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _))
  have hK := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hconv _
    (subset_univ _) hKc
  refine ⟨φ, hφ, curry g, by simpa using (continuousOn_univ.1 hgc).continuousOn,
    fun t x i hx ↦ hg0 (t, x) i hx, ?_⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
    (Metric.tendstoUniformlyOn_iff.1 hK ε hε).mono fun l hl p hp ↦ ?_
  have hGp : timeInterp (h (φ l)) (k (φ l)) (N (φ l)) (v (φ l)) p.1 p.2 = G (φ l) p := by
    simp only [G, projIcc_of_mem hT hp.1]
  rw [uncurry_curry, hGp]
  by_cases hp' : ∃ i, R < |p.2 i|
  · obtain ⟨i, hi⟩ := hp'
    rwa [hg0 p i hi, hz _ p i hi, dist_self]
  refine hl p ⟨hp.1, WithLp.ofLp p.2, mem_closedBall_zero_iff.2 ?_, by simp⟩
  simp only [not_exists, not_lt] at hp'
  exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i ↦
    (Real.norm_eq_abs _).trans_le ((hp' i).trans (le_max_left _ _))

end Normed

end TauCeti.SymmetricHyperbolic.LatticeGrid
