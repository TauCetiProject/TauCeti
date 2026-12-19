/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.DeLeeuw
public import TauCeti.Analysis.Fourier.Multiplier.TorusRestriction
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Torus transference for homogeneous symbols

Let `m : ℝᵈ → 𝓛(X, Y)` be homogeneous of degree zero and strongly continuous off the origin.
Its lattice values `k ↦ m k` act on trigonometric polynomials `∑ₖ eₖ ⊗ cₖ` of `Lᵖ(𝕋ᵈ; X)`.
Restriction of Euclidean multipliers to the torus needs a Lebesgue point at each lattice point,
and the origin is in general not one: a homogeneous symbol is continuous there only if it is
constant. Here the zero mode is the value `m 0`, required only to lie, on every vector, in the
closed convex hull of the values of `m` off the origin; the spherical average is the canonical
choice.

For `1 < p < ∞` and every constant `C`, the following are then equivalent: `m` is a Fourier
multiplier on `Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C`; the lattice values satisfy the
polynomial bound with constant `C` on all trigonometric polynomials; they satisfy it on the
mean-zero ones. So the optimal constants of the three bounds, the Euclidean, full-torus and
mean-zero torus multiplier norms of `m`, coincide.

The torus step is `TauCeti.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le_of_homogeneous`.
Dilating the frequencies of a polynomial by a large integer `N` and shifting them by a nonzero
lattice point `v` preserves `Lᵖ` norms and yields a mean-zero polynomial. On it the lattice
symbol acts on the zero mode by `m v` and on the mode `k ≠ 0` by `m (k + v / N)`, which tends to
`m k`. So the mean-zero bound gives the full bound with zero mode `m v`. Homogeneity and density
of lattice directions extend this to every value `m ξ`, `ξ ≠ 0`, and the bound is preserved by
closed convex combinations of the zero mode.

## Main results

* `TauCeti.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le_of_homogeneous`: the mean-zero torus
  bound gives the full torus bound.
* `TauCeti.fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le`: the Euclidean bound
  is equivalent to the full torus bound.
* `TauCeti.fourierMultiplierBound_iff_forall_zero_notMem_eLpNorm_sum_mFourier_smul_le`: the
  Euclidean bound is equivalent to the mean-zero torus bound.
* `TauCeti.fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le_of_sphereAverage`: the
  same for the spherical average as zero mode.

## References

* K. de Leeuw, *On Lᵖ multipliers*, Ann. of Math. (2) 81 (1965), 364–379.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public section

open MeasureTheory Filter Set
open _root_.UnitAddTorus
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {d : Type*} [Fintype d]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {p : ℝ≥0∞} {C : ℝ≥0}

/-! ### From mean-zero polynomials to all polynomials -/

omit [CompleteSpace Y] in
/-- Changing the coefficients of a trigonometric polynomial changes its `Lᵖ` seminorm by at most
the sum of the norms of the changes. -/
private theorem eLpNorm_sum_mFourier_smul_le_add (hp : 1 ≤ p) (s : Finset (d → ℤ))
    (b b' : (d → ℤ) → Y) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • b k) p volume ≤
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • b' k) p volume +
        ENNReal.ofReal (∑ k ∈ s, ‖b k - b' k‖) := by
  have hsplit : (fun t ↦ ∑ k ∈ s, mFourier k t • b k) =
      (fun t ↦ ∑ k ∈ s, mFourier k t • b' k) + fun t ↦ ∑ k ∈ s, mFourier k t • (b k - b' k) := by
    ext t
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [ofReal_norm]
  exact (eLpNorm_add_le hp).trans
    (add_le_add le_rfl (UnitAddTorus.eLpNorm_sum_mFourier_smul_le_sum_eNorm s _))

section ZeroMode

variable (hp : 1 ≤ p) (hhom : ∀ r : ℝ, 0 < r → ∀ ξ, m (r • ξ) = m ξ)
  (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
  (hC : ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
  (s : Finset (d → ℤ)) (c : (d → ℤ) → X)

/-- The admissible values of the zero output coefficient: those for which the polynomial with
output coefficients `m k (c k)` at the modes `k ≠ 0` satisfies the bound with constant `C`. -/
private def zeroModeSet : Set Y :=
  {y | eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t •
    Function.update (fun n ↦ m (latticePoint n) (c n)) 0 y k) p volume ≤
      C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume}

omit [CompleteSpace X] [CompleteSpace Y] in
include hp in
private theorem convex_zeroModeSet : Convex ℝ (zeroModeSet (m := m) (p := p) (C := C) s c) := by
  intro y hy z hz a b ha hb hab
  simp only [zeroModeSet, mem_ofPred_eq] at hy hz ⊢
  set b₀ : (d → ℤ) → Y := fun n ↦ m (latticePoint n) (c n)
  have hupd : Function.update b₀ 0 (a • y + b • z) =
      a • Function.update b₀ 0 y + b • Function.update b₀ 0 z := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [Function.update_of_ne hn, ← add_smul, hab]
  have hsum : (fun t ↦ ∑ k ∈ s, mFourier k t • Function.update b₀ 0 (a • y + b • z) k) =
      a • (fun t ↦ ∑ k ∈ s, mFourier k t • Function.update b₀ 0 y k) +
        b • fun t ↦ ∑ k ∈ s, mFourier k t • Function.update b₀ 0 z k := by
    ext t
    simp only [hupd, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    simp only [smul_comm (a : ℝ), smul_comm (b : ℝ)]
  rw [hsum]
  refine (eLpNorm_add_le hp).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]
  calc
    _ ≤ ‖a‖ₑ * (C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume) +
        ‖b‖ₑ * (C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume) := by gcongr
    _ = _ := by
      rw [← add_mul, Real.eNorm_of_nonneg ha, Real.eNorm_of_nonneg hb,
        ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

omit [CompleteSpace X] [CompleteSpace Y] in
include hp in
private theorem isClosed_zeroModeSet : IsClosed (zeroModeSet (m := m) (p := p) (C := C) s c) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  simp only [zeroModeSet, mem_ofPred_eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy ε hε
  refine (eLpNorm_sum_mFourier_smul_le_add hp s _
    (Function.update (fun n ↦ m (latticePoint n) (c n)) 0 z)).trans (add_le_add hz ?_)
  have hterm (k : d → ℤ) :
      ‖Function.update (fun n ↦ m (latticePoint n) (c n)) 0 y k -
        Function.update (fun n ↦ m (latticePoint n) (c n)) 0 z k‖ =
        if k = 0 then ‖y - z‖ else 0 := by
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  calc
    _ ≤ ENNReal.ofReal ‖y - z‖ := by gcongr; split_ifs <;> simp
    _ ≤ ε := by
      rw [← dist_eq_norm]
      simpa using ENNReal.ofReal_le_ofReal hyz.le

omit [Fintype d] in
/-- The lattice point of `N • k + v` is `N` times the lattice point of `k` plus that of `v`. -/
private theorem latticePoint_zsmul_add (N : ℤ) (k v : d → ℤ) :
    latticePoint (N • k + v) = (N : ℝ) • latticePoint k + latticePoint v := by
  ext i
  simp

omit [CompleteSpace X] [CompleteSpace Y] in
include hC in
/-- For a nonzero lattice point `v` and all large `N`, the lattice symbol obeys the bound on the
polynomial with coefficients `c k` at the frequencies `N • k + v`, all of which are nonzero. Read
through the dilation, its output has coefficients `m (N • k + v) (c k)` at the frequencies `k`. -/
private theorem eventually_eLpNorm_sum_mFourier_smul_symbol_zsmul_add_le {v : d → ℤ}
    (hv : v ≠ 0) : ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (latticePoint ((N : ℤ) • k + v)) (c k)) p
        volume ≤ C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hv
  filter_upwards [eventually_all.2 fun i ↦ eventually_gt_atTop (v i).natAbs] with N hN
  have hN0 : (N : ℤ) ≠ 0 := by
    have := hN i₀
    omega
  have hinj : Set.InjOn (fun k : d → ℤ ↦ (N : ℤ) • k + v) s := fun k _ l _ h ↦
    smul_right_injective _ hN0 (add_right_cancel h)
  -- No frequency `N • k + v` vanishes, since `N` exceeds every coordinate of `v`.
  have h0 : (0 : d → ℤ) ∉ s.image fun k ↦ (N : ℤ) • k + v := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro k _ hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hv (by simpa using hk)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk0
    have hki : (N : ℤ) * k i = -v i := by
      have := congrFun hk i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      omega
    have habs : (v i).natAbs = N * (k i).natAbs := by
      rw [← Int.natAbs_neg, ← hki, Int.natAbs_mul, Int.natAbs_natCast]
    have := hN i
    have : 1 ≤ (k i).natAbs := Int.natAbs_pos.mpr hi
    nlinarith
  have hc (k : d → ℤ) : (fun i ↦ (((N : ℤ) • k + v) i - v i) / N) = k := by
    ext i
    simp [Int.mul_ediv_cancel_left _ hN0]
  have := hC _ h0 fun n ↦ c fun i ↦ (n i - v i) / N
  simp only [Finset.sum_image hinj, hc] at this
  rwa [UnitAddTorus.eLpNorm_sum_mFourier_zsmul_add_smul hN0,
    UnitAddTorus.eLpNorm_sum_mFourier_zsmul_add_smul hN0] at this

omit [CompleteSpace X] [CompleteSpace Y] in
include hhom hm in
/-- As `N → ∞`, the coefficients `m (N • k + v) (c k)` converge to `m k (c k)` for `k ≠ 0`, and
equal `m v (c 0)` for `k = 0`. -/
private theorem tendsto_sum_norm_update_sub_symbol_zsmul_add (v : d → ℤ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ s,
      ‖Function.update (fun n ↦ m (latticePoint n) (c n)) 0 (m (latticePoint v) (c 0)) k -
        m (latticePoint ((N : ℤ) • k + v)) (c k)‖) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _k ∈ s, (0 : ℝ) by simp]
  refine tendsto_finsetSum s fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk' : latticePoint k ≠ 0 := fun h ↦ hk (funext fun i ↦ by simpa using congrArg (· i) h)
  have hseq : Tendsto (fun N : ℕ ↦ latticePoint k + (N : ℝ)⁻¹ • latticePoint v) atTop
      (𝓝 (latticePoint k)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const
        (latticePoint v))
  have hcont := ((hm (c k)).continuousAt (isOpen_compl_singleton.mem_nhds hk')).tendsto.comp hseq
  rw [tendsto_iff_norm_sub_tendsto_zero] at hcont
  refine hcont.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  -- `N • k + v = N • (k + N⁻¹ • v)`, and `m` is homogeneous.
  have hpt : latticePoint ((N : ℤ) • k + v) =
      (N : ℝ) • (latticePoint k + (N : ℝ)⁻¹ • latticePoint v) := by
    rw [latticePoint_zsmul_add, smul_add, smul_smul, mul_inv_cancel₀ hN', one_smul]
    simp
  simp only [Function.comp_apply, Function.update_of_ne hk, norm_sub_rev, hpt,
    hhom _ (Nat.cast_pos.mpr hN)]

omit [CompleteSpace X] [CompleteSpace Y] in
include hp hhom hm hC in
/-- For a nonzero lattice point `v`, the value `m v (c 0)` is an admissible zero output
coefficient: test the mean-zero bound on the polynomial with frequencies `N • k + v` and let `N`
tend to infinity. -/
private theorem symbol_latticePoint_mem_zeroModeSet {v : d → ℤ} (hv : v ≠ 0) :
    m (latticePoint v) (c 0) ∈ zeroModeSet (m := m) (p := p) (C := C) s c := by
  simp only [zeroModeSet, mem_ofPred_eq]
  have hK := (tendsto_const_nhds (f := (atTop : Filter ℕ))
    (x := C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)).add
      ((ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_sum_norm_update_sub_symbol_zsmul_add hhom hm s c v))
  rw [ENNReal.ofReal_zero, add_zero] at hK
  refine ge_of_tendsto hK ?_
  filter_upwards [eventually_eLpNorm_sum_mFourier_smul_symbol_zsmul_add_le hC s c hv] with N hN
  exact (eLpNorm_sum_mFourier_smul_le_add hp s _ _).trans (add_le_add hN le_rfl)

omit [Fintype d] in
/-- The lattice points `round (j • ξ)`, scaled by `j⁻¹`, converge to `ξ`. -/
private theorem tendsto_inv_smul_latticePoint_round (ξ : EuclideanSpace ℝ d) :
    Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹ • latticePoint fun i ↦ round ((j : ℝ) * ξ i)) atTop (𝓝 ξ) := by
  rw [(EuclideanSpace.equiv d ℝ).toHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  have hcoord (j : ℕ) : (EuclideanSpace.equiv d ℝ).toHomeomorph
      ((j : ℝ)⁻¹ • latticePoint fun i ↦ round ((j : ℝ) * ξ i)) i =
        (j : ℝ)⁻¹ * round ((j : ℝ) * ξ i) := by
    simp
  have hξi : (EuclideanSpace.equiv d ℝ).toHomeomorph ξ i = ξ i := by simp
  simp only [Function.comp_def, hcoord, hξi]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hj := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hj.mul_const (1 / 2))
  filter_upwards [eventually_gt_atTop 0] with j hj0
  have hj0' : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
  have h := abs_sub_round ((j : ℝ) * ξ i)
  rw [abs_sub_comm] at h
  rw [Real.norm_eq_abs, show (j : ℝ)⁻¹ * round ((j : ℝ) * ξ i) - ξ i =
      (j : ℝ)⁻¹ * (round ((j : ℝ) * ξ i) - (j : ℝ) * ξ i) by field_simp, abs_mul,
    abs_of_pos (inv_pos.mpr hj0')]
  gcongr

omit [CompleteSpace X] [CompleteSpace Y] in
include hp hhom hm hC in
/-- For every `ξ ≠ 0`, the value `m ξ (c 0)` is an admissible zero output coefficient: it is the
limit of the values at the lattice points `round (j • ξ)`. -/
private theorem symbol_mem_zeroModeSet {ξ : EuclideanSpace ℝ d} (hξ : ξ ≠ 0) :
    m ξ (c 0) ∈ zeroModeSet (m := m) (p := p) (C := C) s c := by
  have hconv := tendsto_inv_smul_latticePoint_round ξ
  have hne : ∀ᶠ j : ℕ in atTop, (fun i ↦ round ((j : ℝ) * ξ i)) ≠ 0 := by
    filter_upwards [hconv.eventually_ne hξ] with j hj h
    simp [h] at hj
  have htend : Tendsto (fun j : ℕ ↦ m (latticePoint fun i ↦ round ((j : ℝ) * ξ i)) (c 0)) atTop
      (𝓝 (m ξ (c 0))) := by
    refine (((hm (c 0)).continuousAt (isOpen_compl_singleton.mem_nhds hξ)).tendsto.comp
      hconv).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    simp [hhom _ (inv_pos.mpr (Nat.cast_pos.mpr hj))]
  refine (isClosed_zeroModeSet hp s c).mem_of_tendsto htend ?_
  filter_upwards [hne] with j hj
  exact symbol_latticePoint_mem_zeroModeSet hp hhom hm hC s c hj

end ZeroMode

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Mean-zero torus bounds give full torus bounds for homogeneous symbols.** Let `m` be
homogeneous of degree zero and strongly continuous off the origin, with `m 0 x` in the closed
convex hull of the values `m ξ x`, `ξ ≠ 0`, for every `x`. If the lattice values `k ↦ m k`
satisfy the multiplier bound with constant `C` on the mean-zero trigonometric polynomials of
`Lᵖ(𝕋ᵈ; X)`, `1 ≤ p`, then they satisfy it on all trigonometric polynomials. -/
theorem eLpNorm_sum_mFourier_smul_symbol_latticePoint_le_of_homogeneous (hp : 1 ≤ p)
    (hhom : ∀ r : ℝ, 0 < r → ∀ ξ, m (r • ξ) = m ξ)
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
    (h0 : ∀ x, m 0 x ∈ closedConvexHull ℝ ((fun ξ ↦ m ξ x) '' {0}ᶜ))
    (hC : ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  have hmem : m 0 (c 0) ∈ zeroModeSet (m := m) (p := p) (C := C) s c := by
    refine closedConvexHull_min ?_ (convex_zeroModeSet hp s c) (isClosed_zeroModeSet hp s c)
      (h0 (c 0))
    rintro _ ⟨ξ, hξ, rfl⟩
    exact symbol_mem_zeroModeSet hp hhom hm hC s c hξ
  have hupd : Function.update (fun n ↦ m (latticePoint n) (c n)) 0 (m 0 (c 0)) =
      fun n ↦ m (latticePoint n) (c n) := Function.update_eq_self_iff.mpr (by simp)
  simpa only [zeroModeSet, mem_ofPred_eq, hupd] using hmem

/-- A Fourier multiplier bound restricts to the nonzero lattice points of a symbol that is strongly
continuous off the origin: its lattice values satisfy the same bound on the mean-zero trigonometric
polynomials of `Lᵖ(𝕋ᵈ; X)`, `1 ≤ p < ∞`. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le_of_zero_notMem
    (h : FourierMultiplierBound p m C) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {s : Finset (d → ℤ)} (hs : 0 ∉ s)
    (c : (d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  refine h.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le hp hp' s c fun k hk ↦ ?_
  have hk0 : k ≠ 0 := fun h0 ↦ hs (h0 ▸ hk)
  have hk' : latticePoint k ≠ 0 := fun h ↦ hk0 (funext fun i ↦ by simpa using congrArg (· i) h)
  exact ((hm (c k)).continuousAt
    (isOpen_compl_singleton.mem_nhds hk')).tendsto_setAverage_ball_norm_sub volume

/-! ### Transference for homogeneous symbols -/

/-- **Euclidean and mean-zero torus bounds of homogeneous symbols.** Let `1 < p < ∞` and let `m`
be homogeneous of degree zero and strongly continuous off the origin. Then `m` is a Fourier
multiplier on `Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C` if and only if its lattice values satisfy
the multiplier bound with constant `C` on the mean-zero trigonometric polynomials of
`Lᵖ(𝕋ᵈ; X)`. -/
theorem fourierMultiplierBound_iff_forall_zero_notMem_eLpNorm_sum_mFourier_smul_le [Nonempty d]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hhom : ∀ r : ℝ, 0 < r → ∀ ξ, m (r • ξ) = m ξ)
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) :
    FourierMultiplierBound p m C ↔ ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  refine ⟨fun h s hs c ↦
    h.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le_of_zero_notMem hp1.le hp hm hs c,
    fun hC ↦ fourierMultiplierBound_of_eLpNorm_sum_mFourier_smul_le hp1 hp
      (ε := fun k ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat hm fun k s hs c ↦ ?_⟩
  simpa only [hhom _ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))] using hC s hs c

/-- **Euclidean and torus bounds of homogeneous symbols.** Let `1 < p < ∞` and let `m` be
homogeneous of degree zero and strongly continuous off the origin, with `m 0 x` in the closed
convex hull of the values `m ξ x`, `ξ ≠ 0`, for every `x`. Then `m` is a Fourier multiplier on
`Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C` if and only if its lattice values satisfy the
multiplier bound with constant `C` on all trigonometric polynomials of `Lᵖ(𝕋ᵈ; X)`. -/
theorem fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le
    (hp1 : 1 < p) (hp : p ≠ ∞) (hhom : ∀ r : ℝ, 0 < r → ∀ ξ, m (r • ξ) = m ξ)
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
    (h0 : ∀ x, m 0 x ∈ closedConvexHull ℝ ((fun ξ ↦ m ξ x) '' {0}ᶜ)) :
    FourierMultiplierBound p m C ↔ ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  -- The closed convex hull in `h0` is nonempty, so the space has a nonzero point.
  have : Nonempty d := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    have hcompl : ({0}ᶜ : Set (EuclideanSpace ℝ d)) = ∅ :=
      eq_empty_of_forall_notMem fun ξ hξ ↦ hξ (by ext i; exact isEmptyElim i)
    have hempty : closedConvexHull ℝ (∅ : Set Y) = ∅ :=
      subset_empty_iff.mp (closedConvexHull_min subset_rfl convex_empty isClosed_empty)
    simpa [hcompl, hempty] using h0 0
  rw [fourierMultiplierBound_iff_forall_zero_notMem_eLpNorm_sum_mFourier_smul_le hp1 hp hhom hm]
  exact ⟨eLpNorm_sum_mFourier_smul_symbol_latticePoint_le_of_homogeneous hp1.le hhom hm h0,
    fun hC s _ c ↦ hC s c⟩

/-- **Euclidean and torus bounds of homogeneous symbols, spherical average.** Let `1 < p < ∞`
and let `m` be homogeneous of degree zero and strongly continuous off the origin, with `m 0` the
spherical average of `m` on every vector. Then `m` is a Fourier multiplier on
`Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C` if and only if its lattice values satisfy the
multiplier bound with constant `C` on all trigonometric polynomials of `Lᵖ(𝕋ᵈ; X)`. -/
theorem fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le_of_sphereAverage
    (hp1 : 1 < p) (hp : p ≠ ∞) (hhom : ∀ r : ℝ, 0 < r → ∀ ξ, m (r • ξ) = m ξ)
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)
    (h0 : ∀ x, m 0 x = ⨍ θ, m θ x ∂(volume : Measure (EuclideanSpace ℝ d)).toSphere) :
    FourierMultiplierBound p m C ↔ ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (latticePoint n) (c n)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  rcases isEmpty_or_nonempty d with hd | hd
  · -- In dimension zero the sphere is empty, so the symbol vanishes and both bounds hold.
    have hξ (ξ : EuclideanSpace ℝ d) : ξ = 0 := by ext i; exact isEmptyElim i
    have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ d) 1) :=
      ⟨fun θ ↦ by simpa [hξ θ.val] using θ.property⟩
    have hm0 : m = 0 := funext fun ξ ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [hξ ξ, h0 x, Measure.eq_zero_of_isEmpty (volume : Measure _).toSphere,
        average_zero_measure]
      simp
    subst hm0
    simp [fourierMultiplierBound_zero]
  refine fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le hp1 hp hhom hm fun x ↦ ?_
  have hcont : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ d) 1 ↦ m θ x :=
    (hm x).comp_continuous continuous_subtypeVal fun θ ↦ ne_zero_of_mem_unit_sphere θ
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ d) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  rw [h0 x]
  exact Convex.average_mem convex_closedConvexHull isClosed_closedConvexHull
    (.of_forall fun θ ↦ subset_closedConvexHull ⟨θ, ne_zero_of_mem_unit_sphere θ, rfl⟩)
    (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))

end TauCeti
