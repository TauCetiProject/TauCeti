/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Compactness
import TauCeti.Analysis.Complex.Wirtinger.Regularity.Linear
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Normalized limits of nearly solutions of a linear Cauchy–Riemann equation

Let `a` and `b` be functions on the plane that are Hölder continuous on compact sets. If a sequence
of smooth functions `vₙ : ℂ → ℂ`, none of them zero, solves the real-linear Cauchy–Riemann equation
`\bar∂v + a v + b \bar v = 0` up to an error that is small compared with `vₙ`, and every `vₙ` is
determined by its values on a fixed compact set through its periods, then after rescaling by real
constants a subsequence converges locally uniformly to a *nonzero* classical solution
(`TauCeti.exists_strictMono_tendstoLocallyUniformly_mul_of_isLittleO`).

This is the linearization step in the proof that a nondegenerate solution of a nonlinear
Cauchy–Riemann equation is isolated: the differences of nearby solutions, divided by their maxima,
converge to an element of the kernel of the linearized operator. The periods are allowed to vary
with `n`, as they do for pseudoholomorphic tori whose complex structure varies.

The rescaled functions are bounded by `1`, and so are, up to a constant, their `\bar∂`-derivatives.
Hence a subsequence converges locally uniformly
(`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_norm_conjWirtingerDeriv_sub_le`), the
equation passes to the limit in the sense of distributions, and elliptic regularity makes the limit
a classical solution. It is not zero, since the rescaled functions have norm `1` at a point of the
compact set.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix B.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff NNReal ENNReal Topology

namespace TauCeti

variable {a b : ℂ → ℂ} {v : ℕ → ℂ → ℂ} {K : Set ℂ}

/-- An estimate `\bar∂vₙ + a vₙ + b \bar vₙ = o(vₙ)` near each point is uniform on compact sets. -/
private theorem eventually_forall_norm_le_of_isLittleO (hK : IsCompact K)
    (ho : ∀ z₀, (fun p : ℕ × ℂ ↦ conjWirtingerDeriv (v p.1) p.2 1 + a p.2 * v p.1 p.2 +
      b p.2 * conj (v p.1 p.2)) =o[atTop ×ˢ 𝓝 z₀] fun p ↦ v p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖conjWirtingerDeriv (v n) z 1 + a z * v n z + b z * conj (v n z)‖ ≤ ε * ‖v n z‖ :=
  (Eventually.curry (hK.mem_prod_nhdsSet_of_forall fun z₀ _ ↦ (ho z₀).def hε)).mono
    fun _ h ↦ h.self_of_nhdsSet

/-- Near a compact set of representatives modulo periods, `\bar∂vₙ` is bounded by `vₙ`, uniformly
on the plane. -/
private theorem exists_eventually_norm_conjWirtingerDeriv_le (ha : Continuous a)
    (hb : Continuous b) (hK : IsCompact K)
    (hper : ∀ n z, ∃ c, z + c ∈ K ∧ ∀ w, v n (w + c) = v n w)
    (ho : ∀ z₀, (fun p : ℕ × ℂ ↦ conjWirtingerDeriv (v p.1) p.2 1 + a p.2 * v p.1 p.2 +
      b p.2 * conj (v p.1 p.2)) =o[atTop ×ˢ 𝓝 z₀] fun p ↦ v p.1 p.2) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ z, ‖conjWirtingerDeriv (v n) z 1‖ ≤ C * ‖v n z‖ := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨(1 + A + B).toNNReal, ?_⟩
  filter_upwards [eventually_forall_norm_le_of_isLittleO hK ho one_pos] with n hn z
  obtain ⟨c, hc, hvc⟩ := hper n z
  -- Both sides are invariant under the period `c`, which moves `z` into `K`.
  have hd : conjWirtingerDeriv (v n) z = conjWirtingerDeriv (v n) (z + c) := by
    rw [← conjWirtingerDeriv_comp_add_right, funext hvc]
  rw [hd, ← hvc z]
  set y := z + c
  calc ‖conjWirtingerDeriv (v n) y 1‖
      = ‖(conjWirtingerDeriv (v n) y 1 + a y * v n y + b y * conj (v n y)) - a y * v n y -
          b y * conj (v n y)‖ := by ring_nf
    _ ≤ 1 * ‖v n y‖ + A * ‖v n y‖ + B * ‖v n y‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (hn y hc) ?_)) ?_)
        · rw [norm_mul]
          gcongr
          exact hA y hc
        · rw [norm_mul, Complex.norm_conj]
          gcongr
          exact hB y hc
    _ ≤ (1 + A + B).toNNReal * ‖v n y‖ := by
        rw [← add_mul, ← add_mul]
        gcongr
        exact Real.le_coe_toNNReal _

/-- The `\bar∂`-derivative commutes with real rescaling. -/
private theorem conjWirtingerDeriv_ofReal_mul (c : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conjWirtingerDeriv (fun z ↦ (c : ℂ) * f z) z 1 = c * conjWirtingerDeriv f z 1 :=
  congrArg (· 1) (conjWirtingerDeriv_const_smul (g := f) (x := z) (c : ℂ))

/-- Rescaled by the inverse of its maximum, each `vₙ` is bounded by `1` and attains the norm `1` on
the compact set of representatives modulo periods. -/
private theorem exists_forall_norm_mul_le_one (hv : ∀ n, Continuous (v n)) (hv0 : ∀ n, v n ≠ 0)
    (hK : IsCompact K) (hper : ∀ n z, ∃ c, z + c ∈ K ∧ ∀ w, v n (w + c) = v n w) :
    ∃ c : ℕ → ℝ, (∀ n z, ‖(c n : ℂ) * v n z‖ ≤ 1) ∧ ∀ n, ∃ y ∈ K, ‖(c n : ℂ) * v n y‖ = 1 := by
  have hKne : K.Nonempty := let ⟨c, hc, _⟩ := hper 0 0; ⟨_, hc⟩
  choose y hyK hymax using fun n ↦ hK.exists_isMaxOn hKne (hv n).norm.continuousOn
  have hmax (n : ℕ) (z : ℂ) : ‖v n z‖ ≤ ‖v n (y n)‖ := by
    obtain ⟨c, hc, hvc⟩ := hper n z
    exact hvc z ▸ hymax n hc
  have hpos (n : ℕ) : 0 < ‖v n (y n)‖ := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (hv0 n)
    exact (norm_pos_iff.2 hz).trans_le (hmax n z)
  refine ⟨fun n ↦ ‖v n (y n)‖⁻¹, fun n z ↦ ?_, fun n ↦ ⟨y n, hyK n, ?_⟩⟩
  · rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_le_one₀ (hpos n)]
    exact hmax n z
  · rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']

/-- A locally uniform limit of bounded rescalings `cₙ vₙ` solves the limiting equation in the sense
of distributions. -/
private theorem hasWeakConjWirtingerDerivOn_of_isLittleO (ha : Continuous a) (hb : Continuous b)
    (hv : ∀ n, ContDiff ℝ 1 (v n))
    (ho : ∀ z₀, (fun p : ℕ × ℂ ↦ conjWirtingerDeriv (v p.1) p.2 1 + a p.2 * v p.1 p.2 +
      b p.2 * conj (v p.1 p.2)) =o[atTop ×ˢ 𝓝 z₀] fun p ↦ v p.1 p.2) {c : ℕ → ℝ}
    (hc : ∀ n z, ‖(c n : ℂ) * v n z‖ ≤ 1) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {u : ℂ → ℂ}
    (hu : TendstoLocallyUniformly (fun n z ↦ (c (ψ n) : ℂ) * v (ψ n) z) u atTop)
    (huc : Continuous u) :
    HasWeakConjWirtingerDerivOn volume ⊤ u fun z ↦ -(a z * u z + b z * conj (u z)) := by
  have hab : Continuous fun q : ℂ × ℂ ↦ -(a q.1 * q.2 + b q.1 * conj q.2) := by fun_prop
  have hloc := tendstoLocallyUniformly_iff_forall_isCompact.1 hu
  refine hasWeakConjWirtingerDerivOn_of_tendstoLocallyUniformlyOn (l := atTop)
    (u := fun n z ↦ (c (ψ n) : ℂ) * v (ψ n) z)
    (g := fun n z ↦ -(a z * (c (ψ n) * v (ψ n) z) + b z * conj (c (ψ n) * v (ψ n) z)))
    (fun n ↦ (contDiff_const.mul (hv _)).contDiffOn) hu.tendstoLocallyUniformlyOn
    (fun n ↦ (hab.comp (continuous_id.prodMk
      (continuous_const.mul (hv _).continuous))).continuousOn) ?_ fun L _ hL ↦ ?_
  · refine TendstoLocallyUniformly.tendstoLocallyUniformlyOn
      (tendstoLocallyUniformly_iff_forall_isCompact.2 fun L hL ↦ ?_)
    exact hL.tendstoUniformlyOn_comp_prodMk_of_continuous hab huc.continuousOn (hloc L hL)
  -- The error of `c n * v n` is at most `ε` on `L` for large `n`.
  have h0 : TendstoUniformlyOn (fun n z ↦ conjWirtingerDeriv
      (fun z ↦ (c (ψ n) : ℂ) * v (ψ n) z) z 1 -
        -(a z * (c (ψ n) * v (ψ n) z) + b z * conj (c (ψ n) * v (ψ n) z))) 0 atTop L := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [hψ.eventually
      (eventually_forall_norm_le_of_isLittleO hL ho (half_pos hε))] with n hn z hz
    have h (d x y : ℂ) : d * x - -(a z * (d * v (ψ n) z) + b z * (d * y)) =
      d * (x + a z * v (ψ n) z + b z * y) := by ring
    rw [Pi.zero_apply, dist_zero_left, conjWirtingerDeriv_ofReal_mul, map_mul, conj_ofReal, h,
      norm_mul]
    refine (mul_le_mul_of_nonneg_left (hn z hz) (norm_nonneg _)).trans_lt ?_
    rw [mul_left_comm, ← norm_mul]
    exact (mul_le_of_le_one_right (half_pos hε).le (hc _ z)).trans_lt (half_lt_self hε)
  simpa using h0.tendsto_setLIntegral_enorm_sub hL.measure_lt_top.ne

/-- **Normalized limits of nearly solutions.** Let `a` and `b` be functions on the plane that are
`α`-Hölder continuous on compact sets, and let `vₙ : ℂ → ℂ` be smooth functions, none of them
zero, such that every point can be moved into a fixed compact set `K` by a period of `vₙ`. If
`\bar∂vₙ + a vₙ + b \bar vₙ = o(vₙ)` locally uniformly as `n → ∞`, then after passing to a
subsequence and rescaling by real constants, the functions `vₙ` converge locally uniformly to a
nonzero `C¹` solution of `\bar∂u + a u + b \bar u = 0`. -/
theorem exists_strictMono_tendstoLocallyUniformly_mul_of_isLittleO {α : ℝ≥0} (hα : 0 < α)
    (ha : ∀ L, IsCompact L → ∃ C, HolderOnWith C α a L)
    (hb : ∀ L, IsCompact L → ∃ C, HolderOnWith C α b L) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hv0 : ∀ n, v n ≠ 0) (hK : IsCompact K)
    (hper : ∀ n z, ∃ c, z + c ∈ K ∧ ∀ w, v n (w + c) = v n w)
    (ho : ∀ z₀, (fun p : ℕ × ℂ ↦ conjWirtingerDeriv (v p.1) p.2 1 + a p.2 * v p.1 p.2 +
      b p.2 * conj (v p.1 p.2)) =o[atTop ×ˢ 𝓝 z₀] fun p ↦ v p.1 p.2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (c : ℕ → ℝ) (u : ℂ → ℂ),
      TendstoLocallyUniformly (fun n z ↦ (c n : ℂ) * v (φ n) z) u atTop ∧ u ≠ 0 ∧
      ContDiff ℝ 1 u ∧ ∀ z, conjWirtingerDeriv u z 1 + a z * u z + b z * conj (u z) = 0 := by
  have hcont {f : ℂ → ℂ} (hf : ∀ L, IsCompact L → ∃ C, HolderOnWith C α f L) : Continuous f :=
    continuousOn_univ.1 (continuousOn_of_forall_isCompact_holderOnWith isOpen_univ hα
      fun L _ hL ↦ hf L hL)
  obtain ⟨c, hc, hy⟩ := exists_forall_norm_mul_le_one (fun n ↦ (hv n).continuous) hv0 hK hper
  obtain ⟨C, hC⟩ := exists_eventually_norm_conjWirtingerDeriv_le (hcont ha) (hcont hb) hK
    hper ho
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  have hd (n : ℕ) (z : ℂ) :
      ‖conjWirtingerDeriv (fun z ↦ (c (n + N) : ℂ) * v (n + N) z) z 1‖ ≤ C := by
    rw [conjWirtingerDeriv_ofReal_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hN (n + N) (by omega) z) (norm_nonneg _)).trans ?_
    rw [mul_left_comm, ← norm_mul]
    exact mul_le_of_le_one_right C.coe_nonneg (hc _ z)
  -- The rescaled functions subconverge, since they and their `\bar∂`-derivatives are bounded.
  obtain ⟨φ, hφ, u, huc, hu, -⟩ :=
    exists_strictMono_tendstoLocallyUniformlyOn_of_norm_conjWirtingerDeriv_sub_le (p := 4)
      (U := univ) (A := 1) (M := C) (B := 0) (g := 0) (u := fun n z ↦ (c (n + N) : ℂ) * v (n + N) z)
      (by norm_num) isOpen_univ (fun n ↦ (contDiff_const.mul (hv _)).contDiffOn)
      (fun n z _ ↦ hc _ z) (fun n z _ ↦ by simpa using hd n z) (by simp)
  rw [continuousOn_univ] at huc
  rw [tendstoLocallyUniformlyOn_univ] at hu
  have hψ : StrictMono fun n ↦ φ n + N := fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N
  refine ⟨_, hψ, fun n ↦ c (φ n + N), u, hu, ?_, ?_⟩
  · -- The limit is not zero, as `c n * v n` has norm `1` at a point of `K`.
    rintro rfl
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hu K hK) 1 one_pos).exists
    obtain ⟨y, hyK, hy⟩ := hy (φ n + N)
    have := hn y hyK
    rw [Pi.zero_apply, dist_zero_left, hy] at this
    exact this.false
  -- The equation passes to the limit in the sense of distributions, hence classically.
  obtain ⟨h1, h2, -⟩ := (hasWeakConjWirtingerDerivOn_of_isLittleO (hcont ha) (hcont hb)
    (fun n ↦ (hv n).of_le (by simp)) ho hc hψ.tendsto_atTop hu
      huc).contDiffOn_one_of_linear_of_holderOnWith hα huc.continuousOn (fun L _ hL ↦ ha L hL)
        fun L _ hL ↦ hb L hL
  exact ⟨contDiffOn_univ.1 h1, fun z ↦ h2 z trivial⟩

end TauCeti
