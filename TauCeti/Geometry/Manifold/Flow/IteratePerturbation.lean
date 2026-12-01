/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.DilationPerturbation
public import TauCeti.Geometry.Manifold.Flow.Locality
public import TauCeti.Geometry.Manifold.Flow.NondegenerateOrbit
import TauCeti.Geometry.Manifold.Flow.RestPoint

/-!
# Making the closed orbits of bounded period near a closed orbit nondegenerate

Let `v` be a smooth vector field on a smooth manifold with finite-dimensional boundaryless model,
and let `p` lie on a closed orbit of `v` of least period `T₀ > 0`. This file shows that a generic
flow-box dilation of `v` near `p` makes every closed orbit near `p` of period at most `B`
nondegenerate, for every bound `B`: the iterates of the orbit through `p` included, and the
closed orbits through points near `p` included. This is the finite-iterate perturbation step of
the Kupka–Smale theorem for nondegenerate closed orbits.

Nondegeneracy of a closed orbit, the absence of the eigenvalue `1` from its linearized return map,
does not pass to its covers: for the linearized return map `-1`, the orbit is nondegenerate but its
double cover is not. Neither does making the orbit through `p` nondegenerate control the closed
orbits near it of period near a multiple of `T₀`, which need not be covers of nearby orbits. The
argument therefore treats every iterate at once.

**Returns of a point of least period.** If `p` returns to itself at time `T₀ > 0`, its trajectory
is defined for all time and is `T₀`-periodic (`TauCeti.flowOf_intCast_mul_add_of_flowOf_eq`), and
every point of it is reached at a time in `[0, T₀)` (`TauCeti.exists_mem_Ico_flowOf_eq_flowOf`).
If moreover `p` does not return before `T₀`, its returns to itself at positive times are at the
multiples `k T₀`, `k ≠ 0` (`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`). A field `w` agreeing
with `v` on `{Φ_t(p) : 0 ≤ t ≤ T₀}` therefore has the same trajectory through `p`
(`TauCeti.flowOf_eq_of_forall_mem_Icc_eq`), so `p` has least period `T₀` for `w` as well.

**The perturbation.** The flow-box dilation `W` of
`TauCeti.exists_contMDiff_countable_setOf_hasEigenvalue_one_pow` vanishes along the orbit of `p`,
so `p` has least period `T₀` for every `v + a • W`, while the linearized return map of `v + a • W`
at time `T₀` is `exp a` times that of `v`. For all but countably many `a`, no positive power of it
has the eigenvalue `1`. For such `a`, the returns of `p` under `v + a • W` are at the times `k T₀`,
where the linearized return map is the `k`-th power of the one at time `T₀`
(`TauCeti.returnDerivative_natCast_mul`), so every return of `p` is nondegenerate. By
`TauCeti.eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative`, every closed orbit of
`v + a • W` of period at most `B` through a point near `p` is then nondegenerate
(`TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul`).

## Main results

* `TauCeti.flowOf_intCast_mul_add_of_flowOf_eq`, `TauCeti.exists_mem_Ico_flowOf_eq_flowOf`: the
  trajectory of a point returning at time `T₀ > 0` is `T₀`-periodic and traced out on `[0, T₀)`.
* `TauCeti.exists_natCast_mul_eq_of_flowOf_eq`: if `T₀` is the least period, the positive return
  times are the positive multiples of `T₀`.
* `TauCeti.flowOf_eq_of_forall_mem_Icc_eq`: fields agreeing along a closed orbit have the same
  trajectory there.
* `TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul`: a smooth field
  `W`, vanishing outside a compact subset of any prescribed neighbourhood of `p` and along the
  orbit, such that for all but countably many `a` and every `B`, the closed orbits of `v + a • W`
  of period at most `B` through the points near `p` are nondegenerate.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

section Periodic

variable [IsManifold I 1 M] [BoundarylessManifold I M] {v w : (x : M) → TangentSpace I x}
  {T₀ : ℝ} {p : M} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
include hv hP hp

/-- If `p` returns to itself at time `T₀`, flowing it for the time `k * T₀ + t`, for an integer
`k`, gives the same point as flowing it for the time `t`. -/
theorem flowOf_intCast_mul_add_of_flowOf_eq (k : ℤ) (t : ℝ) :
    flowOf v (k * T₀ + t) p = flowOf v t p := by
  rcases eq_or_ne T₀ 0 with rfl | hT₀
  · rw [mul_zero, zero_add]
  have hnat (n : ℕ) (t : ℝ) : flowOf v (n * T₀ + t) p = flowOf v t p := by
    obtain ⟨hn, hnp⟩ := flowOf_natCast_mul_of_flowOf_eq hv hP hp n
    have ht : (t, flowOf v ((n : ℝ) * T₀) p) ∈ flowDomain v := by
      rw [hnp]
      exact mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT₀ t
    rw [← (flowOf_add hv hn ht).2, hnp]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast hnat n t
  · have h := hnat n (-(n * T₀) + t)
    rw [add_neg_cancel_left] at h
    rw [Int.cast_neg, Int.cast_natCast, neg_mul]
    exact h.symm

/-- If `p` returns to itself at a time `T₀ > 0`, every point of its trajectory is reached at a time
in `[0, T₀)`. -/
theorem exists_mem_Ico_flowOf_eq_flowOf (hT₀ : 0 < T₀) (t : ℝ) :
    ∃ r ∈ Ico 0 T₀, flowOf v t p = flowOf v r p := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT₀ t 0
  rw [zero_add, zsmul_eq_mul] at hk
  refine ⟨t - k * T₀, hk, ?_⟩
  rw [← flowOf_intCast_mul_add_of_flowOf_eq hv hP hp k (t - k * T₀), add_sub_cancel]

/-- **Return times of a point of least period.** If `p` returns to itself at time `T₀ > 0` and not
at any time in `(0, T₀)`, then its returns to itself at positive times are at the multiples
`k * T₀` with `k ≠ 0`. -/
theorem exists_natCast_mul_eq_of_flowOf_eq (hT₀ : 0 < T₀)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {t : ℝ} (ht : 0 < t) (htp : flowOf v t p = p) :
    ∃ k : ℕ, k ≠ 0 ∧ t = k * T₀ := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT₀ t 0
  rw [zero_add, zsmul_eq_mul] at hk
  -- The remainder `t - k * T₀ ∈ [0, T₀)` is a return time of `p`, hence `0`.
  have hr : flowOf v (t - k * T₀) p = p := by
    rw [← flowOf_intCast_mul_add_of_flowOf_eq hv hP hp k, add_sub_cancel, htp]
  have hr0 : t - k * T₀ = 0 := by
    by_contra hne
    exact hmin _ ⟨lt_of_le_of_ne hk.1 (Ne.symm hne), hk.2⟩ hr
  have hk0 : 0 < k := by
    by_contra hk0
    have : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hk0
    nlinarith
  refine ⟨k.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0.le]
  linarith

/-- **Fields agreeing along a closed orbit.** If `p` returns to itself at time `T₀ > 0` and a `C¹`
field `w` agrees with `v` at the points `flowOf v s p`, `s ∈ [0, T₀]`, then the trajectory of `p`
under `w` is defined for all time and is the trajectory of `p` under `v`. -/
theorem flowOf_eq_of_forall_mem_Icc_eq (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hvw : ∀ s ∈ Icc 0 T₀, w (flowOf v s p) = v (flowOf v s p)) (t : ℝ) :
    (t, p) ∈ flowDomain w ∧ flowOf w t p = flowOf v t p := by
  refine flowOf_eq_of_forall_mem_Ioo hv hw (a := -|t| - 1) (b := |t| + 1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    (fun s _ ↦ mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT₀.ne' s) (fun s _ ↦ ?_)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  obtain ⟨r, hr, hsr⟩ := exists_mem_Ico_flowOf_eq_flowOf hv hP hp hT₀ s
  rw [hsr]
  exact hvw r (Ico_subset_Icc_self hr)

end Periodic

section Perturbation

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] {T₀ : ℝ}

/-- **The closed orbits of bounded period near a closed orbit become nondegenerate under a generic
flow-box dilation.** Let `v` be a smooth vector field on a smooth manifold with finite-dimensional
boundaryless model, with a closed orbit through `p` of least period `T₀ > 0`. For every
neighbourhood `N` of `p` there are a smooth vector field `W`, vanishing outside a compact subset of
`N` and along the orbit, and a countable set `C` of reals, such that for every `a ∉ C` and every
bound `B`: for `z` near `p`, every return of `z` to itself under `v + a • W` at a time
`t ∈ (0, B]` is nondegenerate, for every section transverse to `v + a • W` at `z`. This includes
the covers of the orbit through `p`, of period `k * T₀ ≤ B`. -/
theorem exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul
    {v : (x : M) → TangentSpace I x} {p : M}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧ (∀ t ∈ Icc 0 T₀, W (flowOf v t p) = 0) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ a ∉ C, ∀ B : ℝ, ∀ᶠ z in 𝓝 p, ∀ t ∈ Ioc 0 B,
        (t, z) ∈ flowDomain (v + a • W) → flowOf (v + a • W) t z = z →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z → mvfderiv I g z ((v + a • W) z) ≠ 0 →
          ¬(returnDerivative (v + a • W) g t z).HasEigenvalue 1 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  obtain ⟨W, hW, hWK, hWorb, hWa, hcount⟩ :=
    exists_contMDiff_countable_setOf_hasEigenvalue_one_pow hv hT₀ hP hp hmin hN
  have hvp : v p ≠ 0 := apply_ne_zero_of_forall_flowOf_ne hv1 hT₀ hmin
  obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvp 1
  refine ⟨W, hW, hWK, hWorb, _, hcount g hg hgv, fun a ha B ↦ ?_⟩
  have hV : CMDiff 1 (fun x ↦ (⟨x, (v + a • W) x⟩ : TangentBundle I M)) :=
    (hv.add_section hW.const_smul_section).of_le (by simp)
  obtain ⟨hPV, hpV⟩ := hWa a
  -- Since `W` vanishes along the orbit, `p` has the same trajectory, of least period `T₀`.
  have hVorb : ∀ s ∈ Icc 0 T₀, (v + a • W) (flowOf v s p) = v (flowOf v s p) := fun s hs ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, hWorb s hs, smul_zero, add_zero]
  have hWp : W p = 0 := by
    have h := hWorb 0 ⟨le_rfl, hT₀.le⟩
    rwa [flowOf_zero] at h
  have hVp : (v + a • W) p = v p := by
    simp only [Pi.add_apply, Pi.smul_apply, hWp, smul_zero, add_zero]
  have hminV : ∀ t ∈ Ioo 0 T₀, flowOf (v + a • W) t p ≠ p := fun t ht ↦ by
    rw [(flowOf_eq_of_forall_mem_Icc_eq hv1 hP hp hV hT₀ hVorb t).2]
    exact hmin t ht
  have hgV : mvfderiv I g p ((v + a • W) p) ≠ 0 := by rwa [hVp]
  -- Every return of `p` is at a time `k * T₀`, where the linearized return map is the `k`-th power
  -- of the one at time `T₀`, which has no eigenvalue `1` since `a ∉ C`.
  refine eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative hV
    (fun t _ ↦ mem_flowDomain_of_flowOf_eq_of_ne_zero hV hPV hpV hT₀.ne' t)
    fun t ht htp ↦ ⟨g, hg, hgV, ?_⟩
  obtain ⟨k, hk, rfl⟩ := exists_natCast_mul_eq_of_flowOf_eq hV hPV hpV hT₀ hminV ht.1 htp
  rw [returnDerivative_natCast_mul hV hPV hpV hg hgV hk]
  exact fun h ↦ ha ⟨k, hk, h⟩

end Perturbation

end TauCeti
