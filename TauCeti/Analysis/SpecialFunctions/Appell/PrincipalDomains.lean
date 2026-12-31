/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The principal domains of the Appell functions

The principal branches of Appell's `F₁` and `F₃` live on the set where neither `1 - x` nor
`1 - y` lies on `(-∞, 0]`, and that of `F₂` on the set where `1 - u x - v y` avoids `(-∞, 0]` for
all `u, v ∈ [0, 1]`, the set on which the integrand of the Euler integral of `F₂` over the unit
square has no singularity (DLMF 16.15.1–16.15.3; Matsumoto, §3.5). This file defines both sets
and proves their basic topology. It also shows that both partial derivatives of a function
vanishing outside `appellDomain1` vanish there too.

## Main definitions

* `Complex.appellDomain1`: `{(x, y) | 1 - x ∈ slitPlane ∧ 1 - y ∈ slitPlane}`.
* `Complex.appellDomain2`: `{(x, y) | ∀ u v ∈ [0, 1], 1 - u x - v y ∈ slitPlane}`.

## Main results

* `Complex.isOpen_appellDomain1`, `Complex.starConvex_appellDomain1`,
  `Complex.isConnected_appellDomain1`: `appellDomain1` is open, star-shaped about `0` and
  connected. It is invariant under exchange of the variables (`Complex.mem_appellDomain1_swap`)
  and under `(x, y) ↦ (x / (x - 1), y / (y - 1))` (`Complex.mem_appellDomain1_div_sub_one`).
* `Complex.appellBidisc_subset_appellDomain1`, `Complex.appellSimplex_subset_appellDomain1`:
  the bidisc `max(‖x‖, ‖y‖) < 1`, and hence the simplex `‖x‖ + ‖y‖ < 1`, lie in `appellDomain1`.
* `Complex.frequently_notMem_appellDomain1` gives nearby points outside the domain along a
  coordinate line. This yields `Complex.deriv_fst_eq_zero_of_notMem_appellDomain1` and
  `Complex.deriv_snd_eq_zero_of_notMem_appellDomain1` for zero extensions.
* `Complex.isOpen_appellDomain2`, `Complex.starConvex_appellDomain2`,
  `Complex.isConnected_appellDomain2`: `appellDomain2` is open, star-shaped about `0` and
  connected. It is invariant under exchange of the variables (`Complex.mem_appellDomain2_swap`).
* `Complex.one_sub_mul_ofReal_mem_slitPlane_of_mem_appellDomain2`,
  `Complex.one_sub_div_one_sub_mul_ofReal_mem_slitPlane`: on `appellDomain2`, the numbers `1 - x u`
  and `1 - y / (1 - x u)` lie in the slit plane for `u ∈ [0, 1]`.
* `Complex.appellSimplex_subset_appellDomain2`: the simplex `‖x‖ + ‖y‖ < 1` lies in
  `appellDomain2`.

So each principal domain contains the simplex, on which all three series converge.

## References

* NIST *Digital Library of Mathematical Functions*, Release 1.2.8, §§16.13–16.15,
  <https://dlmf.nist.gov/16>.
* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, §3.5.

The openness of `appellDomain2` is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Appell/EulerIntegrability.lean` (`isOpen_appellSquareSlit`).
-/

public section

open Set Topology

namespace Complex

/-- The principal domain of Appell's `F₁` and `F₃`: the pairs `(x, y)` with `1 - x` and `1 - y`
off `(-∞, 0]`. -/
def appellDomain1 : Set (ℂ × ℂ) := {p | 1 - p.1 ∈ slitPlane ∧ 1 - p.2 ∈ slitPlane}

@[simp] theorem mem_appellDomain1 {p : ℂ × ℂ} :
    p ∈ appellDomain1 ↔ 1 - p.1 ∈ slitPlane ∧ 1 - p.2 ∈ slitPlane := Iff.rfl

/-- `appellDomain1` is invariant under exchange of the variables. -/
theorem mem_appellDomain1_swap {x y : ℂ} (h : (x, y) ∈ appellDomain1) : (y, x) ∈ appellDomain1 :=
  mem_appellDomain1.2 (mem_appellDomain1.1 h).symm

/-- `appellDomain1` is invariant under `(x, y) ↦ (x / (x - 1), y / (y - 1))`, since
`1 - x / (x - 1) = 1 / (1 - x)`. -/
theorem mem_appellDomain1_div_sub_one {x y : ℂ} (h : (x, y) ∈ appellDomain1) :
    (x / (x - 1), y / (y - 1)) ∈ appellDomain1 :=
  mem_appellDomain1.2 ⟨one_sub_div_sub_one_mem_slitPlane (mem_appellDomain1.1 h).1,
    one_sub_div_sub_one_mem_slitPlane (mem_appellDomain1.1 h).2⟩

/-- `appellDomain1` is the square of the principal cut plane `{z | 1 - z ∈ slitPlane}`. -/
theorem appellDomain1_eq_prod :
    appellDomain1 = {z : ℂ | 1 - z ∈ slitPlane} ×ˢ {z : ℂ | 1 - z ∈ slitPlane} := by
  ext p
  simp

/-- `appellDomain1` is open. -/
theorem isOpen_appellDomain1 : IsOpen appellDomain1 := by
  rw [appellDomain1_eq_prod]
  exact isOpen_setOf_one_sub_mem_slitPlane.prod isOpen_setOf_one_sub_mem_slitPlane

/-- `appellDomain1` is star-shaped about the origin. -/
theorem starConvex_appellDomain1 : StarConvex ℝ 0 appellDomain1 := by
  rw [appellDomain1_eq_prod, ← Prod.mk_zero_zero]
  exact starConvex_zero_setOf_one_sub_mem_slitPlane.prod starConvex_zero_setOf_one_sub_mem_slitPlane

/-- The origin lies in `appellDomain1`. -/
theorem zero_mem_appellDomain1 : (0 : ℂ × ℂ) ∈ appellDomain1 := by
  simp

/-- `appellDomain1` is connected. -/
theorem isConnected_appellDomain1 : IsConnected appellDomain1 :=
  (starConvex_appellDomain1.isPathConnected zero_mem_appellDomain1).isConnected

/-- The bidisc `max(‖x‖, ‖y‖) < 1` lies in `appellDomain1`. -/
theorem appellBidisc_subset_appellDomain1 : appellBidisc ⊆ appellDomain1 := fun _ hp => by
  rw [mem_appellBidisc] at hp
  exact ⟨one_sub_mem_slitPlane_of_norm_lt_one hp.1, one_sub_mem_slitPlane_of_norm_lt_one hp.2⟩

/-- The simplex `‖x‖ + ‖y‖ < 1` lies in `appellDomain1`. -/
theorem appellSimplex_subset_appellDomain1 : appellSimplex ⊆ appellDomain1 :=
  appellSimplex_subset_appellBidisc.trans appellBidisc_subset_appellDomain1

/-- The principal domain of Appell's `F₂`: the pairs `(x, y)` with `1 - u x - v y` off
`(-∞, 0]` for all `u, v ∈ [0, 1]`. -/
def appellDomain2 : Set (ℂ × ℂ) :=
  {p | ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 1 - u * p.1 - v * p.2 ∈ slitPlane}

@[simp] theorem mem_appellDomain2 {p : ℂ × ℂ} :
    p ∈ appellDomain2 ↔
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 1 - u * p.1 - v * p.2 ∈ slitPlane :=
  Iff.rfl

/-- `appellDomain2` is open. -/
theorem isOpen_appellDomain2 : IsOpen appellDomain2 := by
  -- The condition on the compact square `[0, 1]²` persists near each point of `appellDomain2`.
  refine isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => ?_
  rw [mem_appellDomain2] at hp₀
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.1 : ℂ) * z.1.1 - (z.2.2 : ℂ) * z.1.2 :=
    by fun_prop
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p q => 1 - (q.1 : ℂ) * p.1 - (q.2 : ℂ) * p.2 ∈ slitPlane) fun q hq =>
      hc.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (hp₀ q.1 hq.1 q.2 hq.2))
  filter_upwards [this] with p hp
  rw [mem_appellDomain2]
  exact fun u hu v hv => hp (u, v) ⟨hu, hv⟩

/-- `appellDomain2` is invariant under exchange of the two variables. -/
theorem mem_appellDomain2_swap {x y : ℂ} (h : (x, y) ∈ appellDomain2) : (y, x) ∈ appellDomain2 := by
  rw [mem_appellDomain2] at h ⊢
  intro u hu v hv
  simpa only [sub_right_comm] using h v hv u hu

/-- On `appellDomain2`, the factor `1 - x u` lies in the cut plane for `u ∈ [0, 1]`. -/
theorem one_sub_mul_ofReal_mem_slitPlane_of_mem_appellDomain2 {x y : ℂ}
    (h : (x, y) ∈ appellDomain2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 1 - x * u ∈ slitPlane := by
  simpa [mul_comm x] using mem_appellDomain2.1 h u hu 0 ⟨le_rfl, zero_le_one⟩

/-- On `appellDomain2`, also `1 - y / (1 - x u)` lies in the cut plane for `u ∈ [0, 1]`: otherwise
`v y = 1 - x u` for some `v ∈ [0, 1]`. -/
theorem one_sub_div_one_sub_mul_ofReal_mem_slitPlane {x y : ℂ} (h : (x, y) ∈ appellDomain2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 1 - y / (1 - x * u) ∈ slitPlane := by
  have hw := slitPlane_ne_zero (one_sub_mul_ofReal_mem_slitPlane_of_mem_appellDomain2 h hu)
  by_contra hn
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  set r : ℝ := (1 - y / (1 - x * u)).re
  have hz : 1 - y / (1 - x * u) = r := Complex.ext rfl (by simpa using hn.2)
  have hr1 : (0 : ℝ) < 1 - r := by linarith [hn.1]
  have hr1' : ((1 - r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr1.ne'
  have hy : y = ((1 - r : ℝ) : ℂ) * (1 - x * u) := by
    rw [← div_eq_iff hw, ofReal_sub, ofReal_one, ← hz, sub_sub_cancel]
  have h0 := mem_appellDomain2.1 h u hu (1 - r)⁻¹
    ⟨(inv_pos.2 hr1).le, inv_le_one_of_one_le₀ (by linarith [hn.1])⟩
  have h1 : 1 - (u : ℂ) * x - ((1 - r)⁻¹ : ℝ) * y = 0 := by
    rw [hy, ofReal_inv, inv_mul_cancel_left₀ hr1']
    ring
  exact zero_notMem_slitPlane (h1 ▸ h0)

/-- `appellDomain2` is star-shaped about the origin. -/
theorem starConvex_appellDomain2 : StarConvex ℝ 0 appellDomain2 := by
  intro p hp a b _ hb hab
  rw [mem_appellDomain2] at hp ⊢
  intro u hu v hv
  have hb1 : b ≤ 1 := by linarith
  have h := hp (b * u) ⟨mul_nonneg hb hu.1, (mul_le_of_le_one_left hu.1 hb1).trans hu.2⟩
    (b * v) ⟨mul_nonneg hb hv.1, (mul_le_of_le_one_left hv.1 hb1).trans hv.2⟩
  simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, real_smul, ofReal_mul] at h ⊢
  convert h using 2 <;> ring

/-- The origin lies in `appellDomain2`. -/
theorem zero_mem_appellDomain2 : (0 : ℂ × ℂ) ∈ appellDomain2 := by
  simp

/-- `appellDomain2` is connected. -/
theorem isConnected_appellDomain2 : IsConnected appellDomain2 :=
  (starConvex_appellDomain2.isPathConnected zero_mem_appellDomain2).isConnected

/-- The simplex `‖x‖ + ‖y‖ < 1` lies in `appellDomain2`: there
`‖u x + v y‖ ≤ ‖x‖ + ‖y‖ < 1` for `u, v ∈ [0, 1]`. -/
theorem appellSimplex_subset_appellDomain2 : appellSimplex ⊆ appellDomain2 := fun p hp => by
  rw [mem_appellSimplex] at hp
  rw [mem_appellDomain2]
  intro u hu v hv
  rw [sub_sub]
  refine one_sub_mem_slitPlane_of_norm_lt_one ((norm_add_le _ _).trans_lt ?_)
  have hu' : ‖(u : ℂ) * p.1‖ ≤ ‖p.1‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have hv' : ‖(v : ℂ) * p.2‖ ≤ ‖p.2‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hv.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hv.2
  linarith

/-- `(9/10, 9/10)` lies in `appellDomain1` but not in `appellDomain2`, since
`1 - 9/10 - 9/10 < 0`: the principal domain of `F₂` is smaller than that of `F₁` and `F₃`. -/
example : ((9 / 10 : ℂ), (9 / 10 : ℂ)) ∈ appellDomain1 \ appellDomain2 := by
  refine ⟨by norm_num [mem_slitPlane_iff], fun h => ?_⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
  norm_num [mem_slitPlane_iff] at this

/-- `(0, -2)` lies in both principal domains, outside the bidisc where the series of `F₁` and
`F₃` converge. -/
example : ((0 : ℂ), (-2 : ℂ)) ∈ (appellDomain1 ∩ appellDomain2) \ appellBidisc := by
  refine ⟨⟨by norm_num [mem_slitPlane_iff], fun u _ v hv => ?_⟩, by norm_num⟩
  have hv₀ : (0 : ℝ) < 1 + v * 2 := by linarith [hv.1]
  simpa [mem_slitPlane_iff] using hv₀

open Filter in
/-- The complement of `appellDomain1` has no isolated point on a horizontal line: a point off the
principal domain is a limit of other such points with the same `y`. -/
theorem frequently_notMem_appellDomain1 {x y : ℂ} (h : (x, y) ∉ appellDomain1) :
    ∃ᶠ s in 𝓝[≠] x, (s, y) ∉ appellDomain1 := by
  have hlim : Tendsto (fun r : ℝ => x + r) (𝓝[>] 0) (𝓝[≠] x) := by
    have ht : Tendsto (Homeomorph.addLeft x) (𝓝[≠] (0 : ℂ)) (𝓝[≠] x) := by
      simp [Tendsto]
    exact ht.comp (by simpa using tendsto_ofReal_nhdsGT_nhdsNE 0 :
      Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)))
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr h'
  refine h (mem_appellDomain1.2 ⟨?_, (mem_appellDomain1.1 h').2⟩)
  have h₁ := (mem_appellDomain1.1 h').1
  simpa only [← sub_sub, sub_add_cancel] using
    TauCeti.add_ofReal_mem_slitPlane h₁ (Set.mem_Ioi.1 hr).le

/-- If `G` is `0` off `appellDomain1`, so is `∂ₓG`. -/
theorem deriv_fst_eq_zero_of_notMem_appellDomain1 {G : ℂ → ℂ → ℂ}
    (hG : ∀ s t, (s, t) ∉ appellDomain1 → G s t = 0) (s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun s' => G s' t) s = 0 :=
  deriv_zero_of_frequently_const
    ((frequently_notMem_appellDomain1 h).mono fun s' h' => hG s' t h')

/-- If `G` is `0` off `appellDomain1`, so is `∂ᵧG`. -/
theorem deriv_snd_eq_zero_of_notMem_appellDomain1 {G : ℂ → ℂ → ℂ}
    (hG : ∀ s t, (s, t) ∉ appellDomain1 → G s t = 0) (s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun t' => G s t') t = 0 :=
  deriv_fst_eq_zero_of_notMem_appellDomain1 (G := fun t' s' => G s' t')
    (fun _ _ h' => hG _ _ fun h₁ => h' (mem_appellDomain1_swap h₁)) t s
    fun h₁ => h (mem_appellDomain1_swap h₁)

end Complex
