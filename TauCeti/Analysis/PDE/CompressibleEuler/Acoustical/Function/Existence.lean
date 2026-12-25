/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.PDE.HamiltonJacobi.Characteristics

/-!
# Existence of acoustical functions on a slab

An acoustical function of the sound-cone field `(c, v)` on `ℝ × E` is a solution with nonzero
spatial gradient of the eikonal equation

    ∂ₜu + v · ∇u = c |∇u|.

This is the Hamilton–Jacobi equation of the Hamiltonian `H(t, x, p) = ⟪v(t, x), p⟫ - c(t, x) |p|`,
whose characteristics are the null curves `x' = v - c p / |p|` of the acoustical metric, carrying
the covector `p' = -(∇v)ᵀ p + |p| ∇c`. The value of `u` is constant along them because `H` is
homogeneous of degree one in `p`.

For a `C²` field on `[t₀, t₁) × E` with derivatives of order at most two bounded on closed
subslabs, and `C²` initial values `u₀` with bounded first and second derivatives and `|∇u₀|` bounded
below by a positive constant, this file proves that a `C²` acoustical function with initial values
`u₀` exists on `[t₀, t₀ + τ) × E` for some `τ > 0`. The covectors carried by the characteristics
stay, for a short uniform time, in an annulus `0 < a ≤ |p| ≤ b`. So `H` may be cut off outside it,
where it is not `C²` (at `p = 0`) or has unbounded derivatives (as `|p| → ∞`), and
the classical solution of `TauCeti.Analysis.PDE.HamiltonJacobi.Characteristics` for the cut-off
Hamiltonian is an acoustical function.

The sign of `c` is not used. When `c ≥ 0` the function is the only `C²` acoustical function with
these initial values, by `TauCeti.CompressibleEuler.IsAcousticalFunction.eqOn_slab`.

## Main statements

* `TauCeti.CompressibleEuler.exists_isAcousticalFunction_slab`: existence of a `C²` acoustical
  function with prescribed initial values on a short time slab.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, §2.1.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace NNReal

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cut-off eikonal Hamiltonian `⟪v(t, x), g₁(p)⟫ - c(t, x) g₂(p)`, as a function of
`(t, (x, p))`. For `g p = (p, |p|)` it is the Hamiltonian of the eikonal equation. -/
private noncomputable def cutoffHamiltonian (c : ℝ × E → ℝ) (v : ℝ × E → E) (g : E → E × ℝ)
    (q : ℝ × (E × E)) : ℝ :=
  ⟪v (q.1, q.2.1), (g q.2.2).1⟫ - c (q.1, q.2.1) * (g q.2.2).2

/-- The cut-off Hamiltonian of a `C²` field is `C²`, up to the ends of the time interval. -/
private theorem contDiffOn_cutoffHamiltonian {c : ℝ × E → ℝ} {v : ℝ × E → E} {g : E → E × ℝ}
    {I : Set ℝ} (hc : ContDiffOn ℝ 2 c (I ×ˢ univ)) (hv : ContDiffOn ℝ 2 v (I ×ˢ univ))
    (hg : ContDiff ℝ 2 g) : ContDiffOn ℝ 2 (cutoffHamiltonian c v g) (I ×ˢ univ) := by
  have hm : ContDiff ℝ 2 fun q : ℝ × (E × E) ↦ (q.1, q.2.1) := by fun_prop
  have hmaps : MapsTo (fun q : ℝ × (E × E) ↦ (q.1, q.2.1)) (I ×ˢ univ) (I ×ˢ univ) :=
    fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hg' : ContDiff ℝ 2 fun q : ℝ × (E × E) ↦ g q.2.2 := hg.comp (by fun_prop)
  exact ((hv.comp hm.contDiffOn hmaps).inner ℝ hg'.fst.contDiffOn).sub
    ((hc.comp hm.contDiffOn hmaps).mul hg'.snd.contDiffOn)

/-- A pairing `z ↦ B (f (t, z.1)) (h z.2)`, by a bilinear map `B` of norm at most `1`, of a time
slice of a `C²` field `f` on `I ×ˢ univ` with a `C²` map `h` is `C²`, and its derivatives of order
at most two are bounded by `4 |C| D` when those of `f` on `J ×ˢ univ` are bounded by `C` and those
of `h` by `D`. -/
private theorem contDiff_and_norm_iteratedFDeriv_bilinear_slice_le {F G K : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (B : F →L[ℝ] G →L[ℝ] K) (hB : ‖B‖ ≤ 1)
    {f : ℝ × E → F} {h : E → G} {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJ : J ⊆ I)
    (hf : ContDiffOn ℝ 2 f (I ×ˢ univ)) (hh : ContDiff ℝ 2 h) {C D : ℝ}
    (hC : ∀ p ∈ J ×ˢ (univ : Set E), ∀ i ≤ 2, ‖iteratedFDerivWithin ℝ i f (I ×ˢ univ) p‖ ≤ C)
    (hD : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ D) {t : ℝ} (ht : t ∈ J) :
    ContDiff ℝ 2 (fun z : E × E ↦ B (f (t, z.1)) (h z.2)) ∧
      ∀ n ≤ 2, ∀ z, ‖iteratedFDeriv ℝ n (fun z : E × E ↦ B (f (t, z.1)) (h z.2)) z‖ ≤
        4 * (|C| * D) := by
  have hft : ContDiff ℝ 2 fun x ↦ f (t, x) := contDiffOn_univ.1 (hf.curry_right (hJ ht))
  refine ⟨(B.contDiff.comp (hft.comp contDiff_fst)).clm_apply (hh.comp contDiff_snd),
    fun n hn z ↦ ?_⟩
  -- The derivatives of the slice of the field are bounded by those of the field.
  have hfC (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i ((fun x ↦ f (t, x)) ∘ Prod.fst) z‖ ≤ |C| := by
    rw [Prod.norm_iteratedFDeriv_comp_fst, ← iteratedFDerivWithin_univ]
    exact (hf.norm_iteratedFDerivWithin_prod_right_le (hI.prod uniqueDiffOn_univ) i
      (by exact_mod_cast hi) (hJ ht) (mem_univ _)).trans
      ((hC (t, z.1) ⟨ht, mem_univ _⟩ i hi).trans (le_abs_self C))
  refine (B.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB (N := 2) (hft.comp contDiff_fst)
    (hh.comp contDiff_snd) hfC
    (fun i hi ↦ by rw [Prod.norm_iteratedFDeriv_comp_snd]; exact hD i hi _) hn).trans ?_
  have hCD : 0 ≤ |C| * D :=
    mul_nonneg (abs_nonneg C) ((norm_nonneg _).trans (hD 0 (by norm_num) z.2))
  gcongr
  calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
    _ = 4 := by norm_num

/-- The first and second derivatives of the cut-off Hamiltonian in the phase variables are bounded
when the derivatives of the field up to order two are. -/
private theorem exists_forall_norm_iteratedFDeriv_cutoffHamiltonian_le {c : ℝ × E → ℝ}
    {v : ℝ × E → E} {g : E → E × ℝ} {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJ : J ⊆ I)
    (hc : ContDiffOn ℝ 2 c (I ×ˢ univ)) (hv : ContDiffOn ℝ 2 v (I ×ˢ univ))
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {C : ℝ}
    (hC : ∀ p ∈ J ×ˢ (univ : Set E), ∀ i ≤ 2, ‖iteratedFDerivWithin ℝ i c (I ×ˢ univ) p‖ ≤ C ∧
      ‖iteratedFDerivWithin ℝ i v (I ×ˢ univ) p‖ ≤ C) :
    ∃ M : ℝ≥0, ∀ n ≤ 2, ∀ t ∈ J, ∀ z : E × E,
      ‖iteratedFDeriv ℝ n (fun z ↦ cutoffHamiltonian c v g (t, z)) z‖ ≤ M := by
  obtain ⟨D₁, -, hD₁⟩ :=
    (hgc.comp_left (g := Prod.fst) rfl).exists_bound_iteratedFDeriv_of_contDiff hg.fst
  obtain ⟨D₂, -, hD₂⟩ :=
    (hgc.comp_left (g := Prod.snd) rfl).exists_bound_iteratedFDeriv_of_contDiff hg.snd
  refine ⟨(4 * (|C| * D₁) + 4 * (|C| * D₂)).toNNReal, fun n hn t ht z ↦ ?_⟩
  -- The Hamiltonian is the difference of the pairings `⟪v, g₁⟫` and `c * g₂`.
  obtain ⟨hd₁, h₁⟩ := contDiff_and_norm_iteratedFDeriv_bilinear_slice_le (innerSL ℝ)
    (norm_innerSL_le ℝ) hI hJ hv hg.fst (fun p hp i hi ↦ (hC p hp i hi).2) hD₁ ht
  obtain ⟨hd₂, h₂⟩ := contDiff_and_norm_iteratedFDeriv_bilinear_slice_le
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hI hJ hc hg.snd
    (fun p hp i hi ↦ (hC p hp i hi).1) hD₂ ht
  have heq : (fun z ↦ cutoffHamiltonian c v g (t, z)) =
      (fun z : E × E ↦ innerSL ℝ (v (t, z.1)) (g z.2).1) -
        fun z : E × E ↦ ContinuousLinearMap.mul ℝ ℝ (c (t, z.1)) (g z.2).2 := by
    funext z
    simp [cutoffHamiltonian]
  have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
  rw [heq, iteratedFDeriv_sub_apply (hd₁.of_le hn').contDiffAt (hd₂.of_le hn').contDiffAt]
  exact (norm_sub_le _ _).trans ((add_le_add (h₁ n hn z) (h₂ n hn z)).trans
    (Real.le_coe_toNNReal _))

/-- A function on `W` whose differential at each point `(t, x)` is `⟪P, dx⟫ - H(t, x, P) dt` for a
nonzero covector `P`, with `H = ⟪v, P⟫ - c |P|` the eikonal Hamiltonian there, is an acoustical
function. -/
private theorem isAcousticalFunction_of_hasFDerivAt {c : ℝ × E → ℝ} {v : ℝ × E → E}
    {H : ℝ → E × E → ℝ} {W : Set (ℝ × E)} (hW : UniqueDiffOn ℝ W) {u : ℝ × E → ℝ}
    (hu : ContDiffOn ℝ 1 u W) (h : ∀ p ∈ W, ∃ P : E, P ≠ 0 ∧
      H p.1 (p.2, P) = ⟪v p, P⟫ - c p * ‖P‖ ∧
      HasFDerivAt u (hamiltonJacobiCovector H p.1 (p.2, P)) p) :
    IsAcousticalFunction (fun p ↦ (c p, v p)) W u := by
  have hinr (t : ℝ) (z : E × E) : (hamiltonJacobiCovector H t z).comp
      (ContinuousLinearMap.inr ℝ ℝ E) = innerSL ℝ z.2 := by
    ext w
    simp
  refine ⟨hu, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;>
    obtain ⟨P, hP, hH, hd⟩ := h p hp <;>
    rw [hd.hasFDerivWithinAt.fderivWithin (hW p hp), hinr]
  · rwa [← norm_ne_zero_iff, innerSL_apply_norm, norm_ne_zero_iff]
  · rw [hamiltonJacobiCovector_apply, innerSL_apply_norm, hH, real_inner_comm]
    ring

section Characteristics

variable [CompleteSpace E]

/-- The solution by characteristics is an acoustical function for a short uniform time, when the
Hamiltonian agrees with the eikonal Hamiltonian on an annulus of covectors which contains the
initial covectors in its interior. -/
private theorem exists_isAcousticalFunction_of_isRegularHamiltonian {c : ℝ × E → ℝ}
    {v : ℝ × E → E} {t₀ t₂ : ℝ} (ht : t₀ < t₂) {H : ℝ → E × E → ℝ} {K M L : ℝ≥0}
    (hH : IsRegularHamiltonian H K) (hM : ∀ t z, ‖fderiv ℝ (H t) z‖ ≤ M)
    (hH₁ : ContDiffOn ℝ 1 (fun q : ℝ × (E × E) ↦ H q.1 q.2) (Icc t₀ t₂ ×ˢ univ)) {a b ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε)
    (hHeik : ∀ t ∈ Icc t₀ t₂, ∀ x P, a ≤ ‖P‖ → ‖P‖ ≤ b →
      H t (x, P) = ⟪v (t, x), P⟫ - c (t, x) * ‖P‖)
    {u₀ : E → ℝ} (hu₀ : ContDiff ℝ 2 u₀) (hL : LipschitzWith L (gradient u₀))
    (hu₀a : ∀ x, a + ε ≤ ‖gradient u₀ x‖) (hu₀b : ∀ x, ‖gradient u₀ x‖ + ε ≤ b) :
    ∃ τ ∈ Ioc 0 (t₂ - t₀), ∃ u : ℝ × E → ℝ, ContDiffOn ℝ 2 u (Ico t₀ (t₀ + τ) ×ˢ univ) ∧
      IsAcousticalFunction (fun p ↦ (c p, v p)) (Ico t₀ (t₀ + τ) ×ˢ univ) u ∧
      ∀ x, u (t₀, x) = u₀ x := by
  obtain ⟨τ, ⟨hτ₀, hτ₁⟩, hτ⟩ := IsRegularHamiltonian.exists_mem_Ioo_mul_exp_lt_one K L
    (τ₀ := min (t₂ - t₀) (ε / (M + 1))) (lt_min (sub_pos.2 ht) (by positivity))
  have hτ₂ : τ < t₂ - t₀ := hτ₁.trans_le (min_le_left _ _)
  have hMτ : M * τ ≤ ε := by
    have h₁ : τ * (M + 1) < ε := (lt_div_iff₀ (by positivity)).1 (hτ₁.trans_le (min_le_right _ _))
    nlinarith
  set Ω := Ioo (t₀ - τ) (t₀ + τ) ×ˢ (univ : Set E)
  have hbij : BijOn (hH.charMap t₀ u₀) Ω Ω := hH.bijOn_charMap t₀ hL hτ
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hinv := fun q ↦ hH.isInvertible_fderiv_charMap t₀ hu₀ hL hτ (q := q)
  have hsub : Ico t₀ (t₀ + τ) ×ˢ (univ : Set E) ⊆ Ω ∩ Icc t₀ t₂ ×ˢ univ := fun p hp ↦
    ⟨⟨⟨by linarith [hp.1.1], hp.1.2⟩, mem_univ _⟩, ⟨hp.1.1, by linarith [hp.1.2]⟩, mem_univ _⟩
  have hu₂ : ContDiffOn ℝ 2 (hH.solution t₀ u₀ Ω) (Ico t₀ (t₀ + τ) ×ˢ univ) := by
    have h := hH.contDiffOn_two_solution t₀ hu₀ hΩ hbij.injOn hinv hH₁
    rw [hbij.image_eq] at h
    exact h.mono hsub
  refine ⟨τ, ⟨hτ₀, hτ₂.le⟩, hH.solution t₀ u₀ Ω, hu₂, ?_, fun x ↦
    hH.solution_self t₀ hbij.injOn ⟨by simp [hτ₀], mem_univ _⟩⟩
  refine isAcousticalFunction_of_hasFDerivAt (H := H)
    ((uniqueDiffOn_Ico _ _).prod uniqueDiffOn_univ) (hu₂.of_le (by norm_num)) fun p hp ↦ ?_
  obtain ⟨q, hq, rfl⟩ := hbij.surjOn (hsub hp).1
  -- The covector carried along the characteristic stays in the annulus.
  have hP : ‖(hH.charFlow t₀ u₀ q).2 - gradient u₀ q.2‖ ≤ ε := by
    refine (hH.norm_charFlow_snd_sub_le t₀ hM q.1 q.2).trans (le_trans ?_ hMτ)
    gcongr
    exact (abs_sub_lt_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩).le
  have h₁ : a ≤ ‖(hH.charFlow t₀ u₀ q).2‖ := by
    linarith [hu₀a q.2, norm_sub_norm_le (gradient u₀ q.2) (hH.charFlow t₀ u₀ q).2,
      norm_sub_rev (gradient u₀ q.2) (hH.charFlow t₀ u₀ q).2]
  have h₂ : ‖(hH.charFlow t₀ u₀ q).2‖ ≤ b := by
    linarith [hu₀b q.2, norm_sub_norm_le (hH.charFlow t₀ u₀ q).2 (gradient u₀ q.2)]
  exact ⟨(hH.charFlow t₀ u₀ q).2, norm_pos_iff.1 (ha.trans_le h₁),
    hHeik _ (hsub hp).2.1 _ _ h₁ h₂, by
      simpa only [hH.charMap_apply] using
        hH.hasFDerivAt_solution t₀ hu₀ hΩ hbij.injOn hq (hinv q hq)⟩

end Characteristics

variable [FiniteDimensional ℝ E]

/-- The map `p ↦ (p, |p|)` cut off outside an annulus. -/
private theorem exists_cutoff_norm {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ g : E → E × ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ p, a ≤ ‖p‖ → ‖p‖ ≤ b → g p = (p, ‖p‖) := by
  have hK : IsCompact ({p : E | a ≤ ‖p‖} ∩ Metric.closedBall 0 b) :=
    (isCompact_closedBall 0 b).inter_left (isClosed_le continuous_const continuous_norm)
  obtain ⟨g, hg, hgc, hgK⟩ := hK.exists_contDiff_eventuallyEq 2 (f := fun p ↦ (p, ‖p‖))
    fun p hp ↦ contDiffAt_id.prodMk (contDiffAt_norm ℝ (norm_pos_iff.1 (ha.trans_le hp.1)))
  exact ⟨g, hg, hgc, fun p h₁ h₂ ↦ (hgK p ⟨h₁, mem_closedBall_zero_iff.2 h₂⟩).eq_of_nhds⟩

/-- **Existence of acoustical functions on a slab.** Let `(c, v)` be a `C²` field on `[t₀, t₁) × E`
such that `c`, `v` and their first and second derivatives are bounded on `[t₀, t₂] × E` for every
`t₂ < t₁`, and let `u₀` be `C²` on `E` with bounded first and second derivatives and
`|∇u₀| ≥ δ > 0`. Then for some `τ ∈ (0, t₁ - t₀]` there is a `C²` acoustical function `u` of the
field on `[t₀, t₀ + τ) × E` with `u(t₀, ·) = u₀`. -/
theorem exists_isAcousticalFunction_slab {c : ℝ × E → ℝ} {v : ℝ × E → E} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hc : ContDiffOn ℝ 2 c (Ico t₀ t₁ ×ˢ univ))
    (hv : ContDiffOn ℝ 2 v (Ico t₀ t₁ ×ˢ univ))
    (hbdd : ∀ t₂ < t₁, ∃ C : ℝ, ∀ p ∈ Icc t₀ t₂ ×ˢ (univ : Set E), ∀ i ≤ 2,
      ‖iteratedFDerivWithin ℝ i c (Ico t₀ t₁ ×ˢ univ) p‖ ≤ C ∧
        ‖iteratedFDerivWithin ℝ i v (Ico t₀ t₁ ×ˢ univ) p‖ ≤ C)
    {u₀ : E → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀bdd : ∃ C : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 u₀ x‖ ≤ C)
    (hu₀low : ∃ δ > 0, ∀ x, δ ≤ ‖fderiv ℝ u₀ x‖) :
    ∃ τ ∈ Ioc 0 (t₁ - t₀), ∃ u : ℝ × E → ℝ,
      ContDiffOn ℝ 2 u (Ico t₀ (t₀ + τ) ×ˢ univ) ∧
        IsAcousticalFunction (fun p ↦ (c p, v p)) (Ico t₀ (t₀ + τ) ×ˢ univ) u ∧
        ∀ x, u (t₀, x) = u₀ x := by
  -- The bounds of the field on a closed subslab, and of the initial covector.
  set t₂ := (t₀ + t₁) / 2 with ht₂
  have h₀₂ : t₀ < t₂ := by rw [ht₂]; linarith
  have h₂₁ : t₂ < t₁ := by rw [ht₂]; linarith
  obtain ⟨C, hC⟩ := hbdd t₂ h₂₁
  obtain ⟨C₀, hC₀⟩ := hu₀bdd
  obtain ⟨δ, hδ, hδu⟩ := hu₀low
  have hI : UniqueDiffOn ℝ (Ico t₀ t₁) := uniqueDiffOn_Ico t₀ t₁
  -- Cut off `p` and `|p|` outside the annulus `δ / 2 ≤ |p| ≤ C₀ + δ`.
  obtain ⟨g, hg, hgc, hgK⟩ := exists_cutoff_norm (E := E) (half_pos hδ) (C₀ + δ)
  -- Freeze the time outside `[t₀, t₂]`.
  set ρ : ℝ → ℝ := fun t ↦ projIcc t₀ t₂ h₀₂.le t with hρdef
  have hρc : Continuous ρ := continuous_subtypeVal.comp continuous_projIcc
  have hρmem (t : ℝ) : ρ t ∈ Icc t₀ t₂ := (projIcc t₀ t₂ h₀₂.le t).property
  have hJ : Icc t₀ t₂ ⊆ Ico t₀ t₁ := Icc_subset_Ico_right h₂₁
  have hρ {t : ℝ} (ht : t ∈ Icc t₀ t₂) : ρ t = t := by
    simp only [hρdef, projIcc_of_mem h₀₂.le ht]
  have hhC := contDiffOn_cutoffHamiltonian hc hv hg
  obtain ⟨M, hM⟩ := exists_forall_norm_iteratedFDeriv_cutoffHamiltonian_le hI hJ hc hv hg hgc hC
  have hH : IsRegularHamiltonian (fun t z ↦ cutoffHamiltonian c v g (ρ t, z)) M :=
    .of_contDiffOn hI hhC hρc (fun t ↦ hJ (hρmem t)) fun t ↦ hM 2 le_rfl _ (hρmem t)
  have hL : LipschitzWith C₀.toNNReal (gradient u₀) := by
    rw [gradient_eq_toDual_symm_comp_fderiv, ← one_mul C₀.toNNReal]
    exact (toDual ℝ E).symm.lipschitzWith.comp (lipschitzWith_fderiv_of_norm_iteratedFDeriv_le
      ((hu₀.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) fun x ↦ (hC₀ x).2)
  have hH₁ : ContDiffOn ℝ 1 (fun q : ℝ × (E × E) ↦ cutoffHamiltonian c v g (ρ q.1, q.2))
      (Icc t₀ t₂ ×ˢ univ) :=
    ((hhC.mono (prod_mono hJ le_rfl)).of_le (by norm_num)).congr fun q hq ↦ by
      simp only [hρ hq.1]
  have hM₁ (t : ℝ) (z : E × E) :
      ‖fderiv ℝ (fun z ↦ cutoffHamiltonian c v g (ρ t, z)) z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one]
    exact hM 1 one_le_two _ (hρmem t) z
  obtain ⟨τ, hτ, h⟩ := exists_isAcousticalFunction_of_isRegularHamiltonian (c := c) (v := v)
    h₀₂ hH hM₁ hH₁ (half_pos hδ) (half_pos hδ) (b := C₀ + δ)
    (fun t ht x P h₁ h₂ ↦ by simp only [cutoffHamiltonian, hρ ht, hgK P h₁ h₂]) hu₀ hL
    (fun x ↦ by linarith [hδu x, norm_gradient_eq_norm_fderiv u₀ x])
    (fun x ↦ by linarith [(hC₀ x).1, norm_gradient_eq_norm_fderiv u₀ x])
  exact ⟨τ, ⟨hτ.1, by linarith [hτ.2]⟩, h⟩

end TauCeti.CompressibleEuler
