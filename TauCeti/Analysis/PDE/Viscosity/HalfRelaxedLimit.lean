/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.PDE.Viscosity.SecondOrder
public import TauCeti.Topology.Semicontinuity.RelaxedLimit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Normed.Module.Dual.SeparatingForm

/-!
# Half-relaxed limits of monotone schemes

A *scheme* for the equation `F(x, u, Du, D²u) = 0` on a set `K` is a family of functions
`S i x r w` of a point `x ∈ K`, a value `r` at `x` and a function `w`, with approximate solutions
`w i` given by `S i x (w i x) (w i) = 0` on `K`, or approximate subsolutions, with `≤`, and
supersolutions, with `≥`. The index `i` runs along a filter `l`; for a scheme with step size `h`
this is `𝓝[>] 0`. Barles and Souganidis showed that the half-relaxed limits of the `w i` are a
viscosity subsolution and a viscosity supersolution of the equation if the scheme is

* *monotone*: `S i x r w` is nonincreasing in `w`;
* *stable*: the `w i` are bounded on `K`, uniformly in `i`;
* *consistent*: for smooth `φ`, the numbers `S i y (φ y + ξ) (φ + ξ)` have, as `y → x` in `K` and
  `ξ → 0`, a lower limit that is at least `F(x, φ, Dφ, D²φ)` at `x`, for the subsolution, and an
  upper limit that is at most `F(x, φ, Dφ, D²φ)`, for the supersolution. The two halves may be used
  with different operators, which are then the lower and upper semicontinuous envelopes of a
  discontinuous one.

The `w i` are functions on `K` rather than on a finite grid, and they are not assumed to be
continuous, so `w i - φ` need not attain its supremum. Approximate maxima serve instead, for which
one assumes that `S i x r (w i)` is uniformly continuous in the value `r`, uniformly in `x ∈ K`
(but not in `i`); in applications it is Lipschitz.

The set `K` is locally compact, for instance compact, open or closed in a finite-dimensional
space, and the space `E` has smooth bump functions, as finite-dimensional and inner product spaces
do. Bounds and semicontinuity of the half-relaxed limits are in
`TauCeti.Topology.Semicontinuity.RelaxedLimit`.

## Main statements

* `TauCeti.isViscositySubsolutionOn_upperRelaxedLimit`: the upper half-relaxed limit is a viscosity
  subsolution.
* `TauCeti.isViscositySupersolutionOn_lowerRelaxedLimit`: the lower half-relaxed limit is a
  viscosity supersolution.

## Provenance

The statements and the outline of the proof follow `NASC/ViscositySolutions/MonotoneSchemes.lean` of
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), Apache-2.0, which treats
continuous solutions on compact sets by sequences. Approximate maxima, general filters and general
normed spaces are not in that source.

## References

* G. Barles and P. E. Souganidis, *Convergence of approximation schemes for fully nonlinear second
  order equations*, Asymptotic Analysis 4 (1991), 271–283, Theorem 2.1.
* M. Neilan, A. J. Salgado and W. Zhang, *Numerical analysis of strongly nonlinear PDEs*, Acta
  Numerica 26 (2017), Theorem 3.7.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ} {K : Set E}

/-- For a separable set `t` and a point `x₀` there is a smooth function that is positive on `t` away
from `x₀` and whose value and first two derivatives at `x₀` are zero. -/
private theorem exists_contDiff_pos_of_isSeparable {t : Set E} (ht : IsSeparable t) (x₀ : E) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ t, x ≠ x₀ → 0 < g x) ∧
      g x₀ = 0 ∧ fderiv ℝ g x₀ = 0 ∧ fderiv ℝ (fderiv ℝ g) x₀ = 0 := by
  obtain ⟨B, hB, hBt⟩ := (ht.union (finite_singleton x₀).isSeparable).exists_bilinear_sub_pos
  set q : E → ℝ := fun x ↦ B (x - x₀) (x - x₀) with hq
  have hqc : ContDiff ℝ ∞ q := by
    have hsub : ContDiff ℝ ∞ fun x : E ↦ x - x₀ := contDiff_id.sub contDiff_const
    exact (B.contDiff.comp hsub).clm_apply hsub
  have hq0 : q x₀ = 0 := by simp [hq]
  have hdq : Differentiable ℝ q := hqc.differentiable (by simp)
  have hq' : fderiv ℝ q x₀ = 0 :=
    IsLocalMin.fderiv_eq_zero (.of_forall fun x ↦ hq0.trans_le (hB _))
  have hg (x : E) : HasFDerivAt (fun x ↦ q x * q x) ((2 * q x) • fderiv ℝ q x) x := by
    refine ((hdq x).hasFDerivAt.mul (hdq x).hasFDerivAt).congr_fderiv ?_
    rw [← two_smul ℝ, smul_smul]
  refine ⟨fun x ↦ q x * q x, hqc.mul hqc, fun x hx hne ↦ ?_, ?_, ?_, ?_⟩
  · exact mul_self_pos.2 (hBt x (.inl hx) x₀ (.inr rfl) hne).ne'
  · simp [hq0]
  · rw [(hg x₀).fderiv, hq', smul_zero]
  · have hdq' : DifferentiableAt ℝ (fderiv ℝ q) x₀ :=
      (hqc.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x₀
    rw [funext fun x ↦ (hg x).fderiv,
      fderiv_fun_smul ((hdq x₀).const_mul 2) hdq', hq0, hq', mul_zero, zero_smul, zero_add]
    ext
    simp

variable {ι : Type*} {l : Filter ι} {S : ι → E → ℝ → (E → ℝ) → ℝ} {w : ι → E → ℝ} {C : ℝ}

/-- If `v - φ` has a local maximum relative to `K` at `x₀`, then there is a smooth function `ψ` with
the value of `v` and the first two derivatives of `φ` at `x₀` that is greater than `v` on a compact
subset `t` of `K`, except at `x₀`, and is at least a given number `C` on the rest of `K`. -/
private theorem exists_touching [HasContDiffBump E] [WeaklyLocallyCompactSpace K] {v φ : E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ K) (hφ : ContDiff ℝ ∞ φ)
    (hmax : IsLocalMaxOn (fun x ↦ v x - φ x) K x₀) (C : ℝ) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ ψ x₀ = v x₀ ∧ fderiv ℝ ψ x₀ = fderiv ℝ φ x₀ ∧
      fderiv ℝ (fderiv ℝ ψ) x₀ = fderiv ℝ (fderiv ℝ φ) x₀ ∧
      ∃ t ⊆ K, IsCompact t ∧ (∀ x ∈ K \ t, C ≤ ψ x) ∧
        ∀ x ∈ t, x ≠ x₀ → v x < ψ x := by
  -- A compact neighborhood of `x₀` in `K` on which `x₀` maximizes `v - φ`.
  obtain ⟨s, hs, hsx⟩ := exists_compact_mem_nhds (⟨x₀, hx₀⟩ : K)
  have hs' : Subtype.val '' s ∈ 𝓝[K] x₀ := by
    rw [← map_nhds_subtypeVal ⟨x₀, hx₀⟩]
    exact image_mem_map hsx
  obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 (inter_mem hs' hmax)
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : χ.rOut = r / 2 := rfl
  set t : Set E := Subtype.val '' s ∩ closedBall x₀ (r / 2)
  have hts : t ⊆ K := inter_subset_left.trans (Subtype.coe_image_subset K s)
  have htc : IsCompact t := (hs.image continuous_subtypeVal).inter_right isClosed_closedBall
  have hmem {x : E} (hx : x ∈ K) (hxr : dist x x₀ ≤ r / 2) :
      x ∈ t ∧ v x - φ x ≤ v x₀ - φ x₀ := by
    have h := hball ⟨mem_ball.2 (by linarith), hx⟩
    exact ⟨⟨h.1, hxr⟩, h.2⟩
  obtain ⟨g, hgc, hgt, hgx, hg', hg''⟩ := exists_contDiff_pos_of_isSeparable htc.isSeparable x₀
  -- Near `x₀` take `φ + g`, shifted by a constant, and far away a large constant `M`.
  set f : E → ℝ := fun x ↦ φ x + (v x₀ - φ x₀) + g x with hf
  have hfc : ContDiff ℝ ∞ f := (hφ.add contDiff_const).add hgc
  obtain ⟨b, hb⟩ := htc.bddAbove_image hφ.continuous.continuousOn
  set M : ℝ := max C (b + (v x₀ - φ x₀) + 1)
  have hnear : (fun x ↦ χ x * f x + (1 - χ x) * M) =ᶠ[𝓝 x₀] f := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]
  have hf' : fderiv ℝ f = fun x ↦ fderiv ℝ φ x + fderiv ℝ g x := by
    ext1 x
    rw [hf, fderiv_fun_add ((hφ.differentiable (by simp) x).add_const _)
      (hgc.differentiable (by simp) x), fderiv_add_const]
  refine ⟨fun x ↦ χ x * f x + (1 - χ x) * M,
    (χ.contDiff.mul hfc).add ((contDiff_const.sub χ.contDiff).mul contDiff_const),
    ?_, ?_, ?_, t, hts, htc, fun x hx ↦ ?_, fun x hx hne ↦ ?_⟩
  · rw [hnear.self_of_nhds]
    simp [hf, hgx]
  · rw [hnear.fderiv_eq, congrFun hf' x₀, hg', add_zero]
  · rw [hnear.fderiv.fderiv_eq, hf', fderiv_fun_add
      ((hφ.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x₀)
      ((hgc.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x₀), hg'', add_zero]
  · have : χ x = 0 := χ.zero_of_le_dist (by
      rw [hχ]
      by_contra! h
      exact hx.2 (hmem hx.1 h.le).1)
    simp [this, M]
  · have h₁ : v x + g x ≤ f x := by linarith [(hmem (hts hx) hx.2).2]
    have h₂ : v x + 1 ≤ M := (le_max_right _ _).trans' <| by
      linarith [(hmem (hts hx) hx.2).2, hb (mem_image_of_mem φ hx)]
    have hpos : 0 < min (g x) 1 := lt_min (hgt x hx hne) one_pos
    nlinarith [χ.nonneg' x, χ.le_one (x := x), min_le_left (g x) 1, min_le_right (g x) 1]

/-- Approximate maxima: let `ψ` lie above the upper half-relaxed limit of a bounded family `w` on
`K`, with equality at `x₀`, and strictly above it away from `x₀`, uniformly off a compact subset `t`
of `K`. Then, frequently along `l`, the supremum `ξ` of `w i - ψ` on `K` is small and is
approximated at points of `K` near `x₀`. -/
private theorem frequently_exists_approx_max {X : Type*} [TopologicalSpace X] {K : Set X}
    {w : ι → X → ℝ} {ψ : X → ℝ} (hψ : Continuous ψ) {x₀ : X} (hx₀ : x₀ ∈ K)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C) [l.NeBot]
    (hψx : ψ x₀ = upperRelaxedLimit l w K x₀) {t : Set X} (hts : t ⊆ K) (ht : IsCompact t)
    (hψt : ∀ x ∈ K \ t, C + 1 ≤ ψ x)
    (hψlt : ∀ x ∈ t, x ≠ x₀ → upperRelaxedLimit l w K x < ψ x) {O : Set X} (hO : IsOpen O)
    (hx₀O : x₀ ∈ O) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ i in l, ∃ ξ, |ξ| < η ∧ (∀ x ∈ K, w i x ≤ ψ x + ξ) ∧
      ∀ δ > 0, ∃ x ∈ K ∩ O, |ψ x + ξ - w i x| < δ := by
  have hbdd (x : X) := isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le hbound x
  -- Off `O` the family stays below `ψ` by a fixed amount, and on `t` it is at most `ψ + η / 2`.
  obtain ⟨δ, hδ, hoff⟩ := (ht.diff hO).exists_pos_eventually_add_lt (sdiff_subset.trans hts)
    (fun x _ ↦ hψ.lowerSemicontinuous.lowerSemicontinuousWithinAt K x) (fun x _ ↦ hbdd x)
    fun x hx ↦ hψlt x hx.1 fun h ↦ hx.2 (h ▸ hx₀O)
  have hψη : ∀ x ∈ t, upperRelaxedLimit l w K x < ψ x + η / 2 := fun x hx ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · linarith
    · linarith [hψlt x hx hne]
  obtain ⟨δ', hδ', hon⟩ := ht.exists_pos_eventually_add_lt hts (g := fun x ↦ ψ x + η / 2)
    (fun x _ ↦ (hψ.add_const _).lowerSemicontinuous.lowerSemicontinuousWithinAt K x)
    (fun x _ ↦ hbdd x) hψη
  set ε := min η (min δ 1)
  have hε0 : 0 < ε := by positivity
  have hfreq : ∃ᶠ p in l ×ˢ 𝓝[K] x₀, ψ x₀ - ε / 2 < w p.1 p.2 := by
    refine frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le hbound hx₀) ?_
    rw [← upperRelaxedLimit_def, ← hψx]
    linarith
  have hψnear : ∀ᶠ x in 𝓝[K] x₀, x ∈ K ∧ ψ x < ψ x₀ + ε / 2 :=
    eventually_mem_nhdsWithin.and
      ((hψ.tendsto x₀).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by linarith))
  refine tendsto_fst.frequently
    ((hfreq.and_eventually ((hbound.and (hoff.and hon)).prod_mk hψnear)).mono ?_)
  rintro ⟨i, z⟩ ⟨hz, ⟨hi, hioff, hion⟩, hzK, hzψ⟩
  set D : Set ℝ := (fun x ↦ w i x - ψ x) '' K
  have hfar {x : X} (hx : x ∈ K \ t) : w i x - ψ x ≤ -1 := by
    linarith [hψt x hx, (abs_le.1 (hi x hx.1)).2]
  have hub : ∀ a ∈ D, a ≤ η / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxt : x ∈ t
    · linarith [hion x hxt]
    · linarith [hfar ⟨hx, hxt⟩]
  have hle {x : X} (hx : x ∈ K) : w i x - ψ x ≤ sSup D :=
    le_csSup ⟨_, hub⟩ (mem_image_of_mem _ hx)
  have hlow : -ε < sSup D := by linarith [hle hzK]
  have hne : D.Nonempty := ⟨_, mem_image_of_mem _ hzK⟩
  refine ⟨sSup D, abs_lt.2 ⟨by linarith [min_le_left η (min δ 1)], ?_⟩,
    fun x hx ↦ by linarith [hle hx], fun δ₀ hδ₀ ↦ ?_⟩
  · linarith [csSup_le hne hub]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne (max_lt (sub_lt_self _ hδ₀) hlow)
  obtain ⟨hx₁, hx₂⟩ := max_lt_iff.1 hxlt
  have hε₂ : ε ≤ min δ 1 := min_le_right _ _
  refine ⟨x, ⟨hx, by_contra fun hxO ↦ ?_⟩, abs_lt.2 ⟨by linarith [hle hx], by linarith⟩⟩
  by_cases hxt : x ∈ t
  · linarith [hioff x ⟨hxt, hxO⟩, min_le_left δ 1]
  · linarith [hfar ⟨hx, hxt⟩, min_le_right δ 1]

/-- **The upper half-relaxed limit of a monotone scheme is a subsolution** (Barles–Souganidis). Let
`w i` be subsolutions, uniformly bounded on a locally compact set `K`, of a monotone scheme `S i`
that is uniformly continuous in the value at `w i`. If the lower limit of the scheme on smooth
functions is at least `F`, then the upper half-relaxed limit of the `w i` is a viscosity subsolution
of `F(x, u, Du, D²u) = 0` on `K`. -/
theorem isViscositySubsolutionOn_upperRelaxedLimit [HasContDiffBump E]
    [WeaklyLocallyCompactSpace K] [l.NeBot]
    (hmono : ∀ᶠ i in l, ∀ x ∈ K, ∀ (r : ℝ) (v w : E → ℝ), (∀ y ∈ K, v y ≤ w y) →
      S i x r w ≤ S i x r v)
    (hequi : ∀ᶠ i in l, UniformEquicontinuous fun (x : K) (r : ℝ) ↦ S i x r (w i))
    (hsub : ∀ᶠ i in l, ∀ x ∈ K, S i x (w i x) (w i) ≤ 0)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      ∀ c < F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x),
        ∀ᶠ p in l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ)),
          c < S p.1 p.2.1 (φ p.2.1 + p.2.2) fun y ↦ φ y + p.2.2) :
    IsViscositySubsolutionOn F K (upperRelaxedLimit l w K) := by
  refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  obtain ⟨ψ, hψc, hψx, hψ', hψ'', t, hts, htc, hψt, hψlt⟩ :=
    exists_touching hx₀ hφ hmax (C + 1)
  rw [← hψx, ← hψ', ← hψ'']
  by_contra! hpos
  obtain ⟨c, hc, hcF⟩ := exists_between hpos
  -- For `i` along `l`, `x` near `x₀` and small `ξ`, the scheme at `ψ + ξ` is at least `c > 0`.
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (hcons x₀ hx₀ ψ hψc c hcF)
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 hq
  obtain ⟨O, hO, hx₀O, hOa⟩ := mem_nhdsWithin.1 ha
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨i, ⟨ξ, hξ, hdom, happrox⟩, hpi, hmi, hei, hsi⟩ :=
    ((frequently_exists_approx_max hψc.continuous hx₀ hbound hψx hts htc hψt hψlt hO hx₀O
      hη).and_eventually (hp.and (hmono.and (hequi.and hsub)))).exists
  -- At a point where `w i - ψ` almost attains its supremum `ξ` on `K`, it is less than `c`.
  obtain ⟨δ, hδ, hS⟩ := Metric.uniformEquicontinuous_iff.1 hei c hc
  obtain ⟨x, ⟨hx, hxO⟩, hxδ⟩ := happrox δ hδ
  have h₁ := hpq hpi (hab (hOa ⟨hxO, hx⟩) (hηb (by simpa using hξ)))
  have h₂ := hmi x hx (ψ x + ξ) (w i) (fun y ↦ ψ y + ξ) hdom
  have h₃ := hS (ψ x + ξ) (w i x) hxδ ⟨x, hx⟩
  rw [Real.dist_eq] at h₃
  linarith [(abs_lt.1 h₃).2, hsi x hx]

/-- **The lower half-relaxed limit of a monotone scheme is a supersolution** (Barles–Souganidis).
Let `w i` be supersolutions, uniformly bounded on a locally compact set `K`, of a monotone scheme
`S i` that is uniformly continuous in the value at `w i`. If the upper limit of the scheme on smooth
functions is at most `F`, then the lower half-relaxed limit of the `w i` is a viscosity
supersolution of `F(x, u, Du, D²u) = 0` on `K`. -/
theorem isViscositySupersolutionOn_lowerRelaxedLimit [HasContDiffBump E]
    [WeaklyLocallyCompactSpace K] [l.NeBot]
    (hmono : ∀ᶠ i in l, ∀ x ∈ K, ∀ (r : ℝ) (v w : E → ℝ), (∀ y ∈ K, v y ≤ w y) →
      S i x r w ≤ S i x r v)
    (hequi : ∀ᶠ i in l, UniformEquicontinuous fun (x : K) (r : ℝ) ↦ S i x r (w i))
    (hsup : ∀ᶠ i in l, ∀ x ∈ K, 0 ≤ S i x (w i x) (w i))
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      ∀ c > F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x),
        ∀ᶠ p in l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ)),
          S p.1 p.2.1 (φ p.2.1 + p.2.2) (fun y ↦ φ y + p.2.2) < c) :
    IsViscositySupersolutionOn F K (lowerRelaxedLimit l w K) := by
  rw [← isViscositySubsolutionOn_neg_iff]
  simp only [← upperRelaxedLimit_neg]
  -- The functions `-w i` solve the scheme `-S i x (-r) (-v)`, which is consistent with
  -- `-F x (-r) (-p) (-X)`.
  refine isViscositySubsolutionOn_upperRelaxedLimit (C := C)
    (S := fun i x r v ↦ -S i x (-r) (fun y ↦ -v y)) ?_ ?_ ?_ ?_ fun x hx φ hφ c hc ↦ ?_
  · filter_upwards [hmono] with i hi x hx r v v' hv
    exact neg_le_neg (hi x hx _ _ _ fun y hy ↦ neg_le_neg (hv y hy))
  · filter_upwards [hequi] with i hi
    rw [Metric.uniformEquicontinuous_iff] at hi ⊢
    simpa only [neg_neg, dist_neg_neg] using fun ε hε ↦ (hi ε hε).imp fun δ h ↦
      ⟨h.1, fun r r' hr ↦ h.2 (-r) (-r') (by rwa [dist_neg_neg])⟩
  · filter_upwards [hsup] with i hi x hx
    simpa using hi x hx
  · simpa only [abs_neg] using hbound
  · have hD : (fderiv ℝ fun y ↦ -φ y) = fun y ↦ -fderiv ℝ φ y := funext fun _ ↦ fderiv_fun_neg
    have h := hcons x hx _ hφ.neg (-c) (by simpa only [hD, fderiv_fun_neg] using lt_neg.1 hc)
    have hneg : Tendsto (fun p : ι × E × ℝ ↦ (p.1, p.2.1, -p.2.2))
        (l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ))) (l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ))) :=
      tendsto_id.prodMap (tendsto_id.prodMap (by simpa using tendsto_neg (0 : ℝ)))
    filter_upwards [hneg.eventually h] with p hp
    simpa only [neg_add] using lt_neg.1 hp

end TauCeti
