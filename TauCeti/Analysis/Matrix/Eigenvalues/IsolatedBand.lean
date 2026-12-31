/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Isolated spectral bands and band projectors of Hermitian matrices

For a square matrix `H : Matrix n n 𝕜` over an `RCLike` scalar field `𝕜`, a spectral window
`[a, b]`, and a margin `γ`, the predicate `Matrix.IsIsolatedBand H a b γ` asserts that every
out-of-band point of `spectrum ℝ H` is separated from the window `[a, b]` by at least `γ`: every
real eigenvalue of `H` lies in `[a, b]`, is at most `a - γ`, or is at least `b + γ`.

The associated matrix `H.bandProjector a b = cfc ((Set.Icc a b).indicator 1) H` is the orthogonal
spectral projector onto the eigenvalues of `H` in `[a, b]` when `H` is Hermitian (and evaluates to
the junk value `0` of the real continuous functional calculus when `H` is not Hermitian).

## Main definitions

* `Matrix.IsIsolatedBand`: separation of the out-of-band points of `spectrum ℝ H` from the
  interval `[a, b]` by at least `γ`.
* `Matrix.bandProjector`: the spectral projector `cfc ((Set.Icc a b).indicator 1) H` for Hermitian
  `H` (and `0` for non-Hermitian `H`).

## Main results

* `Matrix.isIsolatedBand_iff_infDist` and `Matrix.abs_sub_ge_of_isIsolatedBand`: distance
  characterization and pairwise eigenvalue separation.
* `Matrix.IsIsolatedBand.mem_Icc_iff_widened` and `Matrix.IsIsolatedBand.hasDerivAt_indicator`:
  stability of spectral membership under widening `[a, b]` to `[a₀ - γ / 2, b₀ + γ / 2]` when
  `|a - a₀|, |b - b₀| < γ / 2`, and local constancy of the widened indicator at every eigenvalue.
* `Matrix.star_bandProjector`, `Matrix.conjTranspose_bandProjector`,
  `Matrix.transpose_bandProjector`, `Matrix.bandProjector_mul_comm`,
  `Matrix.IsHermitian.bandProjector_mulVec_of_mulVec_eq_smul`,
  `Matrix.IsHermitian.bandProjector_eq_iff`, `Matrix.IsHermitian.trace_bandProjector_eq_card`,
  and `Matrix.IsHermitian.rank_bandProjector_eq_card`: adjoint normal forms, commutation with `H`,
  action on eigenvectors, window-equality characterization, trace, and rank of a band projector.
* `Matrix.bandProjector_eventuallyEq_fixed` and `Matrix.hasDerivWithinAt_bandProjector`: local
  agreement with a fixed widened window over any topological parameter space, and differentiability
  via the entrywise Daleckii–Krein formula.
* `Matrix.eigenvalues_mem_Icc_iff_of_isPreconnected`, `Matrix.card_eigenvalues_mem_Icc_eq`,
  `Matrix.trace_bandProjector_eq`, `Matrix.rank_bandProjector_eq`, and
  `Matrix.bandProjector_eq_of_eq_initial`: continuity-only invariance of eigenvalue membership,
  the total in-band eigenvalue count (counted with multiplicity), trace, rank, and window-endpoint
  agreement along any preconnected gapped family over a topological space `X`.
-/

public section

noncomputable section

open Matrix Filter Set
open scoped Topology

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every out-of-band point of `spectrum ℝ H` is separated from the interval `[a, b]` by at least
`γ`: every eigenvalue in `spectrum ℝ H` lies in `[a, b]`, or is `≤ a - γ`, or is `≥ b + γ`. -/
def IsIsolatedBand (H : Matrix n n 𝕜) (a b γ : ℝ) : Prop :=
  ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ lam ≤ a - γ ∨ b + γ ≤ lam

theorem isIsolatedBand_def (H : Matrix n n 𝕜) (a b γ : ℝ) :
    H.IsIsolatedBand a b γ ↔
      ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ lam ≤ a - γ ∨ b + γ ≤ lam :=
  Iff.rfl

/-- For `a ≤ b`, `H.IsIsolatedBand a b γ` says every eigenvalue either lies in `[a, b]` or has
distance at least `γ` from `[a, b]`. -/
theorem isIsolatedBand_iff_infDist {H : Matrix n n 𝕜} {a b γ : ℝ} (hab : a ≤ b) :
    H.IsIsolatedBand a b γ ↔
      ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ γ ≤ Metric.infDist lam (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.2 hab
  constructor
  · intro h lam hlam
    by_cases hγ0 : γ ≤ 0
    · exact Or.inr (hγ0.trans Metric.infDist_nonneg)
    push Not at hγ0
    rcases h lam hlam with hmem | hle | hge
    · exact Or.inl hmem
    · refine Or.inr (Metric.le_infDist hne |>.2 fun y hy ↦ ?_)
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
      linarith [hy.1]
    · refine Or.inr (Metric.le_infDist hne |>.2 fun y hy ↦ ?_)
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
      linarith [hy.2]
  · intro h lam hlam
    rcases h lam hlam with hmem | hd
    · exact Or.inl hmem
    · by_cases hmem : lam ∈ Set.Icc a b
      · exact Or.inl hmem
      · by_cases ha : lam < a
        · refine Or.inr (Or.inl ?_)
          have h1 := hd.trans (Metric.infDist_le_dist_of_mem (Set.left_mem_Icc.2 hab))
          rw [Real.dist_eq, abs_of_neg (by linarith)] at h1
          linarith
        · have hb : b < lam := by
            by_contra hnb
            exact hmem ⟨le_of_not_gt ha, le_of_not_gt hnb⟩
          refine Or.inr (Or.inr ?_)
          have h1 := hd.trans (Metric.infDist_le_dist_of_mem (Set.right_mem_Icc.2 hab))
          rw [Real.dist_eq, abs_of_pos (by linarith)] at h1
          linarith

/-- Any in-band eigenvalue and out-of-band eigenvalue are separated by at least `γ`. -/
theorem abs_sub_ge_of_isIsolatedBand {H : Matrix n n 𝕜} {a b γ : ℝ}
    (h : H.IsIsolatedBand a b γ) {lam μ : ℝ}
    (hμ : μ ∈ spectrum ℝ H) (h1 : lam ∈ Set.Icc a b) (h2 : μ ∉ Set.Icc a b) :
    γ ≤ |lam - μ| := by
  by_cases hγ0 : γ ≤ 0
  · exact hγ0.trans (abs_nonneg _)
  push Not at hγ0
  rcases h μ hμ with hmem | hle | hge
  · exact (h2 hmem).elim
  · rw [abs_of_nonneg (by linarith [h1.1])]
    linarith [h1.1]
  · rw [abs_of_nonpos (by linarith [h1.2])]
    linarith [h1.2]

namespace IsIsolatedBand

/-- If `H` has an isolated band in `[a, b]` with separation `γ`, and `[a₀, b₀]` has endpoints
within distance `< γ / 2` of `[a, b]`, then the widened window `[a₀ - γ / 2, b₀ + γ / 2]` captures
exactly the same points of `spectrum ℝ H` as `[a, b]`. -/
theorem mem_Icc_iff_widened {H : Matrix n n 𝕜} {a b a₀ b₀ γ : ℝ}
    (hgap : H.IsIsolatedBand a b γ) (ha : |a - a₀| < γ / 2) (hb : |b - b₀| < γ / 2)
    {lam : ℝ} (hlam : lam ∈ spectrum ℝ H) :
    lam ∈ Set.Icc a b ↔ lam ∈ Set.Icc (a₀ - γ / 2) (b₀ + γ / 2) := by
  rw [abs_lt] at ha hb
  rcases hgap lam hlam with hmem | hle | hge
  · exact iff_of_true hmem ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · exact iff_of_false (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])
  · exact iff_of_false (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2])

/-- The indicator of `[a - γ / 2, b + γ / 2]` is locally constant near every point of an isolated
band's spectrum for `0 < γ`, hence has derivative `0` there. -/
theorem hasDerivAt_indicator {H : Matrix n n 𝕜} {a b γ : ℝ}
    (hgap : H.IsIsolatedBand a b γ) (hγ : 0 < γ) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    HasDerivAt ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ)) 0 x := by
  rcases hgap x hx with hmem | hle | hge
  · have hopen : Set.Ioo (a - γ / 2) (b + γ / 2) ∈ 𝓝 x :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy
    simp [Set.Ioo_subset_Icc_self hy]
  · have hopen : Set.Iio (a - γ / 2) ∈ 𝓝 x :=
      isOpen_Iio.mem_nhds (show x < a - γ / 2 by linarith)
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy
    have hnot : y ∉ Set.Icc (a - γ / 2) (b + γ / 2) := fun hm ↦ by
      have : y < a - γ / 2 := hy
      linarith [hm.1]
    simp [hnot]
  · have hopen : Set.Ioi (b + γ / 2) ∈ 𝓝 x :=
      isOpen_Ioi.mem_nhds (show b + γ / 2 < x by linarith)
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy
    have hnot : y ∉ Set.Icc (a - γ / 2) (b + γ / 2) := fun hm ↦ by
      have : b + γ / 2 < y := hy
      linarith [hm.2]
    simp [hnot]

end IsIsolatedBand

/-- The spectral projector onto the eigenvalues of a Hermitian matrix `H` in `[a, b]`, defined
via the real continuous functional calculus. For non-Hermitian `H`, the real functional calculus
returns the junk value `0`. -/
def bandProjector (H : Matrix n n 𝕜) (a b : ℝ) : Matrix n n 𝕜 :=
  cfc ((Set.Icc a b).indicator (1 : ℝ → ℝ)) H

theorem bandProjector_def (H : Matrix n n 𝕜) (a b : ℝ) :
    H.bandProjector a b = cfc ((Set.Icc a b).indicator (1 : ℝ → ℝ)) H :=
  (rfl)

/-- `H.bandProjector a b` is a star projection (Hermitian and idempotent); for non-Hermitian `H` it
is the zero projection. -/
theorem isStarProjection_bandProjector (H : Matrix n n 𝕜) (a b : ℝ) :
    IsStarProjection (H.bandProjector a b) :=
  TauCeti.isStarProjection_cfc_indicator H (Set.Icc a b)

/-- `H.bandProjector a b` is Hermitian; for non-Hermitian `H` it is `0`. -/
theorem isHermitian_bandProjector (H : Matrix n n 𝕜) (a b : ℝ) :
    (H.bandProjector a b).IsHermitian :=
  (isStarProjection_bandProjector H a b).isSelfAdjoint.isHermitian

@[simp]
theorem star_bandProjector (H : Matrix n n 𝕜) (a b : ℝ) :
    star (H.bandProjector a b) = H.bandProjector a b :=
  (isStarProjection_bandProjector H a b).isSelfAdjoint.star_eq

@[simp]
theorem conjTranspose_bandProjector (H : Matrix n n 𝕜) (a b : ℝ) :
    (H.bandProjector a b)ᴴ = H.bandProjector a b :=
  (isHermitian_bandProjector H a b).eq

@[simp]
theorem transpose_bandProjector (H : Matrix n n ℝ) (a b : ℝ) :
    (H.bandProjector a b)ᵀ = H.bandProjector a b := by
  simpa [conjTranspose_eq_transpose_of_trivial] using conjTranspose_bandProjector H a b

@[simp]
theorem bandProjector_mul_self (H : Matrix n n 𝕜) (a b : ℝ) :
    H.bandProjector a b * H.bandProjector a b = H.bandProjector a b :=
  (isStarProjection_bandProjector H a b).isIdempotentElem

/-- Every band projector commutes with its matrix `H` (for non-Hermitian `H` it is `0`). -/
theorem bandProjector_mul_comm (H : Matrix n n 𝕜) (a b : ℝ) :
    H.bandProjector a b * H = H * H.bandProjector a b := by
  by_cases hH : H.IsHermitian
  · rw [bandProjector_def, hH.cfc_mul, hH.mul_cfc]
    exact cfc_congr fun x _ ↦ mul_comm _ x
  · rw [bandProjector_def, cfc_apply_of_not_predicate H (mt IsSelfAdjoint.isHermitian hH),
      zero_mul, mul_zero]

/-- Replacing the window `[a, b]` by any window `[a', b']` that captures the same spectral points
of `H` leaves `bandProjector` unchanged. -/
theorem bandProjector_congr_window {H : Matrix n n 𝕜} {a b a' b' : ℝ}
    (h : ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ↔ lam ∈ Set.Icc a' b') :
    H.bandProjector a' b' = H.bandProjector a b := by
  refine cfc_congr fun lam hlam ↦ ?_
  by_cases hm : lam ∈ Set.Icc a b
  · simp [hm, (h lam hlam).1 hm]
  · simp [hm, (h lam hlam).not.1 hm]

namespace IsHermitian

/-- In the eigenbasis of a Hermitian matrix `H`, `H.bandProjector a b` is the diagonal indicator
of eigenvalues in `[a, b]`. -/
theorem star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) (a b : ℝ) :
    star (hH.eigenvectorUnitary : Matrix n n 𝕜) * H.bandProjector a b *
        (hH.eigenvectorUnitary : Matrix n n 𝕜) =
      diagonal fun i ↦ (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues i) : ℝ) : 𝕜) := by
  let e := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hH.eigenvectorUnitary
  have h1 : star (hH.eigenvectorUnitary : Matrix n n 𝕜) * H.bandProjector a b *
      (hH.eigenvectorUnitary : Matrix n n 𝕜) = e.symm (H.bandProjector a b) := by
    rw [Unitary.conjStarAlgAut_symm_apply]
  rw [h1, bandProjector_def, hH.cfc_eq, Matrix.IsHermitian.cfc]
  simpa only [Function.comp_def] using
    e.symm_apply_apply (diagonal (RCLike.ofReal ∘
      (Set.Icc a b).indicator (1 : ℝ → ℝ) ∘ hH.eigenvalues))

/-- A band projector of a Hermitian matrix fixes eigenvectors with eigenvalue in `[a, b]` and
annihilates eigenvectors with eigenvalue outside `[a, b]`. -/
theorem bandProjector_mulVec_of_mulVec_eq_smul {H : Matrix n n 𝕜} (hH : H.IsHermitian) (a b : ℝ)
    {μ : ℝ} {v : n → 𝕜} (hv : H *ᵥ v = (μ : 𝕜) • v) :
    H.bandProjector a b *ᵥ v = if μ ∈ Set.Icc a b then v else 0 := by
  have he : toEuclideanLin H (WithLp.toLp 2 v) = (μ : 𝕜) • WithLp.toLp 2 v := by
    rw [Matrix.toLpLin_apply, hv, WithLp.toLp_smul]
  have hact := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul
    ((Set.Icc a b).indicator (1 : ℝ → ℝ)) he
  rw [← bandProjector_def, Matrix.toLpLin_apply] at hact
  have hmul := congrArg WithLp.ofLp hact
  rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp] at hmul
  rw [hmul]
  by_cases hmem : μ ∈ Set.Icc a b <;> simp [hmem]

/-- For a Hermitian matrix `H`, two windows yield the same band projector if and only if they
contain the same real eigenvalues of `H`. -/
theorem bandProjector_eq_iff {H : Matrix n n 𝕜} (hH : H.IsHermitian) {a b a' b' : ℝ} :
    H.bandProjector a b = H.bandProjector a' b' ↔
      ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ↔ lam ∈ Set.Icc a' b' := by
  refine ⟨fun h0 lam hlam ↦ ?_, fun h ↦ (bandProjector_congr_window h).symm⟩
  have heq := eqOn_of_cfc_eq_cfc h0 (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _) hH.isSelfAdjoint hlam
  rw [← Set.indicator_eq_one_iff_mem (M₀ := ℝ) (s := Set.Icc a b),
    ← Set.indicator_eq_one_iff_mem (M₀ := ℝ) (s := Set.Icc a' b')]
  exact ⟨fun h ↦ heq.symm.trans h, fun h ↦ heq.trans h⟩

/-- The trace of `H.bandProjector a b` equals the number of eigenvalues of `H` in `[a, b]`, counted
with multiplicity. -/
theorem trace_bandProjector_eq_card {H : Matrix n n 𝕜} (hH : H.IsHermitian) (a b : ℝ) :
    (H.bandProjector a b).trace =
      ((Finset.univ.filter fun i : n ↦ hH.eigenvalues i ∈ Set.Icc a b).card : 𝕜) := by
  rw [bandProjector_def, hH.trace_cfc, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hH.eigenvalues i ∈ Set.Icc a b <;> simp [hi]

/-- The rank of `H.bandProjector a b` equals the number of eigenvalues of `H` in `[a, b]`, counted
with multiplicity. -/
theorem rank_bandProjector_eq_card {H : Matrix n n 𝕜} (hH : H.IsHermitian) (a b : ℝ) :
    (H.bandProjector a b).rank =
      (Finset.univ.filter fun i : n ↦ hH.eigenvalues i ∈ Set.Icc a b).card := by
  rw [bandProjector_def, hH.rank_cfc]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  by_cases hi : hH.eigenvalues i ∈ Set.Icc a b <;> simp [hi]

end IsHermitian

/-- Locally near any `s₀` where `a` and `b` are continuous within `S`, the moving-window band
projector agrees with the projector of the fixed widened window `[a s₀ - γ / 2, b s₀ + γ / 2]`,
assuming `0 < γ` and `H s` has window separation `γ` on `S`. -/
theorem bandProjector_eventuallyEq_fixed {X : Type*} [TopologicalSpace X]
    {H : X → Matrix n n 𝕜} {a b : X → ℝ} {S : Set X} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ : X} (hacont : ContinuousWithinAt a S s₀) (hbcont : ContinuousWithinAt b S s₀) :
    ∀ᶠ s in 𝓝[S] s₀,
      (H s).bandProjector (a s) (b s) =
        cfc ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ)) (H s) := by
  have ha_ev : ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < γ / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      hacont.tendsto.eventually (Metric.ball_mem_nhds (a s₀) (by linarith : 0 < γ / 2))
  have hb_ev : ∀ᶠ s in 𝓝[S] s₀, |b s - b s₀| < γ / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      hbcont.tendsto.eventually (Metric.ball_mem_nhds (b s₀) (by linarith : 0 < γ / 2))
  filter_upwards [self_mem_nhdsWithin, ha_ev, hb_ev] with s hs ha hb
  rw [← bandProjector_def]
  exact (bandProjector_congr_window fun _ hlam ↦
    (hgap s hs).mem_Icc_iff_widened ha hb hlam).symm

/-- Differentiability of the spectral-band projector via the entrywise Daleckii–Krein formula,
given `0 < γ`, Hermiticity and window separation `γ` of `H` on `S`, `s₀ ∈ S`, continuity of the
moving endpoints `a` and `b` within `S` at `s₀`, and `HasDerivWithinAt H H' S s₀`. -/
theorem hasDerivWithinAt_bandProjector {H : ℝ → Matrix n n 𝕜} {H' : Matrix n n 𝕜}
    {a b : ℝ → ℝ} {S : Set ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hacont : ContinuousWithinAt a S s₀) (hbcont : ContinuousWithinAt b S s₀)
    (hH' : HasDerivWithinAt H H' S s₀) :
    HasDerivWithinAt (fun s ↦ (H s).bandProjector (a s) (b s))
      (((hH s₀ hs₀).eigenvectorUnitary : Matrix n n 𝕜) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ))
          (hH s₀ hs₀).eigenvalues ⊙
          (star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n 𝕜) * H' *
            ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n 𝕜))) *
        star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n 𝕜))
      S s₀ := by
  have hev := bandProjector_eventuallyEq_fixed hγ hgap hacont hbcont
  refine hasDerivWithinAt_iff_entries.2 fun p q ↦ ?_
  have hfixed := hasDerivWithinAt_cfc_of_entries hs₀ hH (hasDerivWithinAt_iff_entries.1 hH')
    (fun _ hx ↦ ((hgap s₀ hs₀).hasDerivAt_indicator hγ hx).differentiableAt) p q
  exact hfixed.congr_of_eventuallyEq
    (hev.mono fun s hs ↦ congrFun (congrFun hs p) q)
    (congrFun (congrFun (hev.self_of_nhdsWithin hs₀) p) q)

/-- Along any preconnected subset `S` of a topological space carrying a continuous family `H` of
Hermitian matrices with continuous window endpoints `a`, `b` and uniform window separation `γ > 0`,
each eigenvalue index `i` stays either inside `[a s, b s]` or outside it throughout `S`. -/
theorem eigenvalues_mem_Icc_iff_of_isPreconnected {X : Type*} [TopologicalSpace X] {γ : ℝ}
    (hγ : 0 < γ) {H : X → Matrix n n 𝕜} {a b : X → ℝ} {S : Set X} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : X} (hs₀ : s₀ ∈ S) (hs : s ∈ S) (i : n) :
    (hH s hs).eigenvalues i ∈ Set.Icc (a s) (b s) ↔
      (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀) := by
  have hHsub : Continuous (fun x : S ↦ (⟨H x.val, hH x.val x.property⟩ :
      {A : Matrix n n 𝕜 // A.IsHermitian})) :=
    (continuousOn_iff_continuous_domRestrict.1 hHcont).subtype_mk fun x ↦ hH x.val x.property
  have heig : Continuous (fun x : S ↦ (hH x.val x.property).eigenvalues i) :=
    ((continuous_apply i).comp (continuous_eigenvalues (n := n) (𝕜 := 𝕜))).comp hHsub
  have ha : Continuous (fun x : S ↦ a x.val) := continuousOn_iff_continuous_domRestrict.1 hacont
  have hb : Continuous (fun x : S ↦ b x.val) := continuousOn_iff_continuous_domRestrict.1 hbcont
  let g : S → ℝ := fun x ↦
    min ((hH x.val x.property).eigenvalues i - a x.val)
      (b x.val - (hH x.val x.property).eigenvalues i)
  have hg : Continuous g := (heig.sub ha).min (hb.sub heig)
  have hcases (x : S) :
      ((hH x.val x.property).eigenvalues i ∈ Set.Icc (a x.val) (b x.val) ∧ 0 ≤ g x) ∨
      ((hH x.val x.property).eigenvalues i ∉ Set.Icc (a x.val) (b x.val) ∧ g x ≤ -γ) := by
    rcases hgap x.val x.property _ ((hH x.val x.property).eigenvalues_mem_spectrum_real i) with
      hmem | hle | hge
    · exact Or.inl ⟨hmem, le_min (by linarith [hmem.1]) (by linarith [hmem.2])⟩
    · exact Or.inr ⟨fun hm ↦ by linarith [hm.1], min_le_of_left_le (by linarith)⟩
    · exact Or.inr ⟨fun hm ↦ by linarith [hm.2], min_le_of_right_le (by linarith)⟩
  have hiff (x : S) :
      (hH x.val x.property).eigenvalues i ∈ Set.Icc (a x.val) (b x.val) ↔ -γ / 2 < g x := by
    rcases hcases x with ⟨hm, hge⟩ | ⟨hn, hle⟩
    · exact iff_of_true hm (by linarith)
    · exact iff_of_false hn (by linarith)
  have hne (x : S) : g x ≠ -γ / 2 := by
    rcases hcases x with ⟨_, hge⟩ | ⟨_, hle⟩ <;> linarith
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  rw [show (hH s hs).eigenvalues i ∈ Set.Icc (a s) (b s) ↔ -γ / 2 < g ⟨s, hs⟩ from hiff ⟨s, hs⟩,
    show (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀) ↔ -γ / 2 < g ⟨s₀, hs₀⟩ from
      hiff ⟨s₀, hs₀⟩]
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio (b := -γ / 2) hg.continuousOn
    (fun x _ ↦ hne x) with hpos | hneg
  · exact iff_of_true (hpos (Set.mem_univ _)) (hpos (Set.mem_univ _))
  · exact iff_of_false (not_lt.2 (le_of_lt (hneg (Set.mem_univ _))))
      (not_lt.2 (le_of_lt (hneg (Set.mem_univ _))))

/-- **Preservation of total in-band eigenvalue count.** Along any continuous Hermitian family `H`
on a preconnected subset `S` of a topological space with continuous window endpoints `a`, `b` and
uniform window separation `γ > 0`, the total number of eigenvalues of `H s` in `[a s, b s]`,
counted with multiplicity, is constant for `s₀, s ∈ S`. -/
theorem card_eigenvalues_mem_Icc_eq {X : Type*} [TopologicalSpace X] {γ : ℝ} (hγ : 0 < γ)
    {H : X → Matrix n n 𝕜} {a b : X → ℝ} {S : Set X} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : X} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    (Finset.univ.filter fun i : n ↦ (hH s hs).eigenvalues i ∈ Set.Icc (a s) (b s)).card =
      (Finset.univ.filter fun i : n ↦ (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀)).card :=
  congrArg Finset.card <| Finset.filter_congr fun i _ ↦
    eigenvalues_mem_Icc_iff_of_isPreconnected hγ hS hH hHcont hacont hbcont hgap hs₀ hs i

/-- **Trace preservation.** Along any continuous Hermitian family `H` on a preconnected subset `S`
of a topological space with continuous window endpoints `a`, `b` and uniform window separation
`γ > 0`, the trace of the band projector is constant for `s₀, s ∈ S`. -/
theorem trace_bandProjector_eq {X : Type*} [TopologicalSpace X] {γ : ℝ} (hγ : 0 < γ)
    {H : X → Matrix n n 𝕜} {a b : X → ℝ} {S : Set X} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : X} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    ((H s).bandProjector (a s) (b s)).trace = ((H s₀).bandProjector (a s₀) (b s₀)).trace := by
  rw [(hH s hs).trace_bandProjector_eq_card, (hH s₀ hs₀).trace_bandProjector_eq_card,
    card_eigenvalues_mem_Icc_eq hγ hS hH hHcont hacont hbcont hgap hs₀ hs]

/-- **Rank preservation.** Along any continuous Hermitian family `H` on a preconnected subset `S`
of a topological space with continuous window endpoints `a`, `b` and uniform window separation
`γ > 0`, the matrix rank of the band projector is constant for `s₀, s ∈ S`. -/
theorem rank_bandProjector_eq {X : Type*} [TopologicalSpace X] {γ : ℝ} (hγ : 0 < γ)
    {H : X → Matrix n n 𝕜} {a b : X → ℝ} {S : Set X} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : X} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    ((H s).bandProjector (a s) (b s)).rank = ((H s₀).bandProjector (a s₀) (b s₀)).rank := by
  rw [(hH s hs).rank_bandProjector_eq_card, (hH s₀ hs₀).rank_bandProjector_eq_card,
    card_eigenvalues_mem_Icc_eq hγ hS hH hHcont hacont hbcont hgap hs₀ hs]

/-- **Window-endpoint independence.** Along a continuous Hermitian family `H` on a preconnected
subset `S` of a topological space, two pairs of continuous window endpoints `(a, b)` and `(a', b')`
with uniform window separations `γ > 0` and `γ' > 0` on `S` that select the same band projector at
`s₀ ∈ S` select the same band projector at every `s ∈ S`. -/
theorem bandProjector_eq_of_eq_initial {X : Type*} [TopologicalSpace X] {γ γ' : ℝ}
    (hγ : 0 < γ) (hγ' : 0 < γ')
    {H : X → Matrix n n 𝕜} {a b a' b' : X → ℝ} {S : Set X} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S)
    (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (ha'cont : ContinuousOn a' S) (hb'cont : ContinuousOn b' S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    (hgap' : ∀ s ∈ S, (H s).IsIsolatedBand (a' s) (b' s) γ')
    {s₀ s : X} (hs₀ : s₀ ∈ S) (hs : s ∈ S)
    (h0 : (H s₀).bandProjector (a' s₀) (b' s₀) = (H s₀).bandProjector (a s₀) (b s₀)) :
    (H s).bandProjector (a' s) (b' s) = (H s).bandProjector (a s) (b s) := by
  have hinit := (hH s₀ hs₀).bandProjector_eq_iff.1 h0.symm
  refine bandProjector_congr_window fun lam hlam ↦ ?_
  rw [(hH s hs).spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨i, rfl⟩ := hlam
  rw [eigenvalues_mem_Icc_iff_of_isPreconnected hγ hS hH hHcont hacont hbcont hgap hs₀ hs i,
    eigenvalues_mem_Icc_iff_of_isPreconnected hγ' hS hH hHcont ha'cont hb'cont hgap' hs₀ hs i,
    hinit _ ((hH s₀ hs₀).eigenvalues_mem_spectrum_real i)]

end Matrix
