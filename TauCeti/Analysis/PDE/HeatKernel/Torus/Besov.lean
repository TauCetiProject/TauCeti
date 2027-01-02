/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Little
public import TauCeti.Analysis.PDE.HeatKernel.Torus.FrequencyLocalized
public import TauCeti.Analysis.Semigroups.Basic
import TauCeti.Analysis.Normed.Group.Tannery

/-!
# The heat semigroup on periodic Besov spaces

On the torus `𝕋ᵈ = UnitAddTorus d` the Laplacian acts on the Fourier mode `eₙ(x) = e^{2πi n·x}` by
`Δ eₙ = -4π² ‖n‖² eₙ`, so the heat semigroup `e^{tΔ}` multiplies the `n`-th Fourier coefficient by
`exp(-4π² t ‖n‖²)`. Periodic distributions, and the periodic Besov spaces `B^s_{p,q}(𝕋ᵈ)`
(`TauCeti.UnitAddTorus.BesovSpace`), are described by their Fourier coefficients `c : ℤᵈ → ℂ`, and
`e^{tΔ}` is defined on all formal Fourier series (`TauCeti.UnitAddTorus.heatSemigroup`).

The heat semigroup acts on every periodic Besov space `B^s_{p,q}(𝕋ᵈ)`, `1 ≤ p, q ≤ ∞`, by
contractions (`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup`), and for `t > 0` it gains any amount
of smoothness: it is a continuous linear map `B^s_{p,q}(𝕋ᵈ) → B^{s'}_{p,q}(𝕋ᵈ)` for every `s'`
(`TauCeti.UnitAddTorus.BesovSpace.heatSemigroupOfNeZero`), and for `σ ≥ 0` there is a constant
`C`, depending only on the bump function `φ` of the Littlewood–Paley partition and on `σ`, such that

`‖e^{tΔ} u‖_{B^{s + 2σ}_{p,q}} ≤ C t^{-σ} ‖u‖_{B^s_{p,q}}` for `0 < t ≤ 1`

(`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le_rpow_neg`). At
`p = q = ∞` this is the smoothing estimate `‖e^{tΔ} u‖_{𝒞^{s + 2σ}} ≤ C t^{-σ} ‖u‖_{𝒞^s}` on the
periodic Hölder–Zygmund scale. For `σ > 0` the restriction `t ≤ 1` cannot be dropped: the constant
function `1`, whose only nonzero Fourier coefficient is at `n = 0`, lies in every `B^s_{p,q}(𝕋ᵈ)`
and is fixed by `e^{tΔ}`, so its norm does not tend to `0` as `t → ∞`, while `t^{-σ}` does. For all
`t > 0` the bound holds with `max 1 (t^{-σ})` in place of `t^{-σ}`
(`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le`). This is the periodic
counterpart of `TauCeti.BesovSpace.exists_norm_heatSemigroupOfNeZero_le_rpow_neg` on `ℝᵈ`.

The heat semigroup is **strongly continuous** on `B^s_{p,q}(𝕋ᵈ)` for `q < ∞`: `e^{tΔ} u → u` as
`t → 0` for every `u` and every `1 ≤ p ≤ ∞`
(`TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup`), so it is a strongly continuous
contraction semigroup there (`TauCeti.UnitAddTorus.BesovSpace.heatContractionSemigroup`). On
`B^s_{p,∞}(𝕋ᵈ)` it is strongly continuous at `u` exactly when `u` lies in the periodic little Besov
space `b^s_{p,∞}(𝕋ᵈ)`, the closure of the trigonometric polynomials
(`TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup_iff_mem_littleBesov`), for every
`1 ≤ p ≤ ∞`. At `p = ∞` this is the periodic little Hölder–Zygmund space `c^s(𝕋ᵈ)`, on which the
heat semigroup is a strongly continuous contraction semigroup
(`TauCeti.UnitAddTorus.BesovSpace.heatLittleContractionSemigroup`). These are the periodic
counterparts of `TauCeti.BesovSpace.tendsto_heatSemigroup` and
`TauCeti.BesovSpace.tendsto_heatSemigroup_iff` on `ℝᵈ`; on the torus the characterization by
the little space holds at `p = ∞` as well.

## The argument

Everything reduces to the blocks `Δⱼ c = ∑ₙ ψⱼ(n) c(n) eₙ`, which are trigonometric polynomials,
and to the estimates for the heat flow of the blocks of a dyadic family in
`TauCeti.Analysis.PDE.HeatKernel.Torus.FrequencyLocalized`, applied to the partition of `φ`.

* The heat flow contracts every block: `‖Δⱼ e^{tΔ} c‖_p ≤ ‖Δⱼ c‖_p`
  (`TauCeti.UnitAddTorus.norm_littlewoodPaleyBlockLp_heatSemigroup_le`).
* For large `j` the symbol `ψⱼ` lives in an annulus of size `2^j`, and the block decays like
  `exp(-κ 4^j t)`. This decay pays for the gain `2^{2σj}` of the weights of `B^{s+2σ}_{p,q}`:
  `2^{js'} ‖Δⱼ e^{tΔ} c‖_p ≤ C max 1 (t^{-σ}) 2^{js} ‖Δⱼ c‖_p` for `s' ≤ s + 2σ`
  (`TauCeti.UnitAddTorus.exists_two_rpow_mul_norm_dyadicBlockLp_heatSemigroup_le`).

For strong continuity, the block `Δⱼ c` has frequencies in a finite set depending only on `j`, on
which `exp(-4π² t ‖n‖²) → 1`, and its Fourier coefficients are bounded by `‖Δⱼ c‖_p`, so
`‖Δⱼ (e^{tΔ} c - c)‖_p ≤ aⱼ(t) ‖Δⱼ c‖_p` with `aⱼ(t) → 0`
(`TauCeti.UnitAddTorus.exists_tendsto_and_norm_dyadicBlockLp_heatSemigroup_sub_le`). Each
weighted block of `e^{tΔ} u - u` is also at most twice that of `u`. For `q < ∞` dominated
convergence in `∑ⱼ (2^{js} ‖Δⱼ (e^{tΔ} u - u)‖_p)^q` gives the convergence; for `q = ∞` the decay
of the weighted blocks of `u` controls the high blocks uniformly in `t`. Conversely, for `t > 0`
the heat flow `e^{tΔ} u` lies in `B^{s+1}_{p,∞}(𝕋ᵈ)`, so its weighted blocks in `B^s_{p,∞}(𝕋ᵈ)`
vanish at high frequency, and it lies in the closed subspace `b^s_{p,∞}(𝕋ᵈ)`, which then contains
the limit `u`.

## Main declarations

* `TauCeti.UnitAddTorus.norm_littlewoodPaleyBlockLp_heatSemigroup_le`: the heat flow of a periodic
  Littlewood–Paley block is a contraction in every `Lᵖ(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.MemBesov.heatSemigroup` and
  `TauCeti.UnitAddTorus.MemBesov.heatSemigroup_of_ne_zero`: `e^{tΔ}` preserves `B^s_{p,q}(𝕋ᵈ)` and,
  for `t > 0`, maps it into every `B^{s'}_{p,q}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.BesovSpace.heatSemigroup`: `e^{tΔ}` as a contraction of `B^s_{p,q}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.BesovSpace.heatSemigroupOfNeZero`: for `t > 0`, `e^{tΔ}` as a continuous
  linear map `B^s_{p,q}(𝕋ᵈ) → B^{s'}_{p,q}(𝕋ᵈ)`, with the bounds
  `TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le` and
  `TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le_rpow_neg`.
* `TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup` and
  `TauCeti.UnitAddTorus.BesovSpace.heatContractionSemigroup`: strong continuity on
  `B^s_{p,q}(𝕋ᵈ)` for `q < ∞`.
* `TauCeti.UnitAddTorus.BesovSpace.heatSemigroup_mem_littleBesov`: for `t > 0`, `e^{tΔ}` maps
  `B^s_{p,∞}(𝕋ᵈ)` into `b^s_{p,∞}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup_iff_mem_littleBesov` and
  `TauCeti.UnitAddTorus.BesovSpace.heatLittleContractionSemigroup`: strong continuity on
  `B^s_{p,∞}(𝕋ᵈ)` exactly on `b^s_{p,∞}(𝕋ᵈ)`, where `e^{tΔ}` is a strongly continuous contraction
  semigroup.

## References

* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (periodic Besov spaces).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Littlewood–Paley blocks and the periodic Besov spaces live on `Lᵖ` for the product
-- of the Haar probability measures on the circle factors, given by this instance; use it here so
-- that the bounds below are about those same spaces.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

/-! ### The heat flow of the periodic Littlewood–Paley blocks -/

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)}

/-- **The heat flow contracts every periodic Littlewood–Paley block:** `‖Δⱼ e^{tΔ} c‖_p ≤ ‖Δⱼ c‖_p`
for every `1 ≤ p ≤ ∞`, every `j`, every `t ≥ 0` and every formal Fourier series `c`. This is
`TauCeti.UnitAddTorus.norm_dyadicBlockLp_heatSemigroup_le` for the partition of `φ`. -/
theorem norm_littlewoodPaleyBlockLp_heatSemigroup_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ)
    (t : ℝ≥0) (c : (d → ℤ) → ℂ) :
    ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖ ≤ ‖littlewoodPaleyBlockLp φ p j c‖ := by
  simpa only [dyadicBlockLp_inhomogeneousLittlewoodPaley] using norm_dyadicBlockLp_heatSemigroup_le
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily p j t c

/-- **The weighted heat flow on a block.** For `σ ≥ 0` there is `C ≥ 0`, depending only on `φ` and
`σ`, such that `2^{js'} ‖Δⱼ e^{tΔ} c‖_p ≤ C max 1 (t^{-σ}) 2^{js} ‖Δⱼ c‖_p` whenever
`s' ≤ s + 2σ` and `t > 0`. -/
private theorem exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le {σ : ℝ}
    (hσ : 0 ≤ σ) (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) :
    ∃ C, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {s s' : ℝ}, s' ≤ s + 2 * σ → ∀ t : ℝ≥0, t ≠ 0 →
      ∀ (j : ℕ) (c : (d → ℤ) → ℂ),
        2 ^ (s' * j) * ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖ ≤
          C * max 1 ((t : ℝ) ^ (-σ)) * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖) := by
  simpa only [dyadicBlockLp_inhomogeneousLittlewoodPaley] using
    exists_two_rpow_mul_norm_dyadicBlockLp_heatSemigroup_le
      φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily hσ

/-! ### The heat semigroup on the periodic Besov spaces -/

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The heat flow preserves periodic Besov membership.** If `c ∈ B^s_{p,q}(𝕋ᵈ)`, then
`e^{tΔ} c ∈ B^s_{p,q}(𝕋ᵈ)` for every `t ≥ 0`: each block is contracted. -/
theorem MemBesov.heatSemigroup {c : (d → ℤ) → ℂ} (hc : MemBesov φ s p q c) (t : ℝ≥0) :
    MemBesov φ s p q (UnitAddTorus.heatSemigroup d t c) :=
  memBesov_def.2 <| (memBesov_def.1 hc).mono fun j ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_littlewoodPaleyBlockLp_heatSemigroup_le p j t c)
      (by positivity)

/-- **The heat flow gains every amount of smoothness.** If `c ∈ B^s_{p,q}(𝕋ᵈ)` and `t > 0`, then
`e^{tΔ} c ∈ B^{s'}_{p,q}(𝕋ᵈ)` for every `s'`. -/
theorem MemBesov.heatSemigroup_of_ne_zero {c : (d → ℤ) → ℂ} (hc : MemBesov φ s p q c)
    {t : ℝ≥0} (ht : t ≠ 0) (s' : ℝ) : MemBesov φ s' p q (UnitAddTorus.heatSemigroup d t c) := by
  obtain ⟨C, -, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le
    (le_max_left 0 ((s' - s) / 2)) φ
  have hs' : s' ≤ s + 2 * max 0 ((s' - s) / 2) := by linarith [le_max_right 0 ((s' - s) / 2)]
  refine memBesov_def.2 <| ((memBesov_def.1 hc).const_mul
    (C * max 1 ((t : ℝ) ^ (-max 0 ((s' - s) / 2))))).mono fun j ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC p hs' t ht j c

namespace BesovSpace

variable [Fact (1 ≤ q)]

variable (φ s p q) in
/-- **The heat semigroup on a periodic Besov space.** For `t ≥ 0`, `e^{tΔ}` maps
`B^s_{p,q}(𝕋ᵈ)` to itself with norm at most `1`. -/
def heatSemigroup (t : ℝ≥0) : BesovSpace φ s p q →L[ℂ] BesovSpace φ s p q :=
  LinearMap.mkContinuous
    { toFun u := ⟨UnitAddTorus.heatSemigroup d t u.coeff, u.memBesov_coeff.heatSemigroup t⟩
      map_add' u v := ext (map_add _ _ _)
      map_smul' a u := ext (map_smul _ _ _) }
    1 fun u ↦ norm_le_mul_norm_of_forall_rpow_mul_norm_le zero_le_one fun j ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_littlewoodPaleyBlockLp_heatSemigroup_le p j t u.coeff) (by positivity)

@[simp]
theorem coeff_heatSemigroup (t : ℝ≥0) (u : BesovSpace φ s p q) :
    (heatSemigroup φ s p q t u).coeff = UnitAddTorus.heatSemigroup d t u.coeff :=
  (rfl)

/-- The heat semigroup is a contraction of `B^s_{p,q}(𝕋ᵈ)`. -/
theorem norm_heatSemigroup_le (t : ℝ≥0) (u : BesovSpace φ s p q) :
    ‖heatSemigroup φ s p q t u‖ ≤ ‖u‖ :=
  ((heatSemigroup φ s p q t).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

variable (φ s p q) in
/-- At time `0` the heat semigroup on `B^s_{p,q}(𝕋ᵈ)` is the identity. -/
@[simp]
theorem heatSemigroup_zero : heatSemigroup φ s p q 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  exact ext (by simp)

/-- **The semigroup law** `e^{t₂Δ} e^{t₁Δ} = e^{(t₁+t₂)Δ}` on `B^s_{p,q}(𝕋ᵈ)`. -/
@[simp]
theorem heatSemigroup_heatSemigroup_apply (t₁ t₂ : ℝ≥0) (u : BesovSpace φ s p q) :
    heatSemigroup φ s p q t₂ (heatSemigroup φ s p q t₁ u) = heatSemigroup φ s p q (t₁ + t₂) u :=
  ext (by simp)

/-- The semigroup law `e^{t₂Δ} ∘ e^{t₁Δ} = e^{(t₁+t₂)Δ}` on `B^s_{p,q}(𝕋ᵈ)` as an identity of
operators. -/
theorem heatSemigroup_compL_heatSemigroup (t₁ t₂ : ℝ≥0) :
    heatSemigroup φ s p q t₂ ∘L heatSemigroup φ s p q t₁ = heatSemigroup φ s p q (t₁ + t₂) := by
  ext1 u
  exact heatSemigroup_heatSemigroup_apply t₁ t₂ u

variable (φ s p q) in
/-- **The smoothing heat semigroup on the periodic Besov scale.** For `t > 0`, `e^{tΔ}` maps
`B^s_{p,q}(𝕋ᵈ)` continuously into `B^{s'}_{p,q}(𝕋ᵈ)` for every `s'`
(`TauCeti.UnitAddTorus.MemBesov.heatSemigroup_of_ne_zero`). For `σ ≥ 0` and `s' ≤ s + 2σ` its norm
is `O(max 1 (t^{-σ}))`, uniformly in `s`, `s'`, `p`, `q` and `t`
(`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le`). -/
def heatSemigroupOfNeZero (s' : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    BesovSpace φ s p q →L[ℂ] BesovSpace φ s' p q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := ⟨UnitAddTorus.heatSemigroup d t u.coeff,
        u.memBesov_coeff.heatSemigroup_of_ne_zero ht s'⟩
      map_add' u v := ext (map_add _ _ _)
      map_smul' a u := ext (map_smul _ _ _) } <| by
    obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le
      (le_max_left 0 ((s' - s) / 2)) φ
    have hs' : s' ≤ s + 2 * max 0 ((s' - s) / 2) := by linarith [le_max_right 0 ((s' - s) / 2)]
    exact ⟨C * max 1 ((t : ℝ) ^ (-max 0 ((s' - s) / 2))), fun u ↦
      norm_le_mul_norm_of_forall_rpow_mul_norm_le (by positivity) fun j ↦
        hC p hs' t ht j u.coeff⟩

@[simp]
theorem coeff_heatSemigroupOfNeZero (s' : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (u : BesovSpace φ s p q) :
    (heatSemigroupOfNeZero φ s p q s' ht u).coeff = UnitAddTorus.heatSemigroup d t u.coeff :=
  (rfl)

/-- At the order `s' = s` the smoothing heat semigroup is the heat semigroup on
`B^s_{p,q}(𝕋ᵈ)`. -/
theorem heatSemigroupOfNeZero_self {t : ℝ≥0} (ht : t ≠ 0) :
    heatSemigroupOfNeZero φ s p q s ht = heatSemigroup φ s p q t := by
  ext1 u
  exact ext (by simp)

variable (φ) in
/-- **The heat semigroup on a periodic Besov space gains smoothness.** For `σ ≥ 0` there is a
constant `C`, depending only on `φ` and `σ`, such that for every `1 ≤ p, q ≤ ∞`, every `s`, every
`s' ≤ s + 2σ`, every `t > 0` and every `u ∈ B^s_{p,q}(𝕋ᵈ)`,

`‖e^{tΔ} u‖_{B^{s'}_{p,q}} ≤ C max 1 (t^{-σ}) ‖u‖_{B^s_{p,q}}`. -/
theorem exists_norm_heatSemigroupOfNeZero_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], s' ≤ s + 2 * σ →
      ∀ {t : ℝ≥0} (ht : t ≠ 0) (u : BesovSpace φ s p q),
        ‖heatSemigroupOfNeZero φ s p q s' ht u‖ ≤ C * max 1 ((t : ℝ) ^ (-σ)) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le hσ φ
  exact ⟨C, hC0, fun {s s' p q} _ _ hs' t ht u ↦
    norm_le_mul_norm_of_forall_rpow_mul_norm_le (by positivity) fun j ↦ hC p hs' t ht j u.coeff⟩

variable (φ) in
/-- **The smoothing estimate of the heat semigroup on periodic Besov spaces.** For `σ ≥ 0` there
is a constant `C`, depending only on `φ` and `σ`, such that for every `1 ≤ p, q ≤ ∞`, every `s`,
every `s' ≤ s + 2σ`, every `0 < t ≤ 1` and every `u ∈ B^s_{p,q}(𝕋ᵈ)`,

`‖e^{tΔ} u‖_{B^{s'}_{p,q}} ≤ C t^{-σ} ‖u‖_{B^s_{p,q}}`.

For `p = q = ∞` and `s' = s + 2σ` this is the smoothing estimate of the heat semigroup on the
periodic Hölder–Zygmund scale `𝒞^s(𝕋ᵈ) = B^s_{∞,∞}(𝕋ᵈ)`. -/
theorem exists_norm_heatSemigroupOfNeZero_le_rpow_neg {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], s' ≤ s + 2 * σ →
      ∀ {t : ℝ≥0} (ht : t ≠ 0), t ≤ 1 → ∀ u : BesovSpace φ s p q,
        ‖heatSemigroupOfNeZero φ s p q s' ht u‖ ≤ C * (t : ℝ) ^ (-σ) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_heatSemigroupOfNeZero_le φ hσ
  refine ⟨C, hC0, fun {s s' p q} _ _ hs' t ht ht1 u ↦ (hC hs' ht u).trans_eq ?_⟩
  rw [max_eq_right (one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
    (by exact_mod_cast ht1) (neg_nonpos.2 hσ))]

end BesovSpace

/-! ### Strong continuity -/

section StrongContinuity

open Filter Topology

namespace BesovSpace

variable [Fact (1 ≤ q)]

/-- The weighted blocks of `e^{tΔ} u - u` are at most twice those of `u`. -/
private theorem rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le (t : ℝ≥0)
    (u : BesovSpace φ s p q) (j : ℕ) :
    2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j (heatSemigroup φ s p q t u - u).coeff‖ ≤
      2 * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j u.coeff‖) := by
  rw [coeff_sub, coeff_heatSemigroup, map_sub, mul_left_comm,
    two_mul ‖littlewoodPaleyBlockLp φ p j u.coeff‖]
  gcongr
  exact (norm_sub_le _ _).trans
    (by gcongr; exact norm_littlewoodPaleyBlockLp_heatSemigroup_le p j t u.coeff)

/-- Each weighted block of `e^{tΔ} u - u` tends to `0` as `t → 0`. -/
private theorem tendsto_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub
    (u : BesovSpace φ s p q) (j : ℕ) :
    Tendsto (fun t ↦ 2 ^ (s * j) *
      ‖littlewoodPaleyBlockLp φ p j (heatSemigroup φ s p q t u - u).coeff‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨a, ha, hau⟩ := exists_tendsto_and_norm_dyadicBlockLp_heatSemigroup_sub_le
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily p j
  simp only [dyadicBlockLp_inhomogeneousLittlewoodPaley] at hau
  refine squeeze_zero (g := fun t ↦ 2 ^ (s * j) * (a t * ‖littlewoodPaleyBlockLp φ p j u.coeff‖))
    (fun t ↦ by positivity) (fun t ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [coeff_sub, coeff_heatSemigroup]
    exact hau t u.coeff
  · simpa using (ha.mul_const ‖littlewoodPaleyBlockLp φ p j u.coeff‖).const_mul (2 ^ (s * j))

/-- **Strong continuity of the heat semigroup on `B^s_{p,q}(𝕋ᵈ)`, `q < ∞`.** For every
`u ∈ B^s_{p,q}(𝕋ᵈ)` with `q < ∞`, `e^{tΔ} u → u` in `B^s_{p,q}(𝕋ᵈ)` as `t → 0`. This holds for
every `1 ≤ p ≤ ∞`, including `p = ∞`. -/
theorem tendsto_heatSemigroup (hq : q ≠ ⊤) (u : BesovSpace φ s p q) :
    Tendsto (fun t ↦ heatSemigroup φ s p q t u) (𝓝 0) (𝓝 u) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_eq_tsum_rpow hq]
  refine TauCeti.tendsto_tsum_rpow_rpow_of_dominated hq0 (fun t j ↦ by positivity)
    (fun t j ↦ rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le t u j)
    (tendsto_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub u)
    (((Memℓp.summable hq0 (memBesov_def.1 u.memBesov_coeff)).mul_left (2 ^ q.toReal)).congr
      fun j ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow zero_le_two (by positivity)]

/-- **The heat flow lies in the periodic little Besov space.** For `t > 0` and every
`u ∈ B^s_{p,∞}(𝕋ᵈ)`, `e^{tΔ} u ∈ b^s_{p,∞}(𝕋ᵈ)`: it lies in `B^{s+1}_{p,∞}(𝕋ᵈ)`, so its weighted
blocks in `B^s_{p,∞}(𝕋ᵈ)` are at most `2^{-j}` times its norm there. -/
theorem heatSemigroup_mem_littleBesov {t : ℝ≥0} (ht : t ≠ 0) (u : BesovSpace φ s p ∞) :
    heatSemigroup φ s p ∞ t u ∈ littleBesov φ s p := by
  rw [mem_littleBesov_iff_tendsto]
  set w := heatSemigroupOfNeZero φ s p ∞ (s + 1) ht u
  have h (j : ℕ) : 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j
      (heatSemigroup φ s p ∞ t u).coeff‖ ≤ ((2 : ℝ) ^ j)⁻¹ * ‖w‖ := by
    have hw := rpow_mul_norm_littlewoodPaleyBlockLp_le w j
    rw [coeff_heatSemigroupOfNeZero, add_mul, one_mul, Real.rpow_add two_pos,
      Real.rpow_natCast] at hw
    rw [coeff_heatSemigroup, le_inv_mul_iff₀ (by positivity)]
    linarith
  refine squeeze_zero (fun j ↦ by positivity) h ?_
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).mul_const ‖w‖

/-- If the weighted blocks of `u ∈ B^s_{p,∞}(𝕋ᵈ)` vanish at high frequency, the heat flow of `u`
tends to `u`: the high blocks are small uniformly in time, and each low block converges. -/
private theorem tendsto_heatSemigroup_of_tendsto_rpow_mul_norm_littlewoodPaleyBlockLp
    {u : BesovSpace φ s p ∞}
    (ha : Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j u.coeff‖) atTop
      (𝓝 0)) :
    Tendsto (fun t ↦ heatSemigroup φ s p ∞ t u) (𝓝 0) (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_eq_ciSup]
  exact TauCeti.tendsto_iSup_of_dominated (fun t j ↦ by positivity)
    (fun t j ↦ rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le t u j)
    (tendsto_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub u)
    (by simpa using ha.const_mul 2)

/-- **Strong continuity of the heat semigroup on `B^s_{p,∞}(𝕋ᵈ)`.** For every `1 ≤ p ≤ ∞` and
`u ∈ B^s_{p,∞}(𝕋ᵈ)`, `e^{tΔ} u → u` in `B^s_{p,∞}(𝕋ᵈ)` as `t → 0` exactly when `u` lies in the
periodic little Besov space `b^s_{p,∞}(𝕋ᵈ)`, the closure of the trigonometric polynomials. At
`p = ∞` this is the periodic little Hölder–Zygmund space `c^s(𝕋ᵈ)` inside `𝒞^s(𝕋ᵈ)`. -/
theorem tendsto_heatSemigroup_iff_mem_littleBesov (u : BesovSpace φ s p ∞) :
    Tendsto (fun t ↦ heatSemigroup φ s p ∞ t u) (𝓝 0) (𝓝 u) ↔ u ∈ littleBesov φ s p := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · exact isClosed_littleBesov.mem_of_tendsto
      (hu.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        heatSemigroup_mem_littleBesov (ne_of_gt ht) u)
  · exact tendsto_heatSemigroup_of_tendsto_rpow_mul_norm_littlewoodPaleyBlockLp
      ((mem_littleBesov_iff_tendsto u).1 hu)

variable (φ s p q) in
/-- **The heat semigroup on `B^s_{p,q}(𝕋ᵈ)`, `q < ∞`, as a strongly continuous contraction
semigroup**, for every `1 ≤ p ≤ ∞`. Its operators are those of
`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup`, viewed as real-linear maps. -/
def heatContractionSemigroup (hq : q ≠ ⊤) :
    Semigroups.ContractionSemigroup (BesovSpace φ s p q) where
  toFun t := (heatSemigroup φ s p q t).restrictScalars ℝ
  map_zero' := by ext1 u; simp
  map_add' t₁ t₂ := by ext1 u; simp [add_comm t₁ t₂]
  continuousAt_zero' u := by
    simpa [ContinuousAt] using tendsto_heatSemigroup hq u
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_heatSemigroup_le t u

@[simp]
theorem heatContractionSemigroup_apply (hq : q ≠ ⊤) (t : ℝ≥0) (u : BesovSpace φ s p q) :
    heatContractionSemigroup φ s p q hq t u = heatSemigroup φ s p q t u :=
  (rfl)

/-- The heat semigroup maps the periodic little Besov space `b^s_{p,∞}(𝕋ᵈ)` into itself. -/
theorem heatSemigroup_mem_littleBesov_of_mem {u : BesovSpace φ s p ∞}
    (hu : u ∈ littleBesov φ s p) (t : ℝ≥0) : heatSemigroup φ s p ∞ t u ∈ littleBesov φ s p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hu
  · exact heatSemigroup_mem_littleBesov ht u

variable (φ s p) in
/-- **The heat semigroup on the periodic little Besov space `b^s_{p,∞}(𝕋ᵈ)` as a strongly
continuous contraction semigroup**, for every `1 ≤ p ≤ ∞`; at `p = ∞` this is the heat semigroup
on the periodic little Hölder–Zygmund space `c^s(𝕋ᵈ)`. Its operators are the restrictions of those
of `TauCeti.UnitAddTorus.BesovSpace.heatSemigroup` on `B^s_{p,∞}(𝕋ᵈ)`, viewed as real-linear maps.
-/
def heatLittleContractionSemigroup :
    Semigroups.ContractionSemigroup (littleBesov φ s p) where
  toFun t := (((heatSemigroup φ s p ∞ t).comp (littleBesov φ s p).subtypeL).codRestrict _
    fun u ↦ by simpa using heatSemigroup_mem_littleBesov_of_mem u.property t).restrictScalars ℝ
  map_zero' := by ext1 u; ext1; simp
  map_add' t₁ t₂ := by ext1 u; ext1; simp [add_comm t₁ t₂]
  continuousAt_zero' u := by
    rw [ContinuousAt, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa [Function.comp_def] using
      (tendsto_heatSemigroup_iff_mem_littleBesov u.val).2 u.property
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_heatSemigroup_le t u.val

@[simp]
theorem coe_heatLittleContractionSemigroup_apply (t : ℝ≥0) (u : littleBesov φ s p) :
    (heatLittleContractionSemigroup φ s p t u : BesovSpace φ s p ∞) =
      heatSemigroup φ s p ∞ t u :=
  (rfl)

end BesovSpace

end StrongContinuity

end TauCeti.UnitAddTorus
