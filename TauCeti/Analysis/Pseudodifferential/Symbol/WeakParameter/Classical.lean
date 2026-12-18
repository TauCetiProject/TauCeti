/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.ParameterElliptic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Cutoff
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Parameter-elliptic modifications of classical symbols with positive principal symbol

Let `a` be a classical symbol of order `d` with values in the operators on a complex Hilbert
space `V`, such as the symbol of a chart compression of a positive elliptic operator. Suppose that
over an open set `U` of positions its principal symbol `σ(a)` is self-adjoint and uniformly
positive: `μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪σ(a)(x, ξ) v, v⟫` for `x ∈ U` and `ξ ≠ 0`. The resolvent
calculus of the weakly parametric symbols needs `1 - r a` to be invertible with the bound
`‖(1 - r a)⁻¹‖ ≤ C (1 + ‖r‖ ⟨ξ⟩ ^ d)⁻¹` at every position (`TauCeti.Symbol.IsParameterElliptic`),
which `a` itself need not satisfy outside `U`, nor at low frequencies. This file modifies `a` away
from a compact set `K ⊆ U` to obtain such a symbol.

* **A positive model**
  (`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`).
  There is a symbol `p` of order `d`, homogeneous of degree `d` above the radius `2`, which is
  parameter-elliptic on every sector `Re r ≤ c ‖r‖` with `c < 1`, and agrees with `a` near `K` up
  to a symbol `q` of order `d - 1` with compact spatial support. It blends the cut-off principal
  symbol `χ₀(x) σ(a)(x, ξ)` with the model `(1 - χ₀(x)) ‖ξ‖ ^ d` at high frequencies, for a cutoff
  `χ₀` equal to `1` near `K` and supported in `U`, and replaces both by the Japanese bracket
  `⟨ξ⟩ ^ d` at low frequencies. Its values are self-adjoint with
  `κ ⟨ξ⟩ ^ d ‖v‖² ≤ re ⟪p(x, ξ) v, v⟫` everywhere, for `κ = min μ 1 · 2 ^ (-|d| / 2) > 0`, so it
  is parameter-elliptic on sectors
  (`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint`).
* **Large spectral parameters**
  (`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq`). The symbol `p + q`
  agrees with `a` near `K` and, `q` having lower order, is parameter-elliptic on such a sector
  intersected with a ball `‖r‖ < r₀`, that is for spectral parameters `λ = 1 / r` with
  `‖λ‖ > 1 / r₀` (`TauCeti.Symbol.IsParameterElliptic.exists_pos_add_inclusion`). The restriction
  to large `‖λ‖` cannot be removed in general, since the lower order part of `a` may move the
  values of `a` off the positive real axis at low frequencies, as for `‖ξ‖ ^ 2 - 5`. A negative
  value `a = λ` makes `1 - r a` singular at `r = 1 / λ`, which lies in the sector, and the value
  `0` violates the bound for large `‖r‖`.
* **The expansion around the positive model**
  (`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add`,
  `exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul` in the
  namespace `TauCeti.ClassicalSymbol`, and
  `TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos`).
  Near `K` and at the frequencies of norm at least `2`, the positive model `p` is the principal
  symbol `σ(a)` itself, so the lower-order part `a - p` is itself classical near `K`
  (`TauCeti.ClassicalSymbol.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add`): with
  `bₗ` the cut-off homogeneous terms `a_{d - (l + 1)}` of `a`, homogeneous above the radius `2`,
  for every `k ≥ 1` `a = p + b₀ + ⋯ + b_{k-2} + e` near `K` with `e` of order `d - k` and compact
  spatial support. This is the expansion `1 - r (p + b₀ + b₁ + ⋯)` whose weakly parametric
  parametrix inverts only `1 - r p`
  (`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`), so that it works
  on the whole sector, for all spectral parameters and not only the large ones. This is Seeley's
  route to the complex powers of an elliptic operator.
* **Symbols positive for a varying Hermitian form**
  (`ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`,
  `TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul`). Both
  constructions only need `σ(a)` to be self-adjoint and uniformly positive for inner products
  `⟪G(x) v, w⟫` depending on the position, with `G(x)` self-adjoint, bounded and uniformly
  positive on compact subsets of `U`: `G(x) σ(a)(x, ξ)` self-adjoint with
  `μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪G(x) σ(a)(x, ξ) v, v⟫` over `U`. The same symbols `p` and `q` work, since
  the identity is self-adjoint for every `G(x)`. Outside the support of `χ₀`, where `p` is a
  multiple of the identity, `G` may be replaced by `1`, and `p` is then positive for
  `⟪G(x) ·, ·⟫` with a constant depending on the lower bound of `G` on each compact set, which
  suffices for parameter-ellipticity (`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint_mul`).
  The
  unweighted statements above are the case `G = 1`. This is the form in which the principal
  symbol of a positive elliptic operator on a Hermitian bundle is known in an arbitrary frame,
  with `G(x)` the Gram operator of the fibre metric in that frame.
* **Scalar symbols** (`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_pos`,
  `TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_principal_of_pos`,
  `TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos`).
  For `V = ℂ` it suffices that the principal symbol be a positive real number at every nonzero
  frequency over `U`: the uniform constant `μ` then exists near `K` by compactness of the unit
  sphere (`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_of_pos`). This is the form in which the
  principal symbol of a positive elliptic pseudodifferential operator on a manifold is known.

Read in a chart, the symbol of a positive elliptic operator therefore admits the weakly parametric
resolvent parametrices near every compact set of the chart, for large spectral parameters
(`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`, in the namespace
`TauCeti.WeakParameterSymbol`), and the parametrices of its expansion on the whole sector
(`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled`,
in the same namespace).

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §9 (operators elliptic with parameter) and §11 (complex powers).
-/

public section

noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff Topology

namespace TauCeti

namespace ClassicalSymbol

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {d : ℝ}

/-- **The homogeneous blend.** Let `G(x)` be self-adjoint, and `χ₀` a cutoff with values in
`[0, 1]` supported in an open set `U` over which the homogeneous symbol `h` of degree `d` is
self-adjoint for `⟪G(x) ·, ·⟫` with `μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪G(x) h(x, ξ) v, v⟫`. The blend
`χ₀(x) h(x, ξ) + (1 - χ₀(x)) ‖ξ‖ ^ d` is a homogeneous symbol of degree `d`, self-adjoint for
`⟪G(x) ·, ·⟫` at every position and positive there with the constant `min μ γ` wherever
`γ ‖v‖² ≤ re ⟪G(x) v, v⟫`, which is `h` where `χ₀ = 1`. -/
private theorem exists_homogeneousSymbol_blend
    (h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V d)
    {G : CoordinateSpace n → V →L[ℂ] V} (hG : ∀ x, IsSelfAdjoint (G x))
    {U : Set (CoordinateSpace n)} {χ₀ : CoordinateSpace n → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀)
    (hχ₀01 : ∀ x, χ₀ x ∈ Icc 0 1) (hχ₀U : ∀ x, χ₀ x ≠ 0 → x ∈ U)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * h.coefficient (x, ξ)))
    {μ : ℝ} (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (h.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ g : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V d,
      (∀ x ξ, IsSelfAdjoint (G x * g.coefficient (x, ξ))) ∧
      (∀ x γ, (∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ) → ∀ ξ, ξ ≠ 0 → ∀ v,
        min μ γ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (g.coefficient (x, ξ) v), v⟫_ℂ) ∧
      ∀ x, χ₀ x = 1 → ∀ ξ, g.coefficient (x, ξ) = h.coefficient (x, ξ) := by
  set f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V := fun p ↦
    (χ₀ p.1 : ℂ) • h.coefficient p + (((1 - χ₀ p.1) * ‖p.2‖ ^ d : ℝ) : ℂ) •
      (1 : V →L[ℂ] V) with hf
  have hfs : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0} := by
    have hχ : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦ (χ₀ p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hχ₀.comp contDiff_fst)
    have hB : ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (((1 - χ₀ p.1) * ‖p.2‖ ^ d : ℝ) : ℂ)) {p | p.2 ≠ 0} := by
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.mul ?_ fun p hp ↦ ?_)
      · exact (contDiff_const.sub (hχ₀.comp contDiff_fst)).contDiffOn
      · exact ((contDiffAt_norm_rpow_of_ne d hp).comp p contDiffAt_snd).contDiffWithinAt
    exact (hχ.contDiffOn.smul h.contDiffOn_coefficient).add (hB.smul contDiffOn_const)
  have hfh : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ d • f (x, ξ) := by
    intro x ξ _ t ht
    have hn : ‖t • ξ‖ ^ d = t ^ d * ‖ξ‖ ^ d := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _)]
    simp only [hf, h.homogeneous x ξ t ht, hn, smul_add, ← Complex.coe_smul, smul_smul]
    congr 1
    · rw [mul_comm]
    · push_cast
      ring_nf
  refine ⟨HomogeneousSymbol.mk' f hfs hfh, fun x ξ ↦ ?_, fun x γ hγ ξ hξ v ↦ ?_, fun x hx ξ ↦ ?_⟩
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, mul_add, mul_smul_comm,
      mul_smul_comm, mul_one]
    refine IsSelfAdjoint.add ?_ (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hG x))
    by_cases hx : χ₀ x = 0
    · simp [hx]
    · exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (hsa x (hχ₀U x hx) ξ hξ)
  · rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, hf,
      ContinuousLinearMap.re_inner_apply_ofReal_smul_add_ofReal_smul_one]
    dsimp only
    obtain ⟨h0, h1⟩ := hχ₀01 x
    have hX : 0 ≤ ‖ξ‖ ^ d * ‖v‖ ^ 2 := by positivity
    -- `χ₀(x) re ⟪G h v, v⟫ ≥ χ₀(x) min μ γ ‖ξ‖ ^ d ‖v‖²`, trivially where `χ₀(x) = 0`.
    have hA : χ₀ x * (min μ γ * (‖ξ‖ ^ d * ‖v‖ ^ 2)) ≤
        χ₀ x * RCLike.re ⟪G x (h.coefficient (x, ξ) v), v⟫_ℂ := by
      by_cases hx : χ₀ x = 0
      · simp [hx]
      refine mul_le_mul_of_nonneg_left ?_ h0
      have := hpos x (hχ₀U x hx) ξ hξ v
      nlinarith [min_le_left μ γ]
    -- `(1 - χ₀(x)) ‖ξ‖ ^ d re ⟪G v, v⟫ ≥ (1 - χ₀(x)) ‖ξ‖ ^ d min μ γ ‖v‖²`.
    have hB : (1 - χ₀ x) * ‖ξ‖ ^ d * (min μ γ * ‖v‖ ^ 2) ≤
        (1 - χ₀ x) * ‖ξ‖ ^ d * RCLike.re ⟪G x v, v⟫_ℂ := by
      refine mul_le_mul_of_nonneg_left ?_ (by have := sub_nonneg.2 h1; positivity)
      nlinarith [hγ v, min_le_right μ γ, sq_nonneg ‖v‖]
    nlinarith
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    simp [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ, hf, hx]

/-- **The lower bound of the positive model at one frequency.** For `0 ≤ μ` and a weight
`0 ≤ t ≤ 1` that vanishes unless `‖ξ‖ ≥ 1`, if `μ ‖ξ‖ ^ d s ≤ A` wherever `t ≠ 0` and `μ s ≤ S`,
then `μ 2 ^ (-|d| / 2) ⟨ξ⟩ ^ d s ≤ t A + (1 - t) ⟨ξ⟩ ^ d S`. -/
private theorem le_blend {μ t s A S : ℝ} (hμ0 : 0 ≤ μ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {ξ : CoordinateSpace n} (hξ : t ≠ 0 → 1 ≤ ‖ξ‖) (hs : 0 ≤ s)
    (hA : t ≠ 0 → μ * ‖ξ‖ ^ d * s ≤ A) (hS : μ * s ≤ S) :
    μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * s ≤
      t * A + (1 - t) * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * S := by
  have h2 : 0 < (2 : ℝ) ^ (|d| / 2) := by positivity
  have h21 : (2 ^ (|d| / 2))⁻¹ ≤ (1 : ℝ) :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
  have hW : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (d / 2) := by positivity
  -- Where `t ≠ 0`, `‖ξ‖ ≥ 1`, so `⟨ξ⟩ ^ d ≤ 2 ^ (|d| / 2) ‖ξ‖ ^ d`.
  have hA' : t * (μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * s) ≤ t * A := by
    rcases eq_or_ne t 0 with ht | ht
    · simp [ht]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hA ht)) ht0
    have : (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) ≤ ‖ξ‖ ^ d := by
      rw [inv_mul_le_iff₀ h2]
      simpa only [abs_norm] using
        Real.one_add_sq_rpow_le_two_rpow_mul_abs_rpow (t := ‖ξ‖) (by rw [abs_norm]; exact hξ ht) d
    calc μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * s
        = μ * ((2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) * s := by ring
      _ ≤ μ * ‖ξ‖ ^ d * s := by gcongr
  -- Elsewhere `μ 2 ^ (-|d| / 2) s ≤ μ s ≤ S`.
  have hS' : μ * (2 ^ (|d| / 2))⁻¹ * s ≤ S :=
    le_trans (by nlinarith [mul_nonneg hμ0 hs]) hS
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) hW) (sub_nonneg.2 hS')]

/-- **The symbol of the positive model.** For a homogeneous symbol `g` of degree `d` whose values
are self-adjoint for `⟪G(x) ·, ·⟫`, and a frequency cutoff `χ`, the function
`χ(ξ) g(x, ξ) + (1 - χ(ξ)) ⟨ξ⟩ ^ d` is a symbol of order `d`, homogeneous above the radius `2`,
with values self-adjoint for `⟪G(x) ·, ·⟫`. At a position where
`μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪G(x) g(x, ξ) v, v⟫` and `μ ‖v‖² ≤ re ⟪G(x) v, v⟫` for some `μ ≥ 0`, it
satisfies `μ 2 ^ (-|d| / 2) ⟨ξ⟩ ^ d ‖v‖² ≤ re ⟪G(x) p(x, ξ) v, v⟫` at every frequency. -/
private theorem exists_symbol_model
    (g : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V d)
    (χ : FrequencyCutoff (CoordinateSpace n)) {G : CoordinateSpace n → V →L[ℂ] V}
    (hG : ∀ x, IsSelfAdjoint (G x)) (hgsa : ∀ x ξ, IsSelfAdjoint (G x * g.coefficient (x, ξ))) :
    ∃ p : Symbol n V V d,
      (∀ x ξ, p.coefficient (x, ξ) = (χ ξ : ℂ) • g.coefficient (x, ξ) +
        (((1 - χ ξ) * (1 + ‖ξ‖ ^ 2) ^ (d / 2) : ℝ) : ℂ) • (1 : V →L[ℂ] V)) ∧
      p.IsHomogeneousAbove d 2 ∧ (∀ x ξ, IsSelfAdjoint (G x * p.coefficient (x, ξ))) ∧
      ∀ x {μ : ℝ}, 0 ≤ μ → (∀ v, μ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ) →
        (∀ ξ, ξ ≠ 0 → ∀ v,
          μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (g.coefficient (x, ξ) v), v⟫_ℂ) →
        ∀ ξ v, μ * (2 ^ (|d| / 2))⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) * ‖v‖ ^ 2 ≤
          RCLike.re ⟪G x (p.coefficient (x, ξ) v), v⟫_ℂ := by
  set f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V := fun q ↦
    (χ q.2 : ℂ) • g.coefficient q +
      (((1 - χ q.2) * (1 + ‖q.2‖ ^ 2) ^ (d / 2) : ℝ) : ℂ) • (1 : V →L[ℂ] V) with hf
  have hfc : ContDiff ℝ ∞ f := by
    have hA : ContDiff ℝ ∞ fun q : CoordinateSpace n × CoordinateSpace n ↦
        (χ q.2 : ℂ) • g.coefficient q := by
      simpa [Complex.coe_smul] using g.contDiff_smul_coefficient χ
    have hB : ContDiff ℝ ∞ fun q : CoordinateSpace n × CoordinateSpace n ↦
        (((1 - χ q.2) * (1 + ‖q.2‖ ^ 2) ^ (d / 2) : ℝ) : ℂ) := by
      refine Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub (χ.contDiff.comp contDiff_snd)).mul ?_)
      exact ContDiff.rpow_const_of_ne (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))
        fun q ↦ by positivity
    exact hA.add (hB.smul contDiff_const)
  obtain ⟨p, hp⟩ := Symbol.exists_coefficient_eq_of_forall_le_norm hfc
    (HomogeneousSymbol.cutoffSymbol χ g) 2 fun x ξ hξ ↦ by
      simp [hf, χ.apply_eq_one_of_two_le_norm hξ, Complex.coe_smul]
  refine ⟨p, fun x ξ ↦ by rw [hp], Symbol.isHomogeneousAbove_iff.2 fun x ξ hξ t ht ↦ ?_,
    fun x ξ ↦ ?_, fun x μ hμ0 hGμ hgpos ξ v ↦ ?_⟩
  · have htξ : 2 ≤ ‖t • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    simp [hp, hf, χ.apply_eq_one_of_two_le_norm hξ, χ.apply_eq_one_of_two_le_norm htξ,
      g.homogeneous x ξ t (by linarith)]
  · rw [hp, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    exact (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hgsa x ξ)).add
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hG x))
  · rw [hp, hf, ContinuousLinearMap.re_inner_apply_ofReal_smul_add_ofReal_smul_one]
    have hξ1 : χ ξ ≠ 0 → 1 ≤ ‖ξ‖ := fun hχ ↦ by
      by_contra h
      exact hχ (χ.apply_eq_zero_of_norm_le_one (not_le.1 h).le)
    have := le_blend hμ0 (χ.nonneg ξ) (χ.le_one ξ) hξ1 (by positivity)
      (fun hχ ↦ hgpos ξ (norm_pos_iff.1 (by linarith [hξ1 hχ])) v) (hGμ v)
    linarith

/-- **Extending a weight by the identity.** Let `G(x)` be self-adjoint, bounded and uniformly
positive on compact subsets of `U`. For a closed set `F ⊆ U`, the weight equal to `G` on `F` and
to `1` elsewhere is self-adjoint at every position, and bounded and uniformly positive on every
compact set. -/
private theorem piecewise_one_weight {G : CoordinateSpace n → V →L[ℂ] V}
    {U F : Set (CoordinateSpace n)} [DecidablePred (· ∈ F)] (hFU : F ⊆ U) (hF : IsClosed F)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ) :
    (∀ x, IsSelfAdjoint (F.piecewise G 1 x)) ∧
      ∀ K' : Set (CoordinateSpace n), IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K',
        ‖F.piecewise G 1 x‖ ≤ B ∧ ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪F.piecewise G 1 x v, v⟫_ℂ := by
  refine ⟨fun x ↦ ?_, fun L hL ↦ ?_⟩
  · by_cases hx : x ∈ F
    · simpa [hx] using hG x (hFU hx)
    · simp [hx]
  obtain ⟨γ, B, hγ, hGL⟩ := hGK (L ∩ F) (inter_subset_right.trans hFU) (hL.inter_right hF)
  refine ⟨min γ 1, max B 1, lt_min hγ one_pos, fun x hx ↦ ?_⟩
  by_cases hxF : x ∈ F
  · obtain ⟨hB, hγx⟩ := hGL x ⟨hx, hxF⟩
    simp only [piecewise_eq_of_mem _ _ _ hxF]
    exact ⟨hB.trans (le_max_left _ _), fun v ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hγx v)⟩
  · simp only [piecewise_eq_of_notMem _ _ _ hxF, Pi.one_apply]
    exact ⟨ContinuousLinearMap.norm_id_le.trans (le_max_right _ _), fun v ↦
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply v)⟩

omit [CompleteSpace V] in
/-- **The identity weight.** The weight `G = 1` is bounded and uniformly positive on every set,
which is the hypothesis on `G` of the weighted theorems below in the case `G = 1`. -/
private theorem one_weight (U : Set (CoordinateSpace n)) :
    ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K',
      ‖(fun _ : CoordinateSpace n ↦ (1 : V →L[ℂ] V)) x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪(fun _ : CoordinateSpace n ↦ (1 : V →L[ℂ] V)) x v, v⟫_ℂ :=
  fun _ _ _ ↦ ⟨1, 1, one_pos, fun _ _ ↦ ⟨ContinuousLinearMap.norm_id_le,
    ContinuousLinearMap.one_mul_norm_sq_le_re_inner_one_apply⟩⟩

/-- **The expansion around a model equal to the principal symbol.** If a symbol `p` of order `d`
equals the principal symbol `σ(a)` of a classical symbol `a` near the compact set `K` at the
frequencies of norm at least `2`, then with `bₗ` the cut-off homogeneous terms `a_{d - (l + 1)}`,
for every `k ≥ 1`, `a = p + b₀ + ⋯ + b_{k-2} + e` near `K` for a symbol `e` of order `d - k` with
compact spatial support. The proof takes `e = χ₁ (a - p - ∑ₗ bₗ)` for a cutoff `χ₁ = 1` near `K`,
which at large frequencies is `χ₁` times the classical remainder of order `d - k`. -/
private theorem exists_eq_add_sum_add_of_eventually_eq_principal (a : ClassicalSymbol n V V d)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) {p : Symbol n V V d}
    (hpσ : ∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) :
    ∃ b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)),
      (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
      (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
      ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n V V (d - k), e.HasCompactSpatialSupport ∧
        ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
          p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
            e.coefficient (x, ξ) := by
  set χ : FrequencyCutoff (CoordinateSpace n) := default
  set b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)) :=
    fun l ↦ HomogeneousSymbol.cutoffSymbol χ (a.term (l + 1))
  refine ⟨b, fun l ↦ Symbol.isHomogeneousAbove_cutoffSymbol χ _,
    fun l x ξ hξ ↦ HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm χ _ hξ, fun k hk ↦ ?_⟩
  -- A cutoff `χ₁ = 1` near `K`, supported where `p = σ(a)` at large frequencies.
  obtain ⟨W, hW, hKW, hpW⟩ := eventually_nhdsSet_iff_exists.1 hpσ
  obtain ⟨χ₁, hχ₁, -, hχ₁1, hχ₁c, hχ₁W⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hW hKW
  have hχ₁c' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ₁) := Complex.ofRealCLM.contDiff.comp hχ₁
  set f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V := fun q ↦ (χ₁ q.1 : ℂ) •
    (a.toSymbol.coefficient q - p.coefficient q - ∑ l ∈ Finset.range (k - 1), (b l).coefficient q)
    with hf
  have hfc : ContDiff ℝ ∞ f := (hχ₁c'.comp contDiff_fst).smul
    ((a.toSymbol.contDiff_coefficient.sub p.contDiff_coefficient).sub
      (ContDiff.sum fun l _ ↦ (b l).contDiff_coefficient))
  -- At large frequencies `f = χ₁ (a - ∑_{j < k} a_{d - j})`, `χ₁` times a remainder of order
  -- `d - k`, since `p = a_d` and `bₗ = a_{d - (l + 1)}` there.
  have hfr (x ξ : CoordinateSpace n) (hξ : 2 ≤ ‖ξ‖) :
      f (x, ξ) = (Symbol.smulLeft hχ₁c' (a.remainder χ k)).coefficient (x, ξ) := by
    rw [Symbol.coefficient_smulLeft, ClassicalSymbol.coefficient_remainder]
    by_cases hx : χ₁ x = 0
    · simp [hf, hx]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [hf, b, Finset.sum_range_succ', hpW x (hχ₁W (subset_tsupport _ hx)) ξ hξ,
      HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm χ _ hξ, coefficient_principal,
      χ.apply_eq_one_of_two_le_norm hξ, one_smul, Nat.succ_sub_one, Function.comp_apply,
      Complex.ofRealCLM_apply]
    module
  obtain ⟨e, he⟩ := Symbol.exists_coefficient_eq_of_forall_le_norm hfc _ 2 hfr
  refine ⟨e, Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport χ₁, hχ₁c.isCompact,
    fun x hx ξ ↦ by simp [he, hf, image_eq_zero_of_notMem_tsupport hx]⟩,
    (eventually_nhdsSet_iff_forall.2 hχ₁1).mono fun x hx ξ ↦ ?_⟩
  simp [he, hf, hx]

/-- **The positive model of a classical symbol whose principal symbol is positive for a varying
Hermitian form.** Let `a` be a classical symbol of order `d` with values in the operators on a
complex Hilbert space, and `K ⊆ U` a compact subset of an open set of positions. Let `G(x)` be
self-adjoint operators for `x ∈ U`, bounded and uniformly positive on compact subsets of `U`:
`‖G(x)‖ ≤ B` and `γ ‖v‖² ≤ re ⟪G(x) v, v⟫` with `γ > 0`. Suppose that over `U` the principal
symbol `σ(a)` is self-adjoint for the inner products `⟪G(x) ·, ·⟫`, that is `G(x) σ(a)(x, ξ)` is
self-adjoint, with `μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪G(x) σ(a)(x, ξ) v, v⟫` at nonzero frequencies, for some
`μ > 0`. Then there
is a symbol `p` of order `d`, homogeneous of degree `d` above the radius `2` and parameter-elliptic
on every set of reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, equal to the
principal symbol `σ(a)` near `K` at the frequencies of norm at least `2`, and a symbol `q` of
order `d - 1` with compact spatial support, such that `a = p + q` near `K`. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul
    (a : ClassicalSymbol n V V d) {G : CoordinateSpace n → V →L[ℂ] V}
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.principal.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ q : Symbol n V V (d - 1), q.HasCompactSpatialSupport ∧
        ∀ᶠ x in 𝓝ˢ K, ∀ ξ,
          a.toSymbol.coefficient (x, ξ) = p.coefficient (x, ξ) + q.coefficient (x, ξ) := by
  -- A cutoff `χ₀ = 1` near `K`, supported in `U`.
  obtain ⟨χ₀, hχ₀, hχ₀r, hχ₀1, -, hχ₀U⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  -- Replace `G` by `1` outside the support of `χ₀`, where the blend is a multiple of `1`.
  classical
  set G' := (tsupport χ₀).piecewise G 1
  obtain ⟨hG', hGK'⟩ := piecewise_one_weight hχ₀U (isClosed_tsupport χ₀) hG hGK
  obtain ⟨g, hgsa, hgpos, hgh⟩ := exists_homogeneousSymbol_blend a.principal hG' hχ₀
    (fun x ↦ hχ₀r ⟨x, rfl⟩) (fun x hx ↦ subset_tsupport _ hx)
    (fun x hx ↦ by simpa [G', hx] using hsa x (hχ₀U hx))
    (fun x hx ↦ by simpa [G', hx] using hpos x (hχ₀U hx))
  set χ : FrequencyCutoff (CoordinateSpace n) := default
  obtain ⟨p, hpf, hph, hpsa, hppos⟩ := exists_symbol_model g χ hG' hgsa
  -- Where `χ₀ = 1` and `χ = 1`, the model is the blend `g`, which is `σ(a)` there.
  have hpσ : ∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ →
      p.coefficient (x, ξ) = a.principal.coefficient (x, ξ) :=
    (eventually_nhdsSet_iff_forall.2 hχ₀1).mono fun x hx ξ hξ ↦ by
      simp [hpf, χ.apply_eq_one_of_two_le_norm hξ, hgh x hx]
  -- On a compact set where `γ ‖v‖² ≤ re ⟪G' v, v⟫`, the model is positive with the constant
  -- `min μ γ * 2 ^ (-|d| / 2)`.
  refine ⟨p, hph, fun hc hR ↦ Symbol.isParameterElliptic_of_isSelfAdjoint_mul hG' hGK' hpsa
      (fun L hL ↦ ?_) hc hR, hpσ, ?_⟩
  · obtain ⟨γ, _, hγ, hGL⟩ := hGK' L hL
    refine ⟨min μ γ * (2 ^ (|d| / 2))⁻¹, by have := lt_min hμ hγ; positivity,
      fun x hx ξ v ↦ ?_⟩
    have hGx := (hGL x hx).2
    refine hppos x (lt_min hμ hγ).le (fun v ↦ ?_) (hgpos x γ hGx) ξ v
    exact le_trans (by gcongr; exact min_le_right _ _) (hGx v)
  -- `q` is the remainder of the expansion around `p` for `k = 1`, where the sum is empty.
  obtain ⟨_, -, -, hexp⟩ := a.exists_eq_add_sum_add_of_eventually_eq_principal hK hpσ
  obtain ⟨e, he, hae⟩ := hexp 1 one_ne_zero
  exact ⟨Symbol.inclusion (by simp) e, he.inclusion _, hae.mono fun x hx ξ ↦ by simp [hx ξ]⟩

/-- **The positive model of a classical symbol with positive principal symbol.** Let `a` be a
classical symbol of order `d` with values in the operators on a complex Hilbert space, and
`K ⊆ U` a compact subset of an open set of positions over which the principal symbol `σ(a)` is
self-adjoint with `μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪σ(a)(x, ξ) v, v⟫` at nonzero frequencies, for some
`μ > 0`. Then there is a symbol `p` of order `d`, homogeneous of degree `d` above the radius `2`
and parameter-elliptic on every set of reciprocal parameters in a sector `Re r ≤ c ‖r‖` with
`c < 1`, equal to `σ(a)` near `K` at the frequencies of norm at least `2`, and a symbol `q` of
order `d - 1` with compact spatial support, such that `a = p + q` near `K`. This is the case
`G = 1` of
`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`.
-/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add (a : ClassicalSymbol n V V d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ q : Symbol n V V (d - 1), q.HasCompactSpatialSupport ∧
        ∀ᶠ x in 𝓝ˢ K, ∀ ξ,
          a.toSymbol.coefficient (x, ξ) = p.coefficient (x, ξ) + q.coefficient (x, ξ) :=
  a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul (G := fun _ ↦ 1)
    hK hU hKU (fun _ _ ↦ .one _) (one_weight U) (by simpa using hsa) hμ (by simpa using hpos)

/-- **A classical symbol whose principal symbol is positive for a varying Hermitian form agrees
near `K` with a symbol that is parameter-elliptic for large spectral parameters.** Under the
hypotheses of
`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`,
for every set `R` of reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1` there are
`r₀ > 0` and a symbol `a'` of order `d`, equal to `a` near `K`, which is parameter-elliptic on the
parameters `r ∈ R` with `‖r‖ < r₀`, that is for the spectral parameters `λ = 1 / r` with
`‖λ‖ > 1 / r₀`. -/
theorem exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul
    (a : ClassicalSymbol n V V d) {G : CoordinateSpace n → V →L[ℂ] V}
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.principal.coefficient (x, ξ) v), v⟫_ℂ)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ a' : Symbol n V V d, a'.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a'.coefficient (x, ξ) = a.toSymbol.coefficient (x, ξ) := by
  obtain ⟨p, -, hp, -, q, hq, hapq⟩ :=
    a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul hK hU hKU hG hGK
      hsa hμ hpos
  obtain ⟨r₀, hr₀, h⟩ := (hp hc hR).exists_pos_add_inclusion (by linarith : d - 1 < d) hq
  exact ⟨r₀, hr₀, _, h, hapq.mono fun x hx ξ ↦ by simp [hx ξ]⟩

/-- **A classical symbol with positive principal symbol agrees near `K` with a symbol that is
parameter-elliptic for large spectral parameters.** Under the hypotheses of
`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`, for every set `R`
of reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1` there are `r₀ > 0` and a symbol
`a'` of order `d`, equal to `a` near `K`, which is parameter-elliptic on the parameters `r ∈ R`
with `‖r‖ < r₀`, that is for the spectral parameters `λ = 1 / r` with `‖λ‖ > 1 / r₀`. -/
theorem exists_isParameterElliptic_inter_ball_eq (a : ClassicalSymbol n V V d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ a' : Symbol n V V d, a'.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a'.coefficient (x, ξ) = a.toSymbol.coefficient (x, ξ) :=
  a.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul (G := fun _ ↦ 1) hK hU hKU
    (fun _ _ ↦ .one _) (one_weight U) (by simpa using hsa) hμ (by simpa using hpos) hc hR

/-! ### The expansion around the positive model -/

/-- **A classical symbol as an expansion around a positive model.** Under the hypotheses of
`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul`,
there are a symbol `p` of order `d`, homogeneous of degree `d` above the radius `2`, equal to
`σ(a)` near `K` at the frequencies of norm at least `2`, and parameter-elliptic on every set of
reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and symbols `bₗ` of orders
`d - (l + 1)`, homogeneous of these degrees above the radius `2`, where they are the homogeneous
terms `a_{d - (l + 1)}` of `a`, such that for every `k ≥ 1`

`a = p + b₀ + ⋯ + b_{k-2} + e`

near `K`, for a symbol `e` of order `d - k` with compact spatial support. This is the form of a
classical symbol that Seeley's construction of complex powers needs, and that the weakly parametric
parametrix of an expansion inverts
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`): only `p` has to be
parameter-elliptic, and its Balakrishnan integral is classical because `p` and the `bₗ` are
homogeneous above a radius
(`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight`, in the
namespace `TauCeti.WeakParameterSymbol`). -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul
    (a : ClassicalSymbol n V V d) {G : CoordinateSpace n → V →L[ℂ] V}
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hG : ∀ x ∈ U, IsSelfAdjoint (G x))
    (hGK : ∀ K' ⊆ U, IsCompact K' → ∃ γ B, 0 < γ ∧ ∀ x ∈ K', ‖G x‖ ≤ B ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (G x * a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.principal.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n V V (d - k), e.HasCompactSpatialSupport ∧
          ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
            p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
              e.coefficient (x, ξ) := by
  obtain ⟨p, hph, hpe, hpσ, -⟩ :=
    a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_isSelfAdjoint_mul hK hU hKU hG hGK
      hsa hμ hpos
  exact ⟨p, hph, hpe, hpσ, a.exists_eq_add_sum_add_of_eventually_eq_principal hK hpσ⟩

/-- **A classical symbol with positive principal symbol as an expansion around a positive model.**
Under the hypotheses of
`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`, there are a
symbol `p` of order `d`, homogeneous of degree `d` above the radius `2`, equal to `σ(a)` near `K`
at the frequencies of norm at least `2`, and parameter-elliptic on every set of reciprocal
parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and symbols `bₗ` of orders `d - (l + 1)`,
homogeneous of these degrees above the radius `2`, where they are the homogeneous terms
`a_{d - (l + 1)}` of `a`, such that for every `k ≥ 1`, `a = p + b₀ + ⋯ + b_{k-2} + e` near `K` for
a symbol `e` of order `d - k` with compact spatial support. This is the case `G = 1` of
`exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul`, in the
namespace `TauCeti.ClassicalSymbol`. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add
    (a : ClassicalSymbol n V V d) {K U : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hsa : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ)))
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n V V (d - k), e.HasCompactSpatialSupport ∧
          ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
            p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
              e.coefficient (x, ξ) :=
  a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul
    (G := fun _ ↦ 1) hK hU hKU (fun _ _ ↦ .one _) (one_weight U) (by simpa using hsa) hμ
    (by simpa using hpos)

/-! ### Scalar symbols -/

section Scalar

open scoped ComplexOrder

/-- A scalar principal symbol that is a positive real number at the nonzero frequencies over `U`
is, over an open set `U'` with `K ⊆ U' ⊆ U`, self-adjoint and uniformly positive:
`μ ‖ξ‖ ^ d ‖v‖² ≤ re ⟪σ(a)(x, ξ) v, v⟫` with `μ > 0`, by compactness of the unit sphere. -/
private theorem exists_isOpen_isSelfAdjoint_and_mul_le_of_pos (a : ClassicalSymbol n ℂ ℂ d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1) :
    ∃ U' : Set (CoordinateSpace n), IsOpen U' ∧ K ⊆ U' ∧
      (∀ x ∈ U', ∀ ξ, ξ ≠ 0 → IsSelfAdjoint (a.principal.coefficient (x, ξ))) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ U', ∀ ξ, ξ ≠ 0 → ∀ v,
        μ * ‖ξ‖ ^ d * ‖v‖ ^ 2 ≤ RCLike.re ⟪a.principal.coefficient (x, ξ) v, v⟫_ℂ := by
  -- A uniform lower bound `μ ‖ξ‖ ^ d ≤ re σ(a)(x, ξ)` near `K`.
  obtain ⟨U', hU', hKU', μ, hμ, hμU'⟩ := a.principal.exists_isOpen_mul_le_of_pos
    (Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)) hK
    fun x hx ξ hξ ↦ by simpa using (Complex.pos_iff.1 (hpos x (hKU hx) ξ hξ)).1
  have him : ∀ x ∈ U ∩ U', ∀ ξ, ξ ≠ 0 → (a.principal.coefficient (x, ξ) 1).im = 0 :=
    fun x hx ξ hξ ↦ (Complex.pos_iff.1 (hpos x hx.1 ξ hξ)).2.symm
  refine ⟨U ∩ U', hU.inter hU', subset_inter hKU hKU',
    fun x hx ξ hξ ↦ ContinuousLinearMap.isSelfAdjoint_of_im_apply_one_eq_zero (him x hx ξ hξ), μ,
    hμ, fun x hx ξ hξ v ↦ ?_⟩
  rw [ContinuousLinearMap.re_inner_apply_self_eq_re_apply_one_mul]
  have h := hμU' x hx.2 ξ hξ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, Complex.reCLM_apply] at h
  gcongr

/-- **The positive model of a scalar classical symbol with positive principal symbol.** Let `a` be
a scalar classical symbol of order `d` whose principal symbol is a positive real number at every
nonzero frequency over an open set `U`, and `K ⊆ U` compact. Then there is a symbol `p` of order
`d`, homogeneous of degree `d` above the radius `2`, parameter-elliptic on every set of reciprocal
parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and equal to `σ(a)` near `K` at the
frequencies of norm at least `2`. Near `K`, `a` is then `p` plus the cut-off lower-order terms of
`a` up to any order
(`TauCeti.ClassicalSymbol.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add`). -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_principal_of_pos
    (a : ClassicalSymbol n ℂ ℂ d) {K U : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1) :
    ∃ p : Symbol n ℂ ℂ d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ) := by
  obtain ⟨U', hU', hKU', hsa, μ, hμ, hμU'⟩ :=
    a.exists_isOpen_isSelfAdjoint_and_mul_le_of_pos hK hU hKU hpos
  obtain ⟨p, hph, hp, hpa, -⟩ :=
    a.exists_isHomogeneousAbove_isParameterElliptic_eq_add hK hU' hKU' hsa hμ hμU'
  exact ⟨p, hph, hp, hpa⟩

/-- **A scalar classical symbol with positive principal symbol agrees near `K` with a symbol that
is parameter-elliptic for large spectral parameters.** Let `a` be a scalar classical symbol of
order `d` whose principal symbol is a positive real number at every nonzero frequency over an open
set `U`, and `K ⊆ U` compact. For every set `R` of reciprocal parameters in a sector
`Re r ≤ c ‖r‖` with `c < 1` there are `r₀ > 0` and a symbol `a'` of order `d`, equal to `a` near
`K`, which is parameter-elliptic on the parameters `r ∈ R` with `‖r‖ < r₀`. -/
theorem exists_isParameterElliptic_inter_ball_eq_of_pos (a : ClassicalSymbol n ℂ ℂ d)
    {K U : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ a' : Symbol n ℂ ℂ d, a'.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a'.coefficient (x, ξ) = a.toSymbol.coefficient (x, ξ) := by
  obtain ⟨U', hU', hKU', hsa, μ, hμ, hμU'⟩ :=
    a.exists_isOpen_isSelfAdjoint_and_mul_le_of_pos hK hU hKU hpos
  exact a.exists_isParameterElliptic_inter_ball_eq hK hU' hKU' hsa hμ hμU' hc hR

/-- **A scalar classical symbol with positive principal symbol as an expansion around a positive
model.** Let `a` be a scalar classical symbol of order `d` whose principal symbol is a positive real
number at every nonzero frequency over an open set `U`, and `K ⊆ U` compact. Then there are a
symbol `p` of order `d`, homogeneous of degree `d` above the radius `2`, equal to `σ(a)` near `K`
at the frequencies of norm at least `2`, and parameter-elliptic on every set of reciprocal
parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and symbols `bₗ` of orders `d - (l + 1)`,
homogeneous of these degrees above the radius `2`, where they are the homogeneous terms
`a_{d - (l + 1)}` of `a`, such that for every `k ≥ 1`, `a = p + b₀ + ⋯ + b_{k-2} + e` near `K` for
a symbol `e` of order `d - k` with compact spatial support. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos
    (a : ClassicalSymbol n ℂ ℂ d) {K U : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hpos : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → 0 < a.principal.coefficient (x, ξ) 1) :
    ∃ p : Symbol n ℂ ℂ d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ ξ, 2 ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l x ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (x, ξ) = (a.term (l + 1)).coefficient (x, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ e : Symbol n ℂ ℂ (d - k), e.HasCompactSpatialSupport ∧
          ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) =
            p.coefficient (x, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (x, ξ) +
              e.coefficient (x, ξ) := by
  obtain ⟨U', hU', hKU', hsa, μ, hμ, hμU'⟩ :=
    a.exists_isOpen_isSelfAdjoint_and_mul_le_of_pos hK hU hKU hpos
  exact a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add hK hU' hKU' hsa hμ hμU'

end Scalar

end ClassicalSymbol

end TauCeti
