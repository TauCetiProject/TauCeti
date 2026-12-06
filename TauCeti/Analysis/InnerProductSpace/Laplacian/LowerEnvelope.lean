/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Order.LocalExtr

/-!
# The minimum principle for lower envelopes and least eigenvalues

Let `q : E → ι → ℝ` be a family of functions on a finite-dimensional real inner product space `E`,
indexed by a compact set `S` of parameters and jointly continuous. Its **lower envelope**
`x ↦ min_{s ∈ S} q x s` is continuous but in general not differentiable, so the maximum principle
cannot be applied to it directly. It can be tested instead: if `(x₀, s₀)` minimizes `q` over
`K × S` with `x₀` in the interior of `K`, and `γ` is a local section of `S` through `s₀`, then `x₀`
is an interior local minimum of `y ↦ q y (γ y)` (`TauCeti.isLocalMin_of_isMinOn_prod`). If this
function is `C²` at `x₀`, its first derivative vanishes and its Laplacian is nonnegative there
(`TauCeti.laplacian_nonneg_of_isLocalMin`). The parameter `s₀` is a minimizing
parameter at `x₀`, so a differential inequality need only be checked at minimizing parameters,
along any convenient section through them, for instance a moving frame.

This gives a strict minimum principle for lower envelopes
(`TauCeti.ge_of_laplacian_add_fderiv_neg_of_isMinOn`): let `K` and `S` be compact and `q` jointly
continuous on `K × S`. If `q ≥ m` on `frontier K` and, at each interior point `x` and each
parameter `s` minimizing `q x` with `q x s < m`, some section `γ` through `s`, with
`y ↦ q y (γ y)` `C²` at `x`, and some drift vector `b` satisfy
`Δ (q · γ) x + D (q · γ) x b < 0`, then `q ≥ m` on `K × S`. Its quantitative form
(`TauCeti.min_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn`), for the same compact `K` and
`S` and jointly continuous `q`, assumes, at minimizing parameters with `q x s < min m (-k / c₀)`, a
section `γ` through `s` with `y ↦ q y (γ y)` `C²` at `x` and a drift vector `b` such that

`Δ (q · γ) x + D (q · γ) x b ≤ c x · q x s + k`,  `c x ≥ c₀ > 0`,  `k ≥ 0`,

and concludes `q ≥ min m (-k / c₀)` on `K × S`. At a minimizing point the Laplacian is nonnegative
and the derivative vanishes, so a negative minimum `μ` satisfies `0 ≤ c₀ μ + k`.

The **weak** form (`TauCeti.ge_of_laplacian_add_fderiv_nonpos_of_isMinOn`) needs no positive
coefficient: on a nontrivial space, if at minimizing parameters with `q x s < m` some section `γ`
through `s` and some drift vector `b` with `‖b‖ ≤ β` satisfy only `Δ (q · γ) x + D (q · γ) x b ≤ 0`,
then `q ≥ m` on `K × S`. The proof applies the strict form to `q - ε w` for the exponential barrier
`w = exp ((β + 1) ⟪u, ·⟫)` of `TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple`,
which does not depend on the parameter, and lets `ε → 0`. This is the form that applies where the
coefficient `c x` of the quantitative form may vanish, as long as `c x ≥ 0` and `k = 0`, with the
level `min m 0` (`TauCeti.min_le_of_laplacian_add_fderiv_le_mul_of_isMinOn`). A source `k ≥ 0`
that a vanishing potential cannot absorb, `Δ (q · γ) x ≤ c x · q x s + k` with `c x ≥ 0`, costs
`k R² / (2 n)` on a set `K` of dimension `n` inside a ball of radius `R`: the weak form applies to
`q + φ` for the barrier `φ = k (R² - ‖· - y₀‖²) / (2 n)`, which is nonnegative on `K` and has
Laplacian `-k`, and gives `q ≥ min m 0 - k R² / (2 n)`
(`TauCeti.min_sub_le_of_laplacian_le_mul_add_of_isMinOn`).

The main application is to a field of bilinear forms `B : E → BilinForm ℝ V` on a proper real
normed space `V`. The quadratic form `(x, v) ↦ B x v v` restricted to the unit sphere of `V` is a
family as above, and the conclusion is the lower bound `B x v v ≥ min m (-k / c₀) ‖v‖²` for every
`v` (`TauCeti.min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn`). When `V` is an
inner product space and `B x` is symmetric, the lower envelope is the **least eigenvalue** of
`B x`, a minimizing parameter is a unit eigenvector for it, and the conclusion bounds the least
eigenvalue from below. Testing with a minimizing eigenvector avoids any regularization of the least
eigenvalue across eigenvalue crossings. This is the elliptic form of Hamilton's maximum principle
for tensors, the mechanism by which Taubes bounds the Hermitian part of the curvature of
large-parameter Seiberg–Witten solutions from below. The weak form for a nonnegative potential is
`TauCeti.min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_of_isMinOn`, and with a source
`TauCeti.min_sub_mul_norm_sq_le_of_laplacian_le_mul_add_of_isMinOn`.

## Main results

* `TauCeti.ge_of_laplacian_add_fderiv_neg_of_isMinOn`: the strict minimum principle for lower
  envelopes over compact `K` and `S`, tested along sections `γ` with `y ↦ q y (γ y)` `C²`.
* `TauCeti.min_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn`: the quantitative minimum
  principle for lower envelopes over compact `K` and `S`, tested along sections `γ` with
  `y ↦ q y (γ y)` `C²`.
* `TauCeti.ge_of_laplacian_add_fderiv_nonpos_of_isMinOn`: the weak minimum principle for lower
  envelopes, with a bounded drift.
* `TauCeti.min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn`: the minimum principle
  for the quadratic form of a field of bilinear forms, a lower bound on the least eigenvalue when
  the forms are symmetric.
* `TauCeti.mul_norm_sq_le_of_laplacian_add_fderiv_nonpos_of_isMinOn`: its weak form.
* `TauCeti.min_le_of_laplacian_add_fderiv_le_mul_of_isMinOn`: the weak minimum principle for lower
  envelopes with a nonnegative potential.
* `TauCeti.min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_of_isMinOn`: its form for the quadratic
  form of a field of bilinear forms.
* `TauCeti.min_sub_le_of_laplacian_le_mul_add_of_isMinOn`: the weak minimum principle for lower
  envelopes with a nonnegative potential and a source, on a set inside a ball.
* `TauCeti.min_sub_mul_norm_sq_le_of_laplacian_le_mul_add_of_isMinOn`: its form for the quadratic
  form of a field of bilinear forms.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, §4.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 3, Theorem 3.1, for the perturbation proof of the weak form.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [TopologicalSpace ι]

/-- **The strict minimum principle for lower envelopes.** Let `K` and `S` be compact and let `q` be
jointly continuous on `K × S`. Suppose that `q ≥ m` on `frontier K × S`, and that at each interior
point `x` and each parameter `s` minimizing `q x` over `S` with `q x s < m`, there are a local
section `γ` of `S` through `s`, with `y ↦ q y (γ y)` `C²` at `x`, and a drift vector `b` such that
`Δ (q · γ) x + D (q · γ) x b < 0`. Then `q ≥ m` on `K × S`. -/
theorem ge_of_laplacian_add_fderiv_neg_of_isMinOn {K : Set E} (hK : IsCompact K) {S : Set ι}
    (hS : IsCompact S) {q : E → ι → ℝ} {m : ℝ}
    (hcont : ContinuousOn (fun p : E × ι ↦ q p.1 p.2) (K ×ˢ S))
    (hsub : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s → q x s < m →
      ∃ γ : E → ι, γ x = s ∧ (∀ᶠ y in 𝓝 x, γ y ∈ S) ∧ ContDiffAt ℝ 2 (fun y ↦ q y (γ y)) x ∧
        ∃ b : E, Δ (fun y ↦ q y (γ y)) x + fderiv ℝ (fun y ↦ q y (γ y)) x b < 0)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s) :
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s := by
  intro x hx s hs
  -- Compare with the value of `q` at a minimizer `(x₀, s₀)` over `K × S`.
  obtain ⟨⟨x₀, s₀⟩, ⟨hx₀, hs₀⟩, hmin⟩ := (hK.prod hS).exists_isMinOn ⟨(x, s), hx, hs⟩ hcont
  refine le_trans ?_ (isMinOn_iff.1 hmin (x, s) ⟨hx, hs⟩)
  dsimp only
  by_cases hfr : x₀ ∈ frontier K
  · exact hbdry hfr hs₀
  have hint := (mem_interior_iff_notMem_frontier hx₀).2 hfr
  by_contra! hm
  obtain ⟨γ, hγx, hγ, hcd, b, hlt⟩ :=
    hsub hint hs₀ (fun t ht ↦ isMinOn_iff.1 hmin (x₀, t) ⟨hx₀, ht⟩) hm
  -- The interior minimizer is a local minimum along `γ`, which the strict inequality forbids.
  exact not_isLocalMin_of_laplacian_add_fderiv_neg hcd hlt
    (isLocalMin_of_isMinOn_prod hint hmin hγx hγ)

/-- **The minimum principle for lower envelopes.** Let `K` and `S` be compact and let `q` be
jointly continuous on `K × S`. Suppose that `q ≥ m` on `frontier K × S`, and that at each interior
point `x` and each parameter `s` minimizing `q x` over `S` with `q x s < min m (-k / c₀)`, we have
`c x ≥ c₀` and there are a local section `γ` of `S` through `s`, with `y ↦ q y (γ y)` `C²` at `x`,
and a drift vector `b` such that `Δ (q · γ) x + D (q · γ) x b ≤ c x · q x s + k`, where `c₀ > 0`
and `k ≥ 0`. Then `q ≥ min m (-k / c₀)` on `K × S`. -/
theorem min_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn {K : Set E} (hK : IsCompact K)
    {S : Set ι} (hS : IsCompact S) {q : E → ι → ℝ} {c : E → ℝ} {m k c₀ : ℝ} (hc₀ : 0 < c₀)
    (hk : 0 ≤ k)
    (hcont : ContinuousOn (fun p : E × ι ↦ q p.1 p.2) (K ×ˢ S))
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s →
      q x s < min m (-(k / c₀)) → c₀ ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s →
      q x s < min m (-(k / c₀)) →
      ∃ γ : E → ι, γ x = s ∧ (∀ᶠ y in 𝓝 x, γ y ∈ S) ∧ ContDiffAt ℝ 2 (fun y ↦ q y (γ y)) x ∧
        ∃ b : E, Δ (fun y ↦ q y (γ y)) x + fderiv ℝ (fun y ↦ q y (γ y)) x b ≤ c x * q x s + k)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s) :
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃s⦄, s ∈ S → min m (-(k / c₀)) ≤ q x s := by
  refine ge_of_laplacian_add_fderiv_neg_of_isMinOn hK hS hcont (fun x hx s hs hmin hlt ↦ ?_)
    (fun x hx s hs ↦ min_le_of_left_le (hbdry hx hs))
  obtain ⟨γ, hγx, hγ, hcd, b, hle⟩ := hsuper hx hs hmin hlt
  refine ⟨γ, hγx, hγ, hcd, b, hle.trans_lt ?_⟩
  -- Below `-k / c₀ ≤ 0` the barrier satisfies `c x · μ + k ≤ c₀ μ + k < 0`.
  have hμ : q x s < -(k / c₀) := hlt.trans_le (min_le_right _ _)
  have h₁ : c x * q x s ≤ c₀ * q x s :=
    mul_le_mul_of_nonpos_right (hc hx hs hmin hlt)
      (hμ.le.trans (neg_nonpos.2 (div_nonneg hk hc₀.le)))
  rw [lt_neg, div_lt_iff₀ hc₀] at hμ
  linarith

/-- **The weak minimum principle for lower envelopes.** Let `K` and `S` be compact, in a nontrivial
space `E`, and let `q` be jointly continuous on `K × S`. Suppose that `q ≥ m` on `frontier K × S`,
and that at each interior point `x` and each parameter `s` minimizing `q x` over `S` with
`q x s < m`, there are a local section `γ` of `S` through `s`, with `y ↦ q y (γ y)` `C²` at `x`,
and a drift vector `b` with `‖b‖ ≤ β` such that `Δ (q · γ) x + D (q · γ) x b ≤ 0`. Then `q ≥ m`
on `K × S`. -/
theorem ge_of_laplacian_add_fderiv_nonpos_of_isMinOn [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {S : Set ι} (hS : IsCompact S) {q : E → ι → ℝ} {m β : ℝ}
    (hcont : ContinuousOn (fun p : E × ι ↦ q p.1 p.2) (K ×ˢ S))
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s → q x s < m →
      ∃ γ : E → ι, γ x = s ∧ (∀ᶠ y in 𝓝 x, γ y ∈ S) ∧ ContDiffAt ℝ 2 (fun y ↦ q y (γ y)) x ∧
        ∃ b : E, ‖b‖ ≤ β ∧ Δ (fun y ↦ q y (γ y)) x + fderiv ℝ (fun y ↦ q y (γ y)) x b ≤ 0)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s) :
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s := by
  intro x hx s hs
  -- A positive barrier `w` that is a strict subsolution of `Δ + b·∇` for every `‖b‖ ≤ β`.
  obtain ⟨w, hw, hwpos, hwsub⟩ := exists_barrier_laplacian_add_fderiv_pos (E := E) β
  obtain ⟨W, hW⟩ := hK.bddAbove_image hw.continuous.continuousOn
  have hwW : ∀ ⦃y⦄, y ∈ K → w y ≤ W := fun y hy ↦ hW (Set.mem_image_of_mem w hy)
  refine le_of_forall_pos_mul_le (C := W) fun ε hε ↦ ?_
  -- The strict principle applies to `q - ε w`, which has the same minimizing parameters as `q`.
  have hstrict := ge_of_laplacian_add_fderiv_neg_of_isMinOn (q := fun y t ↦ q y t + (-ε) • w y)
    (m := m - ε * W) hK hS
    (hcont.add ((hw.continuous.comp continuous_fst).continuousOn.const_smul (-ε)))
    (fun y hy t ht hmin hlt ↦ ?_) (fun y hy t ht ↦ ?_) hx hs
  · have := hwpos x
    simp only [smul_eq_mul] at hstrict
    nlinarith
  · have hminq : IsMinOn (q y) S t := fun t' ht' ↦ by
      have := isMinOn_iff.1 hmin t' ht'
      simp only [smul_eq_mul] at this
      simpa using this
    have hlt' : q y t < m := by
      simp only [smul_eq_mul] at hlt
      nlinarith [hwW (interior_subset hy)]
    obtain ⟨γ, hγx, hγ, hcd, b, hb, hle⟩ := hsuper hy ht hminq hlt'
    refine ⟨γ, hγx, hγ, hcd.add (hw.contDiffAt.const_smul (-ε)), b, ?_⟩
    have hpos := hwsub hb y
    rw [laplacian_add_fderiv_add_const_smul _ w b (-ε) y hcd hw.contDiffAt]
    nlinarith
  · simp only [smul_eq_mul]
    nlinarith [hbdry hy ht, hwW (hK.isClosed.frontier_subset hy)]

/-- **The weak minimum principle for lower envelopes with a nonnegative potential.** Let `K` and `S`
be compact, in a nontrivial space `E`, and let `q` be jointly continuous on `K × S`. Suppose that
`q ≥ m` on `frontier K × S`, and that at each interior point `x` and each parameter `s` minimizing
`q x` over `S` with `q x s < min m 0`, we have `c x ≥ 0` and there are a local section `γ` of `S`
through `s`, with `y ↦ q y (γ y)` `C²` at `x`, and a drift vector `b` with `‖b‖ ≤ β` such that
`Δ (q · γ) x + D (q · γ) x b ≤ c x · q x s`. Then `q ≥ min m 0` on `K × S`.

Unlike `TauCeti.min_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn`, the potential `c` may
vanish: where `q` is negative, `c · q ≤ 0` and the weak principle
`TauCeti.ge_of_laplacian_add_fderiv_nonpos_of_isMinOn` applies. -/
theorem min_le_of_laplacian_add_fderiv_le_mul_of_isMinOn [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {S : Set ι} (hS : IsCompact S) {q : E → ι → ℝ} {c : E → ℝ} {m β : ℝ}
    (hcont : ContinuousOn (fun p : E × ι ↦ q p.1 p.2) (K ×ˢ S))
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s → q x s < min m 0 →
      0 ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s → q x s < min m 0 →
      ∃ γ : E → ι, γ x = s ∧ (∀ᶠ y in 𝓝 x, γ y ∈ S) ∧ ContDiffAt ℝ 2 (fun y ↦ q y (γ y)) x ∧
        ∃ b : E, ‖b‖ ≤ β ∧
          Δ (fun y ↦ q y (γ y)) x + fderiv ℝ (fun y ↦ q y (γ y)) x b ≤ c x * q x s)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s) :
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃s⦄, s ∈ S → min m 0 ≤ q x s := by
  refine ge_of_laplacian_add_fderiv_nonpos_of_isMinOn (β := β) hK hS hcont
    (fun x hx s hs hmin hlt ↦ ?_)
    (fun x hx s hs ↦ min_le_of_left_le (hbdry hx hs))
  obtain ⟨γ, hγx, hγ, hcd, b, hb, hle⟩ := hsuper hx hs hmin hlt
  -- Below `min m 0 ≤ 0` the potential term `c x · q x s` is nonpositive.
  exact ⟨γ, hγx, hγ, hcd, b, hb, hle.trans (mul_nonpos_of_nonneg_of_nonpos (hc hx hs hmin hlt)
    (hlt.le.trans (min_le_right _ _)))⟩

/-- **The weak minimum principle for lower envelopes with a nonnegative potential and a source.**
Let `K` and `S` be compact, with `K` in the closed ball of radius `R` about `y₀` in a nontrivial
space `E` of dimension `n`, and let `q` be jointly continuous on `K × S`. Suppose that `q ≥ m` on
`frontier K × S`, and that at each interior point `x` and each parameter `s` minimizing `q x` over
`S` with `q x s < min m 0`, we have `c x ≥ 0` and there is a local section `γ` of `S` through `s`,
with `y ↦ q y (γ y)` `C²` at `x`, such that `Δ (q · γ) x ≤ c x · q x s + k`, where `k ≥ 0`. Then
`q ≥ min m 0 - k R² / (2 n)` on `K × S`.

The potential `c` may vanish, so it need not absorb the source `k`: the source costs at most
`k R² / (2 n)` below the frontier bound. -/
theorem min_sub_le_of_laplacian_le_mul_add_of_isMinOn [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {y₀ : E} {R : ℝ} (hKR : K ⊆ closedBall y₀ R) {S : Set ι}
    (hS : IsCompact S) {q : E → ι → ℝ} {c : E → ℝ} {m k : ℝ} (hk : 0 ≤ k)
    (hcont : ContinuousOn (fun p : E × ι ↦ q p.1 p.2) (K ×ˢ S))
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s → q x s < min m 0 →
      0 ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃s⦄, s ∈ S → IsMinOn (q x) S s → q x s < min m 0 →
      ∃ γ : E → ι, γ x = s ∧ (∀ᶠ y in 𝓝 x, γ y ∈ S) ∧ ContDiffAt ℝ 2 (fun y ↦ q y (γ y)) x ∧
        Δ (fun y ↦ q y (γ y)) x ≤ c x * q x s + k)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃s⦄, s ∈ S → m ≤ q x s) :
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃s⦄, s ∈ S →
      min m 0 - k * R ^ 2 / (2 * Module.finrank ℝ E) ≤ q x s := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Module.finrank_pos
  -- The barrier `φ = k R² / (2 n) - (k / (2 n)) ‖· - y₀‖²`.
  set w : E → ℝ := fun y ↦ ‖y - y₀‖ ^ 2
  set φ : E → ℝ := (fun _ ↦ k * R ^ 2 / (2 * n)) + (-(k / (2 * n))) • w
  have hw : ContDiff ℝ 2 w := (contDiff_id.sub contDiff_const).norm_sq ℝ
  -- As below, `ContDiff.const_smul` gives `fun y ↦ ε • w y`, which is `ε • w` by definition.
  have hφ : ContDiff ℝ 2 φ := contDiff_const.add (by exact hw.const_smul (-(k / (2 * n))))
  have hφK : ∀ ⦃y⦄, y ∈ K → 0 ≤ φ y ∧ φ y ≤ k * R ^ 2 / (2 * n) := by
    intro y hy
    have hd : ‖y - y₀‖ ≤ R := by simpa [dist_eq_norm] using hKR hy
    have h2 : w y ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hkn : 0 ≤ k / (2 * n) := by positivity
    have hR : k * R ^ 2 / (2 * n) = k / (2 * n) * R ^ 2 := by ring
    have hw0 : 0 ≤ w y := by positivity
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 hkn, mul_nonneg hkn hw0]
  have hΔφ (y : E) : Δ φ y = -k := by
    -- `ContDiffAt.const_smul` is stated for `fun y ↦ ε • w y`, which is `ε • w` by definition.
    have hεw : ContDiffAt ℝ 2 ((-(k / (2 * n))) • w) y := by
      exact hw.contDiffAt.const_smul (-(k / (2 * n)))
    rw [ContDiffAt.laplacian_add contDiffAt_const hεw, laplacian_const,
      laplacian_smul _ hw.contDiffAt, laplacian_norm_sub_sq]
    have hn' : (Module.finrank ℝ E : ℝ) ≠ 0 := hn.ne'
    simp only [Pi.zero_apply, smul_eq_mul, zero_add, n]
    field_simp
  -- Below `min m 0`, a minimizing parameter of `q + φ` is one of `q`, with `q` below `min m 0`.
  have hpre : ∀ ⦃y⦄, y ∈ interior K → ∀ ⦃t⦄, IsMinOn (fun t ↦ q y t + φ y) S t →
      q y t + φ y < min m 0 → IsMinOn (q y) S t ∧ q y t < min m 0 := by
    intro y hy t hmin hlt
    refine ⟨isMinOn_iff.2 fun t' ht' ↦ ?_, by linarith [(hφK (interior_subset hy)).1]⟩
    linarith [isMinOn_iff.1 hmin t' ht']
  intro x hx s hs
  -- The weak principle for `q + φ`, whose potential term absorbs the source.
  have key := min_le_of_laplacian_add_fderiv_le_mul_of_isMinOn (β := 0)
    (q := fun y t ↦ q y t + φ y) (c := c) (m := m) hK hS
    (hcont.add (hφ.continuous.comp continuous_fst).continuousOn)
    (fun y hy t ht hmin hlt ↦ hc hy ht (hpre hy hmin hlt).1 (hpre hy hmin hlt).2)
    (fun y hy t ht hmin hlt ↦ ?_) (fun y hy t ht ↦ ?_) hx hs
  · linarith [(hφK hx).2]
  · obtain ⟨hmin', hlt'⟩ := hpre hy hmin hlt
    obtain ⟨γ, hγx, hγ, hcd, hle⟩ := hsuper hy ht hmin' hlt'
    refine ⟨γ, hγx, hγ, hcd.add hφ.contDiffAt, 0, norm_zero.le, ?_⟩
    -- `ContDiffAt.laplacian_add` is stated for the pointwise sum `(fun y ↦ q y (γ y)) + φ`.
    rw [map_zero, add_zero, show (fun y ↦ q y (γ y) + φ y) = (fun y ↦ q y (γ y)) + φ from rfl,
      hcd.laplacian_add hφ.contDiffAt, hΔφ]
    nlinarith [mul_nonneg (hc hy ht hmin' hlt') (hφK (interior_subset hy)).1]
  · linarith [hbdry hy ht, (hφK (hK.isClosed.frontier_subset hy)).1]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- **The minimum principle for the quadratic form of a field of bilinear forms.** Let `B` be a
field of bilinear forms on `V` over a compact set `K`, with `(x, v) ↦ B x v v` continuous on
`K × sphere 0 1`. Suppose that `B x v v ≥ m` for `x ∈ frontier K` and unit `v`, and that at each
interior point `x` and each unit `v` minimizing `B x u u` over the unit sphere with
`B x v v < min m (-k / c₀)`, we have `c x ≥ c₀` and there are a local section `w` of the unit
sphere through `v`, with `y ↦ B y (w y) (w y)` `C²` at `x`, and a drift vector `b` such that the
differential inequality `Δ (B · (w ·) (w ·)) x + D (B · (w ·) (w ·)) x b ≤ c x · B x v v + k`
holds, where `c₀ > 0` and `k ≥ 0`. Then `B x v v ≥ min m (-k / c₀) ‖v‖²` on `K` for every `v`.
When `V` is an inner product space and each `B x` is symmetric, this bounds the least eigenvalue
of `B x` from below, and the minimizing `v` are its unit eigenvectors. -/
theorem min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn {K : Set E}
    (hK : IsCompact K) {B : E → LinearMap.BilinForm ℝ V} {c : E → ℝ} {m k c₀ : ℝ} (hc₀ : 0 < c₀)
    (hk : 0 ≤ k)
    (hcont : ContinuousOn (fun p : E × V ↦ B p.1 p.2 p.2) (K ×ˢ sphere 0 1))
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < min m (-(k / c₀)) → c₀ ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < min m (-(k / c₀)) →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧
        ContDiffAt ℝ 2 (fun y ↦ B y (w y) (w y)) x ∧
        ∃ b : E, Δ (fun y ↦ B y (w y) (w y)) x + fderiv ℝ (fun y ↦ B y (w y) (w y)) x b ≤
          c x * B x v v + k)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 → m ≤ B x v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v, min m (-(k / c₀)) * ‖v‖ ^ 2 ≤ B x v v := by
  intro x hx v
  have hunit := min_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn (q := fun y u ↦ B y u u) hK
    (isCompact_sphere 0 1) hc₀ hk hcont hc hsuper hbdry hx
  have : FiniteDimensional ℝ V := .of_locallyCompactSpace ℝ
  exact (B x).mul_norm_sq_le_of_forall_mem_sphere (fun u hu ↦ hunit hu) v

/-- **The weak minimum principle for the quadratic form of a field of bilinear forms.** Let `B` be
a field of bilinear forms on `V` over a compact set `K` in a nontrivial space `E`, with
`(x, v) ↦ B x v v` continuous on `K × sphere 0 1`. Suppose that `B x v v ≥ m` for
`x ∈ frontier K` and unit `v`, and that at each interior point `x` and each unit `v` minimizing
`B x u u` over the unit sphere with `B x v v < m`, there are a local section `w` of the unit sphere
through `v`, with `y ↦ B y (w y) (w y)` `C²` at `x`, and a drift vector `b` with `‖b‖ ≤ β` such
that `Δ (B · (w ·) (w ·)) x + D (B · (w ·) (w ·)) x b ≤ 0`. Then `B x v v ≥ m ‖v‖²` on `K` for
every `v`. -/
theorem mul_norm_sq_le_of_laplacian_add_fderiv_nonpos_of_isMinOn [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {B : E → LinearMap.BilinForm ℝ V} {m β : ℝ}
    (hcont : ContinuousOn (fun p : E × V ↦ B p.1 p.2 p.2) (K ×ˢ sphere 0 1))
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < m →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧
        ContDiffAt ℝ 2 (fun y ↦ B y (w y) (w y)) x ∧
        ∃ b : E, ‖b‖ ≤ β ∧
          Δ (fun y ↦ B y (w y) (w y)) x + fderiv ℝ (fun y ↦ B y (w y) (w y)) x b ≤ 0)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 → m ≤ B x v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v, m * ‖v‖ ^ 2 ≤ B x v v := by
  intro x hx v
  have hunit := ge_of_laplacian_add_fderiv_nonpos_of_isMinOn (q := fun y u ↦ B y u u) hK
    (isCompact_sphere 0 1) hcont hsuper hbdry hx
  have : FiniteDimensional ℝ V := .of_locallyCompactSpace ℝ
  exact (B x).mul_norm_sq_le_of_forall_mem_sphere (fun u hu ↦ hunit hu) v

/-- **The weak minimum principle for the quadratic form of a field of bilinear forms, with a
nonnegative potential.** Let `B` be a field of bilinear forms on `V` over a compact set `K` in a
nontrivial space `E`, with `(x, v) ↦ B x v v` continuous on `K × sphere 0 1`. Suppose that
`B x v v ≥ m` for `x ∈ frontier K` and unit `v`, and that at each interior point `x` and each unit
`v` minimizing `B x u u` over the unit sphere with `B x v v < min m 0`, we have `c x ≥ 0` and there
are a local section `w` of the unit sphere through `v`, with `y ↦ B y (w y) (w y)` `C²` at `x`, and
a drift vector `b` with `‖b‖ ≤ β` such that
`Δ (B · (w ·) (w ·)) x + D (B · (w ·) (w ·)) x b ≤ c x · B x v v`. Then `B x v v ≥ min m 0 ‖v‖²` on
`K` for every `v`. When `V` is an inner product space and each `B x` is symmetric, this bounds the
least eigenvalue of `B x` from below by `min m 0`, also where the potential `c` vanishes. -/
theorem min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_of_isMinOn [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {B : E → LinearMap.BilinForm ℝ V} {c : E → ℝ} {m β : ℝ}
    (hcont : ContinuousOn (fun p : E × V ↦ B p.1 p.2 p.2) (K ×ˢ sphere 0 1))
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < min m 0 → 0 ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < min m 0 →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧
        ContDiffAt ℝ 2 (fun y ↦ B y (w y) (w y)) x ∧
        ∃ b : E, ‖b‖ ≤ β ∧ Δ (fun y ↦ B y (w y) (w y)) x +
          fderiv ℝ (fun y ↦ B y (w y) (w y)) x b ≤ c x * B x v v)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 → m ≤ B x v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v, min m 0 * ‖v‖ ^ 2 ≤ B x v v := by
  intro x hx v
  have hunit := min_le_of_laplacian_add_fderiv_le_mul_of_isMinOn (q := fun y u ↦ B y u u) hK
    (isCompact_sphere 0 1) hcont hc hsuper hbdry hx
  have : FiniteDimensional ℝ V := .of_locallyCompactSpace ℝ
  exact (B x).mul_norm_sq_le_of_forall_mem_sphere (fun u hu ↦ hunit hu) v

/-- **The weak minimum principle for the quadratic form of a field of bilinear forms, with a
nonnegative potential and a source.** Let `B` be a field of bilinear forms on `V` over a compact
set `K` lying in the closed ball of radius `R` about `y₀` in a nontrivial space `E` of dimension
`n`, with `(x, v) ↦ B x v v` continuous on `K × sphere 0 1`. Suppose that `B x v v ≥ m` for
`x ∈ frontier K` and unit `v`, and that at each interior point `x` and each unit `v` minimizing
`B x u u` over the unit sphere with `B x v v < min m 0`, we have `c x ≥ 0` and there is a local
section `w` of the unit sphere through `v`, with `y ↦ B y (w y) (w y)` `C²` at `x`, such that
`Δ (B · (w ·) (w ·)) x ≤ c x · B x v v + k`, where `k ≥ 0`. Then
`B x v v ≥ (min m 0 - k R² / (2 n)) ‖v‖²` on `K` for every `v`. When `V` is an inner product space
and each `B x` is symmetric, this bounds the least eigenvalue of `B x` from below, also where the
potential `c` vanishes and cannot absorb the source. -/
theorem min_sub_mul_norm_sq_le_of_laplacian_le_mul_add_of_isMinOn [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {y₀ : E} {R : ℝ} (hKR : K ⊆ closedBall y₀ R)
    {B : E → LinearMap.BilinForm ℝ V} {c : E → ℝ} {m k : ℝ} (hk : 0 ≤ k)
    (hcont : ContinuousOn (fun p : E × V ↦ B p.1 p.2 p.2) (K ×ˢ sphere 0 1))
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < min m 0 → 0 ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ B x u u) (sphere 0 1) v → B x v v < min m 0 →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧
        ContDiffAt ℝ 2 (fun y ↦ B y (w y) (w y)) x ∧
        Δ (fun y ↦ B y (w y) (w y)) x ≤ c x * B x v v + k)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 → m ≤ B x v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v,
      (min m 0 - k * R ^ 2 / (2 * Module.finrank ℝ E)) * ‖v‖ ^ 2 ≤ B x v v := by
  intro x hx v
  have hunit := min_sub_le_of_laplacian_le_mul_add_of_isMinOn (q := fun y u ↦ B y u u) hK hKR
    (isCompact_sphere 0 1) hk hcont hc hsuper hbdry hx
  have : FiniteDimensional ℝ V := .of_locallyCompactSpace ℝ
  exact (B x).mul_norm_sq_le_of_forall_mem_sphere (fun u hu ↦ hunit hu) v

end TauCeti
