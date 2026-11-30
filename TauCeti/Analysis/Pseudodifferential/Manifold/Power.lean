/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm

/-!
# Integer powers of a positive elliptic operator on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `P` an elliptic classical pseudodifferential operator of order `m ≥ 0`. Suppose that
its realization `A` in `L²(M, μ)`, with domain the Sobolev space `H^m(M)`
(`TauCeti.chartSobolevRealization`), is self-adjoint with compact resolvent and strictly positive:
`0 ≤ re ⟪A u, u⟫` and `ker A = 0`; for instance `P = 1 + Δ` for the nonnegative Laplace–Beltrami
operator `Δ` of a Riemannian metric with volume `μ`. The first two conditions hold for every
formally self-adjoint elliptic `P` of positive order
(`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`,
`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`). Then `A` has spectral
powers `A^s = LinearPMap.posPow` and `A^{-s} = LinearPMap.negPow`, defined through the functional
calculus of its inverse.

This file identifies the integer powers of `A` with the realizations of the powers of `P`: for
every `k : ℕ`,

`A^k = (realization of P^k with domain H^{k m}(M))`

(`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`). In particular the
domain of `A^k` is the Sobolev space `H^{k m}(M)`
(`TauCeti.IsClassicalElliptic.mem_domain_posPow_natCast_iff`). The extension of `P^k` is an
isomorphism `H^t(M) → H^{t - k m}(M)` for every real `t`
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`); for `t = k m` it is inverse,
through `H⁰(M) = L²(M, μ)`, to `G^k` for the Green operator `G = A⁻¹`. This needs only that `A`
is self-adjoint with compact resolvent and injective, and under positivity `G^k = A^{-k}`
(`LinearPMap.negPow_natCast`). More generally, the extension of `P^k` to
`H^t(M) → H^{t - k m}(M)` is bijective for every `k` and `t` as soon as that of `P` to
`H^s(M) → H^{s - m}(M)` is bijective for one `s`
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`): invertibility of
an elliptic operator does not depend on the Sobolev order
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_bijective_of_bijective`), and the extension of
`P^k` is a composite of extensions of `P`.

The proof is by induction on `k`, through the Green operator `G = A⁻¹` and its natural powers
`G^{k + 1} = G G^k`. The realization of `P^{k + 1} = P^k ∘ P` has domain the `f ∈ H^m(M)`
with `P f ∈ H^{k m}(M)` and acts as `P^k (P f)`
(`TauCeti.IsClassicalElliptic.mem_domain_chartSobolevRealization_comp_iff`,
`TauCeti.chartSobolevRealization_comp_apply`): the inclusion of the domain into `H^{(k + 1) m}(M)`
is elliptic regularity. So `G^{k + 1} f = G (G^k f)` lies in this domain, with
`P^{k + 1} (G^{k + 1} f) = P^k (G^k f) = f`, and conversely `G^{k + 1} (P^{k + 1} u) = u`
on this domain. These two identities say that the realization of `P^{k + 1}` is the inverse of
`G^{k + 1} = A^{-(k + 1)}`, which is the definition of `A^{k + 1}`.

## Main results

* `TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`: `A^k` is the
  realization of `P^k` with domain `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.mem_domain_posPow_natCast_iff`: the domain of `A^k` is
  `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`: if `P` is an
  isomorphism `H^s(M) → H^{s - m}(M)` for one `s`, then `P^k` is an isomorphism
  `H^t(M) → H^{t - k m}(M)` for all `k` and `t`.
* `TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`: `P^k` is an isomorphism
  `H^t(M) → H^{t - k m}(M)`, without the positivity assumption.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of a positive elliptic operator and their domains).
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m)
  (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hPe hker

/-- The realization of `P^k`, with domain `H^r(M)` for `r = k m`, is the inverse of `G^k` for the
Green operator `G = A⁻¹`: `G^k` maps `L²(M, μ)` into its domain and is a left inverse of it there,
and `G^k` inverts it on its domain. The order `r` is a variable so that `k = 0` can be specialized
to `r = 0`. -/
private theorem chartSobolevRealization_pow_greenOperator_pow (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hkr : k * m = r) :
    (∀ f, ∃ hf : ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) f ∈
        (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr).domain,
      chartSobolevRealization hμ hc ψ hψ (P ^ k) hr ⟨_, hf⟩ = f) ∧
    ∀ u : (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr).domain,
      ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k)
        (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr u) = u := by
  induction k generalizing r with
  | zero =>
    -- `G^0 = 1` and `P^0 = 1`, whose realization in `L²(M, μ)` is the identity.
    obtain rfl : r = 0 := by simpa using hkr.symm
    rw [pow_zero (LinearPMap.greenOperator _ hA h), pow_zero P, chartSobolevRealization_one]
    exact ⟨fun f ↦ ⟨Submodule.mem_top, by simp⟩, fun u ↦ LinearMap.toPMap_apply LinearMap.id ⊤ u⟩
  | succ k ih =>
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    have hPk := pow_mem_classicalPseudodifferentialOperators hP k
    have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkmr : k * m + m = r := by rw [← hkr]; push_cast; ring
    obtain ⟨ih₁, ih₂⟩ := ih hkm rfl
    -- `G^{k + 1} = G G^k`, and `P^{k + 1} = P^k ∘ P`.
    have hpow (f) : (LinearPMap.greenOperator _ hA h ^ (k + 1)) f =
        LinearPMap.greenOperator _ hA h ((LinearPMap.greenOperator _ hA h ^ k) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ P k, Module.End.mul_eq_comp]
    refine ⟨fun f ↦ ?_, fun u ↦ ?_⟩
    · -- `G w` for `w = G^k f`, which lies in `H^{k m}(M)` with `P^k w = f`, lies in `H^m(M)`
      -- with `P (G w) = w`.
      obtain ⟨hw, hPw⟩ := ih₁ f
      have hAv := LinearPMap.apply_greenOperator_of_ker_eq_bot hA h hker
        ((LinearPMap.greenOperator _ hA h ^ k) f)
      have hmem : (LinearPMap.greenOperator _ hA h ^ (k + 1)) f ∈
          (chartSobolevRealization hμ hc ψ hψ ((P ^ k) ∘ₗ P) hr).domain := by
        rw [hpow]
        exact (hPe.mem_domain_chartSobolevRealization_comp_iff hμ hc ψ hψ hm hkm hr hPk
          hkmr).2 ⟨LinearPMap.greenOperator_mem_domain hA h _, by rwa [hAv]⟩
      obtain ⟨hf, _, heq⟩ :=
        chartSobolevRealization_comp_apply hμ hc ψ hψ hm hkm hr hP hPk hkmr ⟨_, hmem⟩
      refine ⟨hmem, heq.symm.trans ((congrArg _ (Subtype.ext ?_)).trans hPw)⟩
      exact (congrArg (fun v ↦ chartSobolevRealization hμ hc ψ hψ P hm v)
        (Subtype.ext (hpow f) : (⟨_, hf⟩ : (chartSobolevRealization hμ hc ψ hψ P hm).domain) =
          ⟨_, LinearPMap.greenOperator_mem_domain hA h _⟩)).trans hAv
    · -- `G^{k + 1} (P^{k + 1} u) = G (G^k (P^k (P u))) = G (P u) = u`.
      obtain ⟨hf, hPf, heq⟩ :=
        chartSobolevRealization_comp_apply hμ hc ψ hψ hm hkm hr hP hPk hkmr u
      rw [← heq, hpow, ih₂ ⟨_, hPf⟩]
      exact LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker ⟨u, hf⟩

include hpos in
/-- **Integer powers of a positive elliptic operator.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(M, μ)`, with domain `H^m(M)`, is self-adjoint with compact resolvent and strictly positive.
Then for every `k : ℕ` the spectral power `A^k` (`LinearPMap.posPow`) is the realization of `P^k`
in `L²(M, μ)`, with domain `H^{k m}(M)`. -/
theorem IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow (k : ℕ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k =
      chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm) := by
  obtain ⟨h₁, h₂⟩ := chartSobolevRealization_pow_greenOperator_pow hμ hc ψ hψ hPe hm hA h hker k
    (mul_nonneg k.cast_nonneg hm) rfl
  rw [← LinearPMap.negPow_natCast hpos] at h₁ h₂
  refine LinearPMap.ext (le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_) fun x hx _ ↦ ?_
  · rw [LinearPMap.posPow_domain] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (h₁ f).1
  · rw [LinearPMap.posPow_domain]
    exact ⟨_, h₂ ⟨x, hx⟩⟩
  · rw [LinearPMap.posPow_apply_eq_iff hpos hker]
    exact (h₂ ⟨x, _⟩).symm

include hpos in
/-- **The domain of `A^k` is `H^{k m}(M)`.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)`, with
domain `H^m(M)`, is self-adjoint with compact resolvent and strictly positive. Then for every
`k : ℕ`, an element of `L²(M, μ)` lies in the domain of the spectral power `A^k` exactly when it
lies in the Sobolev space `H^{k m}(M)`. -/
theorem IsClassicalElliptic.mem_domain_posPow_natCast_iff (k : ℕ) {f : Lp ℂ 2 μ} :
    f ∈ ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain ↔
      ∃ x, chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) x = f := by
  rw [hPe.posPow_natCast_eq_chartSobolevRealization_pow hμ hc ψ hψ hm hA h hpos hker]
  exact mem_domain_chartSobolevRealization_iff hμ hc ψ hψ _ _

include hψ in
omit hker [MeasurableSpace M] [BorelSpace M] in
/-- **Powers of an invertible elliptic operator are invertible on the Sobolev scale.** On a compact
manifold, let `P` be an elliptic classical pseudodifferential operator of order `m` whose extension
`H^s(M) → H^{s - m}(M)` is bijective for one real `s`. Then for every `k : ℕ` and every real `t`
the extension of `P^k` to `H^t(M) → H^{t - k m}(M)` is bijective: it is the composite of the
extensions of `P` to `H^{t - j m}(M) → H^{t - (j + 1) m}(M)` for `j < k`, each bijective
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_bijective_of_bijective`). -/
theorem IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective {s : ℝ}
    (hPb : Function.Bijective (chartSobolevExtension hc ψ hc ψ P s (s - m))) (k : ℕ) (t : ℝ) :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t (t - k * m)) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- The target order is a variable so that it can be matched after each step.
  suffices key : ∀ (k : ℕ) (t r : ℝ), r = t - k * m →
      Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t r) from key k t _ rfl
  intro k
  induction k with
  | zero =>
    rintro t r hr
    obtain rfl : r = t := by simpa using hr
    have h1 : chartSobolevExtension hc ψ hc ψ (P ^ 0) r r = 1 := by
      rw [pow_zero, Module.End.one_eq_id]
      exact LinearMap.rangeClosureExtension_id_self
    rw [h1]
    exact Function.bijective_id
  | succ k ih =>
    rintro t r hr
    -- `P^{k + 1} = P^k ∘ P`, extended through `H^{t - m}(M)`.
    rw [pow_succ P k, Module.End.mul_eq_comp, ← chartSobolevExtension_comp_of_mem
      (pow_mem_classicalPseudodifferentialOperators hP k) hP hψ hψ le_rfl
      (by rw [hr]; push_cast; linarith)]
    exact (ih (t - m) r (by rw [hr]; push_cast; ring)).comp
      (hPe.chartSobolevExtension_bijective_of_bijective hP hψ hψ hPb t)

omit hPe in
include hA h in
/-- The extension of `P` to `H^m(M) → H⁰(M)` is bijective when its realization `A` in
`L²(M, μ)` is self-adjoint with compact resolvent and injective: through `H⁰(M) = L²(M, μ)`, its
inverse is the Green operator `G = A⁻¹`. -/
private theorem chartSobolevExtension_bijective_of_ker_eq_bot :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ P m 0) := by
  have h₁ := LinearPMap.apply_greenOperator_of_ker_eq_bot hA h hker
  have h₂ := LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker
  set J₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  -- The realization of `P` sends the image of `x ∈ H^m(M)` to that of `P x`.
  have happ (x : chartSobolevSpace hc ψ m) :
      chartSobolevRealization hμ hc ψ hψ P hm
          ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hm x⟩ =
        J₀ (chartSobolevExtension hc ψ hc ψ P m 0 x) :=
    chartSobolevRealization_apply hμ hc ψ hψ _ hm rfl
  refine ⟨fun x y hxy ↦ chartSobolevToLp_injective hc ψ hμ hψ hm ?_, fun y ↦ ?_⟩
  · -- `x = G (P x)`, and likewise for `y`.
    have hx := h₂ ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hm x⟩
    have hy := h₂ ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hm y⟩
    rw [happ] at hx hy
    exact hx.symm.trans (hxy ▸ hy)
  · -- `G (J₀ y)` is the image of some `x ∈ H^m(M)`, with `P x = y`.
    have hf := LinearPMap.greenOperator_mem_domain hA h (J₀ y)
    obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ _ hm).1 hf
    refine ⟨x, J₀.injective ?_⟩
    rw [← chartSobolevRealization_apply hμ hc ψ hψ _ hm (y := ⟨_, hf⟩) hx, h₁]

include hA h in
/-- **`P^k` is an isomorphism `H^t(M) → H^{t - k m}(M)`.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(M, μ)`, with domain `H^m(M)`, is self-adjoint with compact resolvent and injective. Then for
every `k : ℕ` and every real `t` the extension of `P^k` to `H^t(M) → H^{t - k m}(M)` is bijective.
For `t = k m`, read in `L²(M, μ)` through `H⁰(M) = L²(M, μ)`, its inverse is `G^k` for the Green
operator `G = A⁻¹` (`LinearPMap.greenOperator`); when `A` is moreover positive, this is the
spectral power `A^{-k}` (`LinearPMap.negPow_natCast`), and `A^k` is the realization of `P^k`
(`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`). -/
theorem IsClassicalElliptic.chartSobolevExtension_pow_bijective (k : ℕ) (t : ℝ) :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t (t - k * m)) :=
  hPe.chartSobolevExtension_pow_bijective_of_bijective hc ψ hψ (s := m)
    (by
      rw [sub_self]
      exact chartSobolevExtension_bijective_of_ker_eq_bot hμ hc ψ hψ hm hA h hker) k t

end TauCeti
