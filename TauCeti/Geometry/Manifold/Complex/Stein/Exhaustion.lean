/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Holomorphically convex exhaustions and separators of compact shells

Let `M` be a complex manifold modelled on `I`, with holomorphic hull `TauCeti.mholomorphicHull I`.
A point outside the hull of a set `K` is separated from `K` by a global holomorphic function of
modulus less than one on `K` and greater than one at the point
(`TauCeti.exists_mdifferentiable_norm_lt_one_lt_of_notMem_mholomorphicHull`). By compactness, a
compact set `L` disjoint from the hull of `K` is separated from `K` by finitely many such functions:
all of them have modulus less than one on `K`, and at each point of `L` one of them has modulus
greater than one
(`IsCompact.exists_mdifferentiable_norm_lt_one_lt_of_disjoint_mholomorphicHull`).
When `K` is compact as well, powers of these functions are smaller than any given `ε > 0` on a
neighbourhood of `K`, while at each point of `L` one of them exceeds any given bound
(`IsCompact.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull`).

On a weakly locally compact σ-compact Stein manifold the hull of a compact set is compact, so the
manifold has a compact exhaustion `K₀ ⊆ interior K₁ ⊆ K₁ ⊆ ⋯` by holomorphically convex compact
sets, those equal to their holomorphic hull
(`TauCeti.IsSteinManifold.exists_compactExhaustion_mholomorphicHull_eq`). Each shell
`K (n + 2) \ interior (K (n + 1))` is compact and disjoint from `K n`, so the separators above
apply to it. In the classical construction of a smooth strictly plurisubharmonic exhaustion of a
Stein manifold, large powers of finitely many separators for each shell are the terms of a series
of squared moduli.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §5.1.
-/

public section

open Set Filter Topology
open scoped Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K L : Set M} {x : M}

/-- A point outside the holomorphic hull of `K` is separated from `K` by a global holomorphic
function whose modulus is less than one on `K` and greater than one at the point. -/
theorem exists_mdifferentiable_norm_lt_one_lt_of_notMem_mholomorphicHull
    (hx : x ∉ mholomorphicHull I K) :
    ∃ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f ∧ (∀ y ∈ K, ‖f y‖ < 1) ∧ 1 < ‖f x‖ := by
  simp only [mem_mholomorphicHull_iff, not_forall, not_le] at hx
  obtain ⟨f, hf, B, hB, hfx⟩ := hx
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun _ ↦ 2, mdifferentiable_const, by simp, by norm_num⟩
  -- Divide `f` by a constant `c` strictly between the bound `B ≥ 0` on `K` and `‖f x‖`.
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ hy₀)
  set c : ℝ := (B + ‖f x‖) / 2 with hc_def
  have hc : 0 < c := by linarith
  have hnorm (y : M) : ‖((c : ℂ)⁻¹ • f) y‖ = c⁻¹ * ‖f y‖ := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hc.le]
  refine ⟨(c : ℂ)⁻¹ • f, hf.const_smul _, fun y hy ↦ ?_, ?_⟩
  · rw [hnorm, inv_mul_lt_one₀ hc]
    linarith [hB y hy]
  · rw [hnorm, one_lt_inv_mul₀ hc]
    linarith

/-- **Holomorphic separators of a compact set.** If a compact set `L` is disjoint from the
holomorphic hull of `K`, there are finitely many global holomorphic functions whose moduli are less
than one on `K`, such that at every point of `L` one of them has modulus greater than one. -/
theorem _root_.IsCompact.exists_mdifferentiable_norm_lt_one_lt_of_disjoint_mholomorphicHull
    (hL : IsCompact L) (hLK : Disjoint L (mholomorphicHull I K)) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      (∀ i, ∀ y ∈ K, ‖f i y‖ < 1) ∧ ∀ x ∈ L, ∃ i, 1 < ‖f i x‖ := by
  have hsep (x : M) (hx : x ∈ L) :=
    exists_mdifferentiable_norm_lt_one_lt_of_notMem_mholomorphicHull (hLK.notMem_of_mem_left hx)
  choose! g hg hgK hgx using hsep
  -- The open sets `{x | 1 < ‖g b x‖}`, for `b ∈ L`, cover `L`; keep finitely many of them.
  obtain ⟨t, htL, hLt⟩ := hL.elim_nhds_subcover (fun b ↦ {x | 1 < ‖g b x‖}) fun b hb ↦
    (isOpen_lt continuous_const (hg b hb).continuous.norm).mem_nhds (hgx b hb)
  have hmem (i : Fin t.card) : (t.equivFin.symm i : M) ∈ L := htL _ (t.equivFin.symm i).property
  refine ⟨t.card, fun i ↦ g (t.equivFin.symm i), fun i ↦ hg _ (hmem i),
    fun i ↦ hgK _ (hmem i), fun x hx ↦ ?_⟩
  obtain ⟨b, hbt, hxb⟩ := mem_iUnion₂.1 (hLt hx)
  exact ⟨t.equivFin ⟨b, hbt⟩, by simpa using hxb⟩

/-- **Small and large holomorphic separators.** Let `K` and `L` be compact sets with `L` disjoint
from the holomorphic hull of `K`. For every `ε > 0` and every bound `A`, there are finitely many
global holomorphic functions whose moduli are less than `ε` on a neighbourhood of `K`, such that at
every point of `L` one of them has modulus greater than `A`. -/
theorem _root_.IsCompact.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull
    (hK : IsCompact K) (hL : IsCompact L) (hLK : Disjoint L (mholomorphicHull I K)) {ε : ℝ}
    (hε : 0 < ε) (A : ℝ) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      (∀ᶠ y in 𝓝ˢ K, ∀ i, ‖f i y‖ < ε) ∧ ∀ x ∈ L, ∃ i, A < ‖f i x‖ := by
  obtain ⟨m, g, hg, hgK, hgL⟩ :=
    hL.exists_mdifferentiable_norm_lt_one_lt_of_disjoint_mholomorphicHull hLK
  -- The values of the separators form a map `Φ` to `ℂᵐ`, whose sup norm is less than one on `K`
  -- and greater than one on `L`; by compactness both inequalities hold with a margin.
  set Φ : M → Fin m → ℂ := fun y i ↦ g i y
  have hΦ : Continuous Φ := continuous_pi fun i ↦ (hg i).continuous
  obtain ⟨ρ, hρ0, hρ1, hKρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ y ∈ K, ‖Φ y‖ < ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hKne hΦ.norm.continuousOn
    have h1 : ‖Φ y₀‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i ↦ hgK i y₀ hy₀
    refine ⟨(‖Φ y₀‖ + 1) / 2, by positivity, by linarith, fun y hy ↦ ?_⟩
    linarith [show ‖Φ y‖ ≤ ‖Φ y₀‖ from hmax hy]
  obtain ⟨r, hr1, hLr⟩ : ∃ r : ℝ, 1 < r ∧ ∀ x ∈ L, r ≤ ‖Φ x‖ := by
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact ⟨2, by norm_num, by simp⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hL.exists_isMinOn hLne hΦ.norm.continuousOn
    obtain ⟨i, hi⟩ := hgL x₀ hx₀
    exact ⟨‖Φ x₀‖, hi.trans_le (norm_le_pi_norm (Φ x₀) i), fun x hx ↦ hmin hx⟩
  -- Raise the separators to a power `k` with `ρ ^ k < ε` and `A < r ^ k`.
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hε hρ1
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt A hr1
  refine ⟨m, fun i ↦ g i ^ (k₁ + k₂), fun i ↦ (hg i).pow _, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [(isOpen_lt hΦ.norm continuous_const).mem_nhdsSet.2 hKρ] with y hy i
    simp only [Pi.pow_apply, norm_pow]
    calc ‖g i y‖ ^ (k₁ + k₂) ≤ ρ ^ (k₁ + k₂) :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (Φ y) i).trans hy.le) _
      _ ≤ ρ ^ k₁ := pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_add_right _ _)
      _ < ε := hk₁
  · -- Some separator has modulus at least `r` at `x`, since otherwise `‖Φ x‖ < r`.
    obtain ⟨i, hi⟩ : ∃ i, r ≤ ‖g i x‖ := by
      by_contra! h
      exact (hLr x hx).not_gt ((pi_norm_lt_iff (by linarith)).2 h)
    refine ⟨i, ?_⟩
    simp only [Pi.pow_apply, norm_pow]
    calc A < r ^ k₂ := hk₂
      _ ≤ r ^ (k₁ + k₂) := pow_le_pow_right₀ hr1.le (Nat.le_add_left _ _)
      _ ≤ ‖g i x‖ ^ (k₁ + k₂) := pow_le_pow_left₀ (by linarith) hi _

namespace IsSteinManifold

variable (I M)

/-- **Holomorphically convex exhaustion.** A weakly locally compact σ-compact Stein manifold, such
as a second-countable one modelled on a finite-dimensional space, has a compact exhaustion
`K₀ ⊆ interior K₁ ⊆ K₁ ⊆ ⋯` by holomorphically convex compact sets: `K n` is its own holomorphic
hull for every `n`. -/
theorem exists_compactExhaustion_mholomorphicHull_eq [IsSteinManifold I M]
    [WeaklyLocallyCompactSpace M] [SigmaCompactSpace M] :
    ∃ K : CompactExhaustion M, ∀ n, mholomorphicHull I (K n) = K n := by
  obtain ⟨K, hK⟩ := (mholomorphicHull (M := M) I).exists_compactExhaustion_forall_isClosed
    fun _ hK ↦ isCompact_mholomorphicHull (I := I) hK
  exact ⟨K, fun n ↦ (hK n).closure_eq⟩

end IsSteinManifold

end TauCeti
