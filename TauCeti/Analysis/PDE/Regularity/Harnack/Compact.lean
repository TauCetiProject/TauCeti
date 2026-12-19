/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.MeasureTheory.Measure.Restrict.Chain

/-!
# Moser's Harnack inequality on compact subsets of a connected domain

Moser's Harnack inequality for nonnegative weak solutions of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` (`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder`)
compares the values of `u` on a ball `B(x₀, r)` with `B(x₀, 4r) ⊆ Ω`. This file proves the
other usual form of the Harnack inequality: on a compact subset `K` of a connected open set `Ω`,

`u(y) ≤ C u(x)` for almost every `x, y ∈ K`,

that is, `ess sup_K u ≤ C ess inf_K u`, with `C` independent of `u`. The coefficients are
measurable, `a` is uniformly elliptic and not necessarily symmetric, and no sign condition is
imposed on `c`. For harmonic functions this is `IsCompact.harnack_inequality`.

* For the pointwise operator-bound predicate `TauCeti.PDE.UniformlyEllipticOn` with constants
  `λ, Λ`, and lower-order coefficients with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, the constant depends
  only on `K`, `Ω`, `λ`, `Λ`, `β`, `γ`, the dimension and the normalization of the Haar measure
  (`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact`).
* For the inverse-coercive predicate `TauCeti.PDE.IsUniformlyEllipticAE`, the constant depends on
  the coefficients only through a bound for the ellipticity ratio `Λ / λ` and a bound for `β / λ`
  and `γ / λ` (in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`,
  `exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact`), and for the principal part
  `-∂ᵢ(aⁱʲ ∂ⱼu)` only through a bound for `Λ / λ`
  (`TauCeti.PDE.exists_ae_ae_value_le_mul_value_of_isCompact_of_isUniformlyEllipticAE`).

Connectedness of `Ω` is needed: on the union of two disjoint balls, a function equal to `1` on one
ball and to `0` on the other is a nonnegative weak solution of `-Δu = 0`, and no constant compares
its values on a compact set meeting both balls.

The proof is the classical covering argument, as in the proof of Gilbarg–Trudinger's Theorem 2.5
for harmonic functions. Every point `z ∈ Ω` is the centre of a ball `B(z, r)` with
`B(z, 4r) ⊆ Ω` and `r ≤ 1`, on which the ball inequality holds with one constant for all
admissible data. Comparisons on overlapping balls compose, connectedness propagates them across
`Ω`, and compactness of `K` makes finitely many balls suffice
(`IsPreconnected.exists_ae_ae_le_mul_of_locally`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 2.5 and 8.20.
-/

public section

open MeasureTheory Metric Set TopologicalSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **Moser's Harnack inequality on compact sets, with lower-order terms.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`,
be a connected open set, let `K ⊆ Ω` be compact, and fix `λ, Λ, β, γ`. There is `C > 0` such that
the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`,
let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`, that is `a(u, v) = 0` for every `v ∈ H¹₀(Ω)`,
with `u ≥ 0` almost everywhere. Then

`u(y) ≤ C u(x)` for almost every `x, y ∈ K`,

that is, `ess sup_K u ≤ C ess inf_K u`. The constant depends only on `K`, `Ω`, `λ`, `Λ`, `β`, `γ`,
the dimension and the normalization of the additive Haar measure `mu`; it does not depend on `u`
or on the sign of `c`. -/
theorem exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact [Nonempty ι] {lam Lam : ℝ}
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) (beta gamma : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤ C * W1p.value u x := by
  rcases le_or_gt lam 0 with hlam | hlam
  · -- Uniform ellipticity forces `λ > 0`, so there is nothing to prove.
    exact ⟨1, one_pos, fun h => absurd h.pos hlam.not_gt⟩
  -- On balls of radius `r ≤ 1`, `βr ≤ σλ` and `γr² ≤ σλ` for `σ = (|β| + |γ|) / λ`.
  obtain ⟨C₀, hC₀, hH⟩ := exists_ae_ae_value_le_mul_value_lowerOrder (mu := mu) (lam := lam)
    (Lam := Lam) ((|beta| + |gamma|) / lam)
  have hσ : (|beta| + |gamma|) / lam * lam = |beta| + |gamma| := div_mul_cancel₀ _ hlam.ne'
  -- The admissible solutions, which the chaining lemma treats as one family.
  let S : Set (W1p mu Omega 2) := {u | ∃ (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ),
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam ∧
    AEStronglyMeasurable a (mu.restrict Omega) ∧ AEStronglyMeasurable b (mu.restrict Omega) ∧
    AEStronglyMeasurable c (mu.restrict Omega) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) ∧
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) ∧
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x}
  -- The ball inequality on `B(z, r)`, with `B(z, 4r) ⊆ Ω` and `r ≤ 1`.
  have hloc : ∀ z ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∃ V ∈ nhds z, ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ u : S, ∀ᵐ x ∂mu.restrict V, ∀ᵐ y ∂mu.restrict V,
        W1p.value (u : W1p mu Omega 2) y ≤ C' * W1p.value (u : W1p mu Omega 2) x := by
    intro z hz
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen z hz
    have hr : 0 < min (ε / 4) 1 := lt_min (by positivity) one_pos
    have hr1 : min (ε / 4) 1 ≤ 1 := min_le_right _ _
    refine ⟨ball z (min (ε / 4) 1), ball_mem_nhds z hr, C₀, hC₀.le, ?_⟩
    rintro ⟨u, a, b, c, h, ha, hb, hc, hbb, hcb, hu, hu0⟩
    refine hH h ha hb hc hbb hcb hu hu0 ((ball_subset_ball ?_).trans hεΩ) ?_ ?_
    · linarith [min_le_left (ε / 4) 1]
    · rw [hσ]
      nlinarith [le_abs_self beta, abs_nonneg beta, abs_nonneg gamma]
    · rw [hσ]
      have hr2 : min (ε / 4) 1 ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith [le_abs_self gamma, abs_nonneg beta, abs_nonneg gamma, sq_nonneg (min (ε / 4) 1)]
  obtain ⟨C, hC, hKC⟩ := hΩ.exists_ae_ae_le_mul_of_locally (μ := mu)
    (g := fun u : S => W1p.value (u : W1p mu Omega 2)) hK hKΩ
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, hu0⟩ => ae_restrict_of_ae_restrict_of_subset hKΩ hu0)
    hloc
  exact ⟨C, hC, fun h ha hb hc hbb hcb hu hu0 =>
    hKC ⟨_, _, _, _, h, ha, hb, hc, hbb, hcb, hu, hu0⟩⟩

/-- Dividing a function by `λ > 0` turns a bound `‖f‖ ≤ β`, with `β ≤ κ λ`, into the bound `κ`. -/
private theorem norm_inv_smul_apply_le_of_le {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} {s : Set X} {lam beta κ : ℝ} (hlam : 0 < lam)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ beta) (hβ : beta ≤ κ * lam) : ∀ x ∈ s, ‖(lam⁻¹ • f) x‖ ≤ κ := by
  intro x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_le_iff₀ hlam,
    mul_comm]
  exact (hf x hx).trans hβ

/-- **Moser's Harnack inequality on compact sets, with lower-order terms, under inverse-coercive
ellipticity.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a connected open set, let `K ⊆ Ω` be compact, and fix a
bound `ratio` for the ellipticity ratio and a bound `κ` for `β / λ` and `γ / λ`. There is `C > 0`,
depending only on `K`, `Ω`, `ratio`, `κ`, the dimension and the normalization of the additive Haar
measure `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in
the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let
`b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, where `β ≤ κ λ` and `γ ≤ κ λ`, and
let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` with `u ≥ 0` almost
everywhere. Then

`u(y) ≤ C u(x)` for almost every `x, y ∈ K`,

that is, `ess sup_K u ≤ C ess inf_K u`. The constant does not depend on the sign of `c`. -/
theorem IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact
    [Nonempty ι] (ratio κ : ℝ) {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι))) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {beta gamma : ℝ} {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤ C * W1p.value u x := by
  -- Dividing the coefficients by `λ` reduces to the operator bound with constants `(1, ratio)`.
  obtain ⟨C, hC, hH⟩ := PDE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact (mu := mu)
    (lam := 1) (Lam := ratio) hΩ hK hKΩ κ κ
  refine ⟨C, hC, fun {lam Lam a b c beta gamma u} h hratio ha hb hc hbb hcb hβ hγ hu hu0 => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  exact hH h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le_of_le h.pos hbb hβ) (norm_inv_smul_apply_le_of_le h.pos hcb hγ) hu'
    hu0

/-- **Moser's Harnack inequality on compact sets under inverse-coercive ellipticity.** Let
`Ω ⊆ ℝⁿ`, `n ≥ 1`, be a connected open set, let `K ⊆ Ω` be compact, and fix a bound `ratio` for
the ellipticity ratio. There is `C > 0`, depending only on `K`, `Ω`, `ratio`, the dimension and
the normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`,
`Λ ≤ ratio · λ`, not necessarily symmetric, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = 0` with `u ≥ 0` almost everywhere. Then

`u(y) ≤ C u(x)` for almost every `x, y ∈ K`,

that is, `ess sup_K u ≤ C ess inf_K u`. -/
theorem exists_ae_ae_value_le_mul_value_of_isCompact_of_isUniformlyEllipticAE [Nonempty ι]
    (ratio : ℝ) {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι))) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hH⟩ :=
    IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact (mu := mu) ratio 0
      hΩ hK hKΩ
  exact ⟨C, hC, fun h hratio ha hu hu0 =>
    hH (b := 0) (c := 0) (beta := 0) (gamma := 0) h hratio ha aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (by simp) (by simp) hu
      hu0⟩

end TauCeti.PDE
