/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Estimate
import TauCeti.Analysis.Pseudodifferential.Manifold.Positivity
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.ResolventParametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Sobolev
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Geometry.Manifold.Sobolev.L2

/-!
# The exact resolvent is a weakly parametric pseudodifferential operator

Let `P` be an operator on the complex-valued smooth functions on a compact manifold `M`, whose
principal symbol of order `d > 0` is positive, and let `Q(r)` be the two-sided inverse of `1 - r P`
for `r` in an open set `R` contained in a sector `re r ≤ c |r|`, `c < 1`, which contains from each
of its points a segment of a fixed length `δ > 0`. With `r = 1 / λ` the
operator `-r Q(r)` is the resolvent `(P - λ)⁻¹`. If the `Q(r)` are bounded between two Sobolev
spaces, uniformly in `r`, then `(Q(r))` is a weakly parametric pseudodifferential operator of
frequency order `0` and anisotropy `d`
(`TauCeti.mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`). If the
`r Q(r)` are bounded in this sense, then `(r Q(r))` has frequency order `-d`
(`TauCeti.smul_mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`).

A uniform bound cannot be omitted: when `P` has a nontrivial Jordan block at the eigenvalue `0`,
the inverses `Q(r)` are unbounded on it as `r → ∞`. For an elliptic `P` with `0 ≤ ∫ ⟪P u, u⟫ dμ` for
all smooth `u`, the bound on `L²(M, μ)` holds, and so does the existence of the inverses: the
spectrum of `P` on the smooth functions lies in `[0, ∞)`
(`TauCeti.IsClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg`), so `1 - r P` is invertible for
every `r` which is not a positive real
(`TauCeti.IsClassicalElliptic.isUnit_one_sub_smul_of_nonneg`). Hence, for the same sets `R`, the
inverses `(1 - r P)⁻¹` are weakly parametric without further hypotheses
(`TauCeti.IsClassicalElliptic.inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators`),
and the resolvent `(1 / r - P)⁻¹` has frequency order `-d` for bounded `R` not containing `0`
(`TauCeti.IsClassicalElliptic.resolvent_inv_mem_weakParameterPseudodifferentialOperators`).

## Implementation notes

The proof compares `Q(r)` with a parametrix `G(r)` in the class, for which the operator
`E(r) = (1 - r P) G(r) - 1` gains any prescribed number of Sobolev orders uniformly in `r`: then
`Q(r) - G(r) = -Q(r) E(r)`. The parameter derivatives `∂ᵣʲ Q = j! Pʲ Qʲ⁺¹` lose at most a number of
orders that depends only on `j` and on the Sobolev norm, and
`TauCeti.mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_sub_le`
applies. No composition theorem for weakly parametric operators is used.

## Main results

* `TauCeti.mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`: uniformly
  bounded inverses of `1 - r P` are weakly parametric of frequency order `0`.
* `TauCeti.smul_mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`: multiplied
  by `r`, they have frequency order `-d` if `r Q(r)` is uniformly bounded.
* `TauCeti.IsClassicalElliptic.isUnit_one_sub_smul_of_nonneg`: for a nonnegative elliptic operator
  `P` of positive order, `1 - r P` is invertible unless `r > 0`.
* `inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators`,
  `smul_inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators`,
  `resolvent_inv_mem_weakParameterPseudodifferentialOperators`, in the namespace
  `TauCeti.IsClassicalElliptic`: for such a `P` and `r` in a set `R` as above, the inverses of
  `1 - r P` have frequency order `0`, and their multiples by `r`, which for `r ≠ 0` are the values
  of the resolvent at `1 / r`, have frequency order `-d`; the last two are for bounded `R`, and the
  resolvent statement also assumes `0 ∉ R`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §§1–2.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ContDiff Manifold Distributions SchwartzMap ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {R : Opens ℂ} {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- The family is bounded on the Sobolev scale, uniformly on `R`. -/
private def UniformBdd (R : Opens ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (F : ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ s : ℝ, ∃ t C : ℝ, 0 ≤ C ∧ ∀ r ∈ R, ∀ u,
    ‖chartReading he ψ s (F r u)‖ ≤ C * ‖chartReading he ψ t u‖

/-- The family is strongly differentiable on the Sobolev scale on `R`, with derivative `F'`. -/
private def StrongDeriv (R : Opens ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (F F' : ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ (s : ℝ) u, ∀ r ∈ R,
    HasDerivAt (fun z ↦ chartReading he ψ s (F z u)) (chartReading he ψ s (F' r u)) r

variable {F G F' G' : ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

private theorem UniformBdd.mul (hF : UniformBdd R he ψ F) (hG : UniformBdd R he ψ G) :
    UniformBdd R he ψ fun r ↦ F r * G r := fun s ↦ by
  obtain ⟨t, C, hC0, hC⟩ := hF s
  obtain ⟨t', C', hC0', hC'⟩ := hG t
  refine ⟨t', C * C', by positivity, fun r hr u ↦ (hC r hr (G r u)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC' r hr u) hC0

private theorem UniformBdd.pow (hF : UniformBdd R he ψ F) (k : ℕ) :
    UniformBdd R he ψ fun r ↦ F r ^ k := by
  induction k with
  | zero => exact fun s ↦ ⟨s, 1, zero_le_one, fun r _ u ↦ by simp⟩
  | succ k ih => simpa only [pow_succ] using ih.mul hF

private theorem UniformBdd.const_smul (hF : UniformBdd R he ψ F) (c : ℂ) :
    UniformBdd R he ψ fun r ↦ c • F r := fun s ↦ by
  obtain ⟨t, C, hC0, hC⟩ := hF s
  refine ⟨t, ‖c‖ * C, by positivity, fun r hr u ↦ ?_⟩
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC r hr u) (norm_nonneg c)

private theorem StrongDeriv.const (T : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    StrongDeriv R he ψ (fun _ ↦ T) 0 := fun s u r _ ↦ by
  simpa using hasDerivAt_const r (chartReading he ψ s (T u))

private theorem StrongDeriv.const_smul (hF : StrongDeriv R he ψ F F') (c : ℂ) :
    StrongDeriv R he ψ (fun r ↦ c • F r) fun r ↦ c • F' r := fun s u r hr ↦ by
  simp only [LinearMap.smul_apply, map_smul]
  exact (hF s u r hr).const_smul c

private theorem StrongDeriv.id_smul (hF : StrongDeriv R he ψ F F') :
    StrongDeriv R he ψ (fun r ↦ r • F r) fun r ↦ r • F' r + F r := fun s u r hr ↦ by
  have h := (hasDerivAt_id r).smul (hF s u r hr)
  rw [one_smul] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  exact h

/-- **The product rule.** -/
private theorem StrongDeriv.mul (hFb : UniformBdd R he ψ F) (hF : StrongDeriv R he ψ F F')
    (hG : StrongDeriv R he ψ G G') :
    StrongDeriv R he ψ (fun r ↦ F r * G r) fun r ↦ F' r * G r + F r * G' r := fun s u r hr ↦ by
  obtain ⟨t, C, -, hC⟩ := hFb s
  have h₁ := hasDerivAt_iff_isLittleO.1 (hG t u r hr)
  have h₂ := hasDerivAt_iff_isLittleO.1 (hF s (G r u) r hr)
  have h₃ := (hF s (G' r u) r hr).continuousAt.tendsto
  rw [← tendsto_sub_nhds_zero_iff] at h₃
  have h₃' := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z - r) (nhds r)).smul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℂ).2 h₃)
  have h₁' : (fun z ↦ chartReading he ψ s (F z (G z u - G r u - (z - r) • G' r u))) =o[nhds r]
      fun z ↦ z - r := by
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C ?_) h₁
    filter_upwards [R.isOpen.mem_nhds hr] with z hz
    simpa only [map_sub, map_smul] using hC z hz (G z u - G r u - (z - r) • G' r u)
  rw [hasDerivAt_iff_isLittleO]
  refine ((h₁'.add h₂).add (h₃'.congr_right fun z ↦ by simp)).congr_left fun z ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, map_sub, map_smul, map_add, smul_add,
    smul_sub]
  abel

section Inverse

variable {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {Q : ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- The inverse of `1 - r P` commutes with `P`. -/
private theorem commute_of_inverse {r : ℂ} (hl : Q r * (1 - r • P) = 1)
    (hr : (1 - r • P) * Q r = 1) : Commute P (Q r) := by
  have h : Commute P (1 - r • P) := (Commute.one_right P).sub_right ((Commute.refl P).smul_right r)
  let _ : Invertible (1 - r • P) := ⟨Q r, hl, hr⟩
  exact h.invOf_right

/-- The derivative of the inverse `Q` of `1 - r P` is `P Q²`. -/
private theorem strongDeriv_inverse (hQ : UniformBdd R he ψ Q)
    (hl : ∀ r ∈ R, Q r * (1 - r • P) = 1) (hr : ∀ r ∈ R, (1 - r • P) * Q r = 1) :
    StrongDeriv R he ψ Q fun r ↦ P * Q r ^ 2 := fun s u r hrR ↦ by
  have hc := commute_of_inverse (hl r hrR) (hr r hrR)
  have hres {z : ℂ} (hz : z ∈ R) : Q z - Q r = (z - r) • (Q z * P * Q r) := by
    calc Q z - Q r = Q z * ((1 - r • P) * Q r) - Q z * (1 - z • P) * Q r := by
          rw [hr r hrR, hl z hz, mul_one, one_mul]
      _ = _ := by
        simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
        module
  obtain ⟨t, C, -, hC⟩ := hQ s
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun z : ℂ ↦ (z - r) ^ 2)
    (.of_bound (C * ‖chartReading he ψ t ((P * Q r * (P * Q r)) u)‖) ?_)
    (((Asymptotics.isLittleO_pow_sub_sub r one_lt_two).congr_left fun z ↦
      (norm_pow (z - r) 2).symm).of_norm_left)
  filter_upwards [R.isOpen.mem_nhds hrR] with z hz
  have hz2 : Q z - Q r - (z - r) • (P * Q r ^ 2) =
      (z - r) ^ 2 • (Q z * (P * Q r * (P * Q r))) := by
    have h1 : P * Q r ^ 2 = Q r * P * Q r := by rw [pow_two, ← mul_assoc, hc.eq]
    calc _ = (z - r) • (Q z * P * Q r) - (z - r) • (Q r * P * Q r) := by rw [hres hz, h1]
      _ = (z - r) • ((Q z - Q r) * (P * Q r)) := by simp only [sub_mul, smul_sub, mul_assoc]
      _ = _ := by rw [hres hz, smul_mul_assoc, smul_smul, pow_two]; simp only [mul_assoc]
  have hz3 : chartReading he ψ s (Q z u) - chartReading he ψ s (Q r u) -
      (z - r) • chartReading he ψ s ((P * Q r ^ 2) u) =
        (z - r) ^ 2 • chartReading he ψ s (Q z ((P * Q r * (P * Q r)) u)) := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      mul_apply_eq_comp] using congr(chartReading he ψ s ($hz2 u))
  rw [hz3, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC z hz _) (norm_nonneg _)

/-- The derivative of `Pⁱ Qᵏ` is `k Pⁱ⁺¹ Qᵏ⁺¹`. -/
private theorem strongDeriv_pow_inverse (hP : UniformBdd R he ψ fun _ ↦ P)
    (hQ : UniformBdd R he ψ Q)
    (hl : ∀ r ∈ R, Q r * (1 - r • P) = 1) (hr : ∀ r ∈ R, (1 - r • P) * Q r = 1) (i k : ℕ) :
    StrongDeriv R he ψ (fun r ↦ P ^ i * Q r ^ k)
      fun r ↦ (k : ℂ) • (P ^ (i + 1) * Q r ^ (k + 1)) := by
  have hpow : StrongDeriv R he ψ (fun r ↦ Q r ^ k) fun r ↦ (k : ℂ) • (P * Q r ^ (k + 1)) := by
    induction k with
    | zero => simpa [Pi.zero_def] using StrongDeriv.const (R := R) (he := he) (ψ := ψ) 1
    | succ k ih =>
      intro s u r hrR
      have hc := commute_of_inverse (hl r hrR) (hr r hrR)
      have h : ((k + 1 : ℕ) : ℂ) • (P * Q r ^ (k + 1 + 1)) =
          (k : ℂ) • (P * Q r ^ (k + 1)) * Q r + Q r ^ k * (P * Q r ^ 2) := by
        rw [← mul_assoc (Q r ^ k), ← (hc.pow_right k).eq]
        simp only [mul_assoc, smul_mul_assoc, ← pow_succ, ← pow_add]
        push_cast
        module
      simp only [pow_succ _ k] at h ⊢
      exact h ▸ StrongDeriv.mul (hQ.pow k) ih (strongDeriv_inverse hQ hl hr) s u r hrR
  intro s u r hrR
  have := StrongDeriv.mul (hP.pow i) (StrongDeriv.const (P ^ i)) hpow s u r hrR
  simpa [pow_succ, mul_assoc] using this

end Inverse

section Elliptic

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] {d : ℝ}
  {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {Q : ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)

include hψ

/-- A classical operator, as a constant family, is bounded on the Sobolev scale. -/
private theorem uniformBdd_const_of_mem (hP : P ∈ classicalPseudodifferentialOperators d) :
    UniformBdd R he ψ fun _ ↦ P := fun s ↦ by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_apply_le (hc' := he) (φ := ψ) (t := s) (s := s + d)
    hP hψ (by linarith)
  exact ⟨s + d, |C|, abs_nonneg C, fun _ _ u ↦ (hC u).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))⟩

/-- **Elliptic regularity for families.** A family of operators commuting with an elliptic operator
of positive order which is uniformly bounded between two Sobolev spaces is uniformly bounded on the
whole Sobolev scale. -/
private theorem UniformBdd.of_commute (hd : 0 < d) (hP : P ∈ classicalPseudodifferentialOperators d)
    (hPe : IsClassicalElliptic d P) (hF : ∀ r ∈ R, Commute P (F r))
    (h : ∃ s t C : ℝ, ∀ r ∈ R, ∀ u,
      ‖chartReading he ψ s (F r u)‖ ≤ C * ‖chartReading he ψ t u‖) : UniformBdd R he ψ F := by
  obtain ⟨s₀, t₀, C₀, h₀⟩ := h
  have hk (k : ℕ) : ∃ t C : ℝ, 0 ≤ C ∧ ∀ r ∈ R, ∀ u,
      ‖chartReading he ψ (s₀ + k * d) (F r u)‖ ≤ C * ‖chartReading he ψ t u‖ := by
    induction k with
    | zero =>
      refine ⟨t₀, |C₀|, abs_nonneg _, fun r hr u ↦ ?_⟩
      exact (norm_chartReading_le_of_le he ψ (by simp) _).trans
        ((h₀ r hr u).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (norm_nonneg _)))
    | succ k ih =>
      obtain ⟨t, C, hC0, hC⟩ := ih
      obtain ⟨t', C', hC0', hC'⟩ := uniformBdd_const_of_mem (R := ⊤) (he := he) hψ hP t
      obtain ⟨D, hD⟩ := hPe.exists_norm_le_mul_norm_chartSobolevExtension_add hP he ψ hψ
        (s := s₀ + k * d) (t := s₀ + (k + 1 : ℕ) * d) (r := s₀) (by push_cast; ring)
        (by have : 0 ≤ ((k + 1 : ℕ) : ℝ) * d := by positivity
            linarith)
      have hPx := chartSobolevExtension_toChartSobolevSpace_of_mem (hc' := he) (φ := ψ) hP hψ
        (s := s₀ + (k + 1 : ℕ) * d) (t := s₀ + k * d) (by push_cast; linarith)
      refine ⟨max t' t₀, |D| * (C * C' + |C₀|), by positivity, fun r hr u ↦ ?_⟩
      have h1 := hD (toChartSobolevSpace he ψ _ (F r u))
      rw [hPx, LinearMap.rangeClosureMap_toRangeClosure] at h1
      simp only [LinearMap.norm_toRangeClosure] at h1
      have h2 : P (F r u) = F r (P u) := by
        simpa only [mul_apply_eq_comp] using congr($((hF r hr).eq) u)
      rw [h2] at h1
      have hm₁ := norm_chartReading_le_of_le he ψ (le_max_left t' t₀) u
      have hm₂ := norm_chartReading_le_of_le he ψ (le_max_right t' t₀) u
      calc _ ≤ _ := h1
        _ ≤ |D| * (C * (C' * ‖chartReading he ψ (max t' t₀) u‖) +
            |C₀| * ‖chartReading he ψ (max t' t₀) u‖) := by
          gcongr
          · exact le_abs_self D
          · exact (hC r hr _).trans (by gcongr; exact (hC' r trivial u).trans (by gcongr))
          · exact (h₀ r hr u).trans (by gcongr; exact le_abs_self C₀)
        _ = _ := by ring
  intro s
  obtain ⟨k, hk'⟩ := exists_nat_ge ((s - s₀) / d)
  obtain ⟨t, C, hC0, hC⟩ := hk k
  exact ⟨t, C, hC0, fun r hr u ↦ (norm_chartReading_le_of_le he ψ
    (by rw [div_le_iff₀ hd] at hk'; linarith) _).trans (hC r hr u)⟩

/-- The common part of the two main theorems, for `w(r) Q(r)` with `w(r) = 1` or `w(r) = r`: the
family `A₀ = w Q` and its parameter derivatives `Aⱼ` are bounded on the Sobolev scale, and
`w(r) G(r)`, for the parametrices `G(r)` of `1 - r P`, belongs to the class. -/
private theorem mem_weakParameterPseudodifferentialOperators_of_eq_smul {δ m c : ℝ} (hδ : 0 < δ)
    (hseg : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)
    (hc : c < 1) (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖)
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    (hl : ∀ r ∈ R, Q r * (1 - r • P) = 1) (w : ℂ → ℂ)
    (hw : ∀ G ∈ weakParameterPseudodifferentialOperators (n := n) (M := M) R d 0,
      (fun r : R ↦ (r : ℂ) • G r) ∈ weakParameterPseudodifferentialOperators R d (-d) →
      (fun r : R ↦ w r • G r) ∈ weakParameterPseudodifferentialOperators R d m)
    {A : ℕ → ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ r, A 0 r = w r • Q r) (hbound : ∀ j, UniformBdd R he ψ (A j))
    (hderiv : ∀ j, StrongDeriv R he ψ (A j) (A (j + 1))) :
    (fun r : R ↦ w r • Q r) ∈ weakParameterPseudodifferentialOperators R d m := by
  simp only [← hA]
  refine mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_sub_le hδ
    hseg hψ (fun j s ↦ let ⟨t, C, _, hC⟩ := hbound j s; ⟨t, C, hC⟩) hderiv fun s ↦ ?_
  -- `A(r) - w(r) G(r) = -A(r) E(r)`, where `E(r)` is the remainder of the parametrix `G(r)`.
  obtain ⟨t, C, hC0, hC⟩ := hbound 0 s
  obtain ⟨G, hG, hrG, hE⟩ :=
    exists_mem_weakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos hP hpos he hψ hc hR
      ⌈t + s⌉₊
  obtain ⟨D, hD⟩ := hE (t - ⌈t + s⌉₊)
  refine ⟨_, hw G hG hrG, C * |D|, fun r u ↦ ?_⟩
  have h : A 0 r u - (w r • G r) u = -A 0 r (G r u - (r : ℂ) • P (G r u) - u) := by
    have h1 : Q r (G r u - (r : ℂ) • P (G r u)) = G r u := by
      simpa only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self] using congr($(hl r r.property) (G r u))
    simp only [hA, LinearMap.smul_apply, map_sub _ _ u, h1, neg_sub]
  rw [h, map_neg, norm_neg, mul_assoc]
  refine (hC r r.property _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have h2 := hD r u
  rw [sub_add_cancel] at h2
  exact h2.trans (mul_le_mul (le_abs_self D) (norm_chartReading_le_of_le he ψ
    (by linarith [Nat.le_ceil (t + s)]) u) (norm_nonneg _) (abs_nonneg D))

omit hψ [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] in
/-- If `r Q(r)` is bounded on the Sobolev scale, so is the inverse `Q(r)` of `1 - r P`, since
`Q(r) = 1 + P (r Q(r))`. -/
private theorem UniformBdd.of_smul_inverse (hPb : UniformBdd R he ψ fun _ ↦ P)
    (hrQb : UniformBdd R he ψ fun r ↦ r • Q r) (hr : ∀ r ∈ R, (1 - r • P) * Q r = 1) :
    UniformBdd R he ψ Q := fun s ↦ by
  obtain ⟨t, C, hC0, hC⟩ := (hPb.mul hrQb) s
  refine ⟨max s t, 1 + C, by positivity, fun r hrR u ↦ ?_⟩
  have h : Q r u = u + (P * r • Q r) u := by
    have := congr($(hr r hrR) u)
    simp only [sub_mul, one_mul, smul_mul_assoc, LinearMap.sub_apply, one_apply_eq_self] at this
    rw [mul_smul_comm]
    exact sub_eq_iff_eq_add.1 this
  rw [h, map_add, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_chartReading_le_of_le he ψ (le_max_left _ _) u)
    ((hC r hrR u).trans (mul_le_mul_of_nonneg_left
      (norm_chartReading_le_of_le he ψ (le_max_right _ _) u) hC0)))

/-- The common setup of the two main theorems: an operator with positive principal symbol on a
compact manifold is classical and elliptic, and bounded on the Sobolev scale. -/
private theorem isClassicalElliptic_and_uniformBdd_of_pos
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ) :
    IsClassicalElliptic d P ∧ P ∈ classicalPseudodifferentialOperators d ∧
      UniformBdd R he ψ fun _ ↦ P := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  have hPe : IsClassicalElliptic d P :=
    isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ (hpos x ξ hξ).ne'
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  exact ⟨hPe, hP, uniformBdd_const_of_mem hψ hP⟩

omit hψ [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] in
/-- A family on `R` is the restriction of a family on `ℂ`. -/
private theorem exists_eq_restrict
    (Q : R → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ Q' : ℂ → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      (fun r : R ↦ Q' r) = Q :=
  ⟨Function.extend Subtype.val Q 0, funext fun r ↦ Subtype.val_injective.extend_apply Q 0 r⟩

variable {δ c : ℝ} (hδ : 0 < δ)
  (hseg : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)
  (hc : c < 1) (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) (hd : 0 < d)
  (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
    0 < classicalPrincipalSymbol d P x ξ)
  {Q : R → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  (hl : ∀ r : R, Q r * (1 - (r : ℂ) • P) = 1) (hr : ∀ r : R, (1 - (r : ℂ) • P) * Q r = 1)

include hδ hseg hc hR hd hpos hl hr

/-- **The exact resolvent is weakly parametric.** Let `P` have a positive principal symbol of order
`d > 0` on a compact manifold and let `Q(r)`, `r ∈ R`, be two-sided inverses of `1 - r P`. If for
some `s` and `t`

`‖Q(r) u‖_{H^s(M)} ≤ C ‖u‖_{H^t(M)}`

with `C` independent of `r ∈ R` and of the smooth function `u`, then `(Q(r))` is a weakly parametric
pseudodifferential operator of frequency order `0` and anisotropy `d`.

The set `R` is open, lies in a sector `re r ≤ c |r|` with `c < 1`, and from each of its points it
contains a segment of a fixed length `δ > 0`; see
`TauCeti.exists_forall_add_mul_mem_of_forall_mul_mem` for sectors and
`TauCeti.exists_forall_add_mul_mem_inter_ball` for truncated sectors. -/
theorem mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one
    (hQ : ∃ s t C : ℝ, ∀ (r : R) u,
      ‖chartReading he ψ s (Q r u)‖ ≤ C * ‖chartReading he ψ t u‖) :
    Q ∈ weakParameterPseudodifferentialOperators R d 0 := by
  obtain ⟨Q, rfl⟩ := exists_eq_restrict Q
  replace hl (r : ℂ) (h : r ∈ R) : Q r * (1 - r • P) = 1 := hl ⟨r, h⟩
  replace hr (r : ℂ) (h : r ∈ R) : (1 - r • P) * Q r = 1 := hr ⟨r, h⟩
  obtain ⟨hPe, hP, hPb⟩ := isClassicalElliptic_and_uniformBdd_of_pos (R := R) hψ hpos
  have hQb : UniformBdd R he ψ Q :=
    .of_commute hψ hd hP hPe (fun r hrR ↦ commute_of_inverse (hl r hrR) (hr r hrR))
      (let ⟨s, t, C, hC⟩ := hQ; ⟨s, t, C, fun r h ↦ hC ⟨r, h⟩⟩)
  have := mem_weakParameterPseudodifferentialOperators_of_eq_smul hψ hδ hseg hc hR hP hpos hl
    (m := 0) (fun _ ↦ 1) (fun G hG _ ↦ by simpa using hG)
    (A := fun j r ↦ (j.factorial : ℂ) • (P ^ j * Q r ^ (j + 1))) (fun r ↦ by simp)
    (fun j ↦ ((hPb.pow j).mul (hQb.pow (j + 1))).const_smul _) (fun j ↦ by
      have h := (strongDeriv_pow_inverse hPb hQb hl hr j (j + 1)).const_smul (j.factorial : ℂ)
      have hj : (j.factorial : ℂ) * (j + 1 : ℕ) = ((j + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
      simp only [smul_smul, hj] at h
      exact h)
  simpa using this

/-- **The exact resolvent has order `-d`.** Let `P` have a positive principal symbol of order
`d > 0` on a compact manifold and let `Q(r)`, `r ∈ R`, be two-sided inverses of `1 - r P`. If for
some `s` and `t`

`‖r Q(r) u‖_{H^s(M)} ≤ C ‖u‖_{H^t(M)}`

with `C` independent of `r ∈ R` and of the smooth function `u`, then `(r Q(r))`, which is
`-(P - r⁻¹)⁻¹`, is a weakly parametric pseudodifferential operator of frequency order `-d` and
anisotropy `d`. The conditions on `R` are those of
`TauCeti.mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`. -/
theorem smul_mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one
    (hQ : ∃ s t C : ℝ, ∀ (r : R) u,
      ‖chartReading he ψ s ((r : ℂ) • Q r u)‖ ≤ C * ‖chartReading he ψ t u‖) :
    (fun r : R ↦ (r : ℂ) • Q r) ∈ weakParameterPseudodifferentialOperators R d (-d) := by
  obtain ⟨Q, rfl⟩ := exists_eq_restrict Q
  replace hl (r : ℂ) (h : r ∈ R) : Q r * (1 - r • P) = 1 := hl ⟨r, h⟩
  replace hr (r : ℂ) (h : r ∈ R) : (1 - r • P) * Q r = 1 := hr ⟨r, h⟩
  obtain ⟨hPe, hP, hPb⟩ := isClassicalElliptic_and_uniformBdd_of_pos (R := R) hψ hpos
  have hrQb : UniformBdd R he ψ fun r ↦ r • Q r :=
    .of_commute hψ hd hP hPe
      (fun r hrR ↦ (commute_of_inverse (hl r hrR) (hr r hrR)).smul_right r)
      (let ⟨s, t, C, hC⟩ := hQ; ⟨s, t, C, fun r h ↦ hC ⟨r, h⟩⟩)
  have hQb : UniformBdd R he ψ Q := .of_smul_inverse hPb hrQb hr
  refine mem_weakParameterPseudodifferentialOperators_of_eq_smul hψ hδ hseg hc hR hP hpos hl
    id (fun G _ hG ↦ hG)
    (A := fun j r ↦ j.casesOn (r • Q r)
      fun j ↦ ((j + 1).factorial : ℂ) • (P ^ j * Q r ^ (j + 2))) (fun r ↦ rfl) ?_ ?_
  · rintro (_ | j)
    · exact hrQb
    · exact ((hPb.pow j).mul (hQb.pow (j + 2))).const_smul _
  · rintro (_ | j)
    · -- `(r Q)' = Q + r P Q² = Q²`.
      intro s u r hrR
      have h := StrongDeriv.id_smul (strongDeriv_inverse hQb hl hr) s u r hrR
      have hQ2 : Q r ^ 2 = r • (P * Q r ^ 2) + Q r := by
        have := congr($(hr r hrR) * Q r)
        rw [mul_assoc, ← pow_two, sub_mul, one_mul, one_mul, smul_mul_assoc] at this
        exact sub_eq_iff_eq_add'.1 this
      beta_reduce at h
      rw [← hQ2] at h
      simpa using h
    · have h := (strongDeriv_pow_inverse hPb hQb hl hr j (j + 2)).const_smul
        ((j + 1).factorial : ℂ)
      have hj : ((j + 1).factorial : ℂ) * (j + 2 : ℕ) = ((j + 1 + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ (j + 1), Nat.cast_mul, mul_comm]
      simp only [smul_smul, hj] at h
      exact h

end Elliptic

section Nonneg

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {d δ c : ℝ}
  {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] in
/-- For a nonnegative `P` the operators `1 - r P` are bounded below in `L²(M, μ)`, uniformly in a
sector `re r ≤ c |r|` with `c < 1`. -/
private theorem exists_pos_mul_norm_toL2_le (hc : c < 1)
    (hnonneg : ∀ u, 0 ≤ ∫ x, ⟪P u x, u x⟫_ℂ ∂μ) :
    ∃ k : ℝ, 0 < k ∧ ∀ r : ℂ, r.re ≤ c * ‖r‖ → ∀ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      k * ‖ContMDiffMap.toL2 μ v‖ ≤ ‖ContMDiffMap.toL2 μ ((1 - r • P) v)‖ := by
  have hk : 0 < (1 - max c (-1)) / 2 := by linarith [max_lt hc (by norm_num : (-1 : ℝ) < 1)]
  refine ⟨_, hk, fun r hr v ↦ ?_⟩
  have hq := hnonneg v
  rw [← ContMDiffMap.inner_toL2] at hq
  set V := ContMDiffMap.toL2 μ v
  obtain ⟨q, hq0, hqe⟩ : ∃ q : ℝ, 0 ≤ q ∧ ⟪ContMDiffMap.toL2 μ (P v), V⟫_ℂ = q :=
    ⟨_, (Complex.nonneg_iff.1 hq).1, Complex.ext rfl (Complex.nonneg_iff.1 hq).2.symm⟩
  have h1 : ⟪ContMDiffMap.toL2 μ ((1 - r • P) v), V⟫_ℂ =
      ((‖V‖ ^ 2 : ℝ) : ℂ) - (starRingEnd ℂ) r * q := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, map_sub,
      map_smul, inner_sub_left, inner_smul_left, hqe]
    simp [V]
  -- The distance from `‖V‖²` to the sector bounds the inner product from below.
  have h2 := Complex.mul_add_norm_le_norm_ofReal_sub (t := ‖V‖ ^ 2)
    (z := (starRingEnd ℂ) r * q) (sq_nonneg _)
    (by
      rw [Complex.re_mul_ofReal, Complex.conj_re, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hq0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr hq0)
  rw [← h1] at h2
  have h3 : (1 - max c (-1)) / 2 * ‖V‖ ^ 2 ≤ ‖ContMDiffMap.toL2 μ ((1 - r • P) v)‖ * ‖V‖ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hk.le).trans
      (h2.trans (norm_inner_le_norm _ _))
  rcases (norm_nonneg V).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · rw [pow_two, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 h

/-- **Invertibility of `1 - r P` for a nonnegative elliptic operator.** Let `P` be elliptic of order
`d > 0` on a compact manifold with a smooth positive density measure `μ`, with `0 ≤ ∫ ⟪P u, u⟫ dμ`
for every smooth `u`. Then `1 - r P` is bijective on the smooth functions for every complex number
`r` which is not a positive real. -/
theorem IsClassicalElliptic.isUnit_one_sub_smul_of_nonneg (hPe : IsClassicalElliptic d P)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hd : 0 < d)
    (hnonneg : ∀ u, 0 ≤ ∫ x, ⟪P u x, u x⟫_ℂ ∂μ) {r : ℂ} (hr : ¬0 < r) : IsUnit (1 - r • P) := by
  rcases eq_or_ne r 0 with rfl | h0
  · simp
  have h : r⁻¹ ∉ spectrum ℂ P := fun h ↦ hr <| inv_pos.1 <|
    (hPe.spectrum_subset_Ici_zero_of_nonneg hμ hd hnonneg h).lt_of_ne (inv_ne_zero h0).symm
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at h
  simpa [smul_sub, smul_smul, Units.smul_def, h0] using h.smul (Units.mk0 r h0)

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hnonneg : ∀ u, 0 ≤ ∫ x, ⟪P u x, u x⟫_ℂ ∂μ) (hc : c < 1) (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖)

include hμ hnonneg hc hR

/-- In a sector `re r ≤ c |r|` with `c < 1`, which contains no positive real, `1 - r P` is
invertible for a nonnegative elliptic `P`. -/
private theorem IsClassicalElliptic.isUnit_one_sub_smul_of_mem (hPe : IsClassicalElliptic d P)
    (hd : 0 < d) (r : R) : IsUnit (1 - (r : ℂ) • P) :=
  hPe.isUnit_one_sub_smul_of_nonneg hμ hd hnonneg fun h ↦ by
    have hr := hR r r.property
    have hre : (r : ℂ).re = ‖(r : ℂ)‖ := congr(Complex.re $(Complex.eq_coe_norm_of_nonneg h.le))
    rw [hre] at hr
    nlinarith [norm_pos_iff.2 h.ne']

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- For a nonnegative `P`, the inverses of `1 - r P` are uniformly bounded on `H⁰(M)`. -/
private theorem exists_norm_chartReading_zero_le_of_nonneg
    (hu : ∀ r : R, IsUnit (1 - (r : ℂ) • P))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) :
    ∃ C : ℝ, ∀ (r : R) u, ‖chartReading he ψ 0 (Ring.inverse (1 - (r : ℂ) • P) u)‖ ≤
      C * ‖chartReading he ψ 0 u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_zero_le_norm_toLp he ψ hμ
  obtain ⟨D, hD⟩ := exists_norm_toLp_le_norm_chartReading_zero he ψ hμ hψ
  simp only [← ContMDiffMap.toL2_apply] at hC hD
  obtain ⟨k, hk, hkP⟩ := exists_pos_mul_norm_toL2_le (μ := μ) hc hnonneg
  refine ⟨|C| * (k⁻¹ * D), fun r u ↦ (hC _).trans ?_⟩
  have h := hkP r (hR r r.property) (Ring.inverse (1 - (r : ℂ) • P) u)
  have hQu : (1 - (r : ℂ) • P) (Ring.inverse (1 - (r : ℂ) • P) u) = u := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congr($(Ring.mul_inverse_cancel _ (hu r)) u)
  rw [hQu, mul_comm, ← le_div_iff₀ hk, div_eq_inv_mul] at h
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (le_abs_self C) (h.trans (mul_le_mul_of_nonneg_left (hD u) (by positivity)))
    (norm_nonneg _) (abs_nonneg C)

/-- The common part of the theorems for a nonnegative elliptic `P`: a finite chart partition of
`M` in which the inverses of `1 - r P` are bounded on `H⁰(M)` uniformly in `r`, and the positivity
of the principal symbol of `P`. -/
private theorem exists_chartPartition_of_nonneg (hPe : IsClassicalElliptic d P) (hd : 0 < d) :
    ∃ (N : ℕ) (e : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) ∧
      (∃ C : ℝ, ∀ (r : R) u, ‖chartReading he ψ 0 (Ring.inverse (1 - (r : ℂ) • P) u)‖ ≤
        C * ‖chartReading he ψ 0 u‖) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        0 < classicalPrincipalSymbol d P x ξ := by
  obtain ⟨N, x, ρ, hρ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  have hψ (y : M) := hρ y (mem_univ y)
  exact ⟨N, _, _, ρ, hψ, exists_norm_chartReading_zero_le_of_nonneg hμ hnonneg hc hR
      (hPe.isUnit_one_sub_smul_of_mem hμ hnonneg hc hR hd) hψ,
    fun y _ hξ ↦ hPe.classicalPrincipalSymbol_pos hμ.isPositiveDensityMeasure
      (fun f _ ↦ hnonneg f) y hξ⟩

variable (hPe : IsClassicalElliptic d P) (hd : 0 < d) (hδ : 0 < δ)
  (hseg : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)

include hPe hd hδ hseg

/-- **The inverses of `1 - r P` are weakly parametric.** Let `P` be elliptic of order `d > 0` on a
compact manifold with a smooth positive density measure `μ`, with `0 ≤ ∫ ⟪P u, u⟫ dμ` for every
smooth `u`. Then `((1 - r P)⁻¹)` for `r ∈ R` is a weakly parametric pseudodifferential operator of
frequency order `0` and anisotropy `d`. The inverses exist by
`TauCeti.IsClassicalElliptic.isUnit_one_sub_smul_of_nonneg`.

The set `R` is open, lies in a sector `re r ≤ c |r|` with `c < 1`, and from each of its points it
contains a segment of a fixed length `δ > 0`; see
`TauCeti.exists_forall_add_mul_mem_of_forall_mul_mem` for sectors and
`TauCeti.exists_forall_add_mul_mem_inter_ball` for truncated sectors. -/
theorem IsClassicalElliptic.inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators :
    (fun r : R ↦ Ring.inverse (1 - (r : ℂ) • P)) ∈
      weakParameterPseudodifferentialOperators R d 0 := by
  have hu := hPe.isUnit_one_sub_smul_of_mem hμ hnonneg hc hR hd
  obtain ⟨N, e, he, ψ, hψ, ⟨C, hC⟩, hpos⟩ :=
    exists_chartPartition_of_nonneg hμ hnonneg hc hR hPe hd
  exact mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one hψ hδ hseg hc hR
    hd hpos (fun r ↦ Ring.inverse_mul_cancel _ (hu r)) (fun r ↦ Ring.mul_inverse_cancel _ (hu r))
    ⟨0, 0, C, hC⟩

/-- **The operators `r (1 - r P)⁻¹` have order `-d`.** Under the hypotheses of
`IsClassicalElliptic.inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators`, if moreover
`R` is bounded, that is, the spectral parameters `1 / r` stay away from `0`, then
`(r (1 - r P)⁻¹)` is a weakly parametric pseudodifferential operator of frequency order `-d` and
anisotropy `d`. -/
theorem IsClassicalElliptic.smul_inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators
    (hb : Bornology.IsBounded (R : Set ℂ)) :
    (fun r : R ↦ (r : ℂ) • Ring.inverse (1 - (r : ℂ) • P)) ∈
      weakParameterPseudodifferentialOperators R d (-d) := by
  have hu := hPe.isUnit_one_sub_smul_of_mem hμ hnonneg hc hR hd
  obtain ⟨N, e, he, ψ, hψ, ⟨C, hC⟩, hpos⟩ :=
    exists_chartPartition_of_nonneg hμ hnonneg hc hR hPe hd
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  refine smul_mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one hψ hδ hseg
    hc hR hd hpos (fun r ↦ Ring.inverse_mul_cancel _ (hu r))
    (fun r ↦ Ring.mul_inverse_cancel _ (hu r)) ⟨0, 0, |B| * C, fun r u ↦ ?_⟩
  rw [map_smul, norm_smul, mul_assoc]
  exact mul_le_mul ((hB r r.property).trans (le_abs_self B)) (hC r u) (norm_nonneg _)
    (abs_nonneg B)

/-- **The resolvent of a nonnegative elliptic operator is weakly parametric.** Let `P` be elliptic
of order `d > 0` on a compact manifold with a smooth positive density measure `μ`, with
`0 ≤ ∫ ⟪P u, u⟫ dμ` for every smooth `u`, and let `R` be a bounded open set as in
`IsClassicalElliptic.inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators` which does
not contain `0`. Then the resolvent `(1 / r - P)⁻¹`, which exists for every `r ∈ R`, is a weakly
parametric pseudodifferential operator of frequency order `-d` and anisotropy `d`. -/
theorem IsClassicalElliptic.resolvent_inv_mem_weakParameterPseudodifferentialOperators
    (hb : Bornology.IsBounded (R : Set ℂ)) (h0 : (0 : ℂ) ∉ R) :
    (fun r : R ↦ resolvent P (r : ℂ)⁻¹) ∈ weakParameterPseudodifferentialOperators R d (-d) := by
  convert hPe.smul_inverse_one_sub_smul_mem_weakParameterPseudodifferentialOperators hμ hnonneg hc
    hR hd hδ hseg hb using 2 with r
  have hr : (r : ℂ) ≠ 0 := fun h ↦ h0 (h ▸ r.property)
  have hu := hPe.isUnit_one_sub_smul_of_mem hμ hnonneg hc hR hd r
  -- `1 / r - P = (1 / r) (1 - r P)`, so `1 / r` is a resolvent point of `P`, and
  -- `(1 / r - P) (r (1 - r P)⁻¹) = 1`.
  have hsub : algebraMap ℂ (Module.End ℂ _) (r : ℂ)⁻¹ - P =
      (r : ℂ)⁻¹ • (1 - (r : ℂ) • P) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul, Algebra.algebraMap_eq_smul_one]
  have hres : (r : ℂ)⁻¹ ∈ resolventSet ℂ P := by
    rw [spectrum.mem_resolventSet_iff, hsub, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.2 (inv_ne_zero hr)).map _).mul hu
  rw [spectrum.resolvent_eq_iff_mul_left_eq_one hres, hsub, smul_mul_smul_comm,
    inv_mul_cancel₀ hr, one_smul, Ring.mul_inverse_cancel _ hu]

end Nonneg

end TauCeti
