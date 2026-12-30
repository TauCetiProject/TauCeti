/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.MeasureTheory.Group.Height
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Seminorm
import TauCeti.RepresentationTheory.Automorphic.SchwartzFunction

/-!
# Integrability of adelic Schwartz functions against functions of moderate growth

Let `K` be a height on `G × Gf`, where `G` is a real Lie group and `Gf` a locally profinite group,
and let `Φ` be an adelic Schwartz function: compactly supported and locally constant in the finite
variable, and with all its archimedean derivatives of rapid decay relative to `K (·, 1)`. Then `Φ`
decays faster than every power of `K` on `G × Gf`.

Suppose that some negative power of `K (·, 1)` is integrable for the measure `μ` on `G`, and let `ν`
be an s-finite measure on `Gf`, finite on compact sets, for instance a Haar measure on a second
countable `Gf`. If `φ` is a measurable function on `G × Gf` with `φ = O(K ^ N)`, then the products
of `φ` with the translates `p ↦ Φ (x⁻¹ * p)` are integrable for `μ × ν`, and they are dominated by
one integrable function as long as `x` stays in a compact set. This is the estimate behind the
absolute convergence of `∫ Φ p * φ (x * p) d(μ × ν)(p)` and behind differentiating it under the
integral sign.

## Main results

* `TauCeti.AdelicSchwartzFunction.exists_forall_pow_mul_norm_le`: `K ^ r * ‖Φ‖` is bounded.
* `TauCeti.AdelicSchwartzFunction.exists_integrable_forall_norm_mul_le`: the locally uniform
  domination.
* `TauCeti.AdelicSchwartzFunction.integrable_mul`: absolute convergence.
* `TauCeti.AdelicSchwartzFunction.integrable_pow_mul_norm`: `K ^ k * ‖Φ‖` is integrable.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.8, eq. (2.5.8.6), p. 18.
-/

public section

open Asymptotics MeasureTheory Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf] {K : GroupHeight (G × Gf)}

/-- **Decay on the product.** An adelic Schwartz function decays faster than every power of the
height `K` on `G × Gf`, not only of its restriction to `G`. -/
theorem exists_forall_pow_mul_norm_le (Φ : AdelicSchwartzFunction I K.restrictFst Gf) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, K p ^ r * ‖Φ p‖ ≤ B := by
  obtain ⟨-, -, -, h⟩ := (exists_coe_eq_iff_height_prod K).1 ⟨Φ, rfl⟩
  obtain ⟨B, hB⟩ := h r [] []
  simp only [invariantDeriv_nil_nil] at hB
  exact ⟨B, (mul_nonneg (pow_nonneg (K.nonneg _) r) (norm_nonneg _)).trans (hB 1 1),
    fun p ↦ hB p.1 p.2⟩

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  (hK : K.restrictFst.HasIntegrableInvPow μ)
  [MeasurableSpace Gf] [BorelSpace Gf] {ν : Measure Gf} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
  {φ : G × Gf → ℂ} {N : ℝ} (hφ : φ =O[⊤] fun p ↦ K p ^ N)
include hK hφ

/-- **Locally uniform domination.** If `φ = O(K ^ N)`, then the functions `p ↦ Φ (x⁻¹ * p) * φ p`,
for `x` in a compact set `Q`, are dominated by one integrable function. -/
theorem exists_integrable_forall_norm_mul_le (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    {Q : Set (G × Gf)} (hQ : IsCompact Q) :
    ∃ b : G × Gf → ℝ, Integrable b (μ.prod ν) ∧ ∀ x ∈ Q, ∀ p, ‖Φ (x⁻¹ * p) * φ p‖ ≤ b p := by
  obtain ⟨S, hS⟩ := Φ.exists_compacts_forall_eq_zero
  obtain ⟨r, hr⟩ := hK.exists_integrableOn_univ_prod (ν := ν)
  obtain ⟨A, hA, hφ⟩ := hφ.exists_nonneg
  obtain ⟨C, hC, hmul⟩ := K.exists_forall_mem_mul_le hQ
  obtain ⟨B, hB₀, hB⟩ := Φ.exists_forall_pow_mul_norm_le (r + ⌈N⌉₊)
  have hS' : IsCompact (closure (Prod.snd '' Q * (S : Set Gf))) :=
    ((hQ.image continuous_snd).mul S.isCompact).closure
  refine ⟨(univ ×ˢ closure (Prod.snd '' Q * (S : Set Gf))).indicator
    fun p ↦ C ^ (r + ⌈N⌉₊) * B * A * (K p ^ r)⁻¹, ?_, fun x hx p ↦ ?_⟩
  · exact (integrable_indicator_iff (MeasurableSet.univ.prod isClosed_closure.measurableSet)).2
      ((hr _ hS' isClosed_closure.measurableSet).const_mul _)
  have hKp := K.pos p
  by_cases hp : x⁻¹.2 * p.2 ∈ S
  · have hmem : p ∈ (univ : Set G) ×ˢ closure (Prod.snd '' Q * (S : Set Gf)) :=
      ⟨mem_univ _, subset_closure ⟨x.2, ⟨x, hx, rfl⟩, _, hp, by simp⟩⟩
    have h₁ : K p ^ (r + ⌈N⌉₊) * ‖Φ (x⁻¹ * p)‖ ≤ C ^ (r + ⌈N⌉₊) * B := calc
      _ ≤ (C * K (x⁻¹ * p)) ^ (r + ⌈N⌉₊) * ‖Φ (x⁻¹ * p)‖ := by
        gcongr
        simpa using (hmul x hx (x⁻¹ * p)).1.1
      _ = C ^ (r + ⌈N⌉₊) * (K (x⁻¹ * p) ^ (r + ⌈N⌉₊) * ‖Φ (x⁻¹ * p)‖) := by ring
      _ ≤ _ := by gcongr; exact hB _
    have h₂ : ‖φ p‖ ≤ A * K p ^ ⌈N⌉₊ := by
      refine (isBigOWith_top.1 hφ p).trans ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hKp.le N), ← Real.rpow_natCast]
      gcongr
      · exact K.one_le p
      · exact Nat.le_ceil N
    rw [indicator_of_mem hmem, norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖Φ (x⁻¹ * p)‖ * ‖φ p‖ * K p ^ r
        ≤ ‖Φ (x⁻¹ * p)‖ * (A * K p ^ ⌈N⌉₊) * K p ^ r := by gcongr
      _ = K p ^ (r + ⌈N⌉₊) * ‖Φ (x⁻¹ * p)‖ * A := by ring
      _ ≤ _ := by gcongr
  · rw [show Φ (x⁻¹ * p) = 0 from hS _ _ hp, zero_mul, norm_zero]
    exact indicator_nonneg (fun p _ ↦ by have := K.pos p; positivity) p

/-- **Absolute convergence.** If some negative power of `K (·, 1)` is `μ`-integrable, then the
product `Φ * φ` of an adelic Schwartz function and an almost everywhere strongly measurable function
`φ = O(K ^ N)` is integrable for `μ × ν`. For a translate of `Φ` apply this to
`TauCeti.AdelicSchwartzFunction.leftTranslate x Φ`. -/
theorem integrable_mul (hφm : AEStronglyMeasurable φ (μ.prod ν))
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) :
    Integrable (fun p ↦ Φ p * φ p) (μ.prod ν) := by
  obtain ⟨b, hb, h⟩ := Φ.exists_integrable_forall_norm_mul_le hK hφ isCompact_singleton (ν := ν)
  exact hb.mono' (Φ.continuous.aestronglyMeasurable.mul hφm)
    (.of_forall fun p ↦ by simpa using h 1 rfl p)

omit hφ in
/-- **Integrability against powers of the height.** If some negative power of `K (·, 1)` is
`μ`-integrable, then `K ^ k * ‖Φ‖` is integrable for `μ × ν`, for every natural number `k`. -/
theorem integrable_pow_mul_norm (Φ : AdelicSchwartzFunction I K.restrictFst Gf) (k : ℕ) :
    Integrable (fun p ↦ K p ^ k * ‖Φ p‖) (μ.prod ν) :=
  (integrable_mul hK (N := k) (φ := fun p ↦ ((K p ^ k : ℝ) : ℂ))
    (isBigO_of_le ⊤ fun p ↦ by simp)
    (Complex.continuous_ofReal.comp (K.continuous.pow k)).aestronglyMeasurable Φ).norm.congr
      (.of_forall fun p ↦ by simp [abs_of_nonneg (K.nonneg p), mul_comm])

end TauCeti.AdelicSchwartzFunction
