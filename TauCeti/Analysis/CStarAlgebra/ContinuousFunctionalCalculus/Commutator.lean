/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Normed.Algebra.Commutator

/-!
# Asymptotic commutation through the continuous functional calculus

Let `e i` be elements of a C⋆-algebra indexed along a filter, and suppose that the commutators
`e i * x - x * e i` with a fixed element `x` tend to `0`. If the `e i` are self-adjoint with
spectrum in a fixed interval `[a, b]`, then `f (e i) * x - x * f (e i)` tends to `0` for every
continuous `f` on `[a, b]`. For polynomials this only needs the `e i` to be bounded, and holds in
every normed algebra (`TauCeti.tendsto_aeval_commutator`); the general case
follows from the Weierstrass approximation theorem. For square roots of bounded positive elements,
`Finset.exists_pos_forall_norm_sqrt_commutator_lt` gives the uniform finite-set estimate.

The main use is for quasicentral approximate units, whose square roots are again quasicentral.

## Main statements

* `Finset.exists_pos_forall_norm_cfc_commutator_lt`: uniform estimates on finite sets.
* `TauCeti.tendsto_cfc_commutator`: asymptotic commutation passes to continuous functions.
* `TauCeti.tendsto_sqrt_commutator`: asymptotic commutation passes to square roots of bounded
  positive elements.
-/

public section

open Filter Topology Polynomial

namespace TauCeti

variable {ι A : Type*} {l : Filter ι}

/-- **Asymptotic commutation through the continuous functional calculus.** If the self-adjoint
elements `e i` have spectrum in `[a, b]` and asymptotically commute with `x`, then so do the
elements `f (e i)`, for every real function `f` continuous on `[a, b]`. -/
theorem tendsto_cfc_commutator [CStarAlgebra A] {e : ι → A} {x : A} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hsa : ∀ᶠ i in l, IsSelfAdjoint (e i))
    (hs : ∀ᶠ i in l, spectrum ℝ (e i) ⊆ Set.Icc a b)
    (h : Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) :
    Tendsto (fun i => cfc f (e i) * x - x * cfc f (e i)) l (𝓝 0) := by
  have hM : ∀ᶠ i in l, ‖e i‖ ≤ max |a| |b| := by
    filter_upwards [hsa, hs] with i hi his
    rw [← cfc_id ℝ (e i)]
    exact norm_cfc_le (by positivity) fun t ht => abs_le_max_abs_abs (his ht).1 (his ht).2
  have hO : e =O[l] (1 : ι → ℝ) := .of_bound (max |a| |b|) (by
    simpa only [Pi.one_apply, norm_one, mul_one] using hM)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * (‖x‖ + 1)) with hδ
  have hx := norm_nonneg x
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf δ hδ0
  filter_upwards [hsa, hs, Metric.tendsto_nhds.mp (tendsto_aeval_commutator hO h p) (ε / 2)
    (half_pos hε)] with i hi his hip
  rw [dist_zero_right] at hip ⊢
  have hd : ‖cfc f (e i) - aeval (e i) p‖ ≤ δ := by
    rw [← cfc_polynomial p (e i), ← cfc_sub f p.eval (e i) (hf.mono his)]
    exact norm_cfc_le hδ0.le fun t ht => by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp t (his ht)).le
  set d := cfc f (e i) - aeval (e i) p with hdd
  have hsplit : cfc f (e i) * x - x * cfc f (e i) =
      (aeval (e i) p * x - x * aeval (e i) p) + (d * x - x * d) := by
    rw [hdd]; noncomm_ring
  have h4 : ‖d * x - x * d‖ ≤ 2 * δ * ‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le d x, norm_mul_le x d]
  have h5 : 2 * δ * ‖x‖ ≤ ε / 2 := by
    rw [hδ]; field_simp; nlinarith
  rw [hsplit]
  linarith [norm_add_le (aeval (e i) p * x - x * aeval (e i) p) (d * x - x * d)]

/-- If the positive elements `e i` are bounded and asymptotically commute with `x`, then so do their
square roots. -/
theorem tendsto_sqrt_commutator [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {e : ι → A}
    {x : A} {M : ℝ} (he : ∀ᶠ i in l, 0 ≤ e i) (hM : ∀ᶠ i in l, ‖e i‖ ≤ M)
    (h : Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) :
    Tendsto (fun i => CFC.sqrt (e i) * x - x * CFC.sqrt (e i)) l (𝓝 0) := by
  refine (tendsto_cfc_commutator (a := 0) (b := M) Real.continuous_sqrt.continuousOn
    (he.mono fun i hi => hi.isSelfAdjoint) ?_ h).congr' ?_
  · filter_upwards [he, hM] with i hi hiM t ht
    refine ⟨spectrum_nonneg_of_nonneg hi ht, ?_⟩
    exact (le_abs_self t).trans
      ((IsometricContinuousFunctionalCalculus.norm_spectrum_le _ ht hi.isSelfAdjoint).trans hiM)
  · filter_upwards [he] with i hi
    rw [CFC.sqrt_eq_real_sqrt (e i) hi, cfcₙ_eq_cfc]

end TauCeti

namespace Finset

variable {E : Type*} [CStarAlgebra E]

/-- Uniform finite-set commutator control for any real function continuous on a fixed
interval containing the spectrum of the self-adjoint element. -/
theorem exists_pos_forall_norm_cfc_commutator_lt (F : Finset E) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : E, IsSelfAdjoint t → spectrum ℝ t ⊆ Set.Icc a b →
      (∀ x ∈ F, ‖t * x - x * t‖ < δ) → ∀ x ∈ F, ‖cfc f t * x - x * cfc f t‖ < ε := by
  let c : E → F → E := fun t x => t * x - x * t
  let l : Filter E := (𝓝 0).comap c ⊓ 𝓟 {t | IsSelfAdjoint t ∧ spectrum ℝ t ⊆ Set.Icc a b}
  have hl : ∀ᶠ t in l, IsSelfAdjoint t ∧ spectrum ℝ t ⊆ Set.Icc a b :=
    mem_inf_of_right (mem_principal_self _)
  have hc : Tendsto c l (𝓝 0) := tendsto_comap.mono_left inf_le_left
  have h : ∀ᶠ t in l, ∀ x ∈ F, ‖cfc f t * x - x * cfc f t‖ < ε := by
    rw [eventually_all_finset]
    intro x hx
    have h := TauCeti.tendsto_cfc_commutator (e := fun t : E => t) (l := l) (x := x) hf
      (hl.mono fun _ h => h.1) (hl.mono fun _ h => h.2) (tendsto_pi_nhds.mp hc ⟨x, hx⟩)
    simpa using Metric.tendsto_nhds.mp h ε hε
  have hbasis := ((Metric.nhds_basis_ball (x := (0 : F → E))).comap c).inf_principal
    {t : E | IsSelfAdjoint t ∧ spectrum ℝ t ⊆ Set.Icc a b}
  obtain ⟨δ, hδ, hsub⟩ := hbasis.eventually_iff.mp h
  refine ⟨δ, hδ, fun t ht0 ht1 hcomm => hsub ⟨?_, ht0, ht1⟩⟩
  rw [Set.mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff hδ]
  exact fun x => hcomm x x.property

variable [PartialOrder E] [StarOrderedRing E]

/-- Given a finite set, sufficiently small commutators of a bounded positive element with
the set give uniformly small commutators of its square root with the set. -/
theorem exists_pos_forall_norm_sqrt_commutator_lt (F : Finset E) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : E, 0 ≤ t → ‖t‖ ≤ M → (∀ x ∈ F, ‖t * x - x * t‖ < δ) →
      ∀ x ∈ F, ‖CFC.sqrt t * x - x * CFC.sqrt t‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_norm_cfc_commutator_lt F (a := 0) (b := M)
    Real.continuous_sqrt.continuousOn hε
  refine ⟨δ, hδ, fun t ht hM => ?_⟩
  rw [CFC.sqrt_eq_real_sqrt t ht, cfcₙ_eq_cfc]
  refine h t ht.isSelfAdjoint fun s hs => ⟨spectrum_nonneg_of_nonneg ht hs, ?_⟩
  exact (le_abs_self s).trans
    ((IsometricContinuousFunctionalCalculus.norm_spectrum_le t hs ht.isSelfAdjoint).trans hM)

end Finset
