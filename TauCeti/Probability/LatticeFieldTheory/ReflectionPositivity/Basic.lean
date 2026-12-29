/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.NonnegForm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Reflection positivity of measures on spin configurations

Let `V` be a set of sites, `S` a measurable space of spins, `θ : V → V` a reflection of the sites
and `s ⊆ V` one half of them. A measure `μ` on the configurations `φ : V → S` is *reflection
positive* for `θ` and `s` if `∫ f(φ) conj (f(φ ∘ θ)) dμ ≥ 0` for every bounded measurable complex
function `f` of the spins in `s`. The half may contain sites fixed by `θ`: this is the case of a
reflection through vertices, while a reflection through edges exchanges `s` with its complement.

Product measures that are invariant under `θ` are reflection positive, and reflection positivity
is preserved by interactions of the form
`exp (A(φ) + A(φ ∘ θ) + ∑_i u_i(φ) u_i(φ ∘ θ))`, where `A` and the `u_i` are real functions of the
spins in `s`. The nearest-neighbour interaction with a nonnegative coupling has this form for the
reflections of an even-sided torus `(ℤ/2Lℤ)^d`, in hyperplanes through vertices and in hyperplanes
bisecting edges. The spins and the functions `A` and `u_i` may be unbounded.

## Main declarations

* `TauCeti.LatticeFieldTheory.IsReflectionPositive μ θ s`: reflection positivity.
  The defining inequality extends to unbounded functions
  (`IsReflectionPositive.integral_mul_conj_nonneg`).
* `TauCeti.LatticeFieldTheory.IsReflectionPositive.norm_integral_mul_conj_sq_le`: the
  Cauchy–Schwarz inequality for the form `(f, g) ↦ ∫ f(φ) conj (g(φ ∘ θ)) dμ` on measurable
  functions of the spins in `s`, if the integrands for `(f, f)`, `(g, f)` and `(g, g)` are
  integrable. If the one for `(f, g)` is integrable too, the form is Hermitian on `f` and `g`
  (`IsReflectionPositive.integral_mul_conj_symm`).
* `TauCeti.LatticeFieldTheory.isReflectionPositive_pi`: product measures are reflection positive.
* `TauCeti.LatticeFieldTheory.IsReflectionPositive.withDensity_ofReal`: reflection positivity is
  preserved by a nonnegative density of the form `∑_k c_k(φ) conj (c_k(φ ∘ θ))` with integrable
  terms, where the `c_k` are measurable functions of the spins in `s`.
* `TauCeti.LatticeFieldTheory.IsReflectionPositive.tilted`: reflection positivity is preserved by
  the exponential interactions above.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79–95.
* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Section 2.7, Propositions 2.14
  and 2.15.
* S. Friedli, Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Chapter 10.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.LatticeFieldTheory

variable {V S : Type*} [MeasurableSpace S] {μ : Measure (V → S)} {θ : V → V} {s : Set V}

/-- A measure `μ` on spin configurations `φ : V → S` is reflection positive for the reflection
`θ : V → V` and the half `s` of the sites if `∫ f(φ) conj (f(φ ∘ θ)) dμ ≥ 0` for every bounded
measurable complex function `f` that depends only on the spins in `s`. -/
def IsReflectionPositive (μ : Measure (V → S)) (θ : V → V) (s : Set V) : Prop :=
  ∀ f : (V → S) → ℂ, Measurable f → (∃ C, ∀ φ, ‖f φ‖ ≤ C) → DependsOn f s →
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ

/-- Reflection positivity, spelled out. -/
theorem isReflectionPositive_iff : IsReflectionPositive μ θ s ↔
    ∀ f : (V → S) → ℂ, Measurable f → (∃ C, ∀ φ, ‖f φ‖ ≤ C) → DependsOn f s →
      0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ := by
  rw [IsReflectionPositive]

/-! ### Auxiliary facts -/

private theorem measurable_mul_conj {f g : (V → S) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (θ : V → V) : Measurable fun φ ↦ f φ * conj (g (φ ∘ θ)) :=
  hf.mul (Complex.continuous_conj.measurable.comp
    (hg.comp (MeasureTheory.measurable_comp_apply θ)))

private theorem ne_zero_of_mul_conj_ne_zero {a b : ℂ} (h : a * conj b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨left_ne_zero_of_mul h, fun h0 ↦ right_ne_zero_of_mul h (by rw [h0, map_zero])⟩

/-- Multiplication by a measurable function that is bounded where `G` does not vanish preserves
integrability of `G`. -/
private theorem integrable_mul_of_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {G w : α → ℂ} (hG : Integrable G ν) (hw : Measurable w) {C : ℝ}
    (hC : ∀ a, G a ≠ 0 → ‖w a‖ ≤ C) : Integrable (fun a ↦ G a * w a) ν := by
  simpa only [smul_eq_mul, mul_comm] using
    hG.smul_of_support_subset subset_rfl hw.aestronglyMeasurable hC

omit [MeasurableSpace S] in
/-- Restricting a function of the spins in `s` to a set determined by the spins in `s` gives a
function of the spins in `s`. -/
private theorem dependsOn_indicator {f : (V → S) → ℂ} {T : Set (V → S)} (hfs : DependsOn f s)
    (hT : ∀ ⦃φ ψ⦄, (∀ x ∈ s, φ x = ψ x) → (φ ∈ T ↔ ψ ∈ T)) : DependsOn (T.indicator f) s := by
  intro φ ψ hφψ
  by_cases hφ : φ ∈ T
  · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem ((hT hφψ).mp hφ), hfs hφψ]
  · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (mt (hT hφψ).mpr hφ)]

/-! ### Unbounded functions and the Cauchy–Schwarz inequality -/

/-- A weighted reflected product has nonnegative integral if this holds for the truncations of `f`
to sets `T n` that eventually contain every configuration. If the integrand is not integrable, the
integral is `0` by convention. -/
private theorem integral_mul_conj_mul_nonneg_of_truncation {f W : (V → S) → ℂ}
    {T : ℕ → Set (V → S)} (hf : Measurable f) (hW : Measurable W) (hT : ∀ n, MeasurableSet (T n))
    (hTφ : ∀ φ, ∀ᶠ n in atTop, φ ∈ T n)
    (h : ∀ n, Integrable (fun φ ↦ (T n).indicator f φ * conj ((T n).indicator f (φ ∘ θ)) * W φ) μ →
      0 ≤ ∫ φ, (T n).indicator f φ * conj ((T n).indicator f (φ ∘ θ)) * W φ ∂μ) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) * W φ ∂μ := by
  by_cases hint : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ)) * W φ) μ
  swap
  · exact (integral_undef hint).ge
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun φ ↦ (T n).indicator f φ * conj ((T n).indicator f (φ ∘ θ)) * W φ) μ :=
    ((measurable_mul_conj (hf.indicator (hT n)) (hf.indicator (hT n)) θ).mul
      hW).aestronglyMeasurable
  have hle (n : ℕ) (φ : V → S) : ‖(T n).indicator f φ * conj ((T n).indicator f (φ ∘ θ)) * W φ‖ ≤
      ‖f φ * conj (f (φ ∘ θ)) * W φ‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    gcongr <;> exact norm_indicator_le_norm_self f _
  have hlim (φ : V → S) : Tendsto (fun n ↦ (T n).indicator f φ) atTop (𝓝 (f φ)) :=
    tendsto_const_nhds.congr' <| (hTφ φ).mono fun n hn ↦ (Set.indicator_of_mem hn f).symm
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence _ hmeas hint.norm
    (fun n ↦ ae_of_all _ (hle n)) (ae_of_all _ fun φ ↦ ((hlim φ).mul
      ((Complex.continuous_conj.tendsto _).comp (hlim (φ ∘ θ)))).mul_const _)) fun n ↦ ?_
  exact h n (hint.mono (hmeas n) (ae_of_all _ (hle n)))

/-- Reflection positivity extends to unbounded functions of the spins in `s`. If the integrand is
not integrable, the integral is `0` by convention. -/
theorem IsReflectionPositive.integral_mul_conj_nonneg (h : IsReflectionPositive μ θ s)
    {f : (V → S) → ℂ} (hf : Measurable f) (hfs : DependsOn f s) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ := by
  -- Truncate `f` where it is larger than `n`.
  let T (n : ℕ) : Set (V → S) := {φ | ‖f φ‖ ≤ n}
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_le hf.norm measurable_const
  have key := integral_mul_conj_mul_nonneg_of_truncation (μ := μ) (θ := θ) (W := fun _ ↦ 1) hf
    measurable_const hT (fun φ ↦ ?_) fun n _ ↦ ?_
  · simpa only [mul_one] using key
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖f φ‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (Nat.cast_le.mpr hn)
  · simp only [mul_one]
    refine h _ (hf.indicator (hT n)) ⟨n, fun φ ↦ ?_⟩ (dependsOn_indicator hfs fun φ ψ hφψ ↦ by
      simp only [T, Set.mem_ofPred_eq, hfs hφψ])
    by_cases hφ : φ ∈ T n
    · rw [Set.indicator_of_mem hφ]
      exact hφ
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact n.cast_nonneg

section CauchySchwarz

variable {f g : (V → S) → ℂ}

private theorem integral_add_mul_conj_add
    (hff : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ)
    (hfg : Integrable (fun φ ↦ f φ * conj (g (φ ∘ θ))) μ)
    (hgf : Integrable (fun φ ↦ g φ * conj (f (φ ∘ θ))) μ)
    (hgg : Integrable (fun φ ↦ g φ * conj (g (φ ∘ θ))) μ) (z : ℂ) :
    ∫ φ, (f φ + z * g φ) * conj (f (φ ∘ θ) + z * g (φ ∘ θ)) ∂μ =
      ∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ + conj z * ∫ φ, f φ * conj (g (φ ∘ θ)) ∂μ +
        z * ∫ φ, g φ * conj (f (φ ∘ θ)) ∂μ + z * conj z * ∫ φ, g φ * conj (g (φ ∘ θ)) ∂μ := by
  have hpt (φ : V → S) : (f φ + z * g φ) * conj (f (φ ∘ θ) + z * g (φ ∘ θ)) =
      f φ * conj (f (φ ∘ θ)) + conj z * (f φ * conj (g (φ ∘ θ))) +
        z * (g φ * conj (f (φ ∘ θ))) + z * conj z * (g φ * conj (g (φ ∘ θ))) := by
    simp only [map_add, map_mul]
    ring
  have h1 : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ)) + conj z * (f φ * conj (g (φ ∘ θ)))) μ :=
    hff.add (hfg.const_mul _)
  have h2 : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ)) + conj z * (f φ * conj (g (φ ∘ θ))) +
      z * (g φ * conj (f (φ ∘ θ)))) μ := h1.add (hgf.const_mul _)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add h2 (hgg.const_mul _),
    integral_add h1 (hgf.const_mul _), integral_add hff (hfg.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]

private theorem IsReflectionPositive.form_nonneg (h : IsReflectionPositive μ θ s)
    (hf : Measurable f) (hfs : DependsOn f s) (hg : Measurable g) (hgs : DependsOn g s)
    (hff : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ)
    (hfg : Integrable (fun φ ↦ f φ * conj (g (φ ∘ θ))) μ)
    (hgf : Integrable (fun φ ↦ g φ * conj (f (φ ∘ θ))) μ)
    (hgg : Integrable (fun φ ↦ g φ * conj (g (φ ∘ θ))) μ) (z : ℂ) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ + conj z * ∫ φ, f φ * conj (g (φ ∘ θ)) ∂μ +
      z * ∫ φ, g φ * conj (f (φ ∘ θ)) ∂μ + z * conj z * ∫ φ, g φ * conj (g (φ ∘ θ)) ∂μ := by
  rw [← integral_add_mul_conj_add hff hfg hgf hgg z]
  exact h.integral_mul_conj_nonneg (f := fun φ ↦ f φ + z * g φ) (hf.add (hg.const_mul z))
    fun φ ψ hφψ ↦ by simp only [hfs hφψ, hgs hφψ]

/-- The form `(f, g) ↦ ∫ f(φ) conj (g(φ ∘ θ)) dμ` of a reflection positive measure is Hermitian on
measurable functions `f` and `g` of the spins in `s` for which the integrands of all four pairings
of `f` and `g` are integrable. -/
theorem IsReflectionPositive.integral_mul_conj_symm (h : IsReflectionPositive μ θ s)
    (hf : Measurable f) (hfs : DependsOn f s) (hg : Measurable g) (hgs : DependsOn g s)
    (hff : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ)
    (hfg : Integrable (fun φ ↦ f φ * conj (g (φ ∘ θ))) μ)
    (hgf : Integrable (fun φ ↦ g φ * conj (f (φ ∘ θ))) μ)
    (hgg : Integrable (fun φ ↦ g φ * conj (g (φ ∘ θ))) μ) :
    ∫ φ, g φ * conj (f (φ ∘ θ)) ∂μ = conj (∫ φ, f φ * conj (g (φ ∘ θ)) ∂μ) :=
  Complex.eq_conj_of_forall_nonneg (h.form_nonneg hf hfs hg hgs hff hfg hgf hgg)

/-- **Cauchy–Schwarz inequality for reflection positive measures.** For measurable functions `f` and
`g` of the spins in `s` such that `f(φ) conj (f(φ ∘ θ))`, `g(φ) conj (f(φ ∘ θ))` and
`g(φ) conj (g(φ ∘ θ))` are integrable,
`|∫ f(φ) conj (g(φ ∘ θ)) dμ|² ≤ ∫ f(φ) conj (f(φ ∘ θ)) dμ · ∫ g(φ) conj (g(φ ∘ θ)) dμ`.
If `f(φ) conj (g(φ ∘ θ))` is not integrable, the left side is `0` by convention. -/
theorem IsReflectionPositive.norm_integral_mul_conj_sq_le (h : IsReflectionPositive μ θ s)
    (hf : Measurable f) (hfs : DependsOn f s) (hg : Measurable g) (hgs : DependsOn g s)
    (hff : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ)
    (hgf : Integrable (fun φ ↦ g φ * conj (f (φ ∘ θ))) μ)
    (hgg : Integrable (fun φ ↦ g φ * conj (g (φ ∘ θ))) μ) :
    ‖∫ φ, f φ * conj (g (φ ∘ θ)) ∂μ‖ ^ 2 ≤
      (∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ).re * (∫ φ, g φ * conj (g (φ ∘ θ)) ∂μ).re := by
  by_cases hfg : Integrable (fun φ ↦ f φ * conj (g (φ ∘ θ))) μ
  · exact Complex.norm_sq_le_of_forall_nonneg (h.form_nonneg hf hfs hg hgs hff hfg hgf hgg)
  · rw [integral_undef hfg, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Complex.nonneg_iff.mp (h.integral_mul_conj_nonneg hf hfs)).1
      (Complex.nonneg_iff.mp (h.integral_mul_conj_nonneg hg hgs)).1

end CauchySchwarz

/-! ### Product measures -/

section Pi

/-- The sites on the same side as their reflection. -/
private def sameSide (θ : V → V) (s : Set V) : Set V := {x | x ∈ s ↔ θ x ∈ s}

/-- The sites of `s` whose reflection is not in `s`. -/
private def strictHalf (θ : V → V) (s : Set V) : Set V := {x | x ∈ s ∧ θ x ∉ s}

private theorem mem_sameSide {x : V} : x ∈ sameSide θ s ↔ (x ∈ s ↔ θ x ∈ s) := by
  rw [sameSide, Set.mem_ofPred_eq]

private theorem mem_strictHalf {x : V} : x ∈ strictHalf θ s ↔ x ∈ s ∧ θ x ∉ s := by
  rw [strictHalf, Set.mem_ofPred_eq]

private theorem strictHalf_subset : strictHalf θ s ⊆ (sameSide θ s)ᶜ := fun x hx ↦ by
  rw [mem_strictHalf] at hx
  rw [Set.mem_compl_iff, mem_sameSide]
  exact fun h ↦ hx.2 (h.mp hx.1)

/-- The reflection exchanges the sites of `s` strictly inside with the remaining sites that are not
on the same side as their reflection. -/
private theorem mem_strictHalf_iff_map_mem (hθ : Function.Involutive θ) (x : V) :
    x ∈ strictHalf θ s ↔ hθ.toPerm θ x ∈ (sameSide θ s)ᶜ \ strictHalf θ s := by
  rw [Function.Involutive.coe_toPerm, Set.mem_sdiff, Set.mem_compl_iff, mem_sameSide,
    mem_strictHalf, mem_strictHalf, hθ x]
  tauto

open Classical in
/-- The sites, split into those on the same side as their reflection, the sites `x ∈ s` with
`θ x ∉ s`, and the reflections of the latter. -/
private def splitEquiv (hθ : Function.Involutive θ) (s : Set V) :
    sameSide θ s ⊕ (strictHalf θ s ⊕ strictHalf θ s) ≃ V :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((hθ.toPerm θ).subtypeEquiv (mem_strictHalf_iff_map_mem hθ))).trans
      (Equiv.Set.sumDiffSubset strictHalf_subset))).trans (Equiv.Set.sumCompl (sameSide θ s))

private theorem splitEquiv_inl (hθ : Function.Involutive θ) (z : sameSide θ s) :
    splitEquiv hθ s (.inl z) = z := by
  simp [splitEquiv]

private theorem splitEquiv_inr_inl (hθ : Function.Involutive θ) (a : strictHalf θ s) :
    splitEquiv hθ s (.inr (.inl a)) = a := by
  simp [splitEquiv]

private theorem splitEquiv_inr_inr (hθ : Function.Involutive θ) (a : strictHalf θ s) :
    splitEquiv hθ s (.inr (.inr a)) = θ a := by
  simp [splitEquiv]

variable [Fintype V] {ν : V → Measure S} [∀ x, SigmaFinite (ν x)]

/-- **Reflection positivity of product measures.** Let `θ` be an involution of the sites and `s` a
set of sites such that every site of `s` whose reflection lies in `s` is fixed by `θ`. A product
measure whose factors at `x` and `θ x` agree for `x ∈ s` is reflection positive.

If `s` contains the sites fixed by `θ` and exactly one site of every other pair `x`, `θ x`, this is
the case of a reflection through vertices. If `θ` exchanges `s` with its complement, it is the case
of a reflection through edges. -/
theorem isReflectionPositive_pi (hθ : Function.Involutive θ)
    (hfix : ∀ x ∈ s, θ x ∈ s → θ x = x) (hν : ∀ x ∈ s, ν (θ x) = ν x) :
    IsReflectionPositive (Measure.pi ν) θ s := by
  intro f _ _ hfs
  let e := splitEquiv hθ s
  have hinl (z : sameSide θ s) : e (.inl z) = z := splitEquiv_inl hθ z
  have hl (a : strictHalf θ s) : e (.inr (.inl a)) = a := splitEquiv_inr_inl hθ a
  have hr (a : strictHalf θ s) : e (.inr (.inr a)) = θ a := splitEquiv_inr_inr hθ a
  -- The spins of `s`, read off from the first two groups of the splitting.
  let Ψ (z : sameSide θ s → S) (a : strictHalf θ s → S) (x : V) : S :=
    Sum.elim z (Sum.elim a a) (e.symm x)
  have key := TauCeti.integral_pi_mul_conj_nonneg e (ν := ν)
    (fun a ↦ by rw [hr, hl, hν a (mem_strictHalf.mp a.property).1]) fun z a ↦ f (Ψ z a)
  refine key.trans_eq (integral_congr_ae (ae_of_all _ fun φ ↦ ?_))
  refine congrArg₂ (fun a b ↦ a * conj b) (hfs fun x hx ↦ ?_) (hfs fun x hx ↦ ?_)
  all_goals
    obtain ⟨i, rfl⟩ := e.surjective x
    simp only [Ψ, Equiv.symm_apply_apply, Function.comp_apply]
    rcases i with z | a | a
  · rw [Sum.elim_inl]
  · rw [Sum.elim_inr, Sum.elim_inl]
  · rw [hr] at hx
    exact absurd hx (mem_strictHalf.mp a.property).2
  · rw [hinl] at hx
    rw [Sum.elim_inl, hinl, hfix z hx ((mem_sameSide.mp z.property).mp hx)]
  · rw [Sum.elim_inr, Sum.elim_inl, hl, hr]
  · rw [hr] at hx
    exact absurd hx (mem_strictHalf.mp a.property).2

end Pi

/-! ### Reflection positive interactions -/

/-- Reflection positivity is preserved by a density `w` that is almost everywhere nonnegative and of
the form `w(φ) = ∑_k c_k(φ) conj (c_k(φ ∘ θ))`, where the `c_k` are measurable functions of the
spins in `s` and every term of the sum is integrable. A further factor `w₀(φ) conj (w₀(φ ∘ θ))` can
be absorbed into the `c_k` if `w₀` is a measurable function of the spins in `s`, the product is
still nonnegative and the terms with `w₀ c_k` in place of `c_k` are still integrable. -/
theorem IsReflectionPositive.withDensity_ofReal {κ : Type*} {t : Finset κ} {w : (V → S) → ℝ}
    {c : κ → (V → S) → ℂ} (h : IsReflectionPositive μ θ s) (hw0 : ∀ᵐ φ ∂μ, 0 ≤ w φ)
    (hc : ∀ k ∈ t, Measurable (c k)) (hcs : ∀ k ∈ t, DependsOn (c k) s)
    (hint : ∀ k ∈ t, Integrable (fun φ ↦ c k φ * conj (c k (φ ∘ θ))) μ)
    (hwc : ∀ᵐ φ ∂μ, (w φ : ℂ) = ∑ k ∈ t, c k φ * conj (c k (φ ∘ θ))) :
    IsReflectionPositive (μ.withDensity fun φ ↦ ENNReal.ofReal (w φ)) θ s := by
  have hw : AEMeasurable w μ := by
    refine (Complex.measurable_re.comp (Finset.measurable_fun_sum t fun k hk ↦
      measurable_mul_conj (hc k hk) (hc k hk) θ)).aemeasurable.congr ?_
    filter_upwards [hwc] with φ hφ
    rw [Function.comp_apply, ← hφ, Complex.ofReal_re]
  intro f hf ⟨C, hC⟩ hfs
  have hpt : ∀ᵐ φ ∂μ, (ENNReal.ofReal (w φ)).toReal • (f φ * conj (f (φ ∘ θ))) =
      ∑ k ∈ t, f φ * c k φ * conj (f (φ ∘ θ) * c k (φ ∘ θ)) := by
    filter_upwards [hw0, hwc] with φ hφ0 hφ
    rw [ENNReal.toReal_ofReal hφ0, Complex.real_smul, hφ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul]
    ring
  have hgint (k : κ) (hk : k ∈ t) :
      Integrable (fun φ ↦ f φ * c k φ * conj (f (φ ∘ θ) * c k (φ ∘ θ))) μ := by
    refine (integrable_mul_of_bound (hint k hk) (measurable_mul_conj hf hf θ) (C := C * C)
      fun φ _ ↦ ?_).congr (ae_of_all _ fun φ ↦ ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC φ) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC φ))
    · simp only [map_mul]
      ring
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_congr_ae hpt, integral_finsetSum _ hgint]
  exact Finset.sum_nonneg fun k hk ↦ h.integral_mul_conj_nonneg (f := fun φ ↦ f φ * c k φ)
    (hf.mul (hc k hk)) fun φ ψ hφψ ↦ by simp only [hfs hφψ, hcs k hk hφψ]

section Exponential

variable {ι : Type*} [Fintype ι] {u : ι → (V → S) → ℝ} {f : (V → S) → ℂ} {K : ℝ}

private theorem norm_sum_ofReal_mul_le {x y : ι → ℝ} (hx : ∀ i, ‖x i‖ ≤ K)
    (hy : ∀ i, ‖y i‖ ≤ K) : ‖∑ i, (x i : ℂ) * y i‖ ≤ ∑ _i : ι, K * K := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  exact mul_le_mul (hx i) (hy i) (norm_nonneg _) ((norm_nonneg _).trans (hx i))

private theorem measurable_sum_ofReal_mul (hu : ∀ i, Measurable (u i)) (θ : V → V) :
    Measurable fun φ ↦ ∑ i, (u i φ : ℂ) * u i (φ ∘ θ) :=
  Finset.measurable_fun_sum _ fun i _ ↦
    (hu i).complex_ofReal.mul ((hu i).comp (MeasureTheory.measurable_comp_apply θ)).complex_ofReal

private theorem mul_conj_mul_sum_mul (a b T : ℂ) (x y : ι → ℝ) :
    a * conj b * ((∑ i, (x i : ℂ) * y i) * T) = ∑ i, a * x i * conj (b * y i) * T := by
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Every power of `∑_i u_i(φ) u_i(φ ∘ θ)` is a reflection positive weight, for `u_i` bounded on
the support of `f`. -/
private theorem IsReflectionPositive.integral_mul_pow_nonneg (h : IsReflectionPositive μ θ s)
    (hu : ∀ i, Measurable (u i)) (hus : ∀ i, DependsOn (u i) s) (k : ℕ) :
    ∀ {f : (V → S) → ℂ}, Measurable f → DependsOn f s → (∀ φ, f φ ≠ 0 → ∀ i, ‖u i φ‖ ≤ K) →
      Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ →
      0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) * (∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ^ k ∂μ := by
  induction k with
  | zero =>
    intro f hf hfs _ _
    simpa only [pow_zero, mul_one] using h.integral_mul_conj_nonneg hf hfs
  | succ k ih =>
    intro f hf hfs hfK hint
    have hgs (i : ι) : DependsOn (fun φ ↦ f φ * (u i φ : ℂ)) s := fun φ ψ hφψ ↦ by
      simp only [hfs hφψ, hus i hφψ]
    have hgK (i : ι) (φ : V → S) (hφ : f φ * (u i φ : ℂ) ≠ 0) : ∀ j, ‖u j φ‖ ≤ K :=
      hfK φ (left_ne_zero_of_mul hφ)
    have hgint (i : ι) :
        Integrable (fun φ ↦ f φ * (u i φ : ℂ) * conj (f (φ ∘ θ) * (u i (φ ∘ θ) : ℂ))) μ := by
      refine (integrable_mul_of_bound hint (w := fun φ ↦ (u i φ : ℂ) * u i (φ ∘ θ)) (C := K * K)
        ((hu i).complex_ofReal.mul
          ((hu i).comp (MeasureTheory.measurable_comp_apply θ)).complex_ofReal)
        fun φ hφ ↦ ?_).congr (ae_of_all _ fun φ ↦ ?_)
      · obtain ⟨h1, h2⟩ := ne_zero_of_mul_conj_ne_zero hφ
        rw [norm_mul, Complex.norm_real, Complex.norm_real]
        exact mul_le_mul (hfK _ h1 i) (hfK _ h2 i) (norm_nonneg _)
          ((norm_nonneg _).trans (hfK _ h1 i))
      · simp only [map_mul, Complex.conj_ofReal]
        ring
    have hpow (i : ι) : Integrable (fun φ ↦ f φ * (u i φ : ℂ) *
        conj (f (φ ∘ θ) * (u i (φ ∘ θ) : ℂ)) * (∑ j, (u j φ : ℂ) * u j (φ ∘ θ)) ^ k) μ := by
      refine integrable_mul_of_bound (hgint i) (C := (∑ _j : ι, K * K) ^ k)
        ((measurable_sum_ofReal_mul hu θ).pow_const k) fun φ hφ ↦ ?_
      obtain ⟨h1, h2⟩ := ne_zero_of_mul_conj_ne_zero hφ
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_ofReal_mul_le (hgK i _ h1) (hgK i _ h2)) k
    have hpt (φ : V → S) :
        f φ * conj (f (φ ∘ θ)) * (∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ^ (k + 1) =
          ∑ i, f φ * (u i φ : ℂ) * conj (f (φ ∘ θ) * (u i (φ ∘ θ) : ℂ)) *
            (∑ j, (u j φ : ℂ) * u j (φ ∘ θ)) ^ k := by
      rw [pow_succ', mul_conj_mul_sum_mul]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun i _ ↦ hpow i]
    exact Finset.sum_nonneg fun i _ ↦
      ih (f := fun φ ↦ f φ * (u i φ : ℂ)) (hf.mul (hu i).complex_ofReal) (hgs i) (hgK i) (hgint i)

/-- The power series of the exponential weight `exp (∑_i u_i(φ) u_i(φ ∘ θ))` can be integrated term
by term, for `u_i` bounded on the support of `f`. -/
private theorem hasSum_integral_mul_pow (hu : ∀ i, Measurable (u i))
    (hfK : ∀ φ, f φ ≠ 0 → ∀ i, ‖u i φ‖ ≤ K)
    (hint : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ) :
    HasSum
      (fun k : ℕ ↦ ∫ φ, f φ * conj (f (φ ∘ θ)) *
        ((∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ^ k / (k.factorial : ℂ)) ∂μ)
      (∫ φ, f φ * conj (f (φ ∘ θ)) * Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ∂μ) := by
  have hX := measurable_sum_ofReal_mul hu θ
  have hexp (z : ℂ) : HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  refine hasSum_integral_of_dominated_convergence
    (fun k φ ↦ ‖f φ * conj (f (φ ∘ θ))‖ * ((∑ _i : ι, K * K) ^ k / (k.factorial : ℝ)))
    (fun k ↦ hint.aestronglyMeasurable.mul ((hX.pow_const k).div_const _).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun φ ↦ ?_)
    (ae_of_all _ fun φ ↦ (Real.summable_pow_div_factorial _).mul_left _) ?_
    (ae_of_all _ fun φ ↦ (hexp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))).mul_left
      (f φ * conj (f (φ ∘ θ))))
  · rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    by_cases h0 : f φ * conj (f (φ ∘ θ)) = 0
    · rw [h0, norm_zero, zero_mul, zero_mul]
    · obtain ⟨h1, h2⟩ := ne_zero_of_mul_conj_ne_zero h0
      have hle := norm_sum_ofReal_mul_le (hfK _ h1) (hfK _ h2)
      gcongr
  · simp only [tsum_mul_left]
    exact hint.norm.mul_const _

/-- The exponential weight `exp (∑_i u_i(φ) u_i(φ ∘ θ))` is reflection positive, for `u_i` bounded
on the support of `f`: it is the sum of its power series. -/
private theorem IsReflectionPositive.integral_mul_cexp_nonneg_of_bound
    (h : IsReflectionPositive μ θ s) (hu : ∀ i, Measurable (u i)) (hus : ∀ i, DependsOn (u i) s)
    (hf : Measurable f) (hfs : DependsOn f s) (hfK : ∀ φ, f φ ≠ 0 → ∀ i, ‖u i φ‖ ≤ K)
    (hint : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) * Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ∂μ := by
  refine (hasSum_integral_mul_pow hu hfK hint).nonneg fun k ↦ ?_
  have hpt (φ : V → S) : f φ * conj (f (φ ∘ θ)) *
      ((∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ^ k / (k.factorial : ℂ)) =
        f φ * conj (f (φ ∘ θ)) * (∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ^ k *
          (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_mul_const]
  exact mul_nonneg (h.integral_mul_pow_nonneg hu hus k hf hfs hfK hint)
    (Complex.zero_le_real.mpr (by positivity))

/-- The exponential weight `exp (∑_i u_i(φ) u_i(φ ∘ θ))` is reflection positive, for `u_i` bounded
on the support of `f`, assuming only that the weighted integrand is integrable. -/
private theorem IsReflectionPositive.integral_mul_cexp_nonneg_of_bound_of_integrable
    (h : IsReflectionPositive μ θ s) (hu : ∀ i, Measurable (u i)) (hus : ∀ i, DependsOn (u i) s)
    (hf : Measurable f) (hfs : DependsOn f s) (hfK : ∀ φ, f φ ≠ 0 → ∀ i, ‖u i φ‖ ≤ K)
    (hint : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ)) *
      Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))) μ) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) * Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ)) ∂μ := by
  refine h.integral_mul_cexp_nonneg_of_bound hu hus hf hfs hfK ?_
  -- On the support of the integrand the exponent is bounded, so the weight can be divided out.
  refine (integrable_mul_of_bound hint
    (w := fun φ ↦ Complex.exp (-∑ i, (u i φ : ℂ) * u i (φ ∘ θ)))
    (C := Real.exp (∑ _i : ι, K * K)) (measurable_sum_ofReal_mul hu θ).neg.cexp
    fun φ hφ ↦ ?_).congr (ae_of_all _ fun φ ↦ ?_)
  · obtain ⟨h1, h2⟩ := ne_zero_of_mul_conj_ne_zero (left_ne_zero_of_mul hφ)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_neg]
    exact norm_sum_ofReal_mul_le (hfK _ h1) (hfK _ h2)
  · simp only [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- **Reflection positivity with an exponential interaction.** If `μ` is reflection positive and
`f` and the real functions `u_i` depend only on the spins in `s`, then
`∫ f(φ) conj (f(φ ∘ θ)) exp (∑_i u_i(φ) u_i(φ ∘ θ)) dμ ≥ 0`. If the integrand is not integrable, the
integral is `0` by convention. -/
theorem IsReflectionPositive.integral_mul_exp_nonneg (h : IsReflectionPositive μ θ s)
    (hu : ∀ i, Measurable (u i)) (hus : ∀ i, DependsOn (u i) s) (hf : Measurable f)
    (hfs : DependsOn f s) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) * (Real.exp (∑ i, u i φ * u i (φ ∘ θ)) : ℂ) ∂μ := by
  simp only [Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_mul]
  -- Restrict `f` to the configurations where all `u_i` are at most `n`.
  let T (n : ℕ) : Set (V → S) := {φ | ∀ i, ‖u i φ‖ ≤ n}
  have hT (n : ℕ) : MeasurableSet (T n) := by
    have hTn : T n = ⋂ i, {φ | ‖u i φ‖ ≤ n} := by
      ext φ
      simp only [T, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hTn]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hu i).norm measurable_const
  refine integral_mul_conj_mul_nonneg_of_truncation hf (measurable_sum_ofReal_mul hu θ).cexp hT
    (fun φ ↦ ?_) fun n hint ↦ ?_
  · obtain ⟨M, hM⟩ := Finite.exists_le fun i ↦ ‖u i φ‖
    obtain ⟨N, hN⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop N] with n hn
    exact fun i ↦ (hM i).trans (hN.trans (Nat.cast_le.mpr hn))
  · have hTs ⦃φ ψ : V → S⦄ (hφψ : ∀ x ∈ s, φ x = ψ x) : φ ∈ T n ↔ ψ ∈ T n := by
      have hu' (i : ι) : u i φ = u i ψ := hus i hφψ
      simp only [T, Set.mem_ofPred_eq, hu']
    exact h.integral_mul_cexp_nonneg_of_bound_of_integrable hu hus (hf.indicator (hT n))
      (dependsOn_indicator hfs hTs) (K := n) (fun φ hφ ↦ Set.mem_of_indicator_ne_zero hφ) hint

/-- **Reflection positivity is preserved by reflection positive interactions.** If `μ` is reflection
positive and the real functions `A` and `u_i` depend only on the spins in `s`, then the normalised
measure with density proportional to `exp (A(φ) + A(φ ∘ θ) + ∑_i u_i(φ) u_i(φ ∘ θ))` is reflection
positive. If this density is not integrable, the tilted measure is `0` by convention. -/
theorem IsReflectionPositive.tilted (h : IsReflectionPositive μ θ s) {A : (V → S) → ℝ}
    (hA : Measurable A) (hAs : DependsOn A s) (hu : ∀ i, Measurable (u i))
    (hus : ∀ i, DependsOn (u i) s) :
    IsReflectionPositive
      (μ.tilted fun φ ↦ A φ + A (φ ∘ θ) + ∑ i, u i φ * u i (φ ∘ θ)) θ s := by
  intro f hf _ hfs
  rw [integral_tilted]
  set Z : ℝ := ∫ φ, Real.exp (A φ + A (φ ∘ θ) + ∑ i, u i φ * u i (φ ∘ θ)) ∂μ
  have hZ : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hpt (φ : V → S) : (Real.exp (A φ + A (φ ∘ θ) + ∑ i, u i φ * u i (φ ∘ θ)) / Z) •
      (f φ * conj (f (φ ∘ θ))) = ((Z⁻¹ : ℝ) : ℂ) * (f φ * (Real.exp (A φ) : ℂ) *
        conj (f (φ ∘ θ) * (Real.exp (A (φ ∘ θ)) : ℂ)) *
          (Real.exp (∑ i, u i φ * u i (φ ∘ θ)) : ℂ)) := by
    simp only [Complex.real_smul, Real.exp_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_inv, map_mul, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hZ))
    (h.integral_mul_exp_nonneg (f := fun φ ↦ f φ * (Real.exp (A φ) : ℂ)) hu hus
      (hf.mul hA.exp.complex_ofReal) fun φ ψ hφψ ↦ by simp only [hfs hφψ, hAs hφψ])

end Exponential

end TauCeti.LatticeFieldTheory
