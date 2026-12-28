/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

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
reflections of a discrete torus, in hyperplanes through vertices and in hyperplanes bisecting
edges. The spins and the functions `A` and `u_i` may be unbounded.

## Main declarations

* `TauCeti.LatticeFieldTheory.IsReflectionPositive μ θ s`: reflection positivity.
  The defining inequality extends to unbounded functions
  (`IsReflectionPositive.integral_mul_conj_nonneg`).
* `TauCeti.LatticeFieldTheory.IsReflectionPositive.norm_integral_mul_conj_sq_le`: the
  Cauchy–Schwarz inequality for the form `(f, g) ↦ ∫ f(φ) conj (g(φ ∘ θ)) dμ`, which is Hermitian
  (`IsReflectionPositive.integral_mul_conj_comm`).
* `TauCeti.LatticeFieldTheory.isReflectionPositive_pi`: product measures are reflection positive.
* `TauCeti.LatticeFieldTheory.IsReflectionPositive.withDensity_ofReal`: reflection positivity is
  preserved by a density of the form `∑_k c_k(φ) conj (c_k(φ ∘ θ))`.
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

private theorem measurable_comp_right (θ : V → V) : Measurable fun φ : V → S ↦ φ ∘ θ :=
  Measurable.of_eval fun x ↦ measurable_pi_apply (θ x)

private theorem measurable_mul_conj {f g : (V → S) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (θ : V → V) : Measurable fun φ ↦ f φ * conj (g (φ ∘ θ)) :=
  hf.mul (Complex.continuous_conj.measurable.comp (hg.comp (measurable_comp_right θ)))

private theorem ne_zero_of_mul_conj_ne_zero {a b : ℂ} (h : a * conj b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨left_ne_zero_of_mul h, fun h0 ↦ right_ne_zero_of_mul h (by rw [h0, map_zero])⟩

/-- Multiplication by a measurable function that is bounded where `G` does not vanish preserves
integrability of `G`. -/
private theorem integrable_mul_of_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {G w : α → ℂ} (hG : Integrable G ν) (hw : Measurable w) {C : ℝ}
    (hC : ∀ a, G a ≠ 0 → ‖w a‖ ≤ C) : Integrable (fun a ↦ G a * w a) ν := by
  refine (hG.norm.mul_const C).mono' (hG.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (ae_of_all _ fun a ↦ ?_)
  rw [norm_mul]
  by_cases h0 : G a = 0
  · rw [h0, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hC a h0) (norm_nonneg _)

/-! ### Unbounded functions and the Cauchy–Schwarz inequality -/

/-- Reflection positivity extends to unbounded functions of the spins in `s`. If the integrand is
not integrable, the integral is `0` by convention. -/
theorem IsReflectionPositive.integral_mul_conj_nonneg (h : IsReflectionPositive μ θ s)
    {f : (V → S) → ℂ} (hf : Measurable f) (hfs : DependsOn f s) :
    0 ≤ ∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ := by
  by_cases hint : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ
  swap
  · exact (integral_undef hint).ge
  -- Truncate `f` where it is larger than `n`, and let `n` tend to infinity.
  let T (n : ℕ) : Set ℂ := {z | ‖z‖ ≤ n}
  let g (n : ℕ) (φ : V → S) : ℂ := (T n).indicator id (f φ)
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_le measurable_norm measurable_const
  have hg (n : ℕ) : Measurable (g n) := (measurable_id.indicator (hT n)).comp hf
  have hgn (n : ℕ) : 0 ≤ ∫ φ, g n φ * conj (g n (φ ∘ θ)) ∂μ := by
    refine h (g n) (hg n) ⟨n, fun φ ↦ ?_⟩ fun φ ψ hφψ ↦ by
      simp only [g, hfs hφψ]
    by_cases hφ : f φ ∈ T n
    · have hgφ : g n φ = f φ := Set.indicator_of_mem hφ id
      rw [hgφ]
      exact hφ
    · simp only [g, Set.indicator_of_notMem hφ, norm_zero, Nat.cast_nonneg]
  have hle (n : ℕ) (φ : V → S) : ‖g n φ‖ ≤ ‖f φ‖ := norm_indicator_le_norm_self id (f φ)
  have hlim (φ : V → S) : Tendsto (fun n ↦ g n φ) atTop (𝓝 (f φ)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖f φ‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmem : f φ ∈ T n := hN.trans (Nat.cast_le.mpr hn)
    simp only [g, Set.indicator_of_mem hmem, id_eq]
  have key : Tendsto (fun n ↦ ∫ φ, g n φ * conj (g n (φ ∘ θ)) ∂μ) atTop
      (𝓝 (∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun φ ↦ ‖f φ * conj (f (φ ∘ θ))‖)
      (fun n ↦ (measurable_mul_conj (hg n) (hg n) θ).aestronglyMeasurable) hint.norm
      (fun n ↦ ae_of_all _ fun φ ↦ ?_) (ae_of_all _ fun φ ↦ ?_)
    · rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      exact mul_le_mul (hle n φ) (hle n _) (norm_nonneg _) (norm_nonneg _)
    · exact (hlim φ).mul ((Complex.continuous_conj.tendsto _).comp (hlim (φ ∘ θ)))
  exact ge_of_tendsto' key hgn

section CauchySchwarz

variable {A B C D : ℂ}

/-- If the form with values `A`, `B`, `C`, `D` on a pair of vectors is nonnegative, it is
Hermitian. -/
private theorem eq_conj_of_forall_nonneg (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hz : ∀ z : ℂ, 0 ≤ A + conj z * B + z * C + z * conj z * D) : C = conj B := by
  have hA' := (Complex.nonneg_iff.mp hA).2
  have hD' := (Complex.nonneg_iff.mp hD).2
  have h1 := (Complex.nonneg_iff.mp (hz 1)).2
  have hI := (Complex.nonneg_iff.mp (hz Complex.I)).2
  simp only [map_one, one_mul, Complex.add_im] at h1
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im] at hI
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- The Cauchy–Schwarz inequality for a nonnegative form with values `A`, `B`, `C`, `D` on a pair
of vectors. -/
private theorem norm_sq_le_of_forall_nonneg (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hz : ∀ z : ℂ, 0 ≤ A + conj z * B + z * C + z * conj z * D) :
    ‖B‖ ^ 2 ≤ A.re * D.re := by
  obtain rfl := eq_conj_of_forall_nonneg hA hD hz
  have key (t : ℝ) : 0 ≤ Complex.normSq B * D.re * (t * t) + -2 * Complex.normSq B * t + A.re := by
    have ht := (Complex.nonneg_iff.mp (hz ((-t : ℝ) * B))).1
    simp only [map_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at ht
    rw [Complex.normSq_apply]
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  rw [← Complex.normSq_eq_norm_sq]
  rcases (Complex.normSq_nonneg B).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (Complex.nonneg_iff.mp hA).1 (Complex.nonneg_iff.mp hD).1
  · by_contra! hlt
    nlinarith [mul_pos h0 (sub_pos.mpr hlt)]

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
    rw [map_add, map_mul]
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
functions of the spins in `s`. -/
theorem IsReflectionPositive.integral_mul_conj_comm (h : IsReflectionPositive μ θ s)
    (hf : Measurable f) (hfs : DependsOn f s) (hg : Measurable g) (hgs : DependsOn g s)
    (hff : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ)
    (hfg : Integrable (fun φ ↦ f φ * conj (g (φ ∘ θ))) μ)
    (hgf : Integrable (fun φ ↦ g φ * conj (f (φ ∘ θ))) μ)
    (hgg : Integrable (fun φ ↦ g φ * conj (g (φ ∘ θ))) μ) :
    ∫ φ, g φ * conj (f (φ ∘ θ)) ∂μ = conj (∫ φ, f φ * conj (g (φ ∘ θ)) ∂μ) :=
  eq_conj_of_forall_nonneg (h.integral_mul_conj_nonneg hf hfs) (h.integral_mul_conj_nonneg hg hgs)
    (h.form_nonneg hf hfs hg hgs hff hfg hgf hgg)

/-- **Cauchy–Schwarz inequality for reflection positive measures.** For functions `f` and `g` of
the spins in `s`,
`|∫ f(φ) conj (g(φ ∘ θ)) dμ|² ≤ ∫ f(φ) conj (f(φ ∘ θ)) dμ · ∫ g(φ) conj (g(φ ∘ θ)) dμ`. -/
theorem IsReflectionPositive.norm_integral_mul_conj_sq_le (h : IsReflectionPositive μ θ s)
    (hf : Measurable f) (hfs : DependsOn f s) (hg : Measurable g) (hgs : DependsOn g s)
    (hff : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ))) μ)
    (hgf : Integrable (fun φ ↦ g φ * conj (f (φ ∘ θ))) μ)
    (hgg : Integrable (fun φ ↦ g φ * conj (g (φ ∘ θ))) μ) :
    ‖∫ φ, f φ * conj (g (φ ∘ θ)) ∂μ‖ ^ 2 ≤
      (∫ φ, f φ * conj (f (φ ∘ θ)) ∂μ).re * (∫ φ, g φ * conj (g (φ ∘ θ)) ∂μ).re := by
  have hA := h.integral_mul_conj_nonneg hf hfs
  have hD := h.integral_mul_conj_nonneg hg hgs
  by_cases hfg : Integrable (fun φ ↦ f φ * conj (g (φ ∘ θ))) μ
  · exact norm_sq_le_of_forall_nonneg hA hD (h.form_nonneg hf hfs hg hgs hff hfg hgf hgg)
  · rw [integral_undef hfg, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Complex.nonneg_iff.mp hA).1 (Complex.nonneg_iff.mp hD).1

end CauchySchwarz

/-! ### Product measures -/

section Pi

/-- Fubini's theorem for a function of a common variable and two independent copies: conditionally
on the common variable, the integral is a square. -/
private theorem integral_prod_mul_conj_nonneg {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ζ : Measure X} {α : Measure Y} [SFinite ζ] [SFinite α]
    (g : X → Y → ℂ) : 0 ≤ ∫ p : X × Y × Y, g p.1 p.2.1 * conj (g p.1 p.2.2) ∂ζ.prod (α.prod α) := by
  by_cases hint : Integrable (fun p : X × Y × Y ↦ g p.1 p.2.1 * conj (g p.1 p.2.2))
    (ζ.prod (α.prod α))
  swap
  · exact (integral_undef hint).ge
  have hinner (x : X) : ∫ q : Y × Y, g x q.1 * conj (g x q.2) ∂α.prod α =
      (Complex.normSq (∫ y, g x y ∂α) : ℂ) := by
    rw [integral_prod_mul (fun y ↦ g x y) (fun y ↦ conj (g x y)), integral_conj, Complex.mul_conj]
  rw [integral_prod _ hint, integral_congr_ae (ae_of_all _ hinner), integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x ↦ Complex.normSq_nonneg _)

variable [Fintype V] {ν : V → Measure S} [∀ x, SigmaFinite (ν x)]

/-- A function on configurations that splits into two conjugate copies of the same function `g`,
of a common group `Z` of spins and of one of two disjoint groups `Y` of spins with the same law,
has nonnegative integral against the product measure. -/
private theorem integral_pi_nonneg_of_split {Z Y : Type*} [Finite Z] [Finite Y]
    (e : Z ⊕ (Y ⊕ Y) ≃ V) (hν : ∀ y, ν (e (.inr (.inr y))) = ν (e (.inr (.inl y))))
    {G : (V → S) → ℂ} (g : (Z → S) → (Y → S) → ℂ)
    (hG : ∀ φ, G φ = g (fun z ↦ φ (e (.inl z))) (fun y ↦ φ (e (.inr (.inl y)))) *
      conj (g (fun z ↦ φ (e (.inl z))) (fun y ↦ φ (e (.inr (.inr y)))))) :
    0 ≤ ∫ φ, G φ ∂Measure.pi ν := by
  have := Fintype.ofFinite Z
  have := Fintype.ofFinite Y
  let E : (V → S) ≃ᵐ (Z → S) × (Y → S) × (Y → S) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : V ↦ S) e).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Z ⊕ (Y ⊕ Y) ↦ S)).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi fun _ : Y ⊕ Y ↦ S))
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : V ↦ S) e).symm
      (Measure.pi ν) (Measure.pi fun i ↦ ν (e i)) :=
    MeasurePreserving.symm _ (measurePreserving_piCongrLeft (α := fun _ : V ↦ S) ν e)
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Z ⊕ (Y ⊕ Y) ↦ S)
      (Measure.pi fun i ↦ ν (e i))
      ((Measure.pi fun z ↦ ν (e (.inl z))).prod (Measure.pi fun i ↦ ν (e (.inr i)))) :=
    measurePreserving_sumPiEquivProdPi fun i ↦ ν (e i)
  have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Y ⊕ Y ↦ S)
      (Measure.pi fun i ↦ ν (e (.inr i)))
      ((Measure.pi fun y ↦ ν (e (.inr (.inl y)))).prod
        (Measure.pi fun y ↦ ν (e (.inr (.inl y))))) := by
    simpa only [hν] using measurePreserving_sumPiEquivProdPi fun i ↦ ν (e (.inr i))
  have hE : MeasurePreserving E (Measure.pi ν) ((Measure.pi fun z ↦ ν (e (.inl z))).prod
      ((Measure.pi fun y ↦ ν (e (.inr (.inl y)))).prod
        (Measure.pi fun y ↦ ν (e (.inr (.inl y)))))) :=
    ((MeasurePreserving.id _).prod h3).comp (h2.comp h1)
  have hGE (φ : V → S) : G φ =
      (fun p : (Z → S) × (Y → S) × (Y → S) ↦ g p.1 p.2.1 * conj (g p.1 p.2.2)) (E φ) :=
    hG φ
  have hGint : ∫ φ, G φ ∂Measure.pi ν = ∫ p : (Z → S) × (Y → S) × (Y → S),
      g p.1 p.2.1 * conj (g p.1 p.2.2) ∂(Measure.pi fun z ↦ ν (e (.inl z))).prod
        ((Measure.pi fun y ↦ ν (e (.inr (.inl y)))).prod
          (Measure.pi fun y ↦ ν (e (.inr (.inl y))))) :=
    (integral_congr_ae (ae_of_all _ hGE)).trans
      (hE.integral_comp' fun p ↦ g p.1 p.2.1 * conj (g p.1 p.2.2))
  rw [hGint]
  exact integral_prod_mul_conj_nonneg g

/-- The sites, split into those on the same side as their reflection, the sites `x ∈ s` with
`θ x ∉ s`, and the reflections of the latter. -/
private def splitEquiv (hθ : Function.Involutive θ) (s : Set V) :
    {x // x ∈ s ↔ θ x ∈ s} ⊕ ({x // x ∈ s ∧ θ x ∉ s} ⊕ {x // x ∈ s ∧ θ x ∉ s}) ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val fun a ↦ θ a.val)) <| by
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · subst h
        rfl
      · subst h
        exact absurd (hx.mp hy.1) hy.2
      · subst h
        rw [hθ y] at hx
        exact absurd (hx.mpr hy.1) hy.2
      · subst h
        exact absurd (hy.mp hx.1) hx.2
      · subst h
        rfl
      · subst h
        exact absurd hx.1 hy.2
      · subst h
        rw [hθ x] at hy
        exact absurd (hy.mpr hx.1) hx.2
      · subst h
        exact absurd hy.1 hx.2
      · obtain rfl := hθ.injective h
        rfl
    · intro x
      by_cases hx : x ∈ s <;> by_cases hx' : θ x ∈ s
      · exact ⟨.inl ⟨x, iff_of_true hx hx'⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨x, hx, hx'⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨θ x, hx', by rwa [hθ x]⟩), hθ x⟩
      · exact ⟨.inl ⟨x, iff_of_false hx hx'⟩, rfl⟩

/-- **Reflection positivity of product measures.** Let `θ` be an involution of the sites and `s` a
set of sites such that every site of `s` whose reflection lies in `s` is fixed by `θ`. A product
measure whose factors at `x` and `θ x` agree for `x ∈ s` is reflection positive.

For `s` containing the sites fixed by `θ` this is the case of a reflection through vertices, and
for `s` disjoint from its reflection that of a reflection through edges. -/
theorem isReflectionPositive_pi (hθ : Function.Involutive θ)
    (hfix : ∀ x ∈ s, θ x ∈ s → θ x = x) (hν : ∀ x ∈ s, ν (θ x) = ν x) :
    IsReflectionPositive (Measure.pi ν) θ s := by
  classical
  intro f _ _ hfs
  let e := splitEquiv hθ s
  -- The spins of `s`, read off from the first two groups of the splitting.
  let Ψ (z : {x // x ∈ s ↔ θ x ∈ s} → S) (a : {x // x ∈ s ∧ θ x ∉ s} → S) (x : V) : S :=
    Sum.elim z (Sum.elim a a) (e.symm x)
  have hinl (z : {x // x ∈ s ↔ θ x ∈ s}) : e (.inl z) = z.val := rfl
  have hl (a : {x // x ∈ s ∧ θ x ∉ s}) : e (.inr (.inl a)) = a.val := rfl
  have hr (a : {x // x ∈ s ∧ θ x ∉ s}) : e (.inr (.inr a)) = θ a.val := rfl
  refine integral_pi_nonneg_of_split e (fun a ↦ ?_) (fun z a ↦ f (Ψ z a)) fun φ ↦ ?_
  · rw [hr, hl]
    exact hν a.val a.property.1
  congr 1
  · refine hfs fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := e.surjective x
    simp only [Ψ, Equiv.symm_apply_apply]
    rcases i with z | a | a
    · rfl
    · rfl
    · exact absurd hx a.property.2
  · refine congrArg (starRingEnd ℂ) (hfs fun x hx ↦ ?_)
    obtain ⟨i, rfl⟩ := e.surjective x
    simp only [Ψ, Equiv.symm_apply_apply, Function.comp_apply]
    rcases i with z | a | a
    · rw [Sum.elim_inl, hinl, hfix z.val hx (z.property.mp hx)]
    · rw [Sum.elim_inr, Sum.elim_inl, hl, hr]
    · exact absurd hx a.property.2

end Pi

/-! ### Reflection positive interactions -/

/-- Reflection positivity is preserved by a nonnegative density of the form
`w(φ) = ∑_k c_k(φ) conj (c_k(φ ∘ θ))`, where the `c_k` are functions of the spins in `s`. A further
factor `w₀(φ) conj (w₀(φ ∘ θ))` can be absorbed into the `c_k`. -/
theorem IsReflectionPositive.withDensity_ofReal {κ : Type*} {t : Finset κ} {w : (V → S) → ℝ}
    {c : κ → (V → S) → ℂ} (h : IsReflectionPositive μ θ s) (hw0 : ∀ φ, 0 ≤ w φ)
    (hc : ∀ k ∈ t, Measurable (c k)) (hcs : ∀ k ∈ t, DependsOn (c k) s)
    (hint : ∀ k ∈ t, Integrable (fun φ ↦ c k φ * conj (c k (φ ∘ θ))) μ)
    (hwc : ∀ φ, (w φ : ℂ) = ∑ k ∈ t, c k φ * conj (c k (φ ∘ θ))) :
    IsReflectionPositive (μ.withDensity fun φ ↦ ENNReal.ofReal (w φ)) θ s := by
  have hw : Measurable w := by
    have hwre : w = fun φ ↦ (∑ k ∈ t, c k φ * conj (c k (φ ∘ θ))).re :=
      funext fun φ ↦ by rw [← hwc φ, Complex.ofReal_re]
    rw [hwre]
    exact Complex.measurable_re.comp
      (Finset.measurable_fun_sum _ fun k hk ↦ measurable_mul_conj (hc k hk) (hc k hk) θ)
  intro f hf ⟨C, hC⟩ hfs
  have hpt (φ : V → S) : (ENNReal.ofReal (w φ)).toReal • (f φ * conj (f (φ ∘ θ))) =
      ∑ k ∈ t, f φ * c k φ * conj (f (φ ∘ θ) * c k (φ ∘ θ)) := by
    rw [ENNReal.toReal_ofReal (hw0 φ), Complex.real_smul, hwc φ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul]
    ring
  have hgint (k : κ) (hk : k ∈ t) :
      Integrable (fun φ ↦ f φ * c k φ * conj (f (φ ∘ θ) * c k (φ ∘ θ))) μ := by
    refine (integrable_mul_of_bound (hint k hk) (measurable_mul_conj hf hf θ) (C := C * C)
      fun φ _ ↦ ?_).congr (ae_of_all _ fun φ ↦ ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC φ) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC φ))
    · simp only [map_mul]
      ring
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_congr_ae (ae_of_all _ hpt),
    integral_finsetSum _ hgint]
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
    (hu i).complex_ofReal.mul ((hu i).comp (measurable_comp_right θ)).complex_ofReal

private theorem mul_conj_mul_sum_mul (a b T : ℂ) (x y : ι → ℝ) :
    a * conj b * ((∑ i, (x i : ℂ) * y i) * T) = ∑ i, a * x i * conj (b * y i) * T := by
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal]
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
        ((hu i).complex_ofReal.mul ((hu i).comp (measurable_comp_right θ)).complex_ofReal)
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

/-- The exponential series, with division by the factorial. -/
private theorem hasSum_cexp (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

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
  refine hasSum_integral_of_dominated_convergence
    (fun k φ ↦ ‖f φ * conj (f (φ ∘ θ))‖ * ((∑ _i : ι, K * K) ^ k / (k.factorial : ℝ)))
    (fun k ↦ hint.aestronglyMeasurable.mul ((hX.pow_const k).div_const _).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun φ ↦ ?_)
    (ae_of_all _ fun φ ↦ (Real.summable_pow_div_factorial _).mul_left _) ?_
    (ae_of_all _ fun φ ↦ (hasSum_cexp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))).mul_left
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
  by_cases hint : Integrable (fun φ ↦ f φ * conj (f (φ ∘ θ)) *
      Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))) μ
  swap
  · exact (integral_undef hint).ge
  -- Restrict `f` to the configurations where all `u_i` are at most `n`, and let `n` tend to `∞`.
  let T (n : ℕ) : Set (V → S) := {φ | ∀ i, ‖u i φ‖ ≤ n}
  have hT (n : ℕ) : MeasurableSet (T n) := by
    have hTn : T n = ⋂ i, {φ | ‖u i φ‖ ≤ n} := by
      ext φ
      simp only [T, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hTn]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hu i).norm measurable_const
  have hg (n : ℕ) : Measurable ((T n).indicator f) := hf.indicator (hT n)
  have hgs (n : ℕ) : DependsOn ((T n).indicator f) s := fun φ ψ hφψ ↦ by
    have hu' (i : ι) : u i φ = u i ψ := hus i hφψ
    have hmem : φ ∈ T n ↔ ψ ∈ T n := by simp only [T, Set.mem_ofPred_eq, hu']
    by_cases hφ : φ ∈ T n
    · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (hmem.mp hφ), hfs hφψ]
    · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (mt hmem.mpr hφ)]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun φ ↦ (T n).indicator f φ *
      conj ((T n).indicator f (φ ∘ θ)) * Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))) μ :=
    ((measurable_mul_conj (hg n) (hg n) θ).mul
      (measurable_sum_ofReal_mul hu θ).cexp).aestronglyMeasurable
  have hle (n : ℕ) (φ : V → S) : ‖(T n).indicator f φ * conj ((T n).indicator f (φ ∘ θ)) *
      Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))‖ ≤ ‖f φ * conj (f (φ ∘ θ)) *
        Complex.exp (∑ i, (u i φ : ℂ) * u i (φ ∘ θ))‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_indicator_le_norm_self f φ)
      (norm_indicator_le_norm_self f _) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hlim (φ : V → S) : Tendsto (fun n ↦ (T n).indicator f φ) atTop (𝓝 (f φ)) := by
    obtain ⟨M, hM⟩ := Finite.exists_le fun i ↦ ‖u i φ‖
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmem : φ ∈ T n := fun i ↦ (hM i).trans (hN.trans (Nat.cast_le.mpr hn))
    exact (Set.indicator_of_mem hmem f).symm
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence _ hmeas hint.norm
    (fun n ↦ ae_of_all _ (hle n)) (ae_of_all _ fun φ ↦ ((hlim φ).mul
      ((Complex.continuous_conj.tendsto _).comp (hlim (φ ∘ θ)))).mul_const _)) fun n ↦ ?_
  exact h.integral_mul_cexp_nonneg_of_bound_of_integrable hu hus (hg n) (hgs n)
    (K := n) (fun φ hφ ↦ Set.mem_of_indicator_ne_zero hφ)
    (hint.mono (hmeas n) (ae_of_all _ (hle n)))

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
    rw [Complex.real_smul, Real.exp_add, Real.exp_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, map_mul, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hZ))
    (h.integral_mul_exp_nonneg (f := fun φ ↦ f φ * (Real.exp (A φ) : ℂ)) hu hus
      (hf.mul hA.exp.complex_ofReal) fun φ ψ hφψ ↦ by simp only [hfs hφψ, hAs hφψ])

end Exponential

end TauCeti.LatticeFieldTheory
