/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chessboard
public import TauCeti.Probability.LatticeFieldTheory.ReflectionPositivity.Basic

/-!
# The chessboard estimate

Let `μ` be a measure on the spin configurations `φ : V → S` of a finite connected graph with at
least two sites. Suppose that any two neighbours `v`, `w` are separated by a reflection through
edges for which `μ` is reflection positive. Then measurable real functions `f_v` of a single spin
satisfy the *chessboard estimate*
`|∫ ∏_v f_v(φ_v) dμ| ^ |V| ≤ ∏_w ∫ ∏_v f_w(φ_v) dμ`,
if all products `∏_v f_{k(v)}(φ_v)` with `k : V → V` are integrable; for a finite measure this holds
for bounded functions. In particular, if `μ` is finite and the sets `E_v` of spins are measurable,
the measure of the event that `φ_v ∈ E_v` for all sites `v` is controlled by the measures of the
constant events that `φ_v ∈ E_w` for all sites `v`.

On the discrete torus `(ℤ/2Lℤ)^d` the reflections in the hyperplanes bisecting edges separate all
pairs of neighbours. The hypothesis of at least two sites excludes the one-point torus, on which
the estimate fails for the constant function `-1`.

Reflection positivity gives the Cauchy–Schwarz inequality for each reflection, and the combinatorial
argument `SimpleGraph.chessboard_of_forall_sq_le` deduces the estimate from these inequalities.

## Main declarations

* `TauCeti.LatticeFieldTheory.chessboard`: the chessboard estimate for a reflection positive measure
  and integrable products, and `TauCeti.LatticeFieldTheory.chessboard_of_bounded` for a finite
  measure and bounded functions.
* `TauCeti.LatticeFieldTheory.measureReal_univ_pi_pow_card_le`: the chessboard estimate for events.

## References

* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Proposition 2.16 and
  Corollary 2.17.
* S. Friedli, Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Section 10.3.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace TauCeti.LatticeFieldTheory

variable {V S X : Type*}

/-! ### Products of functions of a single spin -/

section Product

variable [Fintype V] {θ : V → V} {s : Set V} {f : X → S → ℝ}

open Classical in
/-- The product over the half `s` of the functions `f (k v)` of the spins `φ v`. -/
private def halfProd (f : X → S → ℝ) (s : Set V) (k : V → X) (φ : V → S) : ℝ :=
  ∏ v with v ∈ s, f (k v) (φ v)

open Classical in
/-- The product over one half times a reflected product over the same half is a product over all
sites. -/
private theorem halfProd_mul_halfProd_comp (hθ : Function.Involutive θ)
    (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (k l : V → X) (φ : V → S) :
    halfProd f s k φ * halfProd f s l (φ ∘ θ) =
      ∏ v, f (s.piecewise k (l ∘ θ) v) (φ v) := by
  -- The reflected factor is the product over the complement of `s`.
  have hrefl : halfProd f s l (φ ∘ θ) = ∏ v with v ∉ s, f (l (θ v)) (φ v) := by
    rw [halfProd]
    refine prod_equiv (hθ.toPerm θ) (fun v ↦ ?_) fun v _ ↦ ?_
    · simp only [mem_filter_univ, Function.Involutive.coe_toPerm, hs, not_not]
    · simp only [Function.Involutive.coe_toPerm, Function.comp_apply, hθ v]
  simp only [Set.apply_piecewise _ _ _ fun v a ↦ f a (φ v)]
  simp only [Set.piecewise, prod_ite, Function.comp_apply]
  rw [hrefl, halfProd]

open Classical in
private theorem ofReal_halfProd_mul_conj (hθ : Function.Involutive θ)
    (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (k l : V → X) (φ : V → S) :
    (halfProd f s k φ : ℂ) * conj (halfProd f s l (φ ∘ θ) : ℂ) =
      ((∏ v, f (s.piecewise k (l ∘ θ) v) (φ v) : ℝ) : ℂ) := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, halfProd_mul_halfProd_comp hθ hs]

private theorem dependsOn_halfProd (k : V → X) : DependsOn (fun φ ↦ halfProd f s k φ) s := by
  classical
  intro φ ψ h
  simp only [halfProd]
  exact prod_congr rfl fun v hv ↦ by rw [h v (mem_filter.mp hv).2]

variable [MeasurableSpace S] {μ : Measure (V → S)}

private theorem measurable_halfProd (hf : ∀ a, Measurable (f a)) (k : V → X) :
    Measurable fun φ ↦ halfProd f s k φ := by
  simp only [halfProd]
  exact Finset.measurable_fun_prod _ fun v _ ↦ (hf _).comp (measurable_pi_apply v)

private theorem integrable_prod_comp [IsFiniteMeasure μ] (hf : ∀ a, Measurable (f a)) {C : ℝ}
    (hC : ∀ a t, |f a t| ≤ C) (k : V → X) : Integrable (fun φ ↦ ∏ v, f (k v) (φ v)) μ := by
  refine Integrable.of_bound (Finset.measurable_fun_prod _ fun v _ ↦
    (hf (k v)).comp (measurable_pi_apply v)).aestronglyMeasurable (∏ _v : V, C)
    (ae_of_all _ fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_prod]
  exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun v _ ↦ hC _ _

open Classical in
/-- Reflection positivity for products of functions of a single spin: the Cauchy–Schwarz inequality
bounds the integral of a product by the integrals of the two reflected products. -/
private theorem sq_integral_prod_le (hμ : IsReflectionPositive μ θ s)
    (hθ : Function.Involutive θ) (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (hf : ∀ a, Measurable (f a))
    (hfi : ∀ k : V → X, Integrable (fun φ ↦ ∏ v, f (k v) (φ v)) μ) (g : V → X) :
    |∫ φ, ∏ v, f (g v) (φ v) ∂μ| ^ 2 ≤
      (∫ φ, ∏ v, f (s.piecewise g (g ∘ θ) v) (φ v) ∂μ) *
        ∫ φ, ∏ v, f (s.piecewise (g ∘ θ) g v) (φ v) ∂μ := by
  have hint (k l : V → X) : Integrable
      (fun φ ↦ (halfProd f s k φ : ℂ) * conj (halfProd f s l (φ ∘ θ) : ℂ)) μ := by
    simp only [ofReal_halfProd_mul_conj hθ hs]
    exact (hfi _).ofReal
  have hval (k l : V → X) :
      ∫ φ, (halfProd f s k φ : ℂ) * conj (halfProd f s l (φ ∘ θ) : ℂ) ∂μ =
        ((∫ φ, ∏ v, f (s.piecewise k (l ∘ θ) v) (φ v) ∂μ : ℝ) : ℂ) := by
    simp only [ofReal_halfProd_mul_conj hθ hs]
    exact integral_complex_ofReal
  have hθθ : (g ∘ θ) ∘ θ = g := funext fun v ↦ congrArg g (hθ v)
  have key := hμ.norm_integral_mul_conj_sq_le
    (f := fun φ ↦ (halfProd f s g φ : ℂ)) (g := fun φ ↦ (halfProd f s (g ∘ θ) φ : ℂ))
    (measurable_halfProd hf g).complex_ofReal
    (fun φ ψ h ↦ congrArg Complex.ofReal (dependsOn_halfProd g h))
    (measurable_halfProd hf (g ∘ θ)).complex_ofReal
    (fun φ ψ h ↦ congrArg Complex.ofReal (dependsOn_halfProd (g ∘ θ) h))
    (hint _ _) (hint _ _) (hint _ _)
  simp only [hval, hθθ, Set.piecewise_same, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_re] at key
  exact key

/-- Reflection positivity for a constant labelling. -/
private theorem integral_prod_const_nonneg (hμ : IsReflectionPositive μ θ s)
    (hθ : Function.Involutive θ) (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (hf : ∀ a, Measurable (f a)) (a : X) :
    0 ≤ ∫ φ, ∏ v, f a (φ v) ∂μ := by
  classical
  have h := hμ.integral_mul_conj_nonneg (f := fun φ ↦ (halfProd f s (fun _ ↦ a) φ : ℂ))
    (measurable_halfProd hf fun _ ↦ a).complex_ofReal
    (fun φ ψ h ↦ congrArg Complex.ofReal (dependsOn_halfProd (fun _ ↦ a) h))
  have hcomp : (fun _ : V ↦ a) ∘ θ = fun _ ↦ a := rfl
  simp only [ofReal_halfProd_mul_conj hθ hs, hcomp, Set.piecewise_same] at h
  rw [integral_complex_ofReal] at h
  exact Complex.zero_le_real.mp h

end Product

/-! ### The chessboard estimate -/

section Chessboard

variable [Fintype V] [MeasurableSpace S] {μ : Measure (V → S)} {G : SimpleGraph V}

/-- **The chessboard estimate.** Let `μ` be a measure on the spin configurations of a finite
connected graph with at least two sites, and suppose that any two neighbours are separated by a
reflection through edges for which `μ` is reflection positive. Then
`|∫ ∏_v f_v(φ_v) dμ| ^ |V| ≤ ∏_w ∫ ∏_v f_w(φ_v) dμ` for measurable real functions `f_v` such that
the product `∏_v f_{k(v)}(φ_v)` is integrable for every `k : V → V`. -/
theorem chessboard [Nontrivial V] (hG : G.Preconnected)
    (hμ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, G.IsEdgeReflection θ s ∧ IsReflectionPositive μ θ s ∧
      (v ∈ s ↔ w ∉ s))
    {f : V → S → ℝ} (hf : ∀ v, Measurable (f v))
    (hfi : ∀ k : V → V, Integrable (fun φ ↦ ∏ v, f (k v) (φ v)) μ) :
    |∫ φ, ∏ v, f v (φ v) ∂μ| ^ Fintype.card V ≤ ∏ w, ∫ φ, ∏ v, f w (φ v) ∂μ := by
  classical
  refine SimpleGraph.chessboard_of_forall_sq_le hG (Z := fun g : V → V ↦ ∫ φ, ∏ v, f (g v) (φ v) ∂μ)
    (fun v w hvw ↦ ?_) (fun a ↦ ?_) id
  · obtain ⟨θ, s, hθ, hRP, hsep⟩ := hμ hvw
    have hCS := sq_integral_prod_le hRP hθ.involutive hθ.map_mem_iff hf hfi
    by_cases hv : v ∈ s
    · exact ⟨θ, s, hθ, hv, hsep.mp hv, hCS⟩
    · -- The complementary half contains `v`, and the two reflected labellings change places.
      have hw : w ∈ s := by_contra fun hw ↦ hv (hsep.mpr hw)
      refine ⟨θ, sᶜ, hθ.compl, (Set.mem_compl_iff s v).mpr hv, Set.notMem_compl_iff.mpr hw,
        fun g ↦ ?_⟩
      rw [Set.piecewise_compl, Set.piecewise_compl, mul_comm]
      exact hCS g
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨w, hvw⟩ := hG.exists_adj_of_nontrivial v
    obtain ⟨θ, s, hθ, hRP, -⟩ := hμ hvw
    exact integral_prod_const_nonneg hRP hθ.involutive hθ.map_mem_iff hf a

/-- **The chessboard estimate for bounded functions.** If the measure `μ` in the chessboard estimate
is finite, the estimate holds for bounded measurable real functions `f_v`. -/
theorem chessboard_of_bounded [IsFiniteMeasure μ] [Nontrivial V] (hG : G.Preconnected)
    (hμ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, G.IsEdgeReflection θ s ∧ IsReflectionPositive μ θ s ∧
      (v ∈ s ↔ w ∉ s))
    {f : V → S → ℝ} (hf : ∀ v, Measurable (f v)) (hfb : ∃ C, ∀ v t, |f v t| ≤ C) :
    |∫ φ, ∏ v, f v (φ v) ∂μ| ^ Fintype.card V ≤ ∏ w, ∫ φ, ∏ v, f w (φ v) ∂μ :=
  chessboard hG hμ hf (integrable_prod_comp hf hfb.choose_spec)

/-- **The chessboard estimate for events.** Let `μ` be a finite measure on the spin configurations
of a finite connected graph, and suppose that any two neighbours are separated by a reflection
through edges for which `μ` is reflection positive. Let `E_v` be measurable sets of spins. Then the
measure of the configurations with `φ_v ∈ E_v` for all `v`, raised to the power `|V|`, is at most
the product over the sites `w` of the measures of the configurations with `φ_v ∈ E_w` for all
`v`. -/
theorem measureReal_univ_pi_pow_card_le [IsFiniteMeasure μ] (hG : G.Preconnected)
    (hμ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, G.IsEdgeReflection θ s ∧ IsReflectionPositive μ θ s ∧
      (v ∈ s ↔ w ∉ s))
    {E : V → Set S} (hE : ∀ v, MeasurableSet (E v)) :
    μ.real (Set.univ.pi E) ^ Fintype.card V ≤ ∏ w, μ.real (Set.univ.pi fun _ ↦ E w) := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · -- With at most one site the two sides agree.
    have hE' (w : V) : (fun _ ↦ E w) = E := funext fun v ↦ congrArg E (Subsingleton.elim w v)
    simp only [hE', prod_const, card_univ, le_refl]
  have hprod (k : V → V) :
      ∫ φ, ∏ v, (E (k v)).indicator (1 : S → ℝ) (φ v) ∂μ =
        μ.real (Set.univ.pi fun v ↦ E (k v)) := by
    have hpt (φ : V → S) : ∏ v, (E (k v)).indicator (1 : S → ℝ) (φ v) =
        (Set.univ.pi fun v ↦ E (k v)).indicator (1 : (V → S) → ℝ) φ := by
      rw [← Finset.coe_univ, Set.indicator_pi_one_apply]
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_indicator_one (MeasurableSet.univ_pi fun v ↦ hE (k v))]
  have hbdd (v : V) (t : S) : |(E v).indicator (1 : S → ℝ) t| ≤ 1 := by
    simpa only [Real.norm_eq_abs, Pi.one_apply, abs_one] using
      norm_indicator_le_norm_self (s := E v) (1 : S → ℝ) t
  have h := chessboard_of_bounded hG hμ (f := fun v ↦ (E v).indicator (1 : S → ℝ))
    (fun v ↦ measurable_one.indicator (hE v)) ⟨1, hbdd⟩
  have hid : ∫ φ, ∏ v, (E v).indicator (1 : S → ℝ) (φ v) ∂μ = μ.real (Set.univ.pi E) :=
    hprod fun v ↦ v
  have hconst (w : V) : ∫ φ, ∏ v, (E w).indicator (1 : S → ℝ) (φ v) ∂μ =
      μ.real (Set.univ.pi fun _ ↦ E w) := hprod fun _ ↦ w
  simpa only [hid, hconst, abs_of_nonneg measureReal_nonneg] using h

end Chessboard

end TauCeti.LatticeFieldTheory
