/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Probability.LatticeFieldTheory.ReflectionPositivity.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The chessboard estimate

Let `μ` be a finite measure on the spin configurations `φ : V → S` of a finite connected graph with
at least two sites. Suppose that any two neighbours `v`, `w` are separated by a reflection through
edges for which `μ` is reflection positive. Then bounded measurable real functions `f_v` of a single
spin satisfy the *chessboard estimate*
`|∫ ∏_v f_v(φ_v) dμ| ^ |V| ≤ ∏_w ∫ ∏_v f_w(φ_v) dμ`,
and in particular the probability that `φ_v ∈ E_v` for all sites `v` is controlled by the
probabilities of the constant events that `φ_v ∈ E_w` for all sites `v`.

On the discrete torus `(ℤ/2Lℤ)^d` the reflections in the hyperplanes bisecting edges separate all
pairs of neighbours. The hypothesis of at least two sites excludes the one-point torus, on which
the estimate fails for the constant function `-1`.

## Main declarations

* `TauCeti.LatticeFieldTheory.IsEdgeReflection G θ s`: `θ` is a reflection of the graph `G` through
  edges, which exchanges the half `s` of the sites with its complement.
* `TauCeti.LatticeFieldTheory.chessboard`: the chessboard estimate.
* `TauCeti.LatticeFieldTheory.measureReal_univ_pi_pow_card_le`: the chessboard estimate for events.

## References

* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Proposition 2.16 and
  Corollary 2.17.
* S. Friedli, Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Section 10.3.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

namespace TauCeti.LatticeFieldTheory

variable {V S X : Type*}

/-- `IsEdgeReflection G θ s` states that `θ` is a reflection of the graph `G` through edges, with
half `s`: an involution of the sites that preserves adjacency, exchanges `s` with its complement,
and exchanges the two ends of every edge between `s` and its complement. -/
structure IsEdgeReflection (G : SimpleGraph V) (θ : V → V) (s : Set V) : Prop where
  /-- `θ` is an involution. -/
  involutive : Function.Involutive θ
  /-- `θ` preserves adjacency. -/
  map_adj : ∀ ⦃x y⦄, G.Adj x y → G.Adj (θ x) (θ y)
  /-- `θ` exchanges `s` with its complement. -/
  map_mem_iff : ∀ x, θ x ∈ s ↔ x ∉ s
  /-- An edge between `s` and its complement joins a site to its reflection. -/
  map_eq_of_adj : ∀ ⦃x y⦄, G.Adj x y → x ∈ s → y ∉ s → θ x = y

namespace IsEdgeReflection

variable {G : SimpleGraph V} {θ : V → V} {s : Set V}

/-- A reflection through edges exchanges the two halves, so it is also a reflection for the
complementary half. -/
theorem compl (h : IsEdgeReflection G θ s) : IsEdgeReflection G θ sᶜ where
  involutive := h.involutive
  map_adj := h.map_adj
  map_mem_iff x := by rw [Set.mem_compl_iff, Set.mem_compl_iff, h.map_mem_iff]
  map_eq_of_adj x y hxy hx hy := by
    rw [← h.map_eq_of_adj hxy.symm (Set.notMem_compl_iff.mp hy) hx, h.involutive y]

/-- A reflection through edges preserves and reflects adjacency. -/
theorem adj_iff (h : IsEdgeReflection G θ s) {x y : V} : G.Adj (θ x) (θ y) ↔ G.Adj x y :=
  ⟨fun hxy ↦ by simpa only [h.involutive x, h.involutive y] using h.map_adj hxy,
    fun hxy ↦ h.map_adj hxy⟩

/-- A reflection through edges has no fixed sites. -/
theorem map_ne (h : IsEdgeReflection G θ s) (x : V) : θ x ≠ x := fun hx ↦ by
  have := h.map_mem_iff x
  rw [hx] at this
  exact iff_not_self this

end IsEdgeReflection

/-! ### The combinatorial argument -/

section Combinatorial

variable [Fintype V] {G : SimpleGraph V} {θ : V → V} {s : Set V} {g : V → X}

open Classical in
/-- The number of ordered pairs of neighbours at which the labelling `g` takes different values. -/
private def disagreement (G : SimpleGraph V) (g : V → X) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ g x ≠ g y then 1 else 0

omit [Fintype V] in
/-- The two labellings obtained by reflecting a half onto the other agree at the ends of every edge
between the two halves. -/
private theorem IsEdgeReflection.not_adj_and_ne (h : IsEdgeReflection G θ s) (g : V → X) {x y : V}
    (hx : x ∈ s) (hy : y ∉ s) :
    ¬(G.Adj x y ∧ g x ≠ g (θ y)) ∧ ¬(G.Adj x y ∧ g (θ x) ≠ g y) :=
  ⟨fun hxy ↦ hxy.2 (congrArg g (h.involutive.eq_iff.mp (h.map_eq_of_adj hxy.1 hx hy))),
    fun hxy ↦ hxy.2 (congrArg g (h.map_eq_of_adj hxy.1 hx hy))⟩

open Classical in
/-- If two neighbours on different sides carry different labels, one of the two labellings obtained
by reflecting a half onto the other has fewer disagreements. -/
private theorem disagreement_piecewise_add_lt (h : IsEdgeReflection G θ s) {v w : V}
    (hvw : G.Adj v w) (hg : g v ≠ g w) (hv : v ∈ s) (hw : w ∉ s) :
    disagreement G (s.piecewise g (g ∘ θ)) + disagreement G (s.piecewise (g ∘ θ) g) <
      2 * disagreement G g := by
  let d (g : V → X) (x y : V) : ℕ := if G.Adj x y ∧ g x ≠ g y then 1 else 0
  have hdθ (x y : V) : d g (θ x) (θ y) = if G.Adj x y ∧ g (θ x) ≠ g (θ y) then 1 else 0 := by
    -- CHECK: the decidability instances still agree after rewriting the condition.
    simp only [d, h.adj_iff]
  have hle (x y : V) : d (s.piecewise g (g ∘ θ)) x y + d (s.piecewise (g ∘ θ) g) x y ≤
      if (x ∈ s ↔ y ∈ s) then d g x y + d g (θ x) (θ y) else 0 := by
    rw [hdθ]
    simp only [d]
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · rw [ite_eq_left (iff_of_true hx hy)]
      simp only [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy,
        Function.comp_apply, le_refl]
    · simp only [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_notMem _ _ _ hy,
        Function.comp_apply, ite_eq_right (h.not_adj_and_ne g hx hy).1,
        ite_eq_right (h.not_adj_and_ne g hx hy).2, add_zero, Nat.zero_le]
    · have h1 : ¬(G.Adj x y ∧ g (θ x) ≠ g y) := fun hxy ↦
        (h.not_adj_and_ne g hy hx).1 ⟨hxy.1.symm, hxy.2.symm⟩
      have h2 : ¬(G.Adj x y ∧ g x ≠ g (θ y)) := fun hxy ↦
        (h.not_adj_and_ne g hy hx).2 ⟨hxy.1.symm, hxy.2.symm⟩
      simp only [Set.piecewise_eq_of_notMem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy,
        Function.comp_apply, ite_eq_right h1, ite_eq_right h2, add_zero, Nat.zero_le]
    · rw [ite_eq_left (iff_of_false hx hy)]
      simp only [Set.piecewise_eq_of_notMem _ _ _ hx, Set.piecewise_eq_of_notMem _ _ _ hy,
        Function.comp_apply]
      exact (add_comm _ _).le
  have hle' (x y : V) : d (s.piecewise g (g ∘ θ)) x y + d (s.piecewise (g ∘ θ) g) x y ≤
      d g x y + d g (θ x) (θ y) := by
    refine (hle x y).trans ?_
    split_ifs
    exacts [le_rfl, Nat.zero_le _]
  have hlt : d (s.piecewise g (g ∘ θ)) v w + d (s.piecewise (g ∘ θ) g) v w <
      d g v w + d g (θ v) (θ w) := by
    refine (hle v w).trans_lt ?_
    have hiff : ¬(v ∈ s ↔ w ∈ s) := fun h ↦ hw (h.mp hv)
    rw [ite_eq_right hiff]
    exact Nat.add_pos_left (by simp only [d, ite_eq_left (And.intro hvw hg), zero_lt_one]) _
  -- Summing over all pairs, the reflected disagreements add up to the original ones.
  have hrefl : ∑ x, ∑ y, d g (θ x) (θ y) = ∑ x, ∑ y, d g x y := by
    rw [← h.involutive.bijective.sum_comp fun x ↦ ∑ y, d g x y]
    exact sum_congr rfl fun x _ ↦ h.involutive.bijective.sum_comp fun y ↦ d g (θ x) y
  have hsum : ∑ x, ∑ y, (d (s.piecewise g (g ∘ θ)) x y + d (s.piecewise (g ∘ θ) g) x y) <
      ∑ x, ∑ y, (d g x y + d g (θ x) (θ y)) :=
    sum_lt_sum (fun x _ ↦ sum_le_sum fun y _ ↦ hle' x y)
      ⟨v, mem_univ v, sum_lt_sum (fun y _ ↦ hle' v y) ⟨w, mem_univ w, hlt⟩⟩
  simp only [sum_add_distrib, hrefl, ← two_mul] at hsum
  simpa only [disagreement, d] using hsum

open Classical in
/-- The product of a function of the labels over the two reflected labellings is the square of its
product over the original one. -/
private theorem prod_piecewise_mul_prod_piecewise (hθ : Function.Involutive θ) (N : X → ℝ) :
    (∏ v, N (s.piecewise g (g ∘ θ) v)) * ∏ v, N (s.piecewise (g ∘ θ) g v) =
      (∏ v, N (g v)) ^ 2 := by
  have h (v : V) : N (s.piecewise g (g ∘ θ) v) * N (s.piecewise (g ∘ θ) g v) =
      N (g v) * N (g (θ v)) := by
    by_cases hv : v ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hv, Set.piecewise_eq_of_mem _ _ _ hv, Function.comp_apply]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hv, Set.piecewise_eq_of_notMem _ _ _ hv,
        Function.comp_apply, mul_comm]
  rw [← prod_mul_distrib, prod_congr rfl fun v _ ↦ h v, prod_mul_distrib,
    hθ.bijective.prod_comp fun v ↦ N (g v), sq]

omit [Fintype V] in
/-- A labelling of a connected graph that agrees at any two neighbours is constant. -/
private theorem eq_of_forall_adj (hG : G.Preconnected) (hg : ∀ v w, G.Adj v w → g v = g w)
    (v w : V) : g v = g w := by
  have hvw := (SimpleGraph.reachable_iff_reflTransGen v w).mp (hG v w)
  induction hvw with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hg _ _ hbc)

open Classical in
/-- The chessboard estimate for an abstract functional `Z` of the labellings that satisfies the
Cauchy–Schwarz inequality for reflections separating any two neighbours, with the values of `Z` on
constant labellings replaced by positive upper bounds `N`. -/
private theorem abs_pow_card_le_prod_of_pos [Finite X] (hG : G.Preconnected) {Z : (V → X) → ℝ}
    (hZ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, IsEdgeReflection G θ s ∧ v ∈ s ∧ w ∉ s ∧
      ∀ g, |Z g| ^ 2 ≤ Z (s.piecewise g (g ∘ θ)) * Z (s.piecewise (g ∘ θ) g))
    {N : X → ℝ} (hN : ∀ a, 0 < N a) (hZN : ∀ a, |Z (fun _ ↦ a)| ≤ N a) (g : V → X) :
    |Z g| ^ Fintype.card V ≤ ∏ v, N (g v) := by
  let P (g : V → X) : ℝ := ∏ v, N (g v)
  have hP (g : V → X) : 0 < P g := prod_pos fun v _ ↦ hN (g v)
  let Φ (g : V → X) : ℝ := |Z g| ^ Fintype.card V / P g
  have hΦ0 (g : V → X) : 0 ≤ Φ g := div_nonneg (pow_nonneg (abs_nonneg _) _) (hP g).le
  have : Nonempty (V → X) := ⟨g⟩
  -- Among the labellings that maximise the ratio of the two sides, one is constant.
  obtain ⟨g₀, hg₀⟩ := Finite.exists_max Φ
  have key (n : ℕ) : ∀ g, disagreement G g = n → Φ g = Φ g₀ → Φ g₀ ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hgn hg
      by_cases hconst : ∀ v w, G.Adj v w → g v = g w
      · rw [← hg]
        refine (div_le_one₀ (hP g)).mpr ?_
        rw [← card_univ, ← prod_const]
        refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun v _ ↦ ?_
        have hgv : (fun _ ↦ g v) = g := funext fun w ↦ eq_of_forall_adj hG hconst v w
        simpa only [hgv] using hZN (g v)
      · push Not at hconst
        obtain ⟨v, w, hvw, hne⟩ := hconst
        obtain ⟨θ, s, hθ, hv, hw, hCS⟩ := hZ hvw
        set g₁ := s.piecewise g (g ∘ θ)
        set g₂ := s.piecewise (g ∘ θ) g
        have hlt : disagreement G g₁ + disagreement G g₂ < 2 * disagreement G g :=
          disagreement_piecewise_add_lt hθ hvw hne hv hw
        have hsq : Φ g ^ 2 ≤ Φ g₁ * Φ g₂ := by
          have hPP : P g₁ * P g₂ = P g ^ 2 := prod_piecewise_mul_prod_piecewise hθ.involutive N
          have hCS' : |Z g| ^ 2 ≤ |Z g₁| * |Z g₂| :=
            (hCS g).trans ((le_abs_self _).trans (abs_mul _ _).le)
          simp only [Φ]
          rw [div_mul_div_comm, ← mul_pow, hPP, div_pow, ← pow_mul, mul_comm (Fintype.card V) 2,
            pow_mul]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hCS' _)
            (sq_nonneg _)
        by_contra! hM
        rw [hg] at hsq
        rw [sq] at hsq
        have hpos : 0 < Φ g₀ := zero_lt_one.trans hM
        have h₁ : Φ g₁ = Φ g₀ := le_antisymm (hg₀ g₁) (le_of_mul_le_mul_right
          (hsq.trans (mul_le_mul_of_nonneg_left (hg₀ g₂) (hΦ0 g₁))) hpos)
        have h₂ : Φ g₂ = Φ g₀ := le_antisymm (hg₀ g₂) (le_of_mul_le_mul_left
          (hsq.trans (mul_le_mul_of_nonneg_right (hg₀ g₁) (hΦ0 g₂))) hpos)
        rcases lt_or_ge (disagreement G g₁) n with hn | hn
        · exact absurd (ih _ hn g₁ rfl h₁) hM.not_ge
        · exact absurd (ih _ (by omega) g₂ rfl h₂) hM.not_ge
  exact (div_le_one₀ (hP g)).mp ((hg₀ g).trans (key _ g₀ rfl rfl))

open Classical in
/-- The chessboard estimate for an abstract functional `Z` of the labellings that satisfies the
Cauchy–Schwarz inequality for reflections separating any two neighbours and is nonnegative on
constant labellings. -/
private theorem abs_pow_card_le_prod [Finite X] (hG : G.Preconnected) {Z : (V → X) → ℝ}
    (hZ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, IsEdgeReflection G θ s ∧ v ∈ s ∧ w ∉ s ∧
      ∀ g, |Z g| ^ 2 ≤ Z (s.piecewise g (g ∘ θ)) * Z (s.piecewise (g ∘ θ) g))
    (hZ0 : ∀ a, 0 ≤ Z fun _ ↦ a) (g : V → X) :
    |Z g| ^ Fintype.card V ≤ ∏ v, Z fun _ ↦ g v := by
  -- Add `δ > 0` to the constant values, and let `δ` tend to `0`.
  have hcont : Continuous fun δ : ℝ ↦ ∏ v, ((Z fun _ ↦ g v) + δ) := by fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ ∏ v, ((Z fun _ ↦ g v) + δ)) (𝓝[>] 0)
      (𝓝 (∏ v, Z fun _ ↦ g v)) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using h
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  exact abs_pow_card_le_prod_of_pos hG hZ (N := fun a ↦ (Z fun _ ↦ a) + δ)
    (fun a ↦ add_pos_of_nonneg_of_pos (hZ0 a) hδ')
    (fun a ↦ by rw [abs_of_nonneg (hZ0 a)]; exact le_add_of_nonneg_right hδ'.le) g

end Combinatorial

/-! ### Products of functions of a single spin -/

section Product

variable [Fintype V] [MeasurableSpace S] {μ : Measure (V → S)} {θ : V → V} {s : Set V}
  {f : X → S → ℝ}

open Classical in
/-- The product over the half `s` of the functions `f (k v)` of the spins `φ v`. -/
private def halfProd (f : X → S → ℝ) (s : Set V) (k : V → X) (φ : V → S) : ℝ :=
  ∏ v, if v ∈ s then f (k v) (φ v) else 1

open Classical in
/-- The product over one half times a reflected product over the same half is a product over all
sites. -/
private theorem halfProd_mul_halfProd_comp (hθ : Function.Involutive θ)
    (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (k l : V → X) (φ : V → S) :
    halfProd f s k φ * halfProd f s l (φ ∘ θ) =
      ∏ v, f (s.piecewise k (l ∘ θ) v) (φ v) := by
  have hrefl : halfProd f s l (φ ∘ θ) = ∏ v, if v ∈ s then 1 else f (l (θ v)) (φ v) := by
    rw [halfProd]
    refine (hθ.bijective.prod_comp _).symm.trans (prod_congr rfl fun v _ ↦ ?_)
    simp only [Function.comp_apply, hθ v]
    by_cases hv : v ∈ s
    · rw [ite_eq_right (mt (hs v).mp (not_not.mpr hv)), ite_eq_left hv]
    · rw [ite_eq_left ((hs v).mpr hv), ite_eq_right hv]
  rw [hrefl, halfProd, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, ite_eq_left hv, mul_one, Set.piecewise_eq_of_mem _ _ _ hv]
  · rw [ite_eq_right hv, ite_eq_right hv, one_mul, Set.piecewise_eq_of_notMem _ _ _ hv,
      Function.comp_apply]

private theorem measurable_halfProd (hf : ∀ a, Measurable (f a)) (k : V → X) :
    Measurable fun φ ↦ halfProd f s k φ := by
  classical
  simp only [halfProd]
  refine Finset.measurable_fun_prod _ fun v _ ↦ ?_
  by_cases hv : v ∈ s
  · simp only [ite_eq_left hv]
    exact (hf _).comp (measurable_pi_apply v)
  · simp only [ite_eq_right hv]
    exact measurable_const

private theorem dependsOn_halfProd (k : V → X) : DependsOn (fun φ ↦ halfProd f s k φ) s := by
  classical
  intro φ ψ h
  simp only [halfProd]
  refine prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, ite_eq_left hv, h v hv]
  · rw [ite_eq_right hv, ite_eq_right hv]

private theorem integrable_prod_comp [IsFiniteMeasure μ] (hf : ∀ a, Measurable (f a)) {C : ℝ}
    (hC : ∀ a t, |f a t| ≤ C) (k : V → X) : Integrable (fun φ ↦ ∏ v, f (k v) (φ v)) μ := by
  refine Integrable.of_bound (Finset.measurable_fun_prod _ fun v _ ↦
    (hf (k v)).comp (measurable_pi_apply v)).aestronglyMeasurable (∏ _v : V, C)
    (ae_of_all _ fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_prod]
  exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun v _ ↦ hC _ _

open Classical in
private theorem ofReal_halfProd_mul_conj (hθ : Function.Involutive θ)
    (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (k l : V → X) (φ : V → S) :
    (halfProd f s k φ : ℂ) * conj (halfProd f s l (φ ∘ θ) : ℂ) =
      ((∏ v, f (s.piecewise k (l ∘ θ) v) (φ v) : ℝ) : ℂ) := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, halfProd_mul_halfProd_comp hθ hs]

open Classical in
/-- Reflection positivity for products of functions of a single spin: the Cauchy–Schwarz inequality
bounds the integral of a product by the integrals of the two reflected products. -/
private theorem sq_integral_prod_le [IsFiniteMeasure μ] (hμ : IsReflectionPositive μ θ s)
    (hθ : Function.Involutive θ) (hs : ∀ x, θ x ∈ s ↔ x ∉ s) (hf : ∀ a, Measurable (f a)) {C : ℝ}
    (hC : ∀ a t, |f a t| ≤ C) (g : V → X) :
    |∫ φ, ∏ v, f (g v) (φ v) ∂μ| ^ 2 ≤
      (∫ φ, ∏ v, f (s.piecewise g (g ∘ θ) v) (φ v) ∂μ) *
        ∫ φ, ∏ v, f (s.piecewise (g ∘ θ) g v) (φ v) ∂μ := by
  have hint (k l : V → X) : Integrable
      (fun φ ↦ (halfProd f s k φ : ℂ) * conj (halfProd f s l (φ ∘ θ) : ℂ)) μ := by
    simp only [ofReal_halfProd_mul_conj hθ hs]
    exact (integrable_prod_comp hf hC _).ofReal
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
  -- CHECK: `simp only` rewrites the integrals in `key`, stated with beta-reduced `f` and `g`.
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

variable [Fintype V] [Nontrivial V] [MeasurableSpace S] {μ : Measure (V → S)} [IsFiniteMeasure μ]
  {G : SimpleGraph V}

/-- **The chessboard estimate.** Let `μ` be a finite measure on the spin configurations of a finite
connected graph with at least two sites, and suppose that any two neighbours are separated by a
reflection through edges for which `μ` is reflection positive. Then, for bounded measurable real
functions `f_v`, `|∫ ∏_v f_v(φ_v) dμ| ^ |V| ≤ ∏_w ∫ ∏_v f_w(φ_v) dμ`. -/
theorem chessboard (hG : G.Preconnected)
    (hμ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, IsEdgeReflection G θ s ∧ IsReflectionPositive μ θ s ∧
      (v ∈ s ↔ w ∉ s))
    {f : V → S → ℝ} (hf : ∀ v, Measurable (f v)) (hfb : ∃ C, ∀ v t, |f v t| ≤ C) :
    |∫ φ, ∏ v, f v (φ v) ∂μ| ^ Fintype.card V ≤ ∏ w, ∫ φ, ∏ v, f w (φ v) ∂μ := by
  classical
  obtain ⟨C, hC⟩ := hfb
  refine abs_pow_card_le_prod hG (Z := fun g : V → V ↦ ∫ φ, ∏ v, f (g v) (φ v) ∂μ)
    (fun v w hvw ↦ ?_) (fun a ↦ ?_) id
  · obtain ⟨θ, s, hθ, hRP, hsep⟩ := hμ hvw
    have hCS := sq_integral_prod_le hRP hθ.involutive hθ.map_mem_iff hf hC
    by_cases hv : v ∈ s
    · exact ⟨θ, s, hθ, hv, hsep.mp hv, hCS⟩
    · -- The complementary half contains `v`, and the two reflected labellings change places.
      have hw : w ∈ s := by_contra fun hw ↦ hv (hsep.mpr hw)
      refine ⟨θ, sᶜ, hθ.compl, (Set.mem_compl_iff s v).mpr hv, Set.notMem_compl_iff.mpr hw,
        fun g ↦ ?_⟩
      -- CHECK: `Set.piecewise_compl` matches the decidability instances chosen here.
      rw [Set.piecewise_compl, Set.piecewise_compl, mul_comm]
      exact hCS g
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨w, hvw⟩ := hG.exists_adj_of_nontrivial v
    obtain ⟨θ, s, hθ, hRP, -⟩ := hμ hvw
    exact integral_prod_const_nonneg hRP hθ.involutive hθ.map_mem_iff hf a

/-- **The chessboard estimate for events.** Under the hypotheses of `chessboard`, the measure of the
configurations with `φ_v ∈ E_v` for all `v`, raised to the power `|V|`, is at most the product over
the sites `w` of the measures of the configurations with `φ_v ∈ E_w` for all `v`. -/
theorem measureReal_univ_pi_pow_card_le (hG : G.Preconnected)
    (hμ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, IsEdgeReflection G θ s ∧ IsReflectionPositive μ θ s ∧
      (v ∈ s ↔ w ∉ s))
    {E : V → Set S} (hE : ∀ v, MeasurableSet (E v)) :
    μ.real (Set.univ.pi E) ^ Fintype.card V ≤ ∏ w, μ.real (Set.univ.pi fun _ ↦ E w) := by
  have hprod (k : V → V) :
      ∫ φ, ∏ v, (E (k v)).indicator (1 : S → ℝ) (φ v) ∂μ =
        μ.real (Set.univ.pi fun v ↦ E (k v)) := by
    have hpt (φ : V → S) : ∏ v, (E (k v)).indicator (1 : S → ℝ) (φ v) =
        (Set.univ.pi fun v ↦ E (k v)).indicator (1 : (V → S) → ℝ) φ := by
      by_cases hφ : φ ∈ Set.univ.pi fun v ↦ E (k v)
      · rw [Set.indicator_of_mem hφ, Pi.one_apply]
        exact prod_eq_one fun v _ ↦ by
          rw [Set.indicator_of_mem (Set.mem_univ_pi.mp hφ v), Pi.one_apply]
      · rw [Set.indicator_of_notMem hφ]
        rw [Set.mem_univ_pi, not_forall] at hφ
        obtain ⟨v, hv⟩ := hφ
        exact prod_eq_zero (mem_univ v) (Set.indicator_of_notMem hv _)
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_indicator_one (MeasurableSet.univ_pi fun v ↦ hE (k v))]
  have hbdd (v : V) (t : S) : |(E v).indicator (1 : S → ℝ) t| ≤ 1 := by
    by_cases ht : t ∈ E v
    · rw [Set.indicator_of_mem ht, Pi.one_apply, abs_one]
    · rw [Set.indicator_of_notMem ht, abs_zero]
      exact zero_le_one
  have h := chessboard hG hμ (f := fun v ↦ (E v).indicator (1 : S → ℝ))
    (fun v ↦ measurable_one.indicator (hE v)) ⟨1, hbdd⟩
  have hid : ∫ φ, ∏ v, (E v).indicator (1 : S → ℝ) (φ v) ∂μ = μ.real (Set.univ.pi E) :=
    hprod fun v ↦ v
  have hconst (w : V) : ∫ φ, ∏ v, (E w).indicator (1 : S → ℝ) (φ v) ∂μ =
      μ.real (Set.univ.pi fun _ ↦ E w) := hprod fun _ ↦ w
  simpa only [hid, hconst, abs_of_nonneg measureReal_nonneg] using h

end Chessboard

end TauCeti.LatticeFieldTheory
