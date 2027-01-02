/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.EdgeReflection

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The chessboard estimate for functions of labellings

Let `Z` be a real function of the labellings `g : V → X` of the vertices of a finite connected
graph. Suppose that any two neighbours are separated by a reflection through edges for which `Z`
satisfies the Cauchy–Schwarz inequality `|Z g| ^ 2 ≤ Z g₁ * Z g₂`, where `g₁` and `g₂` are the
labellings obtained from `g` by reflecting one half onto the other. If `Z` is nonnegative on
constant labellings, it satisfies the *chessboard estimate* `|Z g| ^ |V| ≤ ∏_v Z (g v)`, where
`Z (g v)` is the value at the labelling that is constant with value `g v`.

For the integrals of products of functions of a single spin against a reflection positive measure
this is the chessboard estimate of statistical mechanics.

## Main declarations

* `SimpleGraph.chessboard_of_forall_sq_le`: the chessboard estimate.

## References

* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Proposition 2.16.
* S. Friedli, Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Section 10.3.
-/

public section

open Filter Topology Finset

namespace SimpleGraph

variable {V X : Type*} [Fintype V] {G : SimpleGraph V} {θ : V → V} {s : Set V} {g : V → X}

open Classical in
/-- The number of ordered pairs of neighbours at which the labelling `g` takes different values. -/
private noncomputable def disagreement (G : SimpleGraph V) (g : V → X) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ g x ≠ g y then 1 else 0

omit [Fintype V] in
/-- The two labellings obtained by reflecting a half onto the other agree at the ends of every edge
between the two halves. -/
private theorem not_adj_and_ne_of_isEdgeReflection (h : G.IsEdgeReflection θ s) (g : V → X)
    {x y : V} (hx : x ∈ s) (hy : y ∉ s) :
    ¬(G.Adj x y ∧ g x ≠ g (θ y)) ∧ ¬(G.Adj x y ∧ g (θ x) ≠ g y) :=
  ⟨fun hxy ↦ hxy.2 (congrArg g (h.involutive.eq_iff.mp (h.map_eq_of_adj hxy.1 hx hy))),
    fun hxy ↦ hxy.2 (congrArg g (h.map_eq_of_adj hxy.1 hx hy))⟩

open Classical in
/-- If two neighbours on different sides carry different labels, one of the two labellings obtained
by reflecting a half onto the other has fewer disagreements. -/
private theorem disagreement_piecewise_add_lt (h : G.IsEdgeReflection θ s) {v w : V}
    (hvw : G.Adj v w) (hg : g v ≠ g w) (hv : v ∈ s) (hw : w ∉ s) :
    disagreement G (s.piecewise g (g ∘ θ)) + disagreement G (s.piecewise (g ∘ θ) g) <
      2 * disagreement G g := by
  let d (g : V → X) (x y : V) : ℕ := if G.Adj x y ∧ g x ≠ g y then 1 else 0
  have hdθ (x y : V) : d g (θ x) (θ y) = if G.Adj x y ∧ g (θ x) ≠ g (θ y) then 1 else 0 := by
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
        Function.comp_apply, ite_eq_right (not_adj_and_ne_of_isEdgeReflection h g hx hy).1,
        ite_eq_right (not_adj_and_ne_of_isEdgeReflection h g hx hy).2, add_zero, Nat.zero_le]
    · have h1 : ¬(G.Adj x y ∧ g (θ x) ≠ g y) := fun hxy ↦
        (not_adj_and_ne_of_isEdgeReflection h g hy hx).1 ⟨hxy.1.symm, hxy.2.symm⟩
      have h2 : ¬(G.Adj x y ∧ g x ≠ g (θ y)) := fun hxy ↦
        (not_adj_and_ne_of_isEdgeReflection h g hy hx).2 ⟨hxy.1.symm, hxy.2.symm⟩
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
/-- The chessboard estimate for an abstract functional `Z` of the labellings that satisfies the
Cauchy–Schwarz inequality for reflections separating any two neighbours, with the values of `Z` on
constant labellings replaced by positive upper bounds `N`. -/
private theorem abs_pow_card_le_prod_of_pos [Finite X] (hG : G.Preconnected) {Z : (V → X) → ℝ}
    (hZ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, G.IsEdgeReflection θ s ∧ v ∈ s ∧ w ∉ s ∧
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
        have hgv : (fun _ ↦ g v) = g := funext fun w ↦
          Reachable.apply_eq_apply (fun i j ↦ hconst i j) (hG v w)
        simpa only [hgv] using hZN (g v)
      · push Not at hconst
        obtain ⟨v, w, hvw, hne⟩ := hconst
        obtain ⟨θ, s, hθ, hv, hw, hCS⟩ := hZ hvw
        set g₁ := s.piecewise g (g ∘ θ)
        set g₂ := s.piecewise (g ∘ θ) g
        have hlt : disagreement G g₁ + disagreement G g₂ < 2 * disagreement G g :=
          disagreement_piecewise_add_lt hθ hvw hne hv hw
        have hsq : Φ g ^ 2 ≤ Φ g₁ * Φ g₂ := by
          have hPP : P g₁ * P g₂ = P g ^ 2 := by
            simp only [P, g₁, g₂, Set.apply_piecewise _ _ _ fun _ ↦ N]
            rw [prod_piecewise_mul_prod_piecewise, sq]
            exact congrArg _ (hθ.involutive.bijective.prod_comp fun v ↦ N (g v))
          have hCS' : |Z g| ^ 2 ≤ |Z g₁| * |Z g₂| :=
            (hCS g).trans ((le_abs_self _).trans (abs_mul _ _).le)
          simp only [Φ]
          rw [div_mul_div_comm, ← mul_pow, hPP, div_pow, ← pow_mul, mul_comm (Fintype.card V) 2,
            pow_mul]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hCS' _)
            (sq_nonneg _)
        by_contra! hM
        rw [hg, sq] at hsq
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
/-- **The chessboard estimate for a function of labellings.** Let `Z` be a real function of the
labellings `g : V → X` of a finite connected graph that is nonnegative on constant labellings.
Suppose that any two neighbours are separated by a reflection `θ` through edges, with half `s`, for
which the Cauchy–Schwarz inequality `|Z g| ^ 2 ≤ Z g₁ * Z g₂` holds, where `g₁` and `g₂` are the
labellings that agree with `g` on `s` and on its complement and are extended by reflection. Then
`|Z g| ^ |V|` is at most the product over the sites `v` of the values of `Z` at the constant
labellings `g v`. -/
theorem chessboard_of_forall_sq_le (hG : G.Preconnected) {Z : (V → X) → ℝ}
    (hZ : ∀ ⦃v w⦄, G.Adj v w → ∃ θ s, G.IsEdgeReflection θ s ∧ v ∈ s ∧ w ∉ s ∧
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
  -- Only the finitely many labels in the range of `g` occur.
  refine abs_pow_card_le_prod_of_pos hG (X := Set.range g) (Z := fun k ↦ Z fun v ↦ (k v).val)
    (fun v w hvw ↦ ?_) (N := fun a ↦ (Z fun _ ↦ a.val) + δ)
    (fun a ↦ add_pos_of_nonneg_of_pos (hZ0 a) hδ')
    (fun a ↦ by rw [abs_of_nonneg (hZ0 a)]; exact le_add_of_nonneg_right hδ'.le)
    fun v ↦ ⟨g v, Set.mem_range_self v⟩
  obtain ⟨θ, s, hθ, hv, hw, hCS⟩ := hZ hvw
  refine ⟨θ, s, hθ, hv, hw, fun k ↦ ?_⟩
  simp only [Set.apply_piecewise _ _ _ fun _ ↦ Subtype.val]
  exact hCS fun v ↦ (k v).val

end SimpleGraph
