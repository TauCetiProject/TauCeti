/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# Symbol estimates from the Leibniz rules

This file proves two induction principles for functions of two symbols `a` (of order `m'`) and `b`
(of order `m`) that satisfy the Leibniz rules `∂(F a b) = F (∂a) b + F a (∂b)` for position and
frequency derivatives, where each frequency derivative lowers the order of one factor by one:

* `TauCeti.Symbol.exists_norm_mixedDeriv_le_of_leibniz`: if `F a b` satisfies a zero-derivative
  bound `C ⟨ξ⟩ ^ (m' + m - s)` for positions in a set `K` (uniformly over families of factors), then
  every mixed derivative `∂_x^α ∂_ξ^β (F a b)` satisfies the order-`m' + m - s` symbol estimate on
  `K`.
* `TauCeti.Symbol.exists_seminorm_le_of_leibniz`: the quantitative bilinear seminorm form: if the
  seminorm without derivatives `p_{L,[],[]}(B a b)` is bounded by a constant times a finite sum of
  seminorms of `a` on `L` times a finite sum of seminorms of `b` on `K` (for `b` vanishing outside
  `K`), then so is every seminorm `p_{L,α,β}(B a b)`.

These are used for the composition symbol `a # b`
(`TauCeti.Analysis.Pseudodifferential.Composition.Basic`), the remainders of its asymptotic
expansion (`TauCeti.Analysis.Pseudodifferential.Composition.Expansion`), the continuity of both
(`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`), and the uniform composition symbol
(`TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open TopologicalSpace (Compacts)
open scoped ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- **Symbol estimates from the Leibniz rules.** Let `F a b hb i` be smooth functions of the
position and the frequency, indexed by a family `a` of symbols of order `m'`, a family `b` of
symbols of order `m` satisfying a predicate `Q` and an index `i`, which satisfy the Leibniz rules
`∂ (F a b) = F (∂a) b + F a (∂b)` for the position and the frequency derivatives. Let `P` be a
predicate on the families `a`, and let `P` and `Q` be stable under the position and frequency
derivatives. If for every `a` with `P a` and every `b` with `Q b` the members are bounded by
`C ⟨ξ⟩ ^ (m' + m - s)` for positions in a set `K`, with `C` independent of `i`, then so is every
mixed derivative `∂_x^α ∂_ξ^β (F a b)`, with the weight `⟨ξ⟩ ^ (m' + m - s - |β|)`: each frequency
derivative falls on one of the two factors and lowers its order by one.

For single symbols `a` and `b`, take for `ι` the unit type. Taking `P` trivial and `K` compact gives
the local symbol estimates, and taking for `P` the estimates uniform in the position and in the
index (`Symbol.IsUniformFamily`) and `K = univ` gives uniform ones. -/
theorem exists_norm_mixedDeriv_le_of_leibniz {ι : Type*} (s : ℝ)
    (P : ∀ {m' : ℝ}, (ι → Symbol n W U m') → Prop)
    (hPspatial : ∀ {m' : ℝ} {a : ι → Symbol n W U m'}, P a → ∀ j, P fun i ↦ spatialDeriv j (a i))
    (hPfrequency : ∀ {m' : ℝ} {a : ι → Symbol n W U m'}, P a →
      ∀ j, P fun i ↦ frequencyDeriv j (a i))
    (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
    (hQspatial : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b → ∀ j, Q fun i ↦ spatialDeriv j (b i))
    (hQfrequency : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b →
      ∀ j, Q fun i ↦ frequencyDeriv j (b i))
    (F : ∀ {m m' : ℝ}, (ι → Symbol n W U m') → (b : ι → Symbol n V W m) → Q b → ι →
      CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U)
    (hF : ∀ {m m' : ℝ} (a : ι → Symbol n W U m') {b : ι → Symbol n V W m} (hb : Q b) (i : ι),
      ContDiff ℝ ∞ (F a b hb i))
    (hspatial : ∀ {m m' : ℝ} (a : ι → Symbol n W U m') {b : ι → Symbol n V W m} (hb : Q b)
      (j : Fin n) (i : ι) (x ξ : CoordinateSpace n),
        coordinateDeriv [j] (fun y ↦ F a b hb i (y, ξ)) x =
          F (fun i ↦ spatialDeriv j (a i)) b hb i (x, ξ) + F a _ (hQspatial hb j) i (x, ξ))
    (hfrequency : ∀ {m m' : ℝ} (a : ι → Symbol n W U m') {b : ι → Symbol n V W m} (hb : Q b)
      (j : Fin n) (i : ι) (x ξ : CoordinateSpace n),
        coordinateDeriv [j] (fun η ↦ F a b hb i (x, η)) ξ =
          F (fun i ↦ frequencyDeriv j (a i)) b hb i (x, ξ) + F a _ (hQfrequency hb j) i (x, ξ))
    {K : Set (CoordinateSpace n)}
    (hbound : ∀ {m m' : ℝ} (a : ι → Symbol n W U m'), P a → ∀ {b : ι → Symbol n V W m} (hb : Q b),
        ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ,
          ‖F a b hb i (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - s) / 2))
    (a : ι → Symbol n W U m') (ha : P a) {b : ι → Symbol n V W m} (hb : Q b)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (F a b hb i) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - s - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing m m' α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by
      simpa [List.length_eq_zero_iff] using hD
    obtain ⟨C, hC0, hC⟩ := hbound a ha hb
    exact ⟨C, hC0, fun i x hx ξ ↦ by simpa using hC i x hx ξ⟩
  | succ D ih =>
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · obtain ⟨C₁, hC₁0, hC₁⟩ := ih (fun i ↦ spatialDeriv j (a i)) (hPspatial ha j) hb α' []
          (by simpa using hD)
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih a ha (hQspatial hb j) α' [] (by simpa using hD)
        refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x hx ξ ↦ ?_⟩
        have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
            coordinateDeriv [j] (fun y ↦ F a b hb i (y, q.2)) q.1) =
              F (fun i ↦ spatialDeriv j (a i)) b hb i + F a _ (hQspatial hb j) i :=
          funext fun q ↦ hspatial a hb j i q.1 q.2
        rw [← mixedDeriv_coordinateDeriv_fst (hF a hb i), hfun]
        exact norm_mixedDeriv_add_le (hF _ hb i) (hF a _ i) (hC₁ i x hx ξ) (hC₂ i x hx ξ)
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih (fun i ↦ frequencyDeriv j (a i)) (hPfrequency ha j) hb α β' hlen
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih a ha (hQfrequency hb j) α β' hlen
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x hx ξ ↦ ?_⟩
      have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          coordinateDeriv [j] (fun η ↦ F a b hb i (q.1, η)) q.2) =
            F (fun i ↦ frequencyDeriv j (a i)) b hb i + F a _ (hQfrequency hb j) i :=
        funext fun q ↦ hfrequency a hb j i q.1 q.2
      have e₁ : (m' - 1 + m - s - β'.length) / 2 = (m' + m - s - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have e₂ : (m' + (m - 1) - s - β'.length) / 2 = (m' + m - s - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have h₁ := hC₁ i x hx ξ
      have h₂ := hC₂ i x hx ξ
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [← mixedDeriv_coordinateDeriv_snd, hfun]
      exact norm_mixedDeriv_add_le (hF _ hb i) (hF a _ i) h₁ h₂

/-- Two bilinear bounds `x ≤ C₁ P₁ Q₁` and `y ≤ C₂ P₂ Q₂` combine to `x + y ≤ (C₁ + C₂) P Q` for
`P ≥ P₁, P₂` and `Q ≥ Q₁, Q₂`. -/
private theorem add_le_add_mul_mul {x y C₁ C₂ P₁ P₂ Q₁ Q₂ P Q : ℝ}
    (hx : x ≤ C₁ * P₁ * Q₁) (hy : y ≤ C₂ * P₂ * Q₂) (h₁ : P₁ ≤ P) (h₂ : P₂ ≤ P) (h₃ : Q₁ ≤ Q)
    (h₄ : Q₂ ≤ Q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hQ₁ : 0 ≤ Q₁)
    (hQ₂ : 0 ≤ Q₂) : x + y ≤ (C₁ + C₂) * P * Q := by
  have e₁ : C₁ * P₁ * Q₁ ≤ C₁ * P * Q :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC₁) h₃ hQ₁ (mul_nonneg hC₁ (hP₁.trans h₁))
  have e₂ : C₂ * P₂ * Q₂ ≤ C₂ * P * Q :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₂ hC₂) h₄ hQ₂ (mul_nonneg hC₂ (hP₂.trans h₂))
  linarith

/-- **The step of a position derivative** in `exists_seminorm_le_of_leibniz`: a bilinear seminorm
bound for `p_{L,α,β}(B a b)` gives one for `p_{L,α ++ [j],β}(B a b)`, by the Leibniz rule
`∂_{x_j} (B a b) = B (∂_{x_j} a) b + B a (∂_{x_j} b)` and
`p_{L,α,β}(∂_{x_j} a) = p_{L,α ++ [j],β}(a)`. -/
private theorem seminorm_append_le_of_leibniz [DecidableEq (List (Fin n))] {μ : ℝ}
    (B : Symbol n W U m' → (b : Symbol n V W m) → b.HasCompactSpatialSupport → Symbol n V U μ)
    {j : Fin n} (hspatial : ∀ (a : Symbol n W U m') (b : Symbol n V W m)
      (hb : b.HasCompactSpatialSupport),
        spatialDeriv j (B a b hb) = B (spatialDeriv j a) b hb + B a (spatialDeriv j b)
          (hb.spatialDeriv j))
    {K L : Compacts (CoordinateSpace n)} {α β : List (Fin n)}
    {s t : Finset (List (Fin n) × List (Fin n))} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
      (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → Symbol.seminorm L α β (B a b hb) ≤
        C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t, Symbol.seminorm K i.1 i.2 b)
    (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport)
    (hbK : ∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) :
    Symbol.seminorm L (α ++ [j]) β (B a b hb) ≤
      (C + C) * (∑ i ∈ s ∪ s.image (Prod.map (· ++ [j]) id), Symbol.seminorm L i.1 i.2 a) *
        ∑ i ∈ t ∪ t.image (Prod.map (· ++ [j]) id), Symbol.seminorm K i.1 i.2 b := by
  have hf : Function.Injective (Prod.map (· ++ [j]) id : List (Fin n) × List (Fin n) → _) :=
    (List.append_left_injective [j]).prodMap Function.injective_id
  rw [← seminorm_spatialDeriv, hspatial]
  exact (map_add_le_add _ _ _).trans (add_le_add_mul_mul (hC _ b hb hbK)
    (hC a _ _ fun x hx ↦ coefficient_spatialDeriv_eq_zero K.isCompact.isClosed hbK j hx)
    (Finset.sum_le_sum_of_injOn _ hf.injOn Finset.subset_union_right
      (fun i _ ↦ (seminorm_spatialDeriv j L i.1 i.2 a).le) fun _ _ _ ↦ apply_nonneg _ _)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ apply_nonneg _ _)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ apply_nonneg _ _)
    (Finset.sum_le_sum_of_injOn _ hf.injOn Finset.subset_union_right
      (fun i _ ↦ (seminorm_spatialDeriv j K i.1 i.2 b).le) fun _ _ _ ↦ apply_nonneg _ _)
    hC0 hC0 (by positivity) (by positivity) (by positivity) (by positivity))

/-- **The step of a frequency derivative** in `exists_seminorm_le_of_leibniz`: bilinear seminorm
bounds for `p_{L,α,β}(B₁ a' b)` and `p_{L,α,β}(B₂ a b')`, at the orders of `a' = ∂_{ξ_j} a` and
`b' = ∂_{ξ_j} b`, give one for `p_{L,α,β ++ [j]}(B a b)`, by the Leibniz rule
`∂_{ξ_j} (B a b) = B₁ (∂_{ξ_j} a) b + B₂ a (∂_{ξ_j} b)` and
`p_{L,α,β}(∂_{ξ_j} a) = p_{L,α,β ++ [j]}(a)`. -/
private theorem seminorm_frequency_append_le_of_leibniz [DecidableEq (List (Fin n))]
    {μ μ₁ μ₂ : ℝ}
    (B : Symbol n W U m' → (b : Symbol n V W m) → b.HasCompactSpatialSupport → Symbol n V U μ)
    (B₁ : Symbol n W U (m' - 1) → (b : Symbol n V W m) → b.HasCompactSpatialSupport →
      Symbol n V U μ₁)
    (B₂ : Symbol n W U m' → (b : Symbol n V W (m - 1)) → b.HasCompactSpatialSupport →
      Symbol n V U μ₂)
    (h₁ : μ₁ ≤ μ - 1) (h₂ : μ₂ ≤ μ - 1) {j : Fin n}
    (hfrequency : ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
      (frequencyDeriv j (B a b hb)).coefficient = (B₁ (frequencyDeriv j a) b hb).coefficient +
        (B₂ a (frequencyDeriv j b) (hb.frequencyDeriv j)).coefficient)
    {K L : Compacts (CoordinateSpace n)} {α β : List (Fin n)}
    {s₁ t₁ s₂ t₂ : Finset (List (Fin n) × List (Fin n))} {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ (a : Symbol n W U (m' - 1)) (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
      (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → Symbol.seminorm L α β (B₁ a b hb) ≤
        C₁ * (∑ i ∈ s₁, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t₁, Symbol.seminorm K i.1 i.2 b)
    (hC₂ : ∀ (a : Symbol n W U m') (b : Symbol n V W (m - 1)) (hb : b.HasCompactSpatialSupport),
      (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → Symbol.seminorm L α β (B₂ a b hb) ≤
        C₂ * (∑ i ∈ s₂, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t₂, Symbol.seminorm K i.1 i.2 b)
    (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport)
    (hbK : ∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) :
    Symbol.seminorm L α (β ++ [j]) (B a b hb) ≤
      (C₁ + C₂) * (∑ i ∈ s₁.image (Prod.map id (· ++ [j])) ∪ s₂, Symbol.seminorm L i.1 i.2 a) *
        ∑ i ∈ t₁ ∪ t₂.image (Prod.map id (· ++ [j])), Symbol.seminorm K i.1 i.2 b := by
  have hg : Function.Injective (Prod.map id (· ++ [j]) : List (Fin n) × List (Fin n) → _) :=
    Function.injective_id.prodMap (List.append_left_injective [j])
  have hsplit : frequencyDeriv j (B a b hb) = inclusion h₁ (B₁ (frequencyDeriv j a) b hb) +
      inclusion h₂ (B₂ a (frequencyDeriv j b) (hb.frequencyDeriv j)) := by
    ext1
    rw [coefficient_add, coefficient_inclusion, coefficient_inclusion, hfrequency]
  rw [← seminorm_frequencyDeriv, hsplit]
  exact (map_add_le_add _ _ _).trans (add_le_add_mul_mul
    ((seminorm_inclusion_le _ L α β _).trans (hC₁ _ b hb hbK))
    ((seminorm_inclusion_le _ L α β _).trans
      (hC₂ a _ _ fun x hx ↦ coefficient_frequencyDeriv_eq_zero (hbK x hx) j))
    (Finset.sum_le_sum_of_injOn _ hg.injOn Finset.subset_union_left
      (fun i _ ↦ (seminorm_frequencyDeriv j L i.1 i.2 a).le) fun _ _ _ ↦ apply_nonneg _ _)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun _ _ _ ↦ apply_nonneg _ _)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ apply_nonneg _ _)
    (Finset.sum_le_sum_of_injOn _ hg.injOn Finset.subset_union_right
      (fun i _ ↦ (seminorm_frequencyDeriv j K i.1 i.2 b).le) fun _ _ _ ↦ apply_nonneg _ _)
    hC₁0 hC₂0 (by positivity) (by positivity) (by positivity) (by positivity))

/-- **Bilinear seminorm estimates from the Leibniz rules.** Let `B a b` be symbols of order
`o m' m`, defined for symbols `a` of order `m'` and symbols `b` of order `m` with compact spatial
support, which satisfy the Leibniz rules `∂ (B a b) = B (∂a) b + B a (∂b)` for the position and
the frequency derivatives, where a frequency derivative lowers the order `o` by at least one in
either argument. Fix compact sets `K` and `L` of positions. If, at all orders, the seminorm
`p_{L,[],[]}(B a b)` is at most `C` times a finite sum of seminorms of `a` on `L` times a finite
sum of seminorms of `b` on `K`, for all `b` vanishing at positions outside `K`, then so is every
seminorm `p_{L,α,β}(B a b)`: each derivative falls on one of the two symbols, and its seminorms
are seminorms of that symbol with one more derivative. -/
theorem exists_seminorm_le_of_leibniz (o : ℝ → ℝ → ℝ)
    (ho₁ : ∀ m' m, o (m' - 1) m ≤ o m' m - 1) (ho₂ : ∀ m' m, o m' (m - 1) ≤ o m' m - 1)
    (B : ∀ {m m' : ℝ}, Symbol n W U m' → (b : Symbol n V W m) → b.HasCompactSpatialSupport →
      Symbol n V U (o m' m))
    (hspatial : ∀ {m m' : ℝ} (a : Symbol n W U m') (b : Symbol n V W m)
      (hb : b.HasCompactSpatialSupport) (j : Fin n),
        spatialDeriv j (B a b hb) = B (spatialDeriv j a) b hb + B a (spatialDeriv j b)
          (hb.spatialDeriv j))
    (hfrequency : ∀ {m m' : ℝ} (a : Symbol n W U m') (b : Symbol n V W m)
      (hb : b.HasCompactSpatialSupport) (j : Fin n),
        (frequencyDeriv j (B a b hb)).coefficient = (B (frequencyDeriv j a) b hb).coefficient +
          (B a (frequencyDeriv j b) (hb.frequencyDeriv j)).coefficient)
    (K L : Compacts (CoordinateSpace n))
    (hbase : ∀ {m m' : ℝ}, ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → Symbol.seminorm L [] [] (B a b hb) ≤
          C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t, Symbol.seminorm K i.1 i.2 b)
    (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → Symbol.seminorm L α β (B a b hb) ≤
          C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t, Symbol.seminorm K i.1 i.2 b := by
  classical
  -- induction on the number of derivatives, removing the last letter of `β`, or of `α` if `β = []`
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing m m' α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    exact hbase
  | succ D ih =>
    rcases List.eq_nil_or_concat' β with rfl | ⟨β, j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α, j, rfl⟩
      · simp at hD
      obtain ⟨s, t, C, hC0, hC⟩ := ih (m := m) (m' := m') α [] (by simpa using hD)
      exact ⟨_, _, C + C, by positivity,
        seminorm_append_le_of_leibniz B (fun a b hb ↦ hspatial a b hb j) hC0 hC⟩
    · have hlen : α.length + β.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨s₁, t₁, C₁, hC₁0, hC₁⟩ := ih (m := m) (m' := m' - 1) α β hlen
      obtain ⟨s₂, t₂, C₂, hC₂0, hC₂⟩ := ih (m := m - 1) (m' := m') α β hlen
      exact ⟨_, _, C₁ + C₂, by positivity, seminorm_frequency_append_le_of_leibniz B B B
        (ho₁ m' m) (ho₂ m' m) (fun a b hb ↦ hfrequency a b hb j) hC₁0 hC₂0 hC₁ hC₂⟩

end Symbol

end TauCeti
