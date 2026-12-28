/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Dynamics.OmegaLimit

/-!
# Internally chain transitive sets

Let `φ : τ → X → X` be a family of maps of a uniform space `X` indexed by a preordered type of
times: a flow, a semiflow, or the iterates of a map. For an entourage `V` and a time `T`, a
`(V, T)`-*chain* from `a` to `b` in a set `A` is a sequence `a = y₀, y₁, …, yₙ = b` of points of
`A`, with `n ≥ 1`, together with times `t₀, …, tₙ₋₁ ≥ T` such that `(φ tᵢ yᵢ, yᵢ₊₁) ∈ V` for every
`i < n`: one follows `φ` for a time at least `T`, makes a jump of size `V`, and repeats. The set `A`
is *internally chain transitive* if any two of its points are joined by a `(V, T)`-chain in `A` for
every `V` and every `T`. The ω-limit set of a relatively compact orbit has this property
(`Flow.isInternallyChainTransitive_omegaLimit`), and it restricts which sets can be ω-limit sets.

The one-step chains of a single map of a metric space, where each step applies the map once and the
empty chain is allowed, are `TauCeti.EpsilonChain`. Here the length of the steps is bounded below by
an arbitrary time, and a chain has at least one step.

## Main definitions

* `TauCeti.TimedChain φ A V T a b`: there is a `(V, T)`-chain from `a` to `b` in `A`.
* `TauCeti.IsInternallyChainTransitive φ A`: the set `A` is internally chain transitive for `φ`.

## Main results

* `TauCeti.timedChain_iff_exists_seq`: chains as sequences of points and times.
* `TauCeti.isInternallyChainTransitive_iff_dist`: internal chain transitivity in a pseudometric
  space.
* `TauCeti.isInternallyChainTransitive_iff_restrict`: for a set `A` that every `φ t` maps into
  itself, internal chain transitivity is a property of the maps `A → A`.
* `TauCeti.isInternallyChainTransitive_congr_uniformSpace`: for a compact such set it depends only
  on the topology of `A`, not on the uniform structure.
* `IsPreconnected.isInternallyChainTransitive`: a preconnected set each of whose points lies in its
  own ω-limit set is internally chain transitive.

## References

* H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs 41, American Mathematical Society,
  1995.
* M. W. Hirsch, H. L. Smith and X.-Q. Zhao, *Chain transitivity, attractivity, and strong repellors
  for semidynamical systems*, J. Dynam. Differential Equations 13 (2001), 107–131.
-/

public section

open Filter Relation Set Topology
open scoped Uniformity omegaLimit

namespace TauCeti

variable {τ X : Type*}

/-! ### Chains of a given precision -/

section LE

variable [LE τ] {φ : τ → X → X} {A : Set X} {V : SetRel X X} {T : τ} {a b c : X}

/-- There is a `(V, T)`-chain of `φ` from `a` to `b` in `A`: a finite sequence of at least two
points of `A`, starting at `a` and ending at `b`, in which `φ t` carries each point `V`-close to the
next one for some time `t ≥ T`, which may depend on the step. -/
def TimedChain (φ : τ → X → X) (A : Set X) (V : SetRel X X) (T : τ) : X → X → Prop :=
  TransGen fun a b ↦ a ∈ A ∧ b ∈ A ∧ ∃ t, T ≤ t ∧ (φ t a, b) ∈ V

/-- A chain with a single step. -/
theorem TimedChain.single (ha : a ∈ A) (hb : b ∈ A) {t : τ} (ht : T ≤ t) (h : (φ t a, b) ∈ V) :
    TimedChain φ A V T a b :=
  TransGen.single ⟨ha, hb, t, ht, h⟩

/-- Chains can be concatenated. -/
@[trans]
theorem TimedChain.trans (h₁ : TimedChain φ A V T a b) (h₂ : TimedChain φ A V T b c) :
    TimedChain φ A V T a c :=
  TransGen.trans h₁ h₂

theorem TimedChain.mem_left (h : TimedChain φ A V T a b) : a ∈ A := by
  obtain ⟨c, hc, -⟩ := TransGen.head'_iff.1 h
  exact hc.1

theorem TimedChain.mem_right (h : TimedChain φ A V T a b) : b ∈ A := by
  obtain ⟨c, -, hc⟩ := TransGen.tail'_iff.1 h
  exact hc.2.1

/-- Induction along a chain: a property of the starting point that passes along each step holds at
the end of the chain. -/
theorem TimedChain.induction_on {motive : X → Prop} (h : TimedChain φ A V T a b) (ha : motive a)
    (step : ∀ c ∈ A, ∀ d ∈ A, ∀ t, T ≤ t → (φ t c, d) ∈ V → motive c → motive d) : motive b := by
  have key {c d : X} : (c ∈ A ∧ d ∈ A ∧ ∃ t, T ≤ t ∧ (φ t c, d) ∈ V) → motive c → motive d :=
    fun ⟨hc, hd, t, ht, h⟩ ↦ step c hc d hd t ht h
  induction h with
  | single h => exact key h ha
  | tail _ h ih => exact key h ih

/-- A map that carries each step of the chains of `φ` in `A` to a chain of `ψ` in `B` carries chains
to chains. -/
theorem TimedChain.map {σ Y : Type*} [LE σ] {ψ : σ → Y → Y} {B : Set Y} {W : SetRel Y Y} {S : σ}
    {f : X → Y} (h : TimedChain φ A V T a b)
    (hf : ∀ c ∈ A, ∀ d ∈ A, ∀ t, T ≤ t → (φ t c, d) ∈ V → TimedChain ψ B W S (f c) (f d)) :
    TimedChain ψ B W S (f a) (f b) :=
  TransGen.lift' f (fun c d ⟨hc, hd, t, ht, h⟩ ↦ hf c hc d hd t ht h) _ _ h

/-- A `(V, T)`-chain from `a` to `b` in `A` is a sequence `a = y₀, …, yₙ₊₁ = b` of points of `A` and
times `t₀, …, tₙ ≥ T` such that `φ tᵢ yᵢ` is `V`-close to `yᵢ₊₁`. -/
theorem timedChain_iff_exists_seq :
    TimedChain φ A V T a b ↔ ∃ (n : ℕ) (y : ℕ → X) (t : ℕ → τ), y 0 = a ∧ y (n + 1) = b ∧
      (∀ i ≤ n + 1, y i ∈ A) ∧ ∀ i ≤ n, T ≤ t i ∧ (φ (t i) (y i), y (i + 1)) ∈ V := by
  refine ⟨fun h ↦ ?_, fun ⟨n, y, t, h0, hn, hA, h⟩ ↦ ?_⟩
  · induction h with
    | @single c h =>
      obtain ⟨ha, hc, t, ht, h⟩ := h
      refine ⟨0, fun i ↦ if i = 0 then a else c, fun _ ↦ t, by simp, by simp, fun i _ ↦ ?_, ?_⟩
      · dsimp only
        split_ifs <;> assumption
      · simpa using ⟨ht, h⟩
    | @tail c d _ h ih =>
      obtain ⟨n, y, t, h0, hn, hA, hy⟩ := ih
      obtain ⟨-, hd, s, hs, h⟩ := h
      refine ⟨n + 1, fun i ↦ if i ≤ n + 1 then y i else d, fun i ↦ if i ≤ n then t i else s,
        by simpa using h0, by simp, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only
        split_ifs with hi
        exacts [hA i hi, hd]
      · rcases hi.lt_or_eq with hi | rfl
        · simpa [Nat.lt_succ_iff.1 hi, hi.le] using hy i (Nat.lt_succ_iff.1 hi)
        · simpa [hn] using ⟨hs, h⟩
  · have key (k : ℕ) (hk : k ≤ n) : TimedChain φ A V T a (y (k + 1)) := by
      induction k with
      | zero =>
        exact h0 ▸ .single (hA 0 (by omega)) (hA 1 (by omega)) (h 0 hk).1 (h 0 hk).2
      | succ k ih =>
        exact (ih (by omega)).trans
          (.single (hA _ (by omega)) (hA _ (by omega)) (h _ hk).1 (h _ hk).2)
    exact hn ▸ key n le_rfl

end LE

/-- A chain remains a chain in a larger set, for a larger entourage and for a smaller time. -/
theorem TimedChain.mono [Preorder τ] {φ : τ → X → X} {A B : Set X} {V W : SetRel X X} {S T : τ}
    {a b : X} (hAB : A ⊆ B) (hVW : V ⊆ W) (hST : S ≤ T) (h : TimedChain φ A V T a b) :
    TimedChain φ B W S a b :=
  h.map (f := id) fun _ hc _ hd _ ht h ↦ .single (hAB hc) (hAB hd) (hST.trans ht) (hVW h)

/-! ### Internal chain transitivity -/

section LE

variable [LE τ] {φ : τ → X → X} {A : Set X}

/-- A set `A` is **internally chain transitive** for `φ` if any two of its points are joined, for
every entourage `V` and every time `T`, by a `(V, T)`-chain in `A`: a finite sequence of points of
`A` in which `φ t` carries each point `V`-close to the next one for some `t ≥ T`. -/
def IsInternallyChainTransitive [UniformSpace X] (φ : τ → X → X) (A : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ V ∈ 𝓤 X, ∀ T : τ, TimedChain φ A V T a b

theorem isInternallyChainTransitive_iff [UniformSpace X] :
    IsInternallyChainTransitive φ A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ V ∈ 𝓤 X, ∀ T : τ, TimedChain φ A V T a b :=
  Iff.rfl

/-- The empty set is internally chain transitive. -/
@[simp]
theorem isInternallyChainTransitive_empty [UniformSpace X] :
    IsInternallyChainTransitive φ (∅ : Set X) := by
  simp [isInternallyChainTransitive_iff]

/-- Internal chain transitivity can be tested on a basis of entourages. -/
theorem _root_.Filter.HasBasis.isInternallyChainTransitive_iff [UniformSpace X] {ι : Sort*}
    {p : ι → Prop} {s : ι → SetRel X X} (h : (𝓤 X).HasBasis p s) :
    IsInternallyChainTransitive φ A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ i, p i → ∀ T : τ, TimedChain φ A (s i) T a b := by
  refine ⟨fun H a ha b hb i hi T ↦ H a ha b hb _ (h.mem_of_mem hi) T, fun H a ha b hb V hV T ↦ ?_⟩
  obtain ⟨i, hi, hiV⟩ := h.mem_iff.1 hV
  exact (H a ha b hb i hi T).map (f := id) fun _ hc _ hd _ ht h ↦ .single hc hd ht (hiV h)

/-- Internal chain transitivity in a pseudometric space: any two points of `A` are joined, for every
`ε > 0` and every `T`, by a sequence `a = y₀, …, yₙ₊₁ = b` of points of `A` and times
`t₀, …, tₙ ≥ T` with `dist (φ tᵢ yᵢ) yᵢ₊₁ < ε`. -/
theorem isInternallyChainTransitive_iff_dist [PseudoMetricSpace X] :
    IsInternallyChainTransitive φ A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ ε > (0 : ℝ), ∀ T : τ,
      ∃ (n : ℕ) (y : ℕ → X) (t : ℕ → τ), y 0 = a ∧ y (n + 1) = b ∧
        (∀ i ≤ n + 1, y i ∈ A) ∧ ∀ i ≤ n, T ≤ t i ∧ dist (φ (t i) (y i)) (y (i + 1)) < ε := by
  simp only [Metric.uniformity_basis_dist.isInternallyChainTransitive_iff,
    timedChain_iff_exists_seq, mem_ofPred_eq]

/-! ### Dependence on the uniform structure -/

/-- If every `φ t` maps `A` into itself, then `A` is internally chain transitive for `φ` if and only
if the whole subspace `A` is internally chain transitive for the restricted maps `A → A`. -/
theorem isInternallyChainTransitive_iff_restrict [UniformSpace X]
    (h : ∀ t, MapsTo (φ t) A A) :
    IsInternallyChainTransitive φ A ↔
      IsInternallyChainTransitive (fun t ↦ (h t).restrict) (univ : Set A) := by
  refine ⟨fun H a _ b _ V hV T ↦ ?_, fun H a ha b hb V hV T ↦ ?_⟩
  · rw [uniformity_subtype] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    have key (c : X) (hc : TimedChain φ A W T a c) :
        TimedChain (fun t ↦ (h t).restrict) univ V T a ⟨c, hc.mem_right⟩ := by
      induction hc with
      | single h =>
        obtain ⟨-, -, t, ht, h⟩ := h
        exact .single trivial trivial ht (hWV h)
      | tail _ h ih =>
        obtain ⟨-, -, t, ht, h⟩ := h
        exact ih.trans (.single trivial trivial ht (hWV h))
    exact key b (H a a.property b b.property W hW T)
  · exact (H ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial _ (uniformContinuous_subtypeVal hV) T).map
      (f := Subtype.val) fun c _ d _ t ht h ↦ .single c.property d.property ht h

/-- **Internal chain transitivity of a compact set is a topological property.** Let `u₁` and `u₂` be
uniform structures on `X` that induce the same topology on `A`, for which `A` is compact, and
suppose that every `φ t` maps `A` into itself. Then `A` is internally chain transitive for `u₁` if
and only if it is for `u₂`. -/
theorem isInternallyChainTransitive_congr_uniformSpace (u₁ u₂ : UniformSpace X)
    (hA : @IsCompact X u₁.toTopologicalSpace A)
    (hu : u₁.toTopologicalSpace.induced ((↑) : A → X) = u₂.toTopologicalSpace.induced (↑))
    (h : ∀ t, MapsTo (φ t) A A) :
    @IsInternallyChainTransitive τ X _ u₁ φ A ↔ @IsInternallyChainTransitive τ X _ u₂ φ A := by
  have hu' : u₁.comap ((↑) : A → X) = u₂.comap (↑) := by
    have : @CompactSpace A (u₁.toTopologicalSpace.induced (↑)) :=
      (@isCompact_iff_compactSpace X u₁.toTopologicalSpace A).1 hA
    exact @unique_uniformity_of_compact A (u₁.toTopologicalSpace.induced (↑)) this _ _ rfl hu.symm
  rw [@isInternallyChainTransitive_iff_restrict τ X _ φ A u₁ h,
    @isInternallyChainTransitive_iff_restrict τ X _ φ A u₂ h]
  exact iff_of_eq (congrArg (fun u ↦ @IsInternallyChainTransitive τ A _ u _ univ) hu')

end LE

/-- **A preconnected set of recurrent points is internally chain transitive.** If every point of a
preconnected set `A` lies in its own ω-limit set, then chains can drift through `A` in small
jumps, each made when the orbit of the current point is back near that point. -/
theorem _root_.IsPreconnected.isInternallyChainTransitive [Preorder τ] [UniformSpace X]
    {φ : τ → X → X} {A : Set X} (hA : IsPreconnected A) (h : ∀ a ∈ A, a ∈ ω atTop φ {a}) :
    IsInternallyChainTransitive φ A := by
  intro a ha b hb V hV T
  obtain ⟨W, hW, hWs, hWV⟩ := comp_symm_mem_uniformity_sets hV
  -- Each point of `A` returns `W`-close to itself after a time at least `T`, so points of `A` that
  -- are `W`-close are joined by chains with a single step.
  have hstep (c : X) (hc : c ∈ A) (d : X) (hd : d ∈ A) (hcd : (c, d) ∈ W) :
      TimedChain φ A V T c d := by
    obtain ⟨t, ht, htc⟩ := exists_ge_mem_of_mem_omegaLimit (h c hc) (SetRel.ball_mem_nhds c hW) T
    exact .single hc hd ht (hWV ⟨c, htc, hcd⟩)
  refine hA.induction₂' (TimedChain φ A V T) (fun c hc ↦ ?_)
    (fun _ _ _ _ _ _ ↦ TimedChain.trans) ha hb
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (SetRel.ball_mem_nhds c hW)]
    with d hd hdc
  exact ⟨hstep c hc d hd (SetRel.symm W hdc), hstep d hd c hc hdc⟩

end TauCeti
