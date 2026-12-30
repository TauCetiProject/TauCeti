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
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.SuccPred.Relation
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Dynamics.OmegaLimit
import TauCeti.Logic.Relation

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

/-- Induction on a chain with a fixed starting point `a`: a property of chains from `a` holds if it
holds for the chains with a single step and passes from a chain to the chain with one more step at
its end. -/
@[elab_as_elim]
theorem TimedChain.induction_on {motive : ∀ b, TimedChain φ A V T a b → Prop}
    (h : TimedChain φ A V T a b)
    (single : ∀ (b : X) (t : τ) (ha : a ∈ A) (hb : b ∈ A) (ht : T ≤ t) (h : (φ t a, b) ∈ V),
      motive b (.single ha hb ht h))
    (tail : ∀ (c d : X) (t : τ) (hac : TimedChain φ A V T a c) (hc : c ∈ A) (hd : d ∈ A)
      (ht : T ≤ t) (h : (φ t c, d) ∈ V), motive c hac → motive d (hac.trans (.single hc hd ht h))) :
    motive b h := by
  induction h with
  | single h =>
    obtain ⟨ha, hb, t, ht, h⟩ := h
    exact single _ t ha hb ht h
  | tail hac h ih =>
    obtain ⟨hc, hd, t, ht, h⟩ := h
    exact tail _ _ t hac hc hd ht h ih

/-- A property of the starting point of a chain that passes along each step holds at the end of the
chain. -/
theorem TimedChain.of_forall_step {p : X → Prop} (h : TimedChain φ A V T a b) (ha : p a)
    (step : ∀ c ∈ A, ∀ d ∈ A, ∀ t, T ≤ t → (φ t c, d) ∈ V → p c → p d) : p b := by
  induction h using TimedChain.induction_on with
  | single b t ha' hb ht h => exact step a ha' b hb t ht h ha
  | tail c d t _ hc hd ht h ih => exact step c hc d hd t ht h ih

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
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hac, hcb⟩ := TransGen.head'_iff.1 h
    obtain ⟨n, x, hx0, hxn, hx⟩ := hcb.exists_seq
    -- Put `a` in front of the sequence of points from `c` to `b`.
    have hstep : ∀ i ≤ n, Nat.casesOn i a x ∈ A ∧ x i ∈ A ∧
        ∃ t, T ≤ t ∧ (φ t (Nat.casesOn i a x), x i) ∈ V
      | 0, _ => hx0 ▸ hac
      | i + 1, hi => hx i hi
    have : Nonempty τ := ⟨T⟩
    choose! t ht using fun i hi ↦ (hstep i hi).2.2
    refine ⟨n, fun i ↦ Nat.casesOn i a x, t, rfl, hxn, ?_, ht⟩
    rintro (_ | i) hi
    exacts [hac.1, (hstep i (Nat.le_of_succ_le_succ hi)).2.1]
  · rintro ⟨n, y, t, rfl, rfl, hA, h⟩
    refine TransGen.lift (r := fun i j ↦ y i ∈ A ∧ y j ∈ A ∧ ∃ t, T ≤ t ∧ (φ t (y i), y j) ∈ V) y
      (fun _ _ ↦ id) _ _ (transGen_of_succ_of_lt _ (fun i hi ↦ ?_) n.succ_pos)
    have hi : i ≤ n := Nat.lt_succ_iff.1 hi.2
    exact ⟨hA i (by omega), hA (i + 1) (by omega), t i, h i hi⟩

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
      induction hc using TimedChain.induction_on with
      | single c t _ _ ht h =>
        exact .single trivial trivial ht (hWV (by rwa [mem_preimage, MapsTo.val_restrict_apply]))
      | tail c d t _ _ _ ht h ih =>
        exact ih.trans (.single trivial trivial ht
          (hWV (by rwa [mem_preimage, MapsTo.val_restrict_apply])))
    exact key b (H a a.property b b.property W hW T)
  · exact (H ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial _ (uniformContinuous_subtypeVal hV) T).map
      (f := Subtype.val) fun c _ d _ t ht h ↦ .single c.property d.property ht
        (by rwa [mem_preimage, MapsTo.val_restrict_apply] at h)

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
