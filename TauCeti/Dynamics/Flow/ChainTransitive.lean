/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.UniformSpace.Compact

/-!
# Chains in a uniform space and internal chain transitivity

Let `X` be a uniform space, `τ` a preordered (or `LE`-equipped) type of times, and
`φ : τ → X → X` a family of maps. For an entourage `V ∈ 𝓤 X` and a time `T : τ`, a
*`(V, T)`-chain* from `a` to `b` in `A ⊆ X` is a finite sequence `a = y 0, …, y (n + 1) = b` in
`A` (`n + 1 ≥ 1` steps) and times `t 0, …, t n ≥ T` with `(φ (t i) (y i.castSucc), y i.succ) ∈ V`.

A point `a` *chains to* `b` in `A` (`TauCeti.InternalChainReachable φ A a b`) when a `(V, T)`-chain
from `a` to `b` in `A` exists for every `V ∈ 𝓤 X` and `T : τ`. The set `A` is *internally chain
transitive* (`TauCeti.IsInternallyChainTransitive φ A`) when every `a, b ∈ A` chain to each other
in `A`. Taking the bare map `φ` lets the same definition serve flows, semiflows and iterated maps.

## Main definitions

* `TauCeti.IsInternalChain φ A V T a b y t`: `y` and `t` form a `(V, T)`-chain from `a` to `b` in
  `A`.
* `TauCeti.HasInternalChain φ A V T a b`: there exists a `(V, T)`-chain from `a` to `b` in `A`.
* `TauCeti.InternalChainReachable φ A a b`: `a` chains to `b` in `A` for every `V ∈ 𝓤 X` and `T`.
* `TauCeti.IsInternallyChainTransitive φ A`: every `a ∈ A` chains to every `b ∈ A` in `A`.

## Main results

* `TauCeti.HasInternalChain.trans`, `TauCeti.InternalChainReachable.trans`: concatenation of
  chains and chain reachability.
* `TauCeti.internalChainReachable_iff_dist`, `TauCeti.isInternallyChainTransitive_iff_dist`: metric
  characterizations in a pseudometric space using `dist (φ (t i) (y i.castSucc)) (y i.succ) < ε`.
* `TauCeti.IsInternallyChainTransitive.closure`, `TauCeti.IsInternallyChainTransitive.union`:
  stability under closure (when `φ t` maps `closure A` into itself) and intersecting unions.
* `TauCeti.isInternallyChainTransitive_iff_subtype`,
  `TauCeti.isInternallyChainTransitive_image_iff_of_isUniformInducing`: invariance under passage
  to an invariant subtype and uniformly inducing semiconjugacies.
* `TauCeti.isInternallyChainTransitive_congr_uniformSpace`: **independence of the uniformity.**
  For a compact invariant set `A`, internal chain transitivity depends only on the subspace
  topology of `A`, with no separation hypothesis beyond the uniform structure itself.
* `Flow.isInternallyChainTransitive_restrictNonneg_iff`,
  `Flow.isInternallyChainTransitive_restrictNonneg_iff_max`: equivalence for `φ.restrictNonneg`.
* `Flow.isInternallyChainTransitive_orbit_of_apply_eq_self`,
  `Flow.isInternallyChainTransitive_restrictNonneg_orbit_of_apply_eq_self`: periodic orbits are
  internally chain transitive.
-/

public section

open Filter Function Set Topology
open scoped Uniformity

namespace TauCeti

variable {τ X Y : Type*}

/-! ### `(V, T)`-chains -/

section Chains

variable [LE τ] {φ φ₁ φ₂ : τ → X → X} {ψ : τ → Y → Y} {A B : Set X} {V W : Set (X × X)}
  {T : τ} {a b c : X}

/-- The sequences `y : Fin (n + 2) → X` and `t : Fin (n + 1) → τ` form a *`(V, T)`-chain* from
`a` to `b` in `A` for `φ`: `y 0 = a`, `y (last) = b`, `y i ∈ A`, `T ≤ t i`, and
`(φ (t i) (y i.castSucc), y i.succ) ∈ V`. -/
def IsInternalChain (φ : τ → X → X) (A : Set X) (V : Set (X × X)) (T : τ) (a b : X)
    {n : ℕ} (y : Fin (n + 2) → X) (t : Fin (n + 1) → τ) : Prop :=
  y 0 = a ∧ y (Fin.last (n + 1)) = b ∧ (∀ i, y i ∈ A) ∧
    ∀ i : Fin (n + 1), T ≤ t i ∧ (φ (t i) (y i.castSucc), y i.succ) ∈ V

/-- There exists a `(V, T)`-chain from `a` to `b` in `A` for `φ`, with at least one step. -/
def HasInternalChain (φ : τ → X → X) (A : Set X) (V : Set (X × X)) (T : τ) (a b : X) : Prop :=
  ∃ (n : ℕ) (y : Fin (n + 2) → X) (t : Fin (n + 1) → τ), IsInternalChain φ A V T a b y t

theorem HasInternalChain.left_mem (h : HasInternalChain φ A V T a b) : a ∈ A :=
  let ⟨_, _, _, h0, _, hA, _⟩ := h; h0 ▸ hA 0

theorem HasInternalChain.right_mem (h : HasInternalChain φ A V T a b) : b ∈ A :=
  let ⟨n, _, _, _, hl, hA, _⟩ := h; hl ▸ hA (Fin.last (n + 1))

theorem HasInternalChain.mono_set (hAB : A ⊆ B) (h : HasInternalChain φ A V T a b) :
    HasInternalChain φ B V T a b :=
  let ⟨n, y, t, h0, hl, hA, hs⟩ := h; ⟨n, y, t, h0, hl, fun i ↦ hAB (hA i), hs⟩

theorem HasInternalChain.mono_entourage (hVW : V ⊆ W) (h : HasInternalChain φ A V T a b) :
    HasInternalChain φ A W T a b :=
  let ⟨n, y, t, h0, hl, hA, hs⟩ := h
  ⟨n, y, t, h0, hl, hA, fun i ↦ ⟨(hs i).left, hVW (hs i).right⟩⟩

/-- A single jump `(φ t₀ a, b) ∈ V` with `T ≤ t₀` gives a one-step `(V, T)`-chain in `A`. -/
theorem HasInternalChain.single (ha : a ∈ A) (hb : b ∈ A) {t₀ : τ} (ht₀ : T ≤ t₀)
    (hstep : (φ t₀ a, b) ∈ V) : HasInternalChain φ A V T a b := by
  refine ⟨0, fun i ↦ if i = 0 then a else b, fun _ ↦ t₀, by simp, by simp, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = 0 <;> simp [hi, ha, hb]
  · fin_cases i; simpa using ⟨ht₀, hstep⟩

/-- Concatenation of two `(V, T)`-chains sharing an intermediate point. -/
theorem HasInternalChain.trans (h₁ : HasInternalChain φ A V T a b)
    (h₂ : HasInternalChain φ A V T b c) : HasInternalChain φ A V T a c := by
  obtain ⟨n₁, y₁, t₁, hy₁0, hy₁l, hy₁A, hstep₁⟩ := h₁
  obtain ⟨n₂, y₂, t₂, hy₂0, hy₂l, hy₂A, hstep₂⟩ := h₂
  let y : Fin (n₁ + n₂ + 1 + 2) → X := fun i ↦
    if h : i.val ≤ n₁ + 1 then y₁ ⟨i.val, by omega⟩ else y₂ ⟨i.val - (n₁ + 1), by omega⟩
  let t : Fin (n₁ + n₂ + 1 + 1) → τ := fun i ↦
    if h : i.val < n₁ + 1 then t₁ ⟨i.val, h⟩ else t₂ ⟨i.val - (n₁ + 1), by omega⟩
  refine ⟨n₁ + n₂ + 1, y, t, by simp [y, hy₁0], ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hgt : ¬ ((Fin.last (n₁ + n₂ + 1 + 1)).val ≤ n₁ + 1) := by simp [Fin.last]
    simp only [y, hgt, ↓reduceDIte]
    rw [show (⟨(Fin.last (n₁ + n₂ + 1 + 1)).val - (n₁ + 1), by simp [Fin.last]; omega⟩ :
      Fin (n₂ + 2)) = Fin.last (n₂ + 1) from Fin.ext (by simp [Fin.last]; omega), hy₂l]
  · dsimp only [y]; split_ifs <;> [exact hy₁A _; exact hy₂A _]
  · by_cases hi : i.val < n₁ + 1
    · simp only [y, t, hi, show i.castSucc.val ≤ n₁ + 1 by simp; omega,
        show i.succ.val ≤ n₁ + 1 by simp; omega, ↓reduceDIte]; exact hstep₁ ⟨i.val, hi⟩
    · have hj : i.val - (n₁ + 1) < n₂ + 1 := by omega
      have hyc : y i.castSucc = y₂ (⟨i.val - (n₁ + 1), hj⟩ : Fin (n₂ + 1)).castSucc := by
        dsimp only [y]; split_ifs with h1
        · have heq : i.val = n₁ + 1 := by simp at h1; omega
          rw [show (⟨i.castSucc.val, by omega⟩ : Fin (n₁ + 2)) = Fin.last (n₁ + 1) from
              Fin.ext (by simp [heq]), hy₁l,
            show (⟨i.val - (n₁ + 1), hj⟩ : Fin (n₂ + 1)).castSucc = 0 from Fin.ext (by simp [heq]),
            hy₂0]
        · congr 1
      have hys : y i.succ = y₂ (⟨i.val - (n₁ + 1), hj⟩ : Fin (n₂ + 1)).succ := by
        simp only [y, show ¬ (i.succ.val ≤ n₁ + 1) by simp; omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
      simp only [t, hi, ↓reduceDIte]; rw [hyc, hys]; exact hstep₂ ⟨i.val - (n₁ + 1), hj⟩

/-- Two families agreeing on `A` for all times `≥ T` have the same `(V, T)`-chains in `A`. -/
theorem hasInternalChain_congr (h : ∀ t, T ≤ t → EqOn (φ₁ t) (φ₂ t) A) :
    HasInternalChain φ₁ A V T a b ↔ HasInternalChain φ₂ A V T a b := by
  constructor <;> rintro ⟨n, y, t, h0, hl, hA, hs⟩ <;> refine ⟨n, y, t, h0, hl, hA, fun i ↦ ?_⟩
  · exact ⟨(hs i).left, h (t i) (hs i).left (hA i.castSucc) ▸ (hs i).right⟩
  · exact ⟨(hs i).left, (h (t i) (hs i).left (hA i.castSucc)).symm ▸ (hs i).right⟩

/-- Push a `(V, T)`-chain forward along a semiconjugacy `h` on an invariant set `A`. -/
theorem HasInternalChain.image {h : X → Y} {W : Set (Y × Y)}
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (hinv : ∀ t, MapsTo (φ t) A A)
    (hVW : ∀ u ∈ A, ∀ v ∈ A, (u, v) ∈ V → (h u, h v) ∈ W) (hc : HasInternalChain φ A V T a b) :
    HasInternalChain ψ (h '' A) W T (h a) (h b) := by
  obtain ⟨n, y, t, h0, hl, hA, hs⟩ := hc
  refine ⟨n, fun i ↦ h (y i), t, by simp [h0], by simp [hl], fun i ↦ ⟨y i, hA i, rfl⟩,
    fun i ↦ ⟨(hs i).left, ?_⟩⟩
  rw [← hconj (t i) (y i.castSucc) (hA i.castSucc)]
  exact hVW _ (hinv (t i) (hA i.castSucc)) _ (hA i.succ) (hs i).right

/-- Pull a `(W, T)`-chain in `h '' A` back to `A` when `A` is invariant and `h` reflects `W` into
`V` on `A`. No injectivity of `h` is needed. -/
theorem HasInternalChain.of_image {h : X → Y} {W : Set (Y × Y)} (ha : a ∈ A) (hb : b ∈ A)
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (hinv : ∀ t, MapsTo (φ t) A A)
    (hWV : ∀ u ∈ A, ∀ v ∈ A, (h u, h v) ∈ W → (u, v) ∈ V)
    (hc : HasInternalChain ψ (h '' A) W T (h a) (h b)) : HasInternalChain φ A V T a b := by
  obtain ⟨n, z, t, hz0, hzl, hzA, hs⟩ := hc
  choose lift hliftA hlift using hzA
  let y : Fin (n + 2) → X := fun i ↦
    if i = 0 then a else if i = Fin.last (n + 1) then b else lift i
  have hyA : ∀ i, y i ∈ A := fun i ↦ by
    dsimp only [y]; split_ifs <;> [exact ha; exact hb; exact hliftA i]
  have hyh : ∀ i, h (y i) = z i := fun i ↦ by
    dsimp only [y]; split_ifs with h0 hl <;> [simp [h0, hz0]; simp [hl, hzl]; exact hlift i]
  refine ⟨n, y, t, by simp [y], by simp [y], hyA, fun i ↦ ⟨(hs i).left, ?_⟩⟩
  refine hWV _ (hinv (t i) (hyA i.castSucc)) _ (hyA i.succ) ?_
  rw [hconj (t i) (y i.castSucc) (hyA i.castSucc), hyh, hyh]; exact (hs i).right

end Chains

theorem HasInternalChain.mono_time [Preorder τ] {φ : τ → X → X} {A : Set X} {V : Set (X × X)}
    {T₁ T₂ : τ} {a b : X} (hT : T₁ ≤ T₂) (h : HasInternalChain φ A V T₂ a b) :
    HasInternalChain φ A V T₁ a b :=
  let ⟨n, y, t, h0, hl, hA, hs⟩ := h
  ⟨n, y, t, h0, hl, hA, fun i ↦ ⟨hT.trans (hs i).left, (hs i).right⟩⟩

/-! ### Internal chain reachability -/

section InternalChainReachable

variable [LE τ] [UniformSpace X] [UniformSpace Y] {φ : τ → X → X} {ψ : τ → Y → Y}
  {A B : Set X} {a b c : X}

/-- A point `a` *chains to* `b` in `A` for `φ` when for every `V ∈ 𝓤 X` and `T : τ` there is a
`(V, T)`-chain from `a` to `b` in `A`. -/
def InternalChainReachable (φ : τ → X → X) (A : Set X) (a b : X) : Prop :=
  ∀ V ∈ 𝓤 X, ∀ T : τ, HasInternalChain φ A V T a b

theorem InternalChainReachable.trans (hab : InternalChainReachable φ A a b)
    (hbc : InternalChainReachable φ A b c) : InternalChainReachable φ A a c :=
  fun V hV T ↦ (hab V hV T).trans (hbc V hV T)

theorem InternalChainReachable.mono_set (hAB : A ⊆ B) (h : InternalChainReachable φ A a b) :
    InternalChainReachable φ B a b :=
  fun V hV T ↦ (h V hV T).mono_set hAB

theorem InternalChainReachable.left_mem [Nonempty τ] (h : InternalChainReachable φ A a b) :
    a ∈ A := (h univ univ_mem (Classical.arbitrary τ)).left_mem

theorem InternalChainReachable.right_mem [Nonempty τ] (h : InternalChainReachable φ A a b) :
    b ∈ A := (h univ univ_mem (Classical.arbitrary τ)).right_mem

/-- Chain reachability tested against any basis of the uniformity. -/
theorem internalChainReachable_iff_hasBasis {ι : Sort*} {p : ι → Prop} {s : ι → Set (X × X)}
    (hb : (𝓤 X).HasBasis p s) :
    InternalChainReachable φ A a b ↔ ∀ i, p i → ∀ T : τ, HasInternalChain φ A (s i) T a b := by
  refine ⟨fun h i hi T ↦ h (s i) (hb.mem_of_mem hi) T, fun h V hV T ↦ ?_⟩
  obtain ⟨i, hi, hiV⟩ := hb.mem_iff.mp hV; exact (h i hi T).mono_entourage hiV

/-- A semiconjugacy uniformly continuous on an invariant set preserves chain reachability. -/
theorem InternalChainReachable.image_of_uniformContinuousOn {h : X → Y}
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (hinv : ∀ t, MapsTo (φ t) A A)
    (huc : UniformContinuousOn h A) (hc : InternalChainReachable φ A a b) :
    InternalChainReachable ψ (h '' A) (h a) (h b) := by
  intro W hW T
  rw [uniformContinuousOn_iff_restrict, uniformContinuous_def] at huc
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp (huc W hW)
  exact (hc V hV T).image hconj hinv fun u hu v hv huv ↦ hVW (a := (⟨u, hu⟩, ⟨v, hv⟩)) huv

/-- A semiconjugacy uniformly inducing on an invariant set preserves and reflects chain
reachability. -/
theorem internalChainReachable_image_iff_of_isUniformInducing {h : X → Y} (ha : a ∈ A) (hb : b ∈ A)
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (hinv : ∀ t, MapsTo (φ t) A A)
    (hind : IsUniformInducing (A.domRestrict h)) :
    InternalChainReachable ψ (h '' A) (h a) (h b) ↔ InternalChainReachable φ A a b := by
  refine ⟨fun hc V hV T ↦ ?_, fun hc ↦ hc.image_of_uniformContinuousOn hconj hinv
    (uniformContinuousOn_iff_restrict.mpr hind.uniformContinuous)⟩
  have hVA : Prod.map ((↑) : A → X) ((↑) : A → X) ⁻¹' V ∈ 𝓤 A := Filter.preimage_mem_comap hV
  rw [hind.comap_uniformity.symm] at hVA
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hVA
  exact (hc W hW T).of_image ha hb hconj hinv fun u hu v hv huv ↦ hWV (a := (⟨u, hu⟩, ⟨v, hv⟩)) huv

/-- On an invariant `A`, chain reachability in `A` agrees with that in `univ` on the subtype `A`. -/
theorem internalChainReachable_subtype_iff (hinv : ∀ t, MapsTo (φ t) A A) (a b : A) :
    InternalChainReachable φ A a.val b.val ↔
      InternalChainReachable (fun t ↦ (hinv t).restrict) univ a b := by
  have h := internalChainReachable_image_iff_of_isUniformInducing
    (φ := fun t ↦ (hinv t).restrict) (ψ := φ) (A := (univ : Set A))
    (h := ((↑) : A → X)) (mem_univ a) (mem_univ b) (fun _ _ _ ↦ rfl) (fun _ ↦ mapsTo_univ _ _)
    (isUniformEmbedding_subtypeVal.isUniformInducing.comp
      isUniformEmbedding_subtypeVal.isUniformInducing)
  simpa [image_univ, Subtype.range_coe] using h

end InternalChainReachable

/-- If `b` lies in the closure of every tail `{φ t a | T ≤ t}`, then `a` chains to `b` in `A`. -/
theorem internalChainReachable_of_mem_closure_image_Ici [Preorder τ] [UniformSpace X]
    {φ : τ → X → X} {A : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ A)
    (h : ∀ T : τ, b ∈ closure ((fun t ↦ φ t a) '' Ici T)) : InternalChainReachable φ A a b := by
  intro V hV T
  obtain ⟨_, htb, t, ht, rfl⟩ := mem_closure_iff_nhds.mp (h T) _ (SetRel.ball_mem_nhds b hV)
  exact HasInternalChain.single ha hb ht (SetRel.mem_ball.mp htb)

/-- Monotonicity of chain reachability in the uniform structure. -/
theorem InternalChainReachable.mono_uniformity [LE τ] {φ : τ → X → X} {A : Set X} {a b : X}
    {u₁ u₂ : UniformSpace X} (hu : u₁ ≤ u₂) (h : @InternalChainReachable τ X _ u₁ φ A a b) :
    @InternalChainReachable τ X _ u₂ φ A a b :=
  fun V hV T ↦ h V (hu hV) T

/-- Metric characterization of chain reachability in a pseudometric space. -/
theorem internalChainReachable_iff_dist [LE τ] [PseudoMetricSpace X] (φ : τ → X → X) (A : Set X)
    (a b : X) :
    InternalChainReachable φ A a b ↔ ∀ ε : ℝ, 0 < ε → ∀ T : τ,
      ∃ (n : ℕ) (y : Fin (n + 2) → X) (t : Fin (n + 1) → τ),
        y 0 = a ∧ y (Fin.last (n + 1)) = b ∧ (∀ i, y i ∈ A) ∧
          ∀ i : Fin (n + 1), T ≤ t i ∧ dist (φ (t i) (y i.castSucc)) (y i.succ) < ε := by
  simpa [HasInternalChain, IsInternalChain] using internalChainReachable_iff_hasBasis
    (φ := φ) (A := A) (a := a) (b := b) Metric.uniformity_basis_dist

/-- **Independence of the uniformity for chain reachability.** If `A` is compact and invariant,
chain reachability in `A` is the same for any two uniformities inducing the same topology on
`A`. -/
theorem internalChainReachable_congr_uniformSpace [LE τ] {φ : τ → X → X} {A : Set X} {a b : X}
    (ha : a ∈ A) (hb : b ∈ A) (u₁ u₂ : UniformSpace X)
    (htop : TopologicalSpace.induced ((↑) : A → X) u₁.toTopologicalSpace =
      TopologicalSpace.induced ((↑) : A → X) u₂.toTopologicalSpace)
    (hK : @IsCompact X u₁.toTopologicalSpace A) (hinv : ∀ t, MapsTo (φ t) A A) :
    @InternalChainReachable τ X _ u₁ φ A a b ↔ @InternalChainReachable τ X _ u₂ φ A a b := by
  let u₁A : UniformSpace A := UniformSpace.comap ((↑) : A → X) u₁
  let u₂A : UniformSpace A := UniformSpace.comap ((↑) : A → X) u₂
  let _ : TopologicalSpace X := u₁.toTopologicalSpace
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hK
  have huEq : u₁A = u₂A :=
    unique_uniformity_of_compact UniformSpace.toTopologicalSpace_comap
      (UniformSpace.toTopologicalSpace_comap.trans htop.symm)
  rw [@internalChainReachable_subtype_iff τ X _ u₁ φ A hinv ⟨a, ha⟩ ⟨b, hb⟩,
    @internalChainReachable_subtype_iff τ X _ u₂ φ A hinv ⟨a, ha⟩ ⟨b, hb⟩]
  change @InternalChainReachable τ A _ u₁A (fun t ↦ (hinv t).restrict) univ ⟨a, ha⟩ ⟨b, hb⟩ ↔
    @InternalChainReachable τ A _ u₂A (fun t ↦ (hinv t).restrict) univ ⟨a, ha⟩ ⟨b, hb⟩
  rw [huEq]

/-! ### Internal chain transitivity -/

section InternalChainTransitivity

variable [LE τ] [UniformSpace X] [UniformSpace Y] {φ : τ → X → X} {ψ : τ → Y → Y} {A B : Set X}

/-- A set `A` is *internally chain transitive* for `φ` when any two of its points are joined, for
every entourage `V ∈ 𝓤 X` and every time `T : τ`, by a `(V, T)`-chain in `A`. -/
def IsInternallyChainTransitive (φ : τ → X → X) (A : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, InternalChainReachable φ A a b

/-- Unfolded form of `IsInternallyChainTransitive`. -/
theorem isInternallyChainTransitive_iff (φ : τ → X → X) (A : Set X) :
    IsInternallyChainTransitive φ A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ V ∈ 𝓤 X, ∀ T : τ,
      ∃ (n : ℕ) (y : Fin (n + 2) → X) (t : Fin (n + 1) → τ),
        y 0 = a ∧ y (Fin.last (n + 1)) = b ∧ (∀ i, y i ∈ A) ∧
          ∀ i : Fin (n + 1), T ≤ t i ∧ (φ (t i) (y i.castSucc), y i.succ) ∈ V :=
  Iff.rfl

/-- The empty set is vacuously internally chain transitive. -/
@[simp]
theorem isInternallyChainTransitive_empty (φ : τ → X → X) : IsInternallyChainTransitive φ ∅ :=
  fun _ ha ↦ ha.elim

/-- A singleton `{a}` is internally chain transitive iff `φ t a` returns `V`-close to `a` at
arbitrarily large times `t ≥ T`. -/
theorem isInternallyChainTransitive_singleton_iff (φ : τ → X → X) (a : X) :
    IsInternallyChainTransitive φ {a} ↔ ∀ V ∈ 𝓤 X, ∀ T : τ, ∃ t : τ, T ≤ t ∧ (φ t a, a) ∈ V := by
  refine ⟨fun h V hV T ↦ ?_, fun h x hx y hy V hV T ↦ ?_⟩
  · obtain ⟨n, y, t, hy0, _, hyA, hs⟩ := h a rfl a rfl V hV T
    refine ⟨t 0, (hs 0).left, ?_⟩
    have h0 : y (0 : Fin (n + 1)).castSucc = a := hy0
    have h1 : y (0 : Fin (n + 1)).succ = a := hyA _
    have hstep := (hs 0).right; rwa [h0, h1] at hstep
  · obtain rfl := mem_singleton_iff.mp hx; obtain rfl := mem_singleton_iff.mp hy
    obtain ⟨t, ht, hV'⟩ := h V hV T; exact HasInternalChain.single rfl rfl ht hV'

/-- Internal chain transitivity tested against any basis of the uniformity. -/
theorem isInternallyChainTransitive_iff_hasBasis {ι : Sort*} {p : ι → Prop}
    {s : ι → Set (X × X)} (hb : (𝓤 X).HasBasis p s) :
    IsInternallyChainTransitive φ A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ i, p i → ∀ T : τ, HasInternalChain φ A (s i) T a b :=
  forall₄_congr fun _ _ _ _ ↦ internalChainReachable_iff_hasBasis hb

/-- The union of two intersecting internally chain transitive sets is internally chain
transitive. -/
theorem IsInternallyChainTransitive.union (hA : IsInternallyChainTransitive φ A)
    (hB : IsInternallyChainTransitive φ B) (hAB : (A ∩ B).Nonempty) :
    IsInternallyChainTransitive φ (A ∪ B) := by
  obtain ⟨p, hpA, hpB⟩ := hAB
  intro a ha b hb
  exact (ha.elim (fun ha ↦ (hA a ha p hpA).mono_set subset_union_left)
      (fun ha ↦ (hB a ha p hpB).mono_set subset_union_right)).trans
    (hb.elim (fun hb ↦ (hA p hpA b hb).mono_set subset_union_left)
      (fun hb ↦ (hB p hpB b hb).mono_set subset_union_right))

/-- A semiconjugacy uniformly continuous on an invariant set preserves internal chain
transitivity. -/
theorem IsInternallyChainTransitive.image_of_uniformContinuousOn {h : X → Y}
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (hinv : ∀ t, MapsTo (φ t) A A)
    (huc : UniformContinuousOn h A) (hct : IsInternallyChainTransitive φ A) :
    IsInternallyChainTransitive ψ (h '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (hct a ha b hb).image_of_uniformContinuousOn hconj hinv huc

/-- A globally uniformly continuous semiconjugacy preserves internal chain transitivity without
invariance of `A`. -/
theorem IsInternallyChainTransitive.image_of_uniformContinuous {h : X → Y}
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (huc : UniformContinuous h)
    (hct : IsInternallyChainTransitive φ A) : IsInternallyChainTransitive ψ (h '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ W hW T
  obtain ⟨n, y, t, h0, hl, hA, hs⟩ := hct a ha b hb _ (huc hW) T
  refine ⟨n, fun i ↦ h (y i), t, by simp [h0], by simp [hl], fun i ↦ ⟨y i, hA i, rfl⟩,
    fun i ↦ ⟨(hs i).left, ?_⟩⟩
  rw [← hconj (t i) (y i.castSucc) (hA i.castSucc)]; exact (hs i).right

/-- A semiconjugacy uniformly inducing on an invariant set preserves and reflects internal chain
transitivity. -/
theorem isInternallyChainTransitive_image_iff_of_isUniformInducing {h : X → Y}
    (hconj : ∀ t, ∀ x ∈ A, h (φ t x) = ψ t (h x)) (hinv : ∀ t, MapsTo (φ t) A A)
    (hind : IsUniformInducing (A.domRestrict h)) :
    IsInternallyChainTransitive ψ (h '' A) ↔ IsInternallyChainTransitive φ A := by
  refine ⟨fun hct a ha b hb ↦ ?_, fun hct ↦ hct.image_of_uniformContinuousOn hconj hinv
    (uniformContinuousOn_iff_restrict.mpr hind.uniformContinuous)⟩
  exact (internalChainReachable_image_iff_of_isUniformInducing ha hb hconj hinv hind).mp
    (hct _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩)

/-- On an invariant `A`, internal chain transitivity in `X` agrees with that in `univ` on `A`. -/
theorem isInternallyChainTransitive_iff_subtype (hinv : ∀ t, MapsTo (φ t) A A) :
    IsInternallyChainTransitive φ A ↔
      IsInternallyChainTransitive (fun t ↦ (hinv t).restrict) univ :=
  ⟨fun hct a _ b _ ↦
      (internalChainReachable_subtype_iff hinv a b).mp (hct a.val a.property b.val b.property),
    fun hct a ha b hb ↦
      (internalChainReachable_subtype_iff hinv ⟨a, ha⟩ ⟨b, hb⟩).mpr
        (hct ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial)⟩

end InternalChainTransitivity

/-- A singleton `{a}` is internally chain transitive iff `a ∈ closure ((fun t ↦ φ t a) '' Ici T)`
for every `T`. -/
theorem isInternallyChainTransitive_singleton_iff_mem_closure [Preorder τ] [UniformSpace X]
    (φ : τ → X → X) (a : X) :
    IsInternallyChainTransitive φ {a} ↔ ∀ T : τ, a ∈ closure ((fun t ↦ φ t a) '' Ici T) := by
  refine ⟨fun h T ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · obtain ⟨V, hV, hVU⟩ := UniformSpace.mem_nhds_iff.mp hU
    obtain ⟨t, ht, hta⟩ := (isInternallyChainTransitive_singleton_iff φ a).mp h V hV T
    exact ⟨φ t a, hVU (SetRel.mem_ball.mpr hta), t, ht, rfl⟩
  · obtain rfl := mem_singleton_iff.mp hx; obtain rfl := mem_singleton_iff.mp hy
    exact internalChainReachable_of_mem_closure_image_Ici rfl rfl h

/-- If every `b ∈ A` lies in the closure of every tail `{φ t a | T ≤ t}` for `a ∈ A`, then `A` is
internally chain transitive. -/
theorem isInternallyChainTransitive_of_subset_closure_image_Ici [Preorder τ] [UniformSpace X]
    {φ : τ → X → X} {A : Set X}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ T : τ, b ∈ closure ((fun t ↦ φ t a) '' Ici T)) :
    IsInternallyChainTransitive φ A :=
  fun a ha b hb ↦ internalChainReachable_of_mem_closure_image_Ici ha hb (h a ha b hb)

/-- A fixed point forms an internally chain transitive singleton. -/
theorem isInternallyChainTransitive_singleton_of_fixed [Preorder τ] [UniformSpace X]
    {φ : τ → X → X} {p : X} (hp : ∀ t, φ t p = p) : IsInternallyChainTransitive φ {p} :=
  (isInternallyChainTransitive_singleton_iff φ p).mpr fun V hV T ↦
    ⟨T, le_rfl, by simpa [hp T] using refl_mem_uniformity hV⟩

/-- Monotonicity of internal chain transitivity in the uniform structure. -/
theorem IsInternallyChainTransitive.mono_uniformity [LE τ] {φ : τ → X → X} {A : Set X}
    {u₁ u₂ : UniformSpace X} (hu : u₁ ≤ u₂) (h : @IsInternallyChainTransitive τ X _ u₁ φ A) :
    @IsInternallyChainTransitive τ X _ u₂ φ A :=
  fun a ha b hb ↦ (h a ha b hb).mono_uniformity hu

/-- The metric form of internal chain transitivity in a pseudometric space. -/
theorem isInternallyChainTransitive_iff_dist [LE τ] [PseudoMetricSpace X]
    (φ : τ → X → X) (A : Set X) :
    IsInternallyChainTransitive φ A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ ε : ℝ, 0 < ε → ∀ T : τ,
      ∃ (n : ℕ) (y : Fin (n + 2) → X) (t : Fin (n + 1) → τ),
        y 0 = a ∧ y (Fin.last (n + 1)) = b ∧ (∀ i, y i ∈ A) ∧
          ∀ i : Fin (n + 1), T ≤ t i ∧ dist (φ (t i) (y i.castSucc)) (y i.succ) < ε :=
  forall₄_congr fun a _ b _ ↦ internalChainReachable_iff_dist φ A a b

/-- **Closure of an internally chain transitive set.** If `A` is internally chain transitive and
every `φ t` maps `closure A` into `closure A`, then `closure A` is internally chain transitive. -/
theorem IsInternallyChainTransitive.closure [Preorder τ] [UniformSpace X] {φ : τ → X → X}
    {A : Set X} (hct : IsInternallyChainTransitive φ A)
    (hmap : ∀ t, MapsTo (φ t) (_root_.closure A) (_root_.closure A)) :
    IsInternallyChainTransitive φ (_root_.closure A) := by
  intro a ha b hb V hV T
  obtain ⟨W, hW, hWV⟩ := comp_mem_uniformity_sets hV
  obtain ⟨a', ha'V, ha'A⟩ := mem_closure_iff_nhds.mp (hmap T ha) _
    (SetRel.ball_mem_nhds (φ T a) (V := Prod.swap ⁻¹' V) (tendsto_swap_uniformity hV))
  obtain ⟨b', hb'W, hb'A⟩ := mem_closure_iff_nhds.mp hb _ (SetRel.ball_mem_nhds b hW)
  obtain ⟨n, y, t, hy0, hyl, hyA, hs⟩ := hct a' ha'A b' hb'A W hW T
  let y' : Fin (n + 2) → X := fun i ↦ if i = Fin.last (n + 1) then b else y i
  have htail : HasInternalChain φ (_root_.closure A) V T a' b := by
    refine ⟨n, y', t, by simp [y', show (0 : Fin (n + 2)) ≠ Fin.last (n + 1) by simp [Fin.ext_iff],
      hy0], by simp [y'], fun i ↦ ?_, fun i ↦ ⟨(hs i).left, ?_⟩⟩
    · dsimp only [y']; split_ifs <;> [exact hb; exact subset_closure (hyA i)]
    · simp only [y', show i.castSucc ≠ Fin.last (n + 1) by simp [Fin.ext_iff]; omega, ↓reduceIte]
      split_ifs with hl
      · exact hWV ⟨b', by simpa [hl, hyl] using (hs i).right, SetRel.mem_ball.mp hb'W⟩
      · exact hWV ⟨y i.succ, (hs i).right, refl_mem_uniformity hW⟩
  exact (HasInternalChain.single ha (subset_closure ha'A) le_rfl
    (SetRel.mem_ball.mp ha'V)).trans htail

/-- If `A` is internally chain transitive and every `φ t` is continuous and leaves `A` invariant,
then `closure A` is internally chain transitive. -/
theorem IsInternallyChainTransitive.closure_of_continuous [Preorder τ] [UniformSpace X]
    {φ : τ → X → X} {A : Set X} (hct : IsInternallyChainTransitive φ A)
    (hcont : ∀ t, Continuous (φ t)) (hinv : ∀ t, MapsTo (φ t) A A) :
    IsInternallyChainTransitive φ (_root_.closure A) :=
  hct.closure fun t ↦ (hinv t).closure (hcont t)

/-- **Independence of the uniformity.** If `A` is compact and `MapsTo (φ t) A A` for every `t`,
then internal chain transitivity of `A` is the same for every uniform structure on `X` inducing
the given subspace topology on `A`. -/
theorem isInternallyChainTransitive_congr_uniformSpace [LE τ] {φ : τ → X → X} {A : Set X}
    (u₁ u₂ : UniformSpace X)
    (htop : TopologicalSpace.induced ((↑) : A → X) u₁.toTopologicalSpace =
      TopologicalSpace.induced ((↑) : A → X) u₂.toTopologicalSpace)
    (hK : @IsCompact X u₁.toTopologicalSpace A) (hinv : ∀ t, MapsTo (φ t) A A) :
    @IsInternallyChainTransitive τ X _ u₁ φ A ↔ @IsInternallyChainTransitive τ X _ u₂ φ A :=
  forall₄_congr fun _ ha _ hb ↦ internalChainReachable_congr_uniformSpace ha hb u₁ u₂ htop hK hinv

/-- The forward orbit of a periodic point of `f : X → X` (`f^[p] y = y`, `0 < p`) is internally
chain transitive for the iterates of `f`. -/
theorem isInternallyChainTransitive_iterate_orbit_of_apply_eq_self [UniformSpace X] {f : X → X}
    {y : X} {p : ℕ} (hp : 0 < p) (hy : f^[p] y = y) :
    IsInternallyChainTransitive (fun n x ↦ f^[n] x) (range fun n : ℕ ↦ f^[n] y) := by
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ V hV T
  let k : ℕ := m₁ + T; let t₀ : ℕ := m₂ + k * p - m₁
  have hle : m₁ + T ≤ m₂ + k * p := by have := Nat.le_mul_of_pos_right k hp; omega
  have hstep : f^[t₀] (f^[m₁] y) = f^[m₂] y := by
    rw [← iterate_add_apply, show t₀ + m₁ = m₂ + k * p by omega, iterate_add_apply,
      mul_comm, iterate_mul, IsFixedPt.iterate hy k]
  exact HasInternalChain.single ⟨m₁, rfl⟩ ⟨m₂, rfl⟩ (t₀ := t₀) (by omega)
    (hstep ▸ refl_mem_uniformity hV)

end TauCeti

/-! ### Flows and semiflows -/

namespace Flow

open TauCeti

variable {τ X : Type*} [TopologicalSpace τ]

/-- A `(V, T)`-chain for `φ.restrictNonneg` is the same as a `(V, (T : τ))`-chain for `φ`. -/
theorem hasInternalChain_restrictNonneg_iff [TopologicalSpace X] [AddMonoid τ] [Preorder τ]
    [AddLeftMono τ] (φ : Flow τ X) {A : Set X} {V : Set (X × X)} {a b : X}
    (T : AddSubmonoid.nonneg τ) :
    HasInternalChain φ.restrictNonneg A V T a b ↔ HasInternalChain φ A V (T : τ) a b :=
  ⟨fun ⟨n, y, t, h0, hl, hA, hs⟩ ↦ ⟨n, y, fun i ↦ (t i : τ), h0, hl, hA, hs⟩,
    fun ⟨n, y, t, h0, hl, hA, hs⟩ ↦
      ⟨n, y, fun i ↦ ⟨t i, le_trans (AddSubmonoid.mem_nonneg.mp T.property) (hs i).left⟩,
        h0, hl, hA, hs⟩⟩

/-- For a flow over a directed preordered additive monoid, internal chain reachability for
`φ.restrictNonneg` agrees with internal chain reachability for `φ`. -/
theorem internalChainReachable_restrictNonneg_iff [UniformSpace X] [AddMonoid τ] [Preorder τ]
    [AddLeftMono τ] [IsDirectedOrder τ] (φ : Flow τ X) {A : Set X} {a b : X} :
    InternalChainReachable φ.restrictNonneg A a b ↔ InternalChainReachable φ A a b := by
  refine ⟨fun h V hV T ↦ ?_,
    fun h V hV T ↦ (hasInternalChain_restrictNonneg_iff φ T).mpr (h V hV T)⟩
  obtain ⟨S, hTS, h0S⟩ := exists_ge_ge T (0 : τ)
  exact ((hasInternalChain_restrictNonneg_iff φ ⟨S, h0S⟩).mp (h V hV ⟨S, h0S⟩)).mono_time hTS

/-- For a flow over a directed preordered additive monoid, internal chain transitivity for
`φ.restrictNonneg` agrees with internal chain transitivity for `φ`. -/
theorem isInternallyChainTransitive_restrictNonneg_iff [UniformSpace X] [AddMonoid τ] [Preorder τ]
    [AddLeftMono τ] [IsDirectedOrder τ] (φ : Flow τ X) (A : Set X) :
    IsInternallyChainTransitive φ.restrictNonneg A ↔ IsInternallyChainTransitive φ A :=
  forall₄_congr fun _ _ _ _ ↦ internalChainReachable_restrictNonneg_iff φ

/-- For a flow over a linearly ordered additive monoid (in particular `Flow ℝ X`), `A` is
internally chain transitive for `φ.restrictNonneg` iff every `a, b ∈ A`, `V ∈ 𝓤 X`, `T : τ`
admit a `(V, max T 0)`-chain in `A`. -/
theorem isInternallyChainTransitive_restrictNonneg_iff_max [UniformSpace X] [AddMonoid τ]
    [LinearOrder τ] [AddLeftMono τ] (φ : Flow τ X) (A : Set X) :
    IsInternallyChainTransitive φ.restrictNonneg A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ V ∈ 𝓤 X, ∀ T : τ,
        ∃ (n : ℕ) (y : Fin (n + 2) → X) (t : Fin (n + 1) → τ),
          y 0 = a ∧ y (Fin.last (n + 1)) = b ∧ (∀ i, y i ∈ A) ∧
            ∀ i : Fin (n + 1), max T 0 ≤ t i ∧ (φ (t i) (y i.castSucc), y i.succ) ∈ V := by
  refine ⟨fun h a ha b hb V hV T ↦ ?_, fun h a ha b hb V hV T ↦ ?_⟩
  · exact (hasInternalChain_restrictNonneg_iff φ ⟨max T 0, le_max_right T 0⟩).mp
      (h a ha b hb V hV ⟨max T 0, le_max_right T 0⟩)
  · have hmax : max (T : τ) 0 = (T : τ) := max_eq_left (AddSubmonoid.mem_nonneg.mp T.property)
    exact (hasInternalChain_restrictNonneg_iff φ T).mpr (hmax ▸ h a ha b hb V hV (T : τ))

/-- The closure of an invariant internally chain transitive set of a flow is internally chain
transitive. -/
theorem isInternallyChainTransitive_closure_of_isInvariant [UniformSpace X] [AddMonoid τ]
    [Preorder τ] {φ : Flow τ X} {A : Set X}
    (hct : IsInternallyChainTransitive φ A) (hinv : IsInvariant φ A) :
    IsInternallyChainTransitive φ (closure A) :=
  hct.closure_of_continuous φ.continuous_toFun hinv

private theorem map_nsmul_eq_self_of_apply_eq [TopologicalSpace X] [AddMonoid τ] (φ : Flow τ X)
    {L : τ} {y : X} (hy : φ L y = y) : ∀ k : ℕ, φ (k • L) y = y
  | 0 => by simp
  | k + 1 => by rw [succ_nsmul, φ.map_add, hy, map_nsmul_eq_self_of_apply_eq φ hy k]

/-- The forward orbit of a periodic point `y` (`φ L y = y`, `0 < L`) of a semiflow is internally
chain transitive. -/
theorem isInternallyChainTransitive_orbit_of_apply_eq_self [UniformSpace X]
    (φ : Flow (AddSubmonoid.nonneg ℝ) X) {y : X} {L : AddSubmonoid.nonneg ℝ} (hL : 0 < L)
    (hy : φ L y = y) : IsInternallyChainTransitive φ (φ.orbit y) := by
  rintro a ⟨s₁, rfl⟩ b ⟨s₂, rfl⟩ V hV T
  obtain ⟨k, hk⟩ := exists_nat_gt (((s₁ : ℝ) + (T : ℝ) - (s₂ : ℝ)) / (L : ℝ))
  have hle : (s₁ : ℝ) + (T : ℝ) ≤ (s₂ : ℝ) + k * (L : ℝ) := by
    have := (div_lt_iff₀ (Subtype.coe_lt_coe.mpr hL)).mp hk; linarith
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := AddSubmonoid.mem_nonneg.mp T.property
  let t₀ : AddSubmonoid.nonneg ℝ :=
    ⟨(s₂ : ℝ) + k * (L : ℝ) - (s₁ : ℝ), AddSubmonoid.mem_nonneg.mpr (by linarith)⟩
  have hstep : φ t₀ (φ s₁ y) = φ s₂ y := by
    rw [← φ.map_add, show t₀ + s₁ = s₂ + k • L from Subtype.ext (by simp [t₀, nsmul_eq_mul]),
      φ.map_add, map_nsmul_eq_self_of_apply_eq φ hy k]
  have hT : T ≤ t₀ := Subtype.coe_le_coe.mp (by dsimp [t₀]; linarith)
  exact HasInternalChain.single (φ.mem_orbit y s₁) (φ.mem_orbit y s₂) hT
    (hstep ▸ refl_mem_uniformity hV)

/-- The orbit of a periodic point `y` (`φ L y = y`, `0 < L`) of a real flow is internally chain
transitive for `φ.restrictNonneg`. -/
theorem isInternallyChainTransitive_restrictNonneg_orbit_of_apply_eq_self [UniformSpace X]
    (φ : Flow ℝ X) {y : X} {L : ℝ} (hL : 0 < L) (hy : φ L y = y) :
    IsInternallyChainTransitive φ.restrictNonneg (φ.orbit y) := by
  have horb : φ.orbit y = φ.restrictNonneg.orbit y := by
    ext z; refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨(s : ℝ), hs⟩⟩
    change φ s y = z at hs; obtain ⟨k, hk⟩ := exists_nat_gt (-s / L)
    refine ⟨⟨s + k * L, AddSubmonoid.mem_nonneg.mpr
      (by have := (div_lt_iff₀ hL).mp hk; linarith)⟩, ?_⟩
    change φ (s + k * L) y = z
    rw [← nsmul_eq_mul, φ.map_add, map_nsmul_eq_self_of_apply_eq φ hy k, hs]
  rw [horb]
  exact isInternallyChainTransitive_orbit_of_apply_eq_self φ.restrictNonneg
    (L := ⟨L, hL.le⟩) (Subtype.coe_lt_coe.mp hL) hy

end Flow

/-! ### Checks and sharpness examples -/

section Examples

open TauCeti

private theorem exists_fin_interp {a b ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (r : Fin (m + 2) → ℝ), r 0 = a ∧ r (Fin.last (m + 1)) = b ∧
      (∀ k, min a b ≤ r k ∧ r k ≤ max a b) ∧
      ∀ i : Fin (m + 1), |r i.castSucc - r i.succ| < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (|b - a| / ε)
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  let r : Fin (m + 2) → ℝ := fun k ↦ a + (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) * (b - a)
  refine ⟨m, r, by simp [r], by simp only [r, Fin.val_last, div_self hm1.ne', one_mul,
    add_sub_cancel], fun k ↦ ?_, fun i ↦ ?_⟩
  · have h0 : 0 ≤ (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    have h1 : (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hm1).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
    rw [show r k = (1 - (k.val : ℝ) / ((m + 1 : ℕ) : ℝ)) * a +
      ((k.val : ℝ) / ((m + 1 : ℕ) : ℝ)) * b by dsimp [r]; ring]
    constructor <;> nlinarith [min_le_left a b, min_le_right a b, le_max_left a b, le_max_right a b]
  · rw [show r i.castSucc - r i.succ = -(1 / ((m + 1 : ℕ) : ℝ)) * (b - a) by
        simp only [r, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring,
      abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hm1), one_div_mul_eq_div, div_lt_iff₀ hm1]
    have := (div_lt_iff₀ hε).mp hm; push_cast; nlinarith

private noncomputable def rotFlow : Flow ℝ ℂ where
  toFun t z := Complex.exp (Complex.I * t) * z
  cont' := by fun_prop
  map_add' t₁ t₂ z := by simp only [Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  map_zero' z := by simp

private theorem rotFlow_nat_mul_two_pi (k : ℕ) (z : ℂ) :
    rotFlow ((k : ℝ) * (2 * Real.pi)) z = z := by
  change Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * z = z
  rw [show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (k : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Check 1: the unit circle (orbit of `1` under `rotFlow`) is internally chain transitive. -/
example : IsInternallyChainTransitive rotFlow.restrictNonneg (rotFlow.orbit 1) :=
  Flow.isInternallyChainTransitive_restrictNonneg_orbit_of_apply_eq_self rotFlow
    (by positivity : (0 : ℝ) < 2 * Real.pi) (by simpa using rotFlow_nat_mul_two_pi 1 1)

private theorem rotFlow_exists_align {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (T : ℝ) :
    ∃ s : ℝ, max T 0 ≤ s ∧ rotFlow s a = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b := by
  let θ : ℝ := Complex.arg (b / a)
  obtain ⟨k, hk⟩ := exists_nat_gt ((max T 0 - θ) / (2 * Real.pi))
  refine ⟨θ + (k : ℝ) * (2 * Real.pi),
    by have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk; linarith, ?_⟩
  rw [rotFlow.map_add, rotFlow_nat_mul_two_pi]
  have hba : Complex.exp (Complex.I * (θ : ℂ)) = (b / a) / (‖b / a‖ : ℂ) := by
    rw [mul_comm, eq_div_iff (by simp [ha, hb]), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (b / a)
  change Complex.exp (Complex.I * (θ : ℂ)) * a = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b
  rw [hba, norm_div, Complex.ofReal_div, Complex.ofReal_div]
  have ha0 : (‖a‖ : ℂ) ≠ 0 := by simp [ha]
  have hb0 : (‖b‖ : ℂ) ≠ 0 := by simp [hb]
  field_simp [ha, hb, ha0, hb0]

private theorem rotFlow_annulus_chain {a b : ℂ} (ha : 1 ≤ ‖a‖ ∧ ‖a‖ ≤ 2)
    (hb : 1 ≤ ‖b‖ ∧ ‖b‖ ≤ 2) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ (n : ℕ) (y : Fin (n + 2) → ℂ) (t : Fin (n + 1) → ℝ),
      y 0 = a ∧ y (Fin.last (n + 1)) = b ∧ (∀ i, 1 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2) ∧
        ∀ i : Fin (n + 1), T ≤ t i ∧ dist (rotFlow (t i) (y i.castSucc)) (y i.succ) < ε := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith [ha.left])
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by linarith [hb.left])
  obtain ⟨m, r, hr0, hrl, hrbd, hrstep⟩ := exists_fin_interp (a := ‖a‖) (b := ‖b‖) hε
  obtain ⟨s0, hs0, hrot0⟩ := rotFlow_exists_align ha0 hb0 T
  obtain ⟨k1, hk1⟩ := exists_nat_gt (max T 0 / (2 * Real.pi))
  have hs1 : max T 0 ≤ (k1 : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk1; linarith
  let y : Fin (m + 2) → ℂ := fun k ↦ if k = 0 then a else ((r k / ‖b‖ : ℝ) : ℂ) * b
  refine ⟨m, y, fun i ↦ if i = 0 then s0 else (k1 : ℝ) * (2 * Real.pi), by simp [y], ?_,
    fun k ↦ ?_, fun i ↦ ?_⟩
  · simp only [y, show Fin.last (m + 1) ≠ (0 : Fin (m + 2)) by simp [Fin.ext_iff], ↓reduceIte,
      hrl, div_self (norm_ne_zero_iff.mpr hb0), Complex.ofReal_one, one_mul]
  · by_cases hk : k = 0
    · simpa [y, hk] using ha
    · have h1 : 1 ≤ r k := (le_min ha.left hb.left).trans (hrbd k).left
      have hnorm : ‖y k‖ = r k := by
        simp only [y, hk, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg b)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb0)]
      exact hnorm.symm ▸ ⟨h1, (hrbd k).right.trans (max_le ha.right hb.right)⟩
  · refine ⟨by dsimp only; split_ifs <;> exact (le_max_left T 0).trans ‹_›, ?_⟩
    have hphi : rotFlow (if i = 0 then s0 else (k1 : ℝ) * (2 * Real.pi)) (y i.castSucc) =
        ((r i.castSucc / ‖b‖ : ℝ) : ℂ) * b := by
      by_cases hi : i = 0
      · subst hi; simpa [y, hr0] using hrot0
      · have hne : i.castSucc ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
        simpa [y, hi, hne] using rotFlow_nat_mul_two_pi k1 (((r i.castSucc / ‖b‖ : ℝ) : ℂ) * b)
    rw [hphi, show y i.succ = ((r i.succ / ‖b‖ : ℝ) : ℂ) * b by simp [y], dist_eq_norm, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos (norm_pos_iff.mpr hb0), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb0)]
    exact hrstep i

/-- Check 2: the closed annulus `1 ≤ ‖z‖ ≤ 2` is internally chain transitive for `rotFlow`,
although it is not a single orbit. -/
example : IsInternallyChainTransitive rotFlow.restrictNonneg {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∧
    ¬ ∃ z, {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} = rotFlow.orbit z := by
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rw [Flow.isInternallyChainTransitive_restrictNonneg_iff, isInternallyChainTransitive_iff_dist]
    exact fun _ ha _ hb _ hε T ↦ rotFlow_annulus_chain ha hb hε T
  · obtain ⟨t₁, ht₁⟩ : (1 : ℂ) ∈ rotFlow.orbit z := hz ▸ ⟨by simp, by norm_num⟩
    obtain ⟨t₂, ht₂⟩ : (2 : ℂ) ∈ rotFlow.orbit z := hz ▸ ⟨by norm_num, by norm_num⟩
    have hnorm (t : ℝ) : ‖rotFlow t z‖ = ‖z‖ := by
      simp [rotFlow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hn1 : ‖z‖ = 1 := by simpa [hnorm] using congrArg norm (show rotFlow t₁ z = 1 from ht₁)
    have hn2 : ‖z‖ = 2 := by simpa [hnorm] using congrArg norm (show rotFlow t₂ z = 2 from ht₂)
    linarith

private theorem logistic_denom_pos (t : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < x + (1 - x) * Real.exp (-t) :=
  hx.left.eq_or_lt.elim (fun h ↦ by rw [← h]; linarith [Real.exp_pos (-t)])
    fun h ↦ by linarith [mul_nonneg (sub_nonneg.mpr hx.right) (Real.exp_pos (-t)).le]

private noncomputable def logisticFlow : Flow ℝ (Icc (0 : ℝ) 1) where
  toFun t x := ⟨x.val / (x.val + (1 - x.val) * Real.exp (-t)), by
    have hden := logistic_denom_pos t x.property
    refine ⟨div_nonneg x.property.left hden.le, (div_le_one hden).mpr ?_⟩
    linarith [mul_nonneg (sub_nonneg.mpr x.property.right) (Real.exp_pos (-t)).le]⟩
  cont' := Continuous.subtype_mk (Continuous.div (continuous_subtypeVal.comp continuous_snd)
    ((continuous_subtypeVal.comp continuous_snd).add
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).mul
        (Real.continuous_exp.comp continuous_fst.neg)))
    fun p ↦ (logistic_denom_pos p.fst p.snd.property).ne') _
  map_add' t₁ t₂ x := Subtype.ext <| by
    have hd₂ := (logistic_denom_pos t₂ x.property).ne'
    have hd₁₂ := (logistic_denom_pos (t₁ + t₂) x.property).ne'
    dsimp only; rw [neg_add, Real.exp_add]; field_simp [hd₂, hd₁₂]; ring
  map_zero' x := Subtype.ext (by simp)

/-- Check 3: `[0, 1]` under the logistic flow (conjugate to `x' = sin x` on `[0, π]`) is not
internally chain transitive: there is no `(1/6, 1)`-chain from `1` to `0`. -/
example : ¬ IsInternallyChainTransitive logisticFlow.restrictNonneg univ := by
  rw [Flow.isInternallyChainTransitive_restrictNonneg_iff, isInternallyChainTransitive_iff_dist]
  intro hct
  obtain ⟨n, y, t, hy0, hyl, _, hs⟩ := hct ⟨1, zero_le_one, le_rfl⟩ trivial
    ⟨0, le_rfl, zero_le_one⟩ trivial (1 / 6) (by norm_num) 1
  have hge : ∀ k : Fin (n + 2), (1 / 2 : ℝ) ≤ (y k).val := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [hy0]; norm_num
    | succ i ih =>
      have hti : 1 ≤ t i := (hs i).left
      have hdist : |(logisticFlow (t i) (y i.castSucc)).val - (y i.succ).val| < 1 / 6 := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (hs i).right
      have hexp : Real.exp (-t i) < 1 / 2 :=
        (Real.exp_le_exp.mpr (by linarith : -t i ≤ -1)).trans_lt <| by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
      have hval : (2 / 3 : ℝ) ≤ (logisticFlow (t i) (y i.castSucc)).val := by
        change (2 / 3 : ℝ) ≤ (y i.castSucc).val /
          ((y i.castSucc).val + (1 - (y i.castSucc).val) * Real.exp (-t i))
        rw [le_div_iff₀ (logistic_denom_pos (t i) (y i.castSucc).property)]
        nlinarith [(y i.castSucc).property.right]
      linarith [(abs_lt.mp hdist).right]
  have hlast := hge (Fin.last (n + 1)); rw [hyl] at hlast; norm_num at hlast

private theorem exists_nat_mul_sub_int_lt (ξ : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (j : ℕ) (q : ℤ), 1 ≤ j ∧ |(j : ℝ) * ξ - q| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let f : Fin (N + 1) → Fin N := fun k ↦
    ⟨⌊Int.fract ((k.val : ℝ) * ξ) * (N : ℝ)⌋₊,
      (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg N))).mpr
        (mul_lt_of_lt_one_left hNpos (Int.fract_lt_one _))⟩
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hfab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hab.symm))
  refine ⟨b.val - a.val, ⌊(b.val : ℝ) * ξ⌋ - ⌊(a.val : ℝ) * ξ⌋, by omega, ?_⟩
  have hcast : ((b.val - a.val : ℕ) : ℝ) * ξ - ((⌊(b.val : ℝ) * ξ⌋ - ⌊(a.val : ℝ) * ξ⌋ : ℤ) : ℝ) =
      Int.fract ((b.val : ℝ) * ξ) - Int.fract ((a.val : ℝ) * ξ) := by
    rw [Nat.cast_sub hlt.le, Int.cast_sub, Int.fract, Int.fract]; ring
  have hfeq : ⌊Int.fract ((a.val : ℝ) * ξ) * (N : ℝ)⌋₊ =
      ⌊Int.fract ((b.val : ℝ) * ξ) * (N : ℝ)⌋₊ := congrArg Fin.val hfab
  have ha1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((a.val : ℝ) * ξ)) (Nat.cast_nonneg N))
  have ha2 := Nat.lt_floor_add_one (Int.fract ((a.val : ℝ) * ξ) * (N : ℝ))
  have hb1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((b.val : ℝ) * ξ)) (Nat.cast_nonneg N))
  have hb2 := Nat.lt_floor_add_one (Int.fract ((b.val : ℝ) * ξ) * (N : ℝ))
  rw [hcast, abs_lt, ← neg_div, div_lt_iff₀ hNpos, lt_div_iff₀ hNpos]
  rw [hfeq] at ha1 ha2; constructor <;> linarith

private noncomputable def torusFlow : Flow ℝ (UnitAddCircle × UnitAddCircle) where
  toFun t p := (p.fst + (t : UnitAddCircle), p.snd + ((√2 * t : ℝ) : UnitAddCircle))
  cont' := Continuous.prodMk
    (continuous_snd.fst.add (continuous_quotient_mk'.comp continuous_fst) :
      Continuous fun q : ℝ × (UnitAddCircle × UnitAddCircle) ↦ q.snd.fst + (q.fst : UnitAddCircle))
    (continuous_snd.snd.add (continuous_quotient_mk'.comp (continuous_const.mul continuous_fst)) :
      Continuous fun q : ℝ × (UnitAddCircle × UnitAddCircle) ↦
        q.snd.snd + ((√2 * q.fst : ℝ) : UnitAddCircle))
  map_add' t₁ t₂ p := by
    ext <;> simp only [mul_add, QuotientAddGroup.mk_add] <;> abel
  map_zero' p := by simp

private theorem torusFlow_singleton_ict :
    IsInternallyChainTransitive torusFlow.restrictNonneg {(0, 0)} := by
  rw [Flow.isInternallyChainTransitive_restrictNonneg_iff, isInternallyChainTransitive_iff_dist]
  rintro _ rfl _ rfl ε hε T
  obtain ⟨m, hm⟩ := exists_nat_gt (max T 1)
  have hm1 : 1 ≤ m := by exact_mod_cast ((le_max_right T 1).trans_lt hm).le
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / ε)
  have hNpos : 0 < N := by exact_mod_cast (div_pos (by positivity) hε).trans hN
  obtain ⟨j, q, hjpos, hj⟩ := exists_nat_mul_sub_int_lt (√2) hNpos
  let t₀ : ℝ := (m * j : ℕ)
  have ht₀T : T ≤ t₀ := (le_max_left T 1).trans (hm.le.trans
    (by exact_mod_cast Nat.le_mul_of_pos_right m hjpos : (m : ℝ) ≤ ((m * j : ℕ) : ℝ)))
  have hfirst : (t₀ : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨m * j, by simp [t₀]⟩
  have hsecond : ‖((√2 * t₀ : ℝ) : UnitAddCircle)‖ < ε := by
    rw [UnitAddCircle.norm_eq]
    have hmul : |√2 * t₀ - ((m * q : ℤ) : ℝ)| = (m : ℝ) * |(j : ℝ) * √2 - q| := by
      rw [show √2 * t₀ - ((m * q : ℤ) : ℝ) = (m : ℝ) * ((j : ℝ) * √2 - q) by
        dsimp [t₀]; push_cast; ring, abs_mul, abs_of_nonneg (by positivity)]
    have hlt : (m : ℝ) * (1 / (N : ℝ)) < ε := by
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      linarith [(div_lt_iff₀ hε).mp hN]
    exact (round_le (√2 * t₀) (m * q)).trans_lt
      (hmul ▸ (mul_lt_mul_of_pos_left hj (by positivity)).trans hlt)
  refine ⟨0, fun _ ↦ (0, 0), fun _ ↦ t₀, rfl, rfl, fun _ ↦ rfl, fun _ ↦ ⟨ht₀T, ?_⟩⟩
  change dist (0 + (t₀ : UnitAddCircle), 0 + ((√2 * t₀ : ℝ) : UnitAddCircle)) (0, 0) < ε
  simpa [hfirst, Prod.dist_eq, max_eq_right (norm_nonneg _)] using hsecond

/-- Check 4 (sharpness of `hinv` in `isInternallyChainTransitive_congr_uniformSpace`):
for `torusFlow` and `A = {(0, 0)}`, the standard and discrete uniformities induce the same
subspace topology on `A`, yet `A` is internally chain transitive for the standard one, not `⊥`. -/
example :
    TopologicalSpace.induced ((↑) : ({(0, 0)} : Set (UnitAddCircle × UnitAddCircle)) → _)
      (inferInstance : UniformSpace (UnitAddCircle × UnitAddCircle)).toTopologicalSpace =
      TopologicalSpace.induced ((↑) : ({(0, 0)} : Set (UnitAddCircle × UnitAddCircle)) → _)
        (⊥ : UniformSpace (UnitAddCircle × UnitAddCircle)).toTopologicalSpace ∧
    IsInternallyChainTransitive torusFlow.restrictNonneg {(0, 0)} ∧
    ¬ @IsInternallyChainTransitive _ _ _ (⊥ : UniformSpace (UnitAddCircle × UnitAddCircle))
      torusFlow.restrictNonneg {(0, 0)} := by
  refine ⟨Subsingleton.elim _ _, torusFlow_singleton_ict, fun hct ↦ ?_⟩
  have hsing := (@isInternallyChainTransitive_singleton_iff _ _ _
    (⊥ : UniformSpace (UnitAddCircle × UnitAddCircle)) torusFlow.restrictNonneg (0, 0)).mp hct
  obtain ⟨t, ht1, hteq⟩ := hsing SetRel.id (by rw [bot_uniformity]; exact mem_principal_self _)
    ⟨1, zero_le_one⟩
  have hp : torusFlow (t : ℝ) (0, 0) = (0, 0) := hteq
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (by simpa [torusFlow] using congrArg Prod.fst hp : ((t : ℝ) : UnitAddCircle) = 0)
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (by simpa [torusFlow] using congrArg Prod.snd hp : ((√2 * (t : ℝ) : ℝ) : UnitAddCircle) = 0)
  have htpos : (1 : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mp ht1
  have hta : (t : ℝ) = a := by simpa using ha.symm
  have htb : √2 * (a : ℝ) = b := by simpa [hta] using hb.symm
  exact irrational_sqrt_two.ne_rational b a ((eq_div_iff (by linarith : (a : ℝ) ≠ 0)).mpr htb)

/-- Sharpness of `hmap` in `IsInternallyChainTransitive.closure`. -/
example :
    let φ : ℕ → ℝ → ℝ := fun _ x ↦ if x ∈ Ioo (0 : ℝ) 1 then x else 10
    IsInternallyChainTransitive φ (Ioo (0 : ℝ) 1) ∧
      ¬ IsInternallyChainTransitive φ (closure (Ioo (0 : ℝ) 1)) := by
  intro φ; refine ⟨?_, fun hct ↦ ?_⟩
  · rw [isInternallyChainTransitive_iff_dist]; intro a ha b hb ε hε T
    obtain ⟨m, r, hr0, hrl, hrbd, hrstep⟩ := exists_fin_interp (a := a) (b := b) hε
    have hrIoo : ∀ k, r k ∈ Ioo (0 : ℝ) 1 := fun k ↦
      ⟨(lt_min ha.left hb.left).trans_le (hrbd k).left,
        (hrbd k).right.trans_lt (max_lt ha.right hb.right)⟩
    refine ⟨m, r, fun _ ↦ T, hr0, hrl, hrIoo, fun i ↦ ⟨le_rfl, ?_⟩⟩
    have hphi : φ T (r i.castSucc) = r i.castSucc := by
      dsimp only [φ]; simp only [hrIoo i.castSucc, ↓reduceIte]
    simpa [hphi, Real.dist_eq] using hrstep i
  · rw [closure_Ioo zero_ne_one, isInternallyChainTransitive_iff_dist] at hct
    obtain ⟨n, y, t, hy0, _, hyA, hs⟩ := hct 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      1 one_pos 0
    have hstep := (hs 0).right
    have hphi : φ (t 0) (y (0 : Fin (n + 1)).castSucc) = 10 := by
      dsimp only [φ]; rw [show y (0 : Fin (n + 1)).castSucc = 0 from hy0]; simp
    rw [hphi, Real.dist_eq] at hstep
    linarith [(abs_lt.mp hstep).right, (hyA (0 : Fin (n + 1)).succ).right]

/-- Sharpness of `(A ∩ B).Nonempty` in `IsInternallyChainTransitive.union`. -/
example :
    let φ : ℕ → ℝ → ℝ := fun _ x ↦ x
    IsInternallyChainTransitive φ {0} ∧ IsInternallyChainTransitive φ {1} ∧
      ¬ IsInternallyChainTransitive φ ({0} ∪ {1}) := by
  intro φ
  refine ⟨isInternallyChainTransitive_singleton_of_fixed fun _ ↦ rfl,
    isInternallyChainTransitive_singleton_of_fixed fun _ ↦ rfl, fun hct ↦ ?_⟩
  rw [isInternallyChainTransitive_iff_dist] at hct
  obtain ⟨n, y, t, hy0, hyl, hyA, hs⟩ := hct 0 (Or.inl rfl) 1 (Or.inr rfl) (1 / 2) (by norm_num) 0
  have hzero : ∀ k : Fin (n + 2), y k = 0 := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact hy0
    | succ i ih =>
      have hdist : |y i.castSucc - y i.succ| < 1 / 2 := by
        simpa [φ, Real.dist_eq] using (hs i).right
      exact (hyA i.succ).elim id fun h ↦ by
        rw [ih, mem_singleton_iff.mp h] at hdist; norm_num at hdist
  have hlast := hzero (Fin.last (n + 1)); rw [hyl] at hlast; norm_num at hlast

end Examples
