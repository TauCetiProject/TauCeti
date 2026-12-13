/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell

/-!
# Euclidean operations on random closed sets

In a locally compact, second-countable space a map into the closed sets is a random closed set
exactly when the events of hitting open sets are measurable
(`TauCeti.measurable_fell_iff_inter_nonempty`), and the closure of a set hits an open set exactly
when the set does. This makes the following operations on closed sets measurable for the Fell
σ-algebra:

* the closure of the image under a continuous map (`TauCeti.measurable_fell_closure_image`): the
  image hits `U` exactly when the set hits the open preimage of `U`; in particular the closure of
  `α F` for every scalar `α`, including `α = 0`;
* the closure of the image of pairs under a jointly continuous map
  (`TauCeti.measurable_fell_closure_image2`), in particular the closure of `F + G`: `F + G` hits
  `U` exactly when `F` and `G` hit basic open sets `V` and `W` with `V + W ⊆ U`;
* the closure of `F + K` for a fixed set `K` (`TauCeti.measurable_fell_closure_add_const`), in
  particular the parallel sets `F + εB`: `F + K` hits `U` exactly when `F` hits the open set
  `⋃_{k ∈ K} (U - k)`;
* the closed convex hull (`TauCeti.measurable_fell_closure_convexHull`): the convex hull hits `U`
  exactly when some convex combination `∑ wᵢ yᵢ` of points of `F` lies in `U`, and then every
  combination with weights in a basic neighbourhood of `w` and points in basic neighbourhoods of
  the `yᵢ` does.

## Main results

* `TauCeti.measurable_euclidean_operations`: in a finite-dimensional real normed space, the
  closures of `α F` for every real `α`, of `F + G` and of the convex hull of `F`, and the parallel
  sets `F + εB` for every real `ε`, are measurable maps of closed sets.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.4.3
  and the remark after it, p. 39.
-/

public section

open MeasureTheory Set Topology TopologicalSpace Function
open scoped Pointwise

namespace TauCeti

attribute [local instance] fellMeasurableSpace

section Image

variable {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [LocallyCompactSpace E₁]
  [SecondCountableTopology E₁] [TopologicalSpace E₂] [LocallyCompactSpace E₂]
  [SecondCountableTopology E₂] [TopologicalSpace E₃] [LocallyCompactSpace E₃]
  [SecondCountableTopology E₃]

/-- **The closure of a continuous image** is a measurable operation on closed sets: the image of
`F` hits an open set `U` exactly when `F` hits the open preimage of `U`. -/
theorem measurable_fell_closure_image {f : E₁ → E₂} (hf : Continuous f) :
    Measurable fun F : Closeds E₁ ↦ Closeds.closure (f '' (F : Set E₁)) := by
  refine measurable_fell_iff_inter_nonempty.2 fun U hU ↦ ?_
  simp only [Closeds.coe_closure, closure_inter_open_nonempty_iff hU, image_inter_nonempty_iff]
  exact measurableSet_fell_setOf_inter_nonempty (hU.preimage hf)

/-- **The closure of a continuous image of pairs** is a measurable operation on pairs of closed
sets: `image2 f F G` hits an open set `U` exactly when `F` and `G` hit basic open sets `V` and `W`
with `image2 f V W ⊆ U`. -/
theorem measurable_fell_closure_image2 {f : E₁ → E₂ → E₃} (hf : Continuous (uncurry f)) :
    Measurable fun p : Closeds E₁ × Closeds E₂ ↦
      Closeds.closure (image2 f (p.1 : Set E₁) (p.2 : Set E₂)) := by
  refine measurable_fell_iff_inter_nonempty.2 fun U hU ↦ ?_
  obtain ⟨B₁, hB₁c, -, hB₁⟩ := exists_countable_basis E₁
  obtain ⟨B₂, hB₂c, -, hB₂⟩ := exists_countable_basis E₂
  have : {p : Closeds E₁ × Closeds E₂ |
      ((Closeds.closure (image2 f (p.1 : Set E₁) (p.2 : Set E₂)) : Set E₃) ∩ U).Nonempty} =
      ⋃ V ∈ B₁, ⋃ W ∈ B₂, ⋃ (_ : image2 f V W ⊆ U),
        {F : Closeds E₁ | ((F : Set E₁) ∩ V).Nonempty} ×ˢ
          {G : Closeds E₂ | ((G : Set E₂) ∩ W).Nonempty} := by
    ext ⟨F, G⟩
    simp only [mem_ofPred_eq, Closeds.coe_closure, closure_inter_open_nonempty_iff hU,
      mem_iUnion, mem_prod, exists_prop]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hxy⟩
      obtain ⟨V', W', hV', hW', hxV', hyW', hVW⟩ :=
        isOpen_prod_iff.1 (hU.preimage hf) x y hxy
      obtain ⟨V, hV, hxV, hVV'⟩ := hB₁.isOpen_iff.1 hV' x hxV'
      obtain ⟨W, hW, hyW, hWW'⟩ := hB₂.isOpen_iff.1 hW' y hyW'
      refine ⟨V, hV, W, hW, ?_, ⟨x, hx, hxV⟩, ⟨y, hy, hyW⟩⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hVW (mk_mem_prod (hVV' ha) (hWW' hb))
    · rintro ⟨V, -, W, -, hVW, ⟨x, hx, hxV⟩, ⟨y, hy, hyW⟩⟩
      exact ⟨f x y, mem_image2_of_mem hx hy, hVW (mem_image2_of_mem hxV hyW)⟩
  rw [this]
  exact .biUnion hB₁c fun V hV ↦ .biUnion hB₂c fun W hW ↦ .iUnion fun _ ↦
    (measurableSet_fell_setOf_inter_nonempty (hB₁.isOpen hV)).prod
      (measurableSet_fell_setOf_inter_nonempty (hB₂.isOpen hW))

end Image

section Add

variable {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- **The closure of a sum of closed sets** is a measurable operation on pairs of closed sets. -/
theorem measurable_fell_closure_add [Add E] [ContinuousAdd E] :
    Measurable fun p : Closeds E × Closeds E ↦ Closeds.closure ((p.1 : Set E) + (p.2 : Set E)) := by
  simpa only [image2_add] using measurable_fell_closure_image2 (f := fun x y : E ↦ x + y)
    continuous_add

/-- **The closure of a translate by a fixed set** is a measurable operation on closed sets: for a
fixed set `K`, `F + K` hits an open set `U` exactly when `F` hits the open set
`⋃_{k ∈ K} (U - k)`. -/
theorem measurable_fell_closure_add_const [Add E] [ContinuousAdd E] (K : Set E) :
    Measurable fun F : Closeds E ↦ Closeds.closure ((F : Set E) + K) := by
  refine measurable_fell_iff_inter_nonempty.2 fun U hU ↦ ?_
  have : {F : Closeds E | ((Closeds.closure ((F : Set E) + K) : Set E) ∩ U).Nonempty} =
      {F : Closeds E | ((F : Set E) ∩ ⋃ k ∈ K, (· + k) ⁻¹' U).Nonempty} := by
    ext F
    simp only [mem_ofPred_eq, Closeds.coe_closure, closure_inter_open_nonempty_iff hU]
    constructor
    · rintro ⟨_, ⟨x, hx, k, hk, rfl⟩, h⟩
      exact ⟨x, hx, mem_biUnion hk h⟩
    · rintro ⟨x, hx, hV⟩
      obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 hV
      exact ⟨x + k, add_mem_add hx hk, h⟩
  rw [this]
  exact measurableSet_fell_setOf_inter_nonempty
    (isOpen_biUnion fun k _ ↦ hU.preimage (continuous_id.add continuous_const))

end Add

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- A point of the convex hull of `s` in an open set `U` is a convex combination `∑ wᵢ yᵢ` of
points of `s`, and every combination with weights in a basic open neighbourhood `W` of `w` and
points in members `Vᵢ ∋ yᵢ` of a family `B'` of open sets, which contains `univ` and a basis, lies
in `U`. -/
private theorem exists_basic_of_mem_convexHull_inter {B' : Set (Set E)} (hB' : univ ∈ B')
    (hB : ∀ x, ∀ O, IsOpen O → x ∈ O → ∃ V ∈ B', x ∈ V ∧ V ⊆ O) {s U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ convexHull ℝ s) (hxU : x ∈ U) :
    ∃ n : ℕ, ∃ W ∈ countableBasis (Fin n → ℝ), ∃ V : Fin n → Set E, (∀ i, V i ∈ B') ∧
      (W ∩ {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}).Nonempty ∧
      (∀ w ∈ W, ∀ y : Fin n → E, (∀ i, y i ∈ V i) → ∑ i, w i • y i ∈ U) ∧
      ∀ i, (s ∩ V i).Nonempty := by
  classical
  obtain ⟨ι, _, w₀, z₀, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  set e := Fintype.equivFin ι
  set w : Fin (Fintype.card ι) → ℝ := w₀ ∘ e.symm
  set z : Fin (Fintype.card ι) → E := z₀ ∘ e.symm
  have hsum : ∑ i, w i • z i = ∑ j, w₀ j • z₀ j := e.symm.sum_comp fun j ↦ w₀ j • z₀ j
  have hO : IsOpen {p : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card ι) → E) |
      ∑ i, p.1 i • p.2 i ∈ U} :=
    hU.preimage (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  obtain ⟨W₀, Y, hW₀, hY, hwW₀, hzY, hWY⟩ :=
    isOpen_prod_iff.1 hO w z (by simpa only [mem_ofPred_eq, hsum] using hxU)
  obtain ⟨W, hW, hwW, hWW₀⟩ := (isBasis_countableBasis _).isOpen_iff.1 hW₀ w hwW₀
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hY z hzY
  have hV (i : Fin (Fintype.card ι)) : ∃ V ∈ B', z i ∈ V ∧ (i ∈ I → V ⊆ u i) := by
    by_cases hi : i ∈ I
    · obtain ⟨V, hV, hzV, hVu⟩ := hB (z i) (u i) (hu i hi).1 (hu i hi).2
      exact ⟨V, hV, hzV, fun _ ↦ hVu⟩
    · exact ⟨univ, hB', mem_univ _, fun h ↦ (hi h).elim⟩
  choose V hVB hzV hVu using hV
  refine ⟨Fintype.card ι, W, hW, V, hVB, ⟨w, hwW, fun i ↦ hw₀ _, ?_⟩, fun w' hw' y hy ↦
    hWY (mk_mem_prod (hWW₀ hw') (hIu fun i hi ↦ hVu i hi (hy i))), fun i ↦ ⟨z i, hz _, hzV i⟩⟩
  rw [← hw₁]
  exact e.symm.sum_comp w₀

variable [LocallyCompactSpace E] [SecondCountableTopology E]

/-- **The closed convex hull** is a measurable operation on closed sets. -/
theorem measurable_fell_closure_convexHull :
    Measurable fun F : Closeds E ↦ Closeds.closure (convexHull ℝ (F : Set E)) := by
  refine measurable_fell_iff_inter_nonempty.2 fun U hU ↦ ?_
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis E
  set B' : Set (Set E) := insert univ B
  have hB'o (V : Set E) (hV : V ∈ B') : IsOpen V := by
    rcases hV with rfl | hV
    exacts [isOpen_univ, hB.isOpen hV]
  have := (hBc.insert univ).to_subtype
  have : {F : Closeds E | ((Closeds.closure (convexHull ℝ (F : Set E)) : Set E) ∩ U).Nonempty} =
      ⋃ n : ℕ, ⋃ W ∈ countableBasis (Fin n → ℝ), ⋃ V : Fin n → B',
        ⋃ (_ : (W ∩ {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}).Nonempty ∧
          ∀ w ∈ W, ∀ y : Fin n → E, (∀ i, y i ∈ (V i : Set E)) → ∑ i, w i • y i ∈ U),
            ⋂ i, {F : Closeds E | ((F : Set E) ∩ V i).Nonempty} := by
    ext F
    simp only [mem_ofPred_eq, Closeds.coe_closure, closure_inter_open_nonempty_iff hU,
      mem_iUnion, mem_iInter, exists_prop]
    constructor
    · rintro ⟨x, hx, hxU⟩
      obtain ⟨n, W, hW, V, hVB, hsimp, hgood, hhit⟩ := exists_basic_of_mem_convexHull_inter
        (mem_insert _ _) (fun x O hO hxO ↦ (hB.isOpen_iff.1 hO x hxO).imp fun V hV ↦
          ⟨mem_insert_of_mem _ hV.1, hV.2⟩) hU hx hxU
      exact ⟨n, W, hW, fun i ↦ ⟨V i, hVB i⟩, ⟨hsimp, hgood⟩, hhit⟩
    · rintro ⟨n, W, -, V, ⟨⟨w, hwW, hw₀, hw₁⟩, hgood⟩, hhit⟩
      choose y hyF hyV using hhit
      exact ⟨_, mem_convexHull_of_exists_fintype w y hw₀ hw₁ hyF rfl, hgood w hwW y hyV⟩
  rw [this]
  exact .iUnion fun n ↦ .biUnion (countable_countableBasis _) fun W _ ↦ .iUnion fun V ↦
    .iUnion fun _ ↦ .iInter fun i ↦ measurableSet_fell_setOf_inter_nonempty (hB'o _ (V i).property)

end Convex

/-- **Euclidean operations on random closed sets.** In a finite-dimensional real normed space,
the closures of `α F` for every real `α`, of `F + G` and of the convex hull of `F`, and the
parallel sets `F + εB` for every real `ε` (the empty set for `ε < 0`), are measurable maps of
closed sets for the Fell σ-algebra. -/
theorem measurable_euclidean_operations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (∀ α : ℝ, Measurable fun F : Closeds E ↦ Closeds.closure (α • (F : Set E))) ∧
      Measurable (fun p : Closeds E × Closeds E ↦
        Closeds.closure ((p.1 : Set E) + (p.2 : Set E))) ∧
      Measurable (fun F : Closeds E ↦ Closeds.closure (convexHull ℝ (F : Set E))) ∧
      ∀ ε : ℝ, Measurable fun F : Closeds E ↦
        Closeds.closure ((F : Set E) + Metric.closedBall (0 : E) ε) := by
  have := FiniteDimensional.proper ℝ E
  refine ⟨fun α ↦ ?_, measurable_fell_closure_add, measurable_fell_closure_convexHull,
    fun ε ↦ measurable_fell_closure_add_const _⟩
  simpa only [image_smul] using measurable_fell_closure_image (continuous_const_smul α)

end TauCeti
