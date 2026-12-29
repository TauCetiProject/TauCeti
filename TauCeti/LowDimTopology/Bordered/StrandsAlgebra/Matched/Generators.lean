/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.AddHorizontal
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Matched.Basic
import Mathlib.Algebra.Algebra.Operations
import TauCeti.Data.Finset.Image
import TauCeti.Data.Set.Function

/-!
# The generators `a(ρ, h)` of the matched subalgebra

This file develops the explicit spanning description of the matched subalgebra
`TauCeti.StrandsAlgebra.matchedSubalgebra R M`
(`TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Matched.Basic`) in terms of the generators
`a(ρ, h)` of Lipshitz, Ozsváth and Thurston.

A generator `a(ρ, h)` (`TauCeti.StrandsAlgebra.horizontalCompletion`) is obtained from a diagram
`ρ` without horizontal strands and a set `h` of pairs by summing over all ways of adding one
horizontal strand at a point of each pair in `h`. The product of two generators is again a
generator or zero (`TauCeti.StrandsAlgebra.horizontalCompletion_mul_horizontalCompletion`), so
their span `TauCeti.StrandsAlgebra.matchedAlgebra` is a non-unital subalgebra, and `∑ₛ I(s)`
(`TauCeti.StrandsAlgebra.matchedOne`) is a two-sided unit for it. A horizontal strand of the first
factor over a pair in `M(σ⁻)` must sit where a strand of `σ` starts, and one of the second factor
over a pair in `M(ρ⁺)` must sit where a strand of `ρ` ends; over a pair in `h ∩ k` both factors
have a horizontal strand at the same freely chosen point. Common horizontal strands do not affect
composability (`TauCeti.StrandDiagram.composable_addHorizontal_iff`), so the nonzero products are
indexed by the choices over `h ∩ k` and sum to a single generator.

The span of the generators is the matched subalgebra
(`TauCeti.StrandsAlgebra.matchedAlgebra_eq_matchedSubalgebra`), so the algebra of a matching is
also closed under the differential
(`TauCeti.StrandsAlgebra.differential_mem_matchedAlgebra`). The summands of `a(ρ, h)` are the
diagrams which, with their horizontal strands removed (`TauCeti.StrandDiagram.eraseHorizontal`),
are `ρ`, and whose horizontal strands sit at one point of each pair in `h`; moving a horizontal
strand to the other point of its pair permutes them, and any two of them are joined by a sequence
of such moves. So `a(ρ, h)` is the matched completion sum of any of its summands
(`TauCeti.StrandsAlgebra.horizontalCompletion_eq_matchedSum`) and lies in the matched subalgebra.
Conversely, a diagram with no two matched starting or end points splits into a generator
(`TauCeti.StrandsAlgebra.isMatchedGenerator_eraseHorizontal`), so the matched completion sums
spanning the matched subalgebra are generators.

## Main definitions

* `TauCeti.StrandsAlgebra.IsMatchedGenerator M ρ h`: `ρ` has no horizontal strands, `M` is
  injective on its starting points and on its end points, and `h` avoids their images.
* `TauCeti.StrandsAlgebra.matchedChoices M h`: the choices of one point of each pair in `h`.
* `TauCeti.StrandsAlgebra.horizontalCompletion M ρ h`: the generator `a(ρ, h)`.
* `TauCeti.StrandsAlgebra.matchedAlgebra R M`: the span of the `a(ρ, h)`, a non-unital subalgebra
  of the strands algebra.

## Main results

* `TauCeti.StrandsAlgebra.horizontalCompletion_mul_horizontalCompletion`: the product of two
  generators.
* `TauCeti.StrandsAlgebra.matchedOne_mul`, `TauCeti.StrandsAlgebra.mul_matchedOne`: `∑ₛ I(s)` is
  a two-sided unit for `matchedAlgebra R M`.
* `TauCeti.StrandsAlgebra.repr_horizontalCompletion_apply`: the coefficients of `a(ρ, h)`, so
  that `a(ρ, h) ≠ 0` over a nontrivial semiring when `h` consists of pairs of the matching
  (`TauCeti.StrandsAlgebra.horizontalCompletion_ne_zero`).
* `TauCeti.StrandsAlgebra.horizontalCompletion_eq_matchedSum`: `a(ρ, h)` is the matched
  completion sum of any of its summands.
* `TauCeti.StrandsAlgebra.matchedAlgebra_eq_matchedSubalgebra`: the span of the generators
  `a(ρ, h)` is the matched subalgebra.
* `TauCeti.StrandsAlgebra.differential_mem_matchedAlgebra`: the algebra of a matching is closed
  under the differential.
* `TauCeti.StrandsAlgebra.repr_matchedIdem_apply_idOn`: the coefficient of `I(s)` at the identity
  diagram of a set of points over `s` is `1`.
* `TauCeti.StrandsAlgebra.repr_apply_idOn_eq`: an element of the matched subalgebra takes the same
  value at the identity diagrams of any two sets of points over the same pairs.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.2 (pointed
  matched circles, the idempotents `I(s)`, the elements `a(ρ)` and the algebra `A(Z)`).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace StrandDiagram

variable {α : Type*} [LinearOrder α] [Fintype α] {a b : α}

/-- Moving the horizontal strand of `ρ.addHorizontal U` at a point `a ∈ U` to a point `b ∉ U`
gives `ρ` with horizontal strands added along `U` with `a` replaced by `b`, provided no strand of
`ρ` starts or ends at `a` or at `b`. -/
theorem swapHorizontal_addHorizontal {ρ : StrandDiagram α} {U : Finset α} (ha : a ∈ U) (hb : b ∉ U)
    (has : a ∉ ρ.source) (hat : a ∉ ρ.target) (hbs : b ∉ ρ.source) (hbt : b ∉ ρ.target) :
    (ρ.addHorizontal U).swapHorizontal a b = ρ.addHorizontal (insert b (U.erase a)) := by
  have hρ {i j : α} (hij : j ∈ ρ i) : i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
    have hi := mem_source.2 ⟨j, hij⟩
    have hj := mem_target.2 ⟨i, hij⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    exacts [has hi, hbs hi, hat hj, hbt hj]
  have hcan : (ρ.addHorizontal U).CanMoveHorizontal a b := by
    refine canMoveHorizontal_iff.2 ⟨addHorizontal_apply_of_mem ρ ha, fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨j, hj⟩ := mem_source.1 h
      rcases mem_addHorizontal.1 hj with ⟨hbU, -⟩ | ⟨-, -, hbj⟩
      exacts [hb hbU, (hρ hbj).2.1 rfl]
    · obtain ⟨i, hi⟩ := mem_target.1 h
      rcases mem_addHorizontal.1 hi with ⟨hiU, rfl⟩ | ⟨-, -, hib⟩
      exacts [hb hiU, (hρ hib).2.2.2 rfl]
  ext x y
  simp only [← Option.mem_def, mem_swapHorizontal hcan, mem_addHorizontal, Finset.mem_insert,
    Finset.mem_erase]
  have := @hρ x y
  grind

end StrandDiagram

namespace StrandsAlgebra

open StrandDiagram

variable {R α β : Type*} [CommSemiring R] [LinearOrder α] [Fintype α]

/-! ### The generators `a(ρ, h)` and their products -/

section Generators

variable [DecidableEq β] (M : α → β)

/-- The pair `(ρ, h)` indexes a generator of the algebra of the matching `M`: `ρ` has no
horizontal strands, `M` is injective on its starting points and on its end points, and the set `h`
of pairs along which horizontal strands are added avoids the pairs of those points. -/
structure IsMatchedGenerator (ρ : StrandDiagram α) (h : Finset β) : Prop where
  notMem_self : ∀ i, i ∉ ρ i
  injOn_source : Set.InjOn M ρ.source
  injOn_target : Set.InjOn M ρ.target
  disjoint_source : Disjoint (ρ.source.image M) h
  disjoint_target : Disjoint (ρ.target.image M) h

/-- The choices of one point of each pair in `h`: the finite sets `U` with `M(U) = h` and `#U = #h`,
so that `M` is injective on `U` (`mem_matchedChoices`). -/
def matchedChoices (h : Finset β) : Finset (Finset α) :=
  {U | U.image M = h ∧ #U = #h}

variable {M}

omit [LinearOrder α] in
@[simp]
theorem mem_matchedChoices {h : Finset β} {U : Finset α} :
    U ∈ matchedChoices M h ↔ U.image M = h ∧ Set.InjOn M U := by
  simp only [matchedChoices, mem_filter, mem_univ, true_and]
  refine and_congr_right fun hU ↦ ?_
  rw [← card_image_iff, hU, eq_comm]

omit [LinearOrder α] in
/-- There is a choice of one point of each pair in `h` exactly when `h` consists of pairs of
`M`. -/
@[simp]
theorem matchedChoices_nonempty_iff {h : Finset β} :
    (matchedChoices M h).Nonempty ↔ h ⊆ univ.image M := by
  refine ⟨fun ⟨U, hU⟩ ↦ (mem_matchedChoices.1 hU).1 ▸ image_subset_image (subset_univ U),
    fun hh ↦ ?_⟩
  classical
  obtain ⟨u, -, hu, hus⟩ :=
    exists_subset_injOn_image_eq_of_surjOn Set.univ h fun b hb ↦ by simpa using hh hb
  exact ⟨u, mem_matchedChoices.2 ⟨hus, hu⟩⟩

variable (M) in
/-- The element `a(ρ, h)` of the algebra of the matching `M`: the sum of the diagrams obtained from
`ρ` by adding a horizontal strand at one point of each pair in `h`, over all such choices `U`. When
`IsMatchedGenerator M ρ h` holds, each summand is `ρ` together with these horizontal strands; for
other inputs, the strands of `ρ` starting or ending at a chosen point are dropped. -/
def horizontalCompletion (ρ : StrandDiagram α) (h : Finset β) : StrandsAlgebra R α :=
  ∑ U ∈ matchedChoices M h, of (ρ.addHorizontal U)

theorem horizontalCompletion_def (ρ : StrandDiagram α) (h : Finset β) :
    (horizontalCompletion M ρ h : StrandsAlgebra R α) =
      ∑ U ∈ matchedChoices M h, of (ρ.addHorizontal U) :=
  (rfl)

/-- With no pairs to add horizontal strands along, `a(ρ, ∅)` is the diagram `ρ` itself. -/
@[simp]
theorem horizontalCompletion_empty (ρ : StrandDiagram α) :
    (horizontalCompletion M ρ ∅ : StrandsAlgebra R α) = of ρ := by
  simp [horizontalCompletion_def, matchedChoices, image_eq_empty, filter_eq']

/-- `a(ρ, h)` is zero unless `h` consists of pairs of `M`. -/
theorem horizontalCompletion_eq_zero_of_not_subset (ρ : StrandDiagram α) {h : Finset β}
    (hh : ¬h ⊆ univ.image M) : (horizontalCompletion M ρ h : StrandsAlgebra R α) = 0 :=
  (horizontalCompletion_def ρ h).trans <| sum_eq_zero fun U hU ↦
    absurd ((mem_matchedChoices.1 hU).1 ▸ image_subset_image (subset_univ U)) hh

namespace IsMatchedGenerator

variable {ρ : StrandDiagram α} {h : Finset β}

/-- Horizontal strands over the pairs of `h` avoid the starting points of `ρ`. -/
theorem disjoint_source_of_image_subset (hρ : IsMatchedGenerator M ρ h) {U : Finset α}
    (hU : U.image M ⊆ h) : Disjoint ρ.source U :=
  (disjoint_of_subset_right hU hρ.disjoint_source).of_image_finset

/-- Horizontal strands over the pairs of `h` avoid the end points of `ρ`. -/
theorem disjoint_target_of_image_subset (hρ : IsMatchedGenerator M ρ h) {U : Finset α}
    (hU : U.image M ⊆ h) : Disjoint ρ.target U :=
  (disjoint_of_subset_right hU hρ.disjoint_target).of_image_finset

/-- A pair `(ρ, ∅)` indexing a generator stays one when horizontal strands are added along pairs
avoiding the ends of the chords. -/
theorem of_disjoint (hρ : IsMatchedGenerator M ρ ∅)
    (hh : Disjoint (ρ.source.image M ∪ ρ.target.image M) h) : IsMatchedGenerator M ρ h where
  notMem_self := hρ.notMem_self
  injOn_source := hρ.injOn_source
  injOn_target := hρ.injOn_target
  disjoint_source := (disjoint_union_left.1 hh).1
  disjoint_target := (disjoint_union_left.1 hh).2

end IsMatchedGenerator

/-- For a set of Reeb chords without horizontal strands, `(ρ, ∅)` indexes a generator exactly when
no two chords start, or end, at matched points. -/
theorem isMatchedGenerator_empty_iff {ρ : StrandDiagram α} (hρ : ∀ i, i ∉ ρ i) :
    IsMatchedGenerator M ρ ∅ ↔ Set.InjOn M ρ.source ∧ Set.InjOn M ρ.target :=
  ⟨fun h ↦ ⟨h.injOn_source, h.injOn_target⟩, fun h ↦
    ⟨hρ, h.1, h.2, disjoint_empty_right _, disjoint_empty_right _⟩⟩

section Product

variable {ρ σ : StrandDiagram α} {h k : Finset β}

/-- The composable pairs of summands of `a(ρ, h)` and `a(σ, k)`: the horizontal strands of the
first factor over the starting pairs of `σ` sit at the starting points of `σ`, those of the second
factor over the end pairs of `ρ` sit at the end points of `ρ`, and all other horizontal strands
are common to both factors, over the pairs of `h ∩ k`. -/
private theorem eq_union_inter_of_composable (hρ : IsMatchedGenerator M ρ h)
    (hσ : IsMatchedGenerator M σ k) {U V : Finset α} (hU : U.image M = h) (hV : V.image M = k)
    (hUV : (ρ.addHorizontal U).Composable (σ.addHorizontal V)) :
    ρ.target.image M ∪ h = σ.source.image M ∪ k ∧ U = {i ∈ σ.source | M i ∈ h} ∪ U ∩ V ∧
      V = {i ∈ ρ.target | M i ∈ k} ∪ U ∩ V ∧ (U ∩ V).image M = h ∩ k := by
  have hX : ρ.target ∪ U = σ.source ∪ V := by
    rw [← StrandDiagram.target_addHorizontal (hρ.disjoint_source_of_image_subset hU.le),
      ← StrandDiagram.source_addHorizontal (hσ.disjoint_target_of_image_subset hV.le)]
    exact hUV.target_eq
  have hmem (x : α) : x ∈ ρ.target ∨ x ∈ U ↔ x ∈ σ.source ∨ x ∈ V := by
    simpa using congrArg (x ∈ ·) hX
  have hUh (x : α) (hx : x ∈ U) : M x ∈ h := hU ▸ mem_image_of_mem M hx
  have hVk (x : α) (hx : x ∈ V) : M x ∈ k := hV ▸ mem_image_of_mem M hx
  have hTh (x : α) (hx : x ∈ ρ.target) : M x ∉ h :=
    disjoint_left.1 hρ.disjoint_target (mem_image_of_mem M hx)
  have hSk (x : α) (hx : x ∈ σ.source) : M x ∉ k :=
    disjoint_left.1 hσ.disjoint_source (mem_image_of_mem M hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hU, ← hV, ← image_union, ← image_union, hX]
  · ext x
    simp only [mem_union, mem_filter, mem_inter]
    grind
  · ext x
    simp only [mem_union, mem_filter, mem_inter]
    grind
  · ext m
    simp only [mem_image, mem_inter]
    constructor
    · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
      exact ⟨hUh x hxU, hVk x hxV⟩
    · rintro ⟨hmh, hmk⟩
      obtain ⟨x, hxU, rfl⟩ := mem_image.1 (hU ▸ hmh)
      refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
      exact ((hmem x).1 (Or.inr hxU)).resolve_left fun hxS ↦ hSk x hxS hmk

/-- The horizontal strands of `a(ρ, h)` forced at the points of `A` over `h` avoid the end points
of `ρ`, so they add to its starting points. -/
private theorem source_addHorizontal_filter (hρ : IsMatchedGenerator M ρ h) (A : Finset α) :
    (ρ.addHorizontal {i ∈ A | M i ∈ h}).source = ρ.source ∪ {i ∈ A | M i ∈ h} :=
  StrandDiagram.source_addHorizontal
    (hρ.disjoint_target_of_image_subset (image_filter_mem_subset _ _ _))

/-- The horizontal strands of `a(ρ, h)` forced at the points of `A` over `h` avoid the starting
points of `ρ`, so they add to its end points. -/
private theorem target_addHorizontal_filter (hρ : IsMatchedGenerator M ρ h) (A : Finset α) :
    (ρ.addHorizontal {i ∈ A | M i ∈ h}).target = ρ.target ∪ {i ∈ A | M i ∈ h} :=
  StrandDiagram.target_addHorizontal
    (hρ.disjoint_source_of_image_subset (image_filter_mem_subset _ _ _))

/-- Adding common horizontal strands over `h ∩ k` to the forced parts of two summands does not
change their composability, and commutes with their product. -/
private theorem composable_and_trans_of_image_subset_inter (hρ : IsMatchedGenerator M ρ h)
    (hσ : IsMatchedGenerator M σ k) {W : Finset α} (hW : W.image M ⊆ h ∩ k) :
    ((ρ.addHorizontal ({i ∈ σ.source | M i ∈ h} ∪ W)).Composable
        (σ.addHorizontal ({i ∈ ρ.target | M i ∈ k} ∪ W)) ↔
      (ρ.addHorizontal {i ∈ σ.source | M i ∈ h}).Composable
        (σ.addHorizontal {i ∈ ρ.target | M i ∈ k})) ∧
    (ρ.addHorizontal ({i ∈ σ.source | M i ∈ h} ∪ W)).trans
        (σ.addHorizontal ({i ∈ ρ.target | M i ∈ k} ∪ W)) =
      ((ρ.addHorizontal {i ∈ σ.source | M i ∈ h}).trans
        (σ.addHorizontal {i ∈ ρ.target | M i ∈ k})).addHorizontal W := by
  set Uf := {i ∈ σ.source | M i ∈ h}
  set Vf := {i ∈ ρ.target | M i ∈ k}
  have hWh : W.image M ⊆ h := hW.trans inter_subset_left
  have hWk : W.image M ⊆ k := hW.trans inter_subset_right
  -- The forced horizontal strands lie over pairs used by the other factor.
  have hUfW : Disjoint Uf W :=
    (disjoint_of_disjoint_image_of_image_subset hσ.disjoint_source hWk).mono_left
      (filter_subset _ _)
  have hVfW : Disjoint Vf W :=
    (disjoint_of_disjoint_image_of_image_subset hρ.disjoint_target hWh).mono_left
      (filter_subset _ _)
  have h₁s : Disjoint (ρ.addHorizontal Uf).source W := by
    rw [source_addHorizontal_filter hρ]
    exact disjoint_union_left.2 ⟨hρ.disjoint_source_of_image_subset hWh, hUfW⟩
  have h₁t : Disjoint (ρ.addHorizontal Uf).target W := by
    rw [target_addHorizontal_filter hρ]
    exact disjoint_union_left.2 ⟨hρ.disjoint_target_of_image_subset hWh, hUfW⟩
  have h₂s : Disjoint (σ.addHorizontal Vf).source W := by
    rw [source_addHorizontal_filter hσ]
    exact disjoint_union_left.2 ⟨hσ.disjoint_source_of_image_subset hWk, hVfW⟩
  have h₂t : Disjoint (σ.addHorizontal Vf).target W := by
    rw [target_addHorizontal_filter hσ]
    exact disjoint_union_left.2 ⟨hσ.disjoint_target_of_image_subset hWk, hVfW⟩
  rw [← StrandDiagram.addHorizontal_addHorizontal, ← StrandDiagram.addHorizontal_addHorizontal]
  refine ⟨StrandDiagram.composable_addHorizontal_iff h₁s h₁t h₂s h₂t, ?_⟩
  exact StrandDiagram.addHorizontal_trans_addHorizontal fun _ _ ↦
    StrandDiagram.notMem_of_mem_of_disjoint_target h₁t

/-- If every pair of `h` outside `k` is a pair of a point of `A`, the points of `A` over `h`
together with a choice over `h ∩ k` form a choice over `h`. Here `A` is the set of starting points
of the second factor, or that of end points of the first. -/
private theorem filter_union_mem_matchedChoices {A W : Finset α} {h k : Finset β}
    (hA : Set.InjOn M A) (hAk : Disjoint (A.image M) k) (hh : h ⊆ A.image M ∪ k)
    (hW : W ∈ matchedChoices M (h ∩ k)) : {i ∈ A | M i ∈ h} ∪ W ∈ matchedChoices M h := by
  obtain ⟨hWim, hWi⟩ := mem_matchedChoices.1 hW
  refine mem_matchedChoices.2 ⟨image_filter_mem_union_eq hh hWim, ?_⟩
  rw [coe_union]
  refine (hA.mono (coe_subset.2 (filter_subset _ _))).union_of_disjoint_image hWi ?_
  simpa only [coe_image] using disjoint_coe.2 (disjoint_of_subset_left
    (image_subset_image (filter_subset _ _))
    (disjoint_of_subset_right (hWim.le.trans inter_subset_right) hAk))

/-- Under the pair condition `M(ρ⁺) ∪ h = M(σ⁻) ∪ k`, the pairs of choices over `h` and over `k`
whose summands have a nonzero product are the images of the choices `W` over `h ∩ k` under
`W ↦ (U₀ ∪ W, V₀ ∪ W)`, so the expanded product `a(ρ, h) a(σ, k)` is a sum over `h ∩ k`. -/
private theorem sum_mul_eq_sum_matchedChoices_inter (hρ : IsMatchedGenerator M ρ h)
    (hσ : IsMatchedGenerator M σ k) (hC : ρ.target.image M ∪ h = σ.source.image M ∪ k) :
    ∑ p ∈ matchedChoices M h ×ˢ matchedChoices M k,
        (of (ρ.addHorizontal p.1) * of (σ.addHorizontal p.2) : StrandsAlgebra R α) =
      ∑ W ∈ matchedChoices M (h ∩ k), of (ρ.addHorizontal ({i ∈ σ.source | M i ∈ h} ∪ W)) *
        of (σ.addHorizontal ({i ∈ ρ.target | M i ∈ k} ∪ W)) := by
  set Uf := {i ∈ σ.source | M i ∈ h}
  set Vf := {i ∈ ρ.target | M i ∈ k}
  set g : Finset α → Finset α × Finset α := fun W ↦ (Uf ∪ W, Vf ∪ W)
  have hUfk : Disjoint (Uf.image M) k :=
    disjoint_of_subset_left (image_subset_image (filter_subset _ _)) hσ.disjoint_source
  -- A choice `W` over `h ∩ k` is recovered from `Uf ∪ W`, as the points over `k`.
  have hrec {W : Finset α} (hW : W ∈ matchedChoices M (h ∩ k)) :
      {x ∈ Uf ∪ W | M x ∈ k} = W := by
    rw [filter_union, filter_false_of_mem fun x hx ↦
        disjoint_left.1 hUfk (mem_image_of_mem M hx),
      filter_true_of_mem fun x hx ↦
        (mem_matchedChoices.1 hW).1.le.trans inter_subset_right (mem_image_of_mem M hx),
      empty_union]
  have hg : Set.InjOn g (matchedChoices M (h ∩ k)) := fun W hW W' hW' hWW' ↦ by
    have hfst : Uf ∪ W = Uf ∪ W' := congrArg Prod.fst hWW'
    rw [← hrec hW, ← hrec hW', hfst]
  refine ((sum_subset ?_ ?_).symm.trans (sum_image hg)).trans (sum_congr rfl fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hp
    exact mem_product.2 ⟨filter_union_mem_matchedChoices hσ.injOn_source hσ.disjoint_source
      (subset_union_right.trans hC.le) hW, filter_union_mem_matchedChoices hρ.injOn_target
      hρ.disjoint_target (subset_union_right.trans hC.ge) (inter_comm h k ▸ hW)⟩
  · intro p hp hpg
    obtain ⟨hU, hV⟩ := mem_product.1 hp
    refine of_mul_of_of_not_composable fun hUV ↦ hpg (mem_image.2 ⟨p.1 ∩ p.2, ?_⟩)
    obtain ⟨-, h₁, h₂, h₃⟩ := eq_union_inter_of_composable hρ hσ (mem_matchedChoices.1 hU).1
      (mem_matchedChoices.1 hV).1 hUV
    exact ⟨mem_matchedChoices.2 ⟨h₃, (mem_matchedChoices.1 hU).2.mono
      (coe_subset.2 inter_subset_left)⟩, Prod.ext h₁.symm h₂.symm⟩

/-- **The product of two generators of the algebra of a matching.** Let `U₀` be the starting
points of `σ` over the pairs of `h` and `V₀` the end points of `ρ` over the pairs of `k`. The
product `a(ρ, h) a(σ, k)` is zero unless the pairs at the right of the first factor are those at
the left of the second, `M(ρ⁺) ∪ h = M(σ⁻) ∪ k`, and `ρ` with horizontal strands at `U₀` is
composable with `σ` with horizontal strands at `V₀`; then it is the generator of their
composite and of the common pairs `h ∩ k`. -/
theorem horizontalCompletion_mul_horizontalCompletion (hρ : IsMatchedGenerator M ρ h)
    (hσ : IsMatchedGenerator M σ k) :
    (horizontalCompletion M ρ h * horizontalCompletion M σ k : StrandsAlgebra R α) =
      if ρ.target.image M ∪ h = σ.source.image M ∪ k ∧
          (ρ.addHorizontal {i ∈ σ.source | M i ∈ h}).Composable
            (σ.addHorizontal {i ∈ ρ.target | M i ∈ k}) then
        horizontalCompletion M ((ρ.addHorizontal {i ∈ σ.source | M i ∈ h}).trans
          (σ.addHorizontal {i ∈ ρ.target | M i ∈ k})) (h ∩ k)
      else 0 := by
  -- Expand the product as a sum over pairs `(U, V)` of choices over `h` and over `k`.
  have hLHS : (horizontalCompletion M ρ h * horizontalCompletion M σ k : StrandsAlgebra R α) =
      ∑ p ∈ matchedChoices M h ×ˢ matchedChoices M k,
        of (ρ.addHorizontal p.1) * of (σ.addHorizontal p.2) := by
    rw [horizontalCompletion_def, horizontalCompletion_def, sum_mul_sum, sum_product]
  rw [hLHS]
  split_ifs with hC
  · rw [sum_mul_eq_sum_matchedChoices_inter hρ hσ hC.1, horizontalCompletion_def]
    refine sum_congr rfl fun W hW ↦ ?_
    obtain ⟨hcomp, htrans⟩ :=
      composable_and_trans_of_image_subset_inter hρ hσ (mem_matchedChoices.1 hW).1.le
    rw [of_mul_of_of_composable (hcomp.2 hC.2), htrans]
  · -- A nonzero summand has the shape described by `eq_union_inter_of_composable`.
    refine sum_eq_zero fun p hp ↦ of_mul_of_of_not_composable fun hUV ↦ hC ?_
    obtain ⟨hU, hV⟩ := mem_product.1 hp
    obtain ⟨hC', h₁, h₂, h₃⟩ := eq_union_inter_of_composable hρ hσ (mem_matchedChoices.1 hU).1
      (mem_matchedChoices.1 hV).1 hUV
    refine ⟨hC', ?_⟩
    have := (composable_and_trans_of_image_subset_inter hρ hσ h₃.le).1
    rw [← h₁, ← h₂] at this
    exact this.1 hUV

/-- The composite in `horizontalCompletion_mul_horizontalCompletion`, together with the common
pairs `h ∩ k`, again indexes a generator. -/
theorem IsMatchedGenerator.trans (hρ : IsMatchedGenerator M ρ h) (hσ : IsMatchedGenerator M σ k)
    (hτ : (ρ.addHorizontal {i ∈ σ.source | M i ∈ h}).Composable
      (σ.addHorizontal {i ∈ ρ.target | M i ∈ k})) :
    IsMatchedGenerator M ((ρ.addHorizontal {i ∈ σ.source | M i ∈ h}).trans
      (σ.addHorizontal {i ∈ ρ.target | M i ∈ k})) (h ∩ k) := by
  set Uf := {i ∈ σ.source | M i ∈ h}
  set Vf := {i ∈ ρ.target | M i ∈ k}
  have hUf : Uf.image M ⊆ h := image_filter_mem_subset _ _ _
  have hVf : Vf.image M ⊆ k := image_filter_mem_subset _ _ _
  have hUfS : Uf.image M ⊆ σ.source.image M := image_subset_image (filter_subset _ _)
  have hVfT : Vf.image M ⊆ ρ.target.image M := image_subset_image (filter_subset _ _)
  have hsource : ((ρ.addHorizontal Uf).trans (σ.addHorizontal Vf)).source = ρ.source ∪ Uf := by
    rw [StrandDiagram.source_trans_of_target_eq hτ.target_eq, source_addHorizontal_filter hρ]
  have htarget : ((ρ.addHorizontal Uf).trans (σ.addHorizontal Vf)).target = σ.target ∪ Vf := by
    rw [StrandDiagram.target_trans_of_target_eq hτ.target_eq, target_addHorizontal_filter hσ]
  -- Pairs over `h` avoid the end points of `ρ`, so no point carries forced strands of both kinds.
  have hUfVf : Disjoint Uf Vf :=
    ((disjoint_of_disjoint_image_of_image_subset hρ.disjoint_target hUf).mono_left
      (filter_subset _ _)).symm
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hij, hji⟩ := StrandDiagram.mem_trans.1 hi
    obtain rfl : j = i := le_antisymm ((σ.addHorizontal Vf).le_of_mem hji)
      ((ρ.addHorizontal Uf).le_of_mem hij)
    exact disjoint_left.1 hUfVf ((StrandDiagram.mem_addHorizontal_self hρ.notMem_self).1 hij)
      ((StrandDiagram.mem_addHorizontal_self hσ.notMem_self).1 hji)
  · rw [hsource, coe_union]
    refine hρ.injOn_source.union_of_disjoint_image
      (hσ.injOn_source.mono (coe_subset.2 (filter_subset _ _))) ?_
    simpa only [coe_image] using disjoint_coe.2 (disjoint_of_subset_right hUf hρ.disjoint_source)
  · rw [htarget, coe_union]
    refine hσ.injOn_target.union_of_disjoint_image
      (hρ.injOn_target.mono (coe_subset.2 (filter_subset _ _))) ?_
    simpa only [coe_image] using disjoint_coe.2 (disjoint_of_subset_right hVf hσ.disjoint_target)
  · rw [hsource, image_union]
    exact disjoint_union_left.2 ⟨disjoint_of_subset_right inter_subset_left hρ.disjoint_source,
      disjoint_of_subset_left hUfS (disjoint_of_subset_right inter_subset_right
        hσ.disjoint_source)⟩
  · rw [htarget, image_union]
    exact disjoint_union_left.2 ⟨disjoint_of_subset_right inter_subset_right hσ.disjoint_target,
      disjoint_of_subset_left hVfT (disjoint_of_subset_right inter_subset_left
        hρ.disjoint_target)⟩

end Product

/-! ### The algebra of a matching -/

open scoped Pointwise in
variable (R M) in
/-- The algebra of the matching `M`, spanned by the elements `a(ρ, h)`. For the matching of a
pointed matched circle `Z` this is the span description of the algebra `A(Z)` of Lipshitz,
Ozsváth and Thurston; `matchedSubalgebra R M` is the intrinsic description, and the two agree
(`matchedAlgebra_eq_matchedSubalgebra`). It is closed under multiplication because the product of
two of its generators is again one or zero (`horizontalCompletion_mul_horizontalCompletion`), and
under the differential (`differential_mem_matchedAlgebra`). It is a
non-unital subalgebra of the strands algebra; its own unit is `matchedOne R M`. -/
def matchedAlgebra : NonUnitalSubalgebra R (StrandsAlgebra R α) :=
  (Submodule.span R {x | ∃ ρ h, IsMatchedGenerator M ρ h ∧ horizontalCompletion M ρ h = x}
    ).toNonUnitalSubalgebra fun x y hx hy ↦ by
      have hxy := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hxy
      refine Submodule.span_le.2 ?_ hxy
      rintro _ ⟨_, ⟨ρ, h, hρ, rfl⟩, _, ⟨σ, k, hσ, rfl⟩, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, horizontalCompletion_mul_horizontalCompletion hρ hσ]
      split_ifs with hC
      · exact Submodule.subset_span ⟨_, _, hρ.trans hσ hC.2, rfl⟩
      · exact zero_mem _

theorem mem_matchedAlgebra_iff {x : StrandsAlgebra R α} :
    x ∈ matchedAlgebra R M ↔
      x ∈ Submodule.span R {x | ∃ ρ h, IsMatchedGenerator M ρ h ∧ horizontalCompletion M ρ h = x} :=
  Iff.rfl

theorem horizontalCompletion_mem_matchedAlgebra {ρ : StrandDiagram α} {h : Finset β}
    (hρ : IsMatchedGenerator M ρ h) :
    (horizontalCompletion M ρ h : StrandsAlgebra R α) ∈ matchedAlgebra R M :=
  Submodule.subset_span ⟨ρ, h, hρ, rfl⟩

/-- To prove a linear property of the elements of the algebra of a matching, it suffices to prove
it for the generators `a(ρ, h)`. -/
@[elab_as_elim]
theorem matchedAlgebra_induction {p : (x : StrandsAlgebra R α) → x ∈ matchedAlgebra R M → Prop}
    (generator : ∀ ρ h (hρ : IsMatchedGenerator M ρ h),
      p (horizontalCompletion M ρ h) (horizontalCompletion_mem_matchedAlgebra hρ))
    (zero : p 0 (zero_mem _)) (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (smul : ∀ (r : R) x hx, p x hx → p (r • x) (SMulMemClass.smul_mem r hx))
    {x : StrandsAlgebra R α} (hx : x ∈ matchedAlgebra R M) : p x hx := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ, h, hρ, rfl⟩ := hx
    exact generator ρ h hρ
  | zero => exact zero
  | add x y hx hy px py => exact add x y hx hy px py
  | smul r x hx px => exact smul r x hx px

end Generators

/-! ### Idempotents and the unit -/

section Unit

variable [DecidableEq β] (M : α → β)

/-- The empty diagram, with no horizontal strands added, indexes a generator for every set of
pairs. -/
theorem isMatchedGenerator_idOn_empty (s : Finset β) :
    IsMatchedGenerator M (StrandDiagram.idOn ∅) s where
  notMem_self i := by simp
  injOn_source := by simp
  injOn_target := by simp
  disjoint_source := by simp
  disjoint_target := by simp

/-- The single strand of a chord `i < j`, with no horizontal strands added, indexes a generator. -/
theorem isMatchedGenerator_single_empty {i j : α} (h : i < j) :
    IsMatchedGenerator M (single i j h.le) ∅ :=
  ⟨fun _ hk ↦ h.ne ((mem_single.1 hk).1.symm.trans (mem_single.1 hk).2), by simp, by simp,
    disjoint_empty_right _, disjoint_empty_right _⟩

variable {M} in
/-- A chord `i ↦ j` with horizontal strands over a set `k` of pairs indexes a generator when the
pairs of its ends are not in `k`. -/
theorem isMatchedGenerator_single {i j : α} (h : i < j) {k : Finset β} (hi : M i ∉ k)
    (hj : M j ∉ k) : IsMatchedGenerator M (single i j h.le) k :=
  (isMatchedGenerator_single_empty M h).of_disjoint <| by
    simpa [source_single, target_single, disjoint_insert_left] using ⟨hi, hj⟩

variable {M} in
/-- A chord `i ↦ j` with horizontal strands over the pairs of `s` other than that of `i` indexes a
generator when the pair of `j` is not among them. -/
theorem isMatchedGenerator_single_erase {i j : α} (h : i < j) {s : Finset β}
    (hj : M j ∉ s.erase (M i)) : IsMatchedGenerator M (single i j h.le) (s.erase (M i)) :=
  isMatchedGenerator_single h (notMem_erase _ _) hj

/-- The idempotent `I(s)` is the generator `a(∅, s)`: the empty diagram with a horizontal strand
added at one point of each pair in `s`. -/
theorem matchedIdem_eq_horizontalCompletion (s : Finset β) :
    matchedIdem R M s = horizontalCompletion M (StrandDiagram.idOn ∅) s := by
  simp [matchedIdem_def, horizontalCompletion_def, matchedChoices,
    StrandDiagram.idOn_addHorizontal, idem_def]

theorem matchedIdem_mem_matchedAlgebra (s : Finset β) :
    matchedIdem R M s ∈ matchedAlgebra R M :=
  matchedIdem_eq_horizontalCompletion (R := R) M s ▸
    horizontalCompletion_mem_matchedAlgebra (isMatchedGenerator_idOn_empty M s)

variable {M} in
/-- Multiplying `a(ρ, h)` on the left by `I(s)` keeps it exactly when `s` is the set of pairs at
its left, those of the starting points of `ρ` together with `h`. -/
@[simp]
theorem matchedIdem_mul_horizontalCompletion (s : Finset β) {ρ : StrandDiagram α} {h : Finset β}
    (hρ : IsMatchedGenerator M ρ h) :
    (matchedIdem R M s * horizontalCompletion M ρ h : StrandsAlgebra R α) =
      if s = ρ.source.image M ∪ h then horizontalCompletion M ρ h else 0 := by
  rw [matchedIdem_eq_horizontalCompletion, horizontalCompletion_mul_horizontalCompletion
    (isMatchedGenerator_idOn_empty M s) hρ]
  simp only [StrandDiagram.target_idOn, image_empty, empty_union, filter_empty,
    StrandDiagram.addHorizontal_empty, StrandDiagram.idOn_addHorizontal,
    StrandDiagram.composable_idOn_left_iff]
  by_cases hs : s = ρ.source.image M ∪ h
  · subst hs
    have hfilter : {i ∈ ρ.source | M i ∈ ρ.source.image M ∪ h} = ρ.source :=
      filter_true_of_mem fun i hi ↦ mem_union_left _ (mem_image_of_mem M hi)
    simp only [hfilter, and_self, ↓reduceIte, StrandDiagram.idOn_trans_of_eq_source rfl,
      inter_eq_right.2 (subset_union_right (s₁ := ρ.source.image M))]
  · simp only [hs, false_and, ↓reduceIte]

variable {M} in
/-- Multiplying `a(ρ, h)` on the right by `I(t)` keeps it exactly when `t` is the set of pairs at
its right, those of the end points of `ρ` together with `h`. -/
@[simp]
theorem horizontalCompletion_mul_matchedIdem {ρ : StrandDiagram α} {h : Finset β}
    (hρ : IsMatchedGenerator M ρ h) (t : Finset β) :
    (horizontalCompletion M ρ h * matchedIdem R M t : StrandsAlgebra R α) =
      if ρ.target.image M ∪ h = t then horizontalCompletion M ρ h else 0 := by
  rw [matchedIdem_eq_horizontalCompletion, horizontalCompletion_mul_horizontalCompletion hρ
    (isMatchedGenerator_idOn_empty M t)]
  simp only [StrandDiagram.source_idOn, image_empty, empty_union, filter_empty,
    StrandDiagram.addHorizontal_empty, StrandDiagram.idOn_addHorizontal,
    StrandDiagram.composable_idOn_right_iff]
  by_cases ht : ρ.target.image M ∪ h = t
  · subst ht
    have hfilter : {i ∈ ρ.target | M i ∈ ρ.target.image M ∪ h} = ρ.target :=
      filter_true_of_mem fun i hi ↦ mem_union_left _ (mem_image_of_mem M hi)
    simp only [hfilter, and_self, ↓reduceIte, StrandDiagram.trans_idOn_of_target_eq rfl,
      inter_eq_left.2 (subset_union_right (s₁ := ρ.target.image M))]
  · simp only [ht, false_and, ↓reduceIte]

theorem matchedOne_mem_matchedAlgebra : matchedOne R M ∈ matchedAlgebra R M := by
  rw [matchedOne_def]
  exact sum_mem fun s _ ↦ matchedIdem_mem_matchedAlgebra M s

variable {M} in
/-- `∑ₛ I(s)` is a left unit for the algebra of a matching. -/
@[simp]
theorem matchedOne_mul {x : StrandsAlgebra R α} (hx : x ∈ matchedAlgebra R M) :
    matchedOne R M * x = x := by
  induction hx using matchedAlgebra_induction with
  | generator ρ h hρ =>
    simp only [matchedOne_def, sum_mul, matchedIdem_mul_horizontalCompletion _ hρ, sum_ite_eq',
      mem_powerset]
    split_ifs with hS
    · rfl
    · exact (horizontalCompletion_eq_zero_of_not_subset ρ fun hh ↦
        hS (union_subset (image_subset_image (subset_univ _)) hh)).symm
  | zero => exact mul_zero _
  | add x y _ _ hx hy => rw [mul_add, hx, hy]
  | smul r x _ hx => rw [mul_smul_comm, hx]

variable {M} in
/-- `∑ₛ I(s)` is a right unit for the algebra of a matching. -/
@[simp]
theorem mul_matchedOne {x : StrandsAlgebra R α} (hx : x ∈ matchedAlgebra R M) :
    x * matchedOne R M = x := by
  induction hx using matchedAlgebra_induction with
  | generator ρ h hρ =>
    simp only [matchedOne_def, mul_sum, horizontalCompletion_mul_matchedIdem hρ, sum_ite_eq,
      mem_powerset]
    split_ifs with hS
    · rfl
    · exact (horizontalCompletion_eq_zero_of_not_subset ρ fun hh ↦
        hS (union_subset (image_subset_image (subset_univ _)) hh)).symm
  | zero => exact zero_mul _
  | add x y _ _ hx hy => rw [add_mul, hx, hy]
  | smul r x _ hx => rw [smul_mul_assoc, hx]

end Unit

/-! ### The algebra of a matching is the matched subalgebra -/

section Span

variable [DecidableEq β] {M : α → β} {ρ : StrandDiagram α} {h : Finset β}

/-- Replacing a point of a choice of points over `h` by another point of the same pair gives
another choice. -/
private theorem insert_erase_mem_matchedChoices {U : Finset α} {a b : α}
    (hU : U ∈ matchedChoices M h) (ha : a ∈ U) (hb : b ∉ U) (hab : M a = M b) :
    insert b (U.erase a) ∈ matchedChoices M h := by
  simp only [matchedChoices, mem_filter, mem_univ, true_and] at hU ⊢
  refine ⟨?_, ?_⟩
  · rw [image_insert, ← hab, ← image_insert, insert_erase ha, hU.1]
  · rw [card_insert_of_notMem fun h' ↦ hb (mem_of_mem_erase h'), card_erase_of_mem ha, ← hU.2]
    have := card_pos.2 ⟨a, ha⟩
    omega

namespace IsMatchedGenerator

/-- A summand of `a(ρ, h)` is determined by its horizontal strands: it is a summand exactly when
removing its horizontal strands gives `ρ` and these strands sit at one point of each pair in
`h`. -/
theorem mem_image_addHorizontal_iff (hρ : IsMatchedGenerator M ρ h) {φ : StrandDiagram α} :
    φ ∈ (matchedChoices M h).image ρ.addHorizontal ↔
      φ.eraseHorizontal = ρ ∧ φ.horizontals ∈ matchedChoices M h := by
  constructor
  · intro hφ
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hφ
    have hUh := (mem_matchedChoices.1 hU).1.le
    rw [StrandDiagram.eraseHorizontal_addHorizontal hρ.notMem_self
      (hρ.disjoint_source_of_image_subset hUh) (hρ.disjoint_target_of_image_subset hUh),
      StrandDiagram.horizontals_addHorizontal hρ.notMem_self]
    exact ⟨rfl, hU⟩
  · rintro ⟨hφ, hH⟩
    exact mem_image.2 ⟨_, hH, hφ ▸ φ.addHorizontal_eraseHorizontal_horizontals⟩

/-- Moving a horizontal strand of a summand `ρ.addHorizontal U` of `a(ρ, h)` to the other point of
its pair gives the summand with that point in place of the first. -/
private theorem swapHorizontal_addHorizontal (hρ : IsMatchedGenerator M ρ h) {U : Finset α}
    {a b : α} (hU : U ∈ matchedChoices M h) (ha : a ∈ U) (hb : b ∉ U) (hab : M a = M b) :
    (ρ.addHorizontal U).swapHorizontal a b = ρ.addHorizontal (insert b (U.erase a)) := by
  have hah : M a ∈ h := (mem_matchedChoices.1 hU).1 ▸ mem_image_of_mem M ha
  have hs {c : α} (hc : M c ∈ h) : c ∉ ρ.source := fun hc' ↦
    disjoint_left.1 hρ.disjoint_source (mem_image_of_mem M hc') hc
  have ht {c : α} (hc : M c ∈ h) : c ∉ ρ.target := fun hc' ↦
    disjoint_left.1 hρ.disjoint_target (mem_image_of_mem M hc') hc
  exact StrandDiagram.swapHorizontal_addHorizontal ha hb (hs hah) (ht hah) (hs (hab ▸ hah))
    (ht (hab ▸ hah))

/-- Moving a horizontal strand of a summand of `a(ρ, h)` to a matched point gives a summand. -/
private theorem swapHorizontal_mem_image_addHorizontal (hρ : IsMatchedGenerator M ρ h)
    {φ : StrandDiagram α} {a b : α} (hab : M a = M b) (hφ : φ.CanMoveHorizontal a b)
    (hφρ : φ ∈ (matchedChoices M h).image ρ.addHorizontal) :
    φ.swapHorizontal a b ∈ (matchedChoices M h).image ρ.addHorizontal := by
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hφρ
  have ha : a ∈ U := (StrandDiagram.mem_addHorizontal_self hρ.notMem_self).1 hφ.mem
  have hb : b ∉ U := fun hb ↦
    hφ.notMem_source (StrandDiagram.mem_source.2 ⟨b, ρ.addHorizontal_apply_of_mem hb⟩)
  rw [hρ.swapHorizontal_addHorizontal hU ha hb hab]
  exact mem_image_of_mem _ (insert_erase_mem_matchedChoices hU ha hb hab)

/-- Moving a horizontal strand to a matched point does not change whether a diagram is a summand
of `a(ρ, h)`. -/
private theorem swapHorizontal_mem_image_addHorizontal_iff (hρ : IsMatchedGenerator M ρ h)
    {φ : StrandDiagram α} {a b : α} (hab : M a = M b) :
    φ.swapHorizontal a b ∈ (matchedChoices M h).image ρ.addHorizontal ↔
      φ ∈ (matchedChoices M h).image ρ.addHorizontal := by
  wlog hφ : φ.CanMoveHorizontal a b generalizing a b
  · by_cases hφ' : φ.CanMoveHorizontal b a
    · rw [swapHorizontal_comm]
      exact this hab.symm hφ'
    · rw [swapHorizontal_of_not hφ hφ']
  refine ⟨fun h' ↦ ?_, hρ.swapHorizontal_mem_image_addHorizontal hab hφ⟩
  simpa [swapHorizontal_comm _ b a] using
    hρ.swapHorizontal_mem_image_addHorizontal hab.symm hφ.swapHorizontal h'

/-- Any two summands of `a(ρ, h)` are related by moving horizontal strands to matched points. -/
private theorem matchedSetoid_addHorizontal (hρ : IsMatchedGenerator M ρ h) {U V : Finset α}
    (hU : U ∈ matchedChoices M h) (hV : V ∈ matchedChoices M h) :
    matchedSetoid M (ρ.addHorizontal U) (ρ.addHorizontal V) := by
  -- Move the horizontal strands of `U` outside `V` to `V` one at a time.
  induction hn : #(U \ V) using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    have hcard {W : Finset α} (hW : W ∈ matchedChoices M h) : #W = #h := by
      simp only [matchedChoices, mem_filter, mem_univ, true_and] at hW
      exact hW.2
    by_cases hUV : U ⊆ V
    · rw [eq_of_subset_of_card_le hUV (by rw [hcard hU, hcard hV])]
    obtain ⟨a, haU, haV⟩ := not_subset.1 hUV
    have hah : M a ∈ V.image M := by
      rw [(mem_matchedChoices.1 hV).1, ← (mem_matchedChoices.1 hU).1]
      exact mem_image_of_mem M haU
    obtain ⟨b, hbV, hba⟩ := mem_image.1 hah
    have hbU : b ∉ U := fun hbU ↦ haV ((mem_matchedChoices.1 hU).2 hbU haU hba ▸ hbV)
    have hlt : #(insert b (U.erase a) \ V) < n := by
      have : insert b (U.erase a) \ V = (U \ V).erase a := by
        ext c
        simp only [mem_sdiff, mem_insert, mem_erase]
        grind
      rw [this, ← hn]
      exact card_erase_lt_of_mem (mem_sdiff.2 ⟨haU, haV⟩)
    refine (matchedSetoid M).iseqv.trans (matchedSetoid_swapHorizontal hba.symm) ?_
    rw [hρ.swapHorizontal_addHorizontal hU haU hbU hba.symm]
    exact ih _ hlt (insert_erase_mem_matchedChoices hU haU hbU hba.symm) rfl

/-- The summands of `a(ρ, h)` form the class of any one of them under moving horizontal strands to
matched points. -/
private theorem matchedSetoid_addHorizontal_iff (hρ : IsMatchedGenerator M ρ h) {U : Finset α}
    (hU : U ∈ matchedChoices M h) {φ : StrandDiagram α} :
    matchedSetoid M (ρ.addHorizontal U) φ ↔ φ ∈ (matchedChoices M h).image ρ.addHorizontal := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
  · exact (apply_eq_of_matchedSetoid (f := (· ∈ (matchedChoices M h).image ρ.addHorizontal))
      (fun _ _ _ hab ↦ propext (hρ.swapHorizontal_mem_image_addHorizontal_iff hab)) hφ).mp
      (mem_image_of_mem _ hU)
  · obtain ⟨V, hV, rfl⟩ := mem_image.1 hφ
    exact hρ.matchedSetoid_addHorizontal hU hV
end IsMatchedGenerator

/-- The coefficient of a diagram in `a(ρ, h)` is `1` when it is one of its summands, `ρ` with a
horizontal strand added at one point of each pair in `h`, and `0` otherwise. -/
theorem repr_horizontalCompletion_apply (hρ : IsMatchedGenerator M ρ h) (φ : StrandDiagram α) :
    (basis R α).repr (horizontalCompletion M ρ h) φ =
      if φ ∈ (matchedChoices M h).image ρ.addHorizontal then 1 else 0 := by
  rw [horizontalCompletion_def, ← sum_image (f := of) fun U _ V _ hUV ↦
    StrandDiagram.addHorizontal_injective hρ.notMem_self hUV]
  simp [← basis_apply, Finsupp.single_apply]

/-- A generator `a(ρ, h)` over pairs of the matching is nonzero over a nontrivial semiring. -/
theorem horizontalCompletion_ne_zero [Nontrivial R] (hρ : IsMatchedGenerator M ρ h)
    (hh : (h : Set β) ⊆ Set.range M) : (horizontalCompletion M ρ h : StrandsAlgebra R α) ≠ 0 := by
  obtain ⟨U, hU⟩ := matchedChoices_nonempty_iff.2 fun b hb ↦ by simpa using hh hb
  intro h0
  have := congrArg (fun x ↦ (basis R α).repr x (ρ.addHorizontal U)) h0
  simp [repr_horizontalCompletion_apply hρ, mem_image_of_mem _ hU] at this

/-- **A generator is a matched completion sum.** `a(ρ, h)` is the matched completion sum of any of
its summands. -/
theorem horizontalCompletion_eq_matchedSum (hρ : IsMatchedGenerator M ρ h) {U : Finset α}
    (hU : U ∈ matchedChoices M h) :
    (horizontalCompletion M ρ h : StrandsAlgebra R α) = matchedSum R M (ρ.addHorizontal U) := by
  classical
  refine (basis R α).repr.injective (Finsupp.ext fun φ ↦ ?_)
  rw [repr_horizontalCompletion_apply hρ, repr_matchedSum_apply]
  exact if_congr (hρ.matchedSetoid_addHorizontal_iff hU).symm rfl rfl

/-- **The generators `a(ρ, h)` lie in the matched subalgebra.** -/
theorem horizontalCompletion_mem_matchedSubalgebra (hρ : IsMatchedGenerator M ρ h) :
    (horizontalCompletion M ρ h : StrandsAlgebra R α) ∈ matchedSubalgebra R M := by
  rcases (matchedChoices M h).eq_empty_or_nonempty with hh | ⟨U, hU⟩
  · rw [horizontalCompletion_def, hh, sum_empty]
    exact zero_mem _
  -- The points of a summand are those of `ρ` and one point of each pair in `h`, which `h` keeps
  -- apart from those of `ρ`.
  obtain ⟨hUh, hUinj⟩ := mem_matchedChoices.1 hU
  have key {S : Finset α} (hS : Set.InjOn M S) (hSh : Disjoint (S.image M) h) :
      Set.InjOn M ↑(S ∪ U) := by
    rw [coe_union]
    exact hS.union_of_disjoint_image hUinj
      (by rw [← coe_image, ← coe_image, disjoint_coe, hUh]; exact hSh)
  rw [horizontalCompletion_eq_matchedSum hρ hU]
  refine matchedSum_mem_matchedSubalgebra ?_ ?_
  · rw [StrandDiagram.source_addHorizontal (hρ.disjoint_target_of_image_subset hUh.le)]
    exact key hρ.injOn_source hρ.disjoint_source
  · rw [StrandDiagram.target_addHorizontal (hρ.disjoint_source_of_image_subset hUh.le)]
    exact key hρ.injOn_target hρ.disjoint_target

/-- The span of the generators `a(ρ, h)` lies in the matched subalgebra. -/
theorem matchedAlgebra_le_matchedSubalgebra : matchedAlgebra R M ≤ matchedSubalgebra R M :=
  fun _ hx ↦ by
    induction hx using matchedAlgebra_induction with
    | generator ρ h hρ => exact horizontalCompletion_mem_matchedSubalgebra hρ
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => exact SMulMemClass.smul_mem r hx

/-- A diagram with no two matched starting points and no two matched end points splits into a
generator: its strands that are not horizontal, and the pairs of its horizontal strands. -/
theorem isMatchedGenerator_eraseHorizontal {φ : StrandDiagram α}
    (hs : Set.InjOn M φ.source) (ht : Set.InjOn M φ.target) :
    IsMatchedGenerator M φ.eraseHorizontal (φ.horizontals.image M) := by
  -- A point of `S` that is not horizontal is not matched with a horizontal strand.
  have hdisj {S : Finset α} (hS : Set.InjOn M S) (hHS : φ.horizontals ⊆ S) :
      Disjoint ((S \ φ.horizontals).image M) (φ.horizontals.image M) := by
    refine disjoint_left.2 fun m hm hm' ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
    obtain ⟨j, hj, hji⟩ := mem_image.1 hm'
    exact (mem_sdiff.1 hi).2 (hS (hHS hj) (mem_sdiff.1 hi).1 hji ▸ hj)
  refine ⟨φ.notMem_eraseHorizontal_self, ?_, ?_, ?_, ?_⟩
  · simpa using hs.mono (coe_subset.2 sdiff_subset)
  · simpa using ht.mono (coe_subset.2 sdiff_subset)
  · simpa using hdisj hs φ.horizontals_subset_source
  · simpa using hdisj ht φ.horizontals_subset_target

/-- **The matched subalgebra is spanned by the generators `a(ρ, h)`.** It is spanned by the matched
completion sums of the diagrams with no two matched starting or end points, and each of these is
the generator of the diagram's strands that are not horizontal and the pairs of its horizontal
strands. -/
theorem matchedSubalgebra_le_matchedAlgebra : matchedSubalgebra R M ≤ matchedAlgebra R M := by
  intro x hx
  rw [← NonUnitalSubalgebra.mem_toSubmodule, ← span_matchedSum] at hx
  refine (Submodule.span_le (p := (matchedAlgebra R M).toSubmodule)).2 ?_ hx
  rintro _ ⟨φ, ⟨hS, hT⟩, rfl⟩
  have hρ := isMatchedGenerator_eraseHorizontal hS hT
  have h := horizontalCompletion_eq_matchedSum (R := R) hρ
    (mem_matchedChoices.2 ⟨rfl, hS.mono (coe_subset.2 φ.horizontals_subset_source)⟩)
  rw [φ.addHorizontal_eraseHorizontal_horizontals] at h
  rw [SetLike.mem_coe, NonUnitalSubalgebra.mem_toSubmodule, ← h]
  exact horizontalCompletion_mem_matchedAlgebra hρ
/-- **The algebra of a matching is the matched subalgebra.** The span of the generators `a(ρ, h)`
of Lipshitz, Ozsváth and Thurston is the subalgebra of the elements whose diagrams have no two
matched starting or end points and whose coefficients do not change when a horizontal strand
moves to a matched point. -/
theorem matchedAlgebra_eq_matchedSubalgebra : matchedAlgebra R M = matchedSubalgebra R M :=
  le_antisymm matchedAlgebra_le_matchedSubalgebra matchedSubalgebra_le_matchedAlgebra

/-- **The algebra of a matching is closed under the differential.** -/
theorem differential_mem_matchedAlgebra {x : StrandsAlgebra R α} (hx : x ∈ matchedAlgebra R M) :
    differential R α x ∈ matchedAlgebra R M := by
  rw [matchedAlgebra_eq_matchedSubalgebra] at hx ⊢
  exact differential_mem_matchedSubalgebra hx

end Span

/-! ### The idempotents `I(s)` and the identity diagrams -/

section IdemIdOn

variable [DecidableEq β] {M : α → β} {s : Finset β}

/-- The coefficient of `I(s)` at the identity diagram of a set `S` of points over `s` is `1`. -/
@[simp]
theorem repr_matchedIdem_apply_idOn {S : Finset α} (hS : S ∈ matchedChoices M s) :
    (basis R α).repr (matchedIdem R M s) (idOn S) = 1 := by
  rw [mem_matchedChoices] at hS
  have hcard : #S = #s := by rw [← hS.1, card_image_of_injOn hS.2]
  simp [repr_matchedIdem_apply, hS.1, hcard]

/-- An element of the matched subalgebra takes the same value at the identity diagrams of any two
sets of points over the same pairs: they differ by moving horizontal strands within matched
pairs. -/
theorem repr_apply_idOn_eq {x : StrandsAlgebra R α} (hx : x ∈ matchedSubalgebra R M)
    {S T : Finset α} (hS : S ∈ matchedChoices M s) (hT : T ∈ matchedChoices M s) :
    (basis R α).repr x (idOn S) = (basis R α).repr x (idOn T) := by
  refine repr_eq_of_matchedSetoid hx ?_
  simpa [idOn_addHorizontal] using
    (isMatchedGenerator_idOn_empty M s).matchedSetoid_addHorizontal hS hT

end IdemIdOn

end StrandsAlgebra

end TauCeti
