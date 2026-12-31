/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.Topology.LocallyFinite.Basic
public import TauCeti.Topology.LocallyFinsupp.LocallyFiniteSum
public import TauCeti.Topology.LocallyFinsupp.Supported
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Cycles of dimension `k`, rational equivalence and Chow groups

This file defines the Chow groups `CH_k(X)` of a locally Noetherian scheme `X` as quotients of
Mathlib's algebraic cycles by rational equivalence. Compare Fulton, *Intersection Theory*, §1.3,
and [Stacks, Section 42.19](https://stacks.math.columbia.edu/tag/02RV). Stacks takes `X` locally of
finite type over a base with a dimension function
([Stacks, Situation 42.7.1](https://stacks.math.columbia.edu/tag/02QL)). Here we use the
dimension of each point's closure, which can give a different grading.

* `Chow.pointsOfDimension X k`: the points `x` of `X` whose closure has dimension `k`, that is,
  whose height for the specialization order (`x ≤ y ↔ y ⤳ x`) is the natural number `k`.
* `Chow.cyclesOfDimension X k`: the group `Z_k(X)` of `k`-cycles, the subgroup of
  `AlgebraicCycle X ℤ` of cycles supported on points of dimension `k`
  ([Stacks, Definition 42.8.1](https://stacks.math.columbia.edu/tag/02QR)). It vanishes for
  `k < 0`. A point `x` of dimension `k` gives the `k`-cycle `n [x]`
  (`Chow.single_mem_cyclesOfDimension`); a closed point has dimension `0`
  (`Chow.single_mem_cyclesOfDimension_zero`).
* `Chow.RatEquivFamily X k`: a family of integral closed subschemes `i_j : W_j ⟶ X` of dimension
  `k + 1`, with nonzero rational functions `r_j ∈ κ(W_j)ˣ`, whose closed supports `i_j(W_j)` form
  a locally finite family. Its cycle `Σ_j (i_j)_* div(r_j)`, with `div` the principal cycle
  `AlgebraicCycle.div`, is a locally finite sum; each pushforward is Mathlib's
  `AlgebraicCycle.map` with height weights, which along a closed immersion simply transports
  coefficients (`AlgebraicCycle.map_height_apply_of_isClosedImmersion`).
* `Chow.RatEquiv X k`: the subgroup of `Z_k(X)` of cycles rationally equivalent to zero, those of
  the form `Σ_j (i_j)_* div(r_j)` for such a family (`Chow.mem_ratEquiv_iff`)
  ([Stacks, Definition 42.19.1 and Remark 42.19.6](https://stacks.math.columbia.edu/tag/02RV)).
  In particular a single pushforward `i_* div(r)`, the cycle of the one-member family
  `Chow.RatEquivFamily.single`, is rationally equivalent to zero
  (`Chow.mem_ratEquiv_of_coe_eq_map_div`). Families `G j` whose members lie in the members `s j`
  of a locally finite family of sets glue to one family `Chow.RatEquivFamily.glue`, whose cycle is
  `Σ_j` of the cycles of the `G j` (`Chow.RatEquivFamily.cycle_glue_apply`).
  Local finiteness is imposed on the supports `|W_j|`, not merely on the principal cycles: an
  infinite family of copies of one subscheme with `r_j = 1` is not allowed.
* `Chow.ChowGroup X k`: the Chow group `CH_k(X) = Z_k(X) / RatEquiv X k`, with the class map
  `Chow.cycleClass` and its universal property `Chow.ChowGroup.lift`. A surjective map out of the
  cycles with kernel `RatEquiv X k` identifies its target with it (`Chow.ChowGroup.liftEquiv`).
  Chow groups in equal dimensions are identified by `Chow.ChowGroup.congr`.

No quasi-compactness or separation is imposed. For `X` locally of finite type over a field the
dimension formula shows that every sum `Σ_j (i_j)_* div(r_j)` as above is itself a `k`-cycle, so
the condition that a rationally trivial cycle lies in `Z_k(X)` is then automatic; it is part of the
definition here.

We also record the basic computations of Fulton, §1.3: `CH_k(X) = 0` for `k < 0` and for empty `X`,
`RatEquiv X k = 0` when `X` has no point of dimension `k + 1`, and `CH_0(X) ≃ ℤ` for a scheme with
exactly one point, such as the spectrum of a field.
-/

public section

open AlgebraicGeometry Order CategoryTheory Topology TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Cycles

variable (X : Scheme.{u})

/-- The points of dimension `k` of a scheme: the points `x` whose height for the specialization
order is the natural number `k`. Since `x ≤ y ↔ y ⤳ x`, the height of `x` is the Krull dimension of
the closure of `x`. -/
def pointsOfDimension (k : ℤ) : Set X :=
  {x | ∃ n : ℕ, height x = n ∧ (n : ℤ) = k}

variable {X} in
/-- A point has dimension `k` exactly when its height is the natural number `k`. -/
@[simp]
lemma mem_pointsOfDimension {k : ℤ} {x : X} :
    x ∈ pointsOfDimension X k ↔ ∃ n : ℕ, height x = n ∧ (n : ℤ) = k :=
  Iff.rfl

/-- A point of an affine scheme has dimension `d` exactly when its prime quotient does. -/
theorem mem_pointsOfDimension_spec_iff {R : Type*} [CommRing R] {d : ℕ} {p : PrimeSpectrum R} :
    (p : Spec (.of R)) ∈ pointsOfDimension (Spec (.of R)) d ↔ ringKrullDim (R ⧸ p.asIdeal) = d := by
  have h : Order.height (α := Spec (.of R)) p = Order.coheight p :=
    (Order.height_orderIso (specOrderIsoPrimeSpectrum (.of R)) p).symm.trans (Order.height_toDual p)
  refine (mem_pointsOfDimension (X := Spec (.of R)) (x := p) (k := d)).trans ?_
  rw [h, ← p.coheight_eq_ringKrullDim_quotient]
  constructor
  · rintro ⟨n, h, hn⟩
    obtain rfl : n = d := by exact_mod_cast hn
    exact_mod_cast h
  · intro h
    exact ⟨d, by exact_mod_cast h, rfl⟩

/-- There are no points of negative dimension. -/
lemma pointsOfDimension_eq_empty_of_neg {k : ℤ} (hk : k < 0) : pointsOfDimension X k = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨n, _, hn⟩ ↦ by omega

variable {X} in
/-- The generic point of an irreducible scheme has dimension `n` exactly when the scheme has Krull
dimension `n`. -/
theorem genericPoint_mem_pointsOfDimension_iff [IrreducibleSpace X] {n : ℕ} :
    genericPoint X ∈ pointsOfDimension X n ↔ topologicalKrullDim X = n := by
  rw [mem_pointsOfDimension, ← (genericPoint_spec X).height_eq_topologicalKrullDim]
  simp only [Nat.cast_inj, exists_eq_right]
  norm_cast

variable {X} in
/-- Irreducible schemes of the same Krull dimension have generic points of the same dimension. -/
lemma genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq {Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y] (h : topologicalKrullDim Y = topologicalKrullDim X)
    {k : ℤ} (hX : genericPoint X ∈ pointsOfDimension X k) :
    genericPoint Y ∈ pointsOfDimension Y k := by
  obtain ⟨d, hd, hdk⟩ := mem_pointsOfDimension.mp hX
  refine mem_pointsOfDimension.mpr ⟨d, ?_, hdk⟩
  rw [← (genericPoint_spec X).height_eq_topologicalKrullDim, hd,
    ← (genericPoint_spec Y).height_eq_topologicalKrullDim] at h
  exact_mod_cast h

variable {X} in
/-- If an element `x` of a preorder, for instance a point of another scheme, has height at most `b`
with `b + 1 < k`, then its height is less than that of a point of dimension `k` by more than one. -/
lemma height_add_one_lt_height_of_mem_pointsOfDimension {P : Type*} [Preorder P] {x : P} {v : X}
    {k : ℤ} {b : ℕ} (hv : v ∈ pointsOfDimension X k) (hb : height x ≤ b) (hbk : (b : ℤ) + 1 < k) :
    height x + 1 < height v := by
  obtain ⟨m, hm, rfl⟩ := mem_pointsOfDimension.mp hv
  rw [hm]
  refine (add_le_add_left hb 1).trans_lt ?_
  exact_mod_cast hbk

/-- The group `Z_k(X)` of `k`-cycles: algebraic cycles all of whose points with nonzero coefficient
have dimension `k`. -/
def cyclesOfDimension (k : ℤ) : AddSubgroup (AlgebraicCycle X ℤ) :=
  Function.locallyFinsuppWithin.supported ℤ Set.univ (pointsOfDimension X k)

variable {X} in
/-- A cycle is a `k`-cycle exactly when its support consists of points of dimension `k`. -/
@[simp]
lemma mem_cyclesOfDimension_iff {k : ℤ} {α : AlgebraicCycle X ℤ} :
    α ∈ cyclesOfDimension X k ↔ α.support ⊆ pointsOfDimension X k :=
  Iff.rfl

variable {X} in
/-- For a point `x` of dimension `k`, the cycle `n [x]` is a `k`-cycle. -/
lemma single_mem_cyclesOfDimension [DecidableEq X] {k : ℤ} {x : X}
    (hx : x ∈ pointsOfDimension X k) (n : ℤ) :
    Function.locallyFinsuppWithin.single x n ∈ cyclesOfDimension X k :=
  Function.locallyFinsuppWithin.single_mem_supported_iff.mpr (.inr hx)

variable {X} in
/-- For a closed point `x`, the cycle `n [x]` is a zero-cycle. -/
lemma single_mem_cyclesOfDimension_zero [DecidableEq X] {x : X}
    (hx : IsClosed ({x} : Set X)) (n : ℤ) :
    Function.locallyFinsuppWithin.single x n ∈ cyclesOfDimension X 0 :=
  single_mem_cyclesOfDimension
    (mem_pointsOfDimension.2 ⟨0, by simp [Scheme.height_of_isClosed hx]⟩) n

variable {X} in
/-- A `k`-cycle has coefficient zero at every point that is not of dimension `k`. -/
lemma apply_eq_zero_of_notMem_pointsOfDimension {k : ℤ} {α : AlgebraicCycle X ℤ}
    (hα : α ∈ cyclesOfDimension X k) {x : X} (hx : x ∉ pointsOfDimension X k) : α x = 0 :=
  Function.notMem_support.mp fun h ↦ hx (mem_cyclesOfDimension_iff.mp hα h)

/-- There are no nonzero cycles of negative dimension. -/
lemma cyclesOfDimension_eq_bot_of_neg {k : ℤ} (hk : k < 0) : cyclesOfDimension X k = ⊥ := by
  ext α
  rw [mem_cyclesOfDimension_iff, pointsOfDimension_eq_empty_of_neg X hk, AddSubgroup.mem_bot,
    Set.subset_empty_iff, Function.support_eq_empty_iff]
  exact ⟨fun h ↦ Function.locallyFinsuppWithin.ext (congrFun h),
    fun h ↦ h ▸ rfl⟩

end Cycles

section RatEquiv

/-- The data of a rational equivalence to zero in dimension `k` on `X`: integral closed subschemes
`i j : W j ⟶ X` of dimension `k + 1` with nonzero rational functions `r j`, such that the closed
supports `i j (W j)` form a locally finite family. Its cycle is `Σ_j (i j)_* div (r j)`
(`RatEquivFamily.cycle`). -/
structure RatEquivFamily (X : Scheme.{u}) (k : ℤ) where
  /-- The index type of the family. -/
  ι : Type u
  /-- The integral closed subschemes. -/
  W : ι → Scheme.{u}
  /-- The closed immersions of the subschemes into `X`. -/
  i (j : ι) : W j ⟶ X
  /-- Each `i j` is a closed immersion. -/
  [isClosedImmersion (j : ι) : IsClosedImmersion (i j)]
  /-- Each `W j` is integral. -/
  [isIntegral (j : ι) : IsIntegral (W j)]
  /-- Each `W j` has dimension `k + 1`: its generic point has height `k + 1`. -/
  genericPoint_mem (j : ι) : genericPoint (W j) ∈ pointsOfDimension (W j) (k + 1)
  /-- The nonzero rational functions on the subschemes. -/
  r (j : ι) : (W j).functionFieldˣ
  /-- The closed supports of the subschemes form a locally finite family. -/
  locallyFinite : LocallyFinite fun j ↦ Set.range (i j)

namespace RatEquivFamily

attribute [instance] isClosedImmersion isIntegral

variable {X : Scheme.{u}} {k : ℤ}

/-- A closed subscheme of a locally Noetherian scheme is locally Noetherian. -/
instance isLocallyNoetherian [IsLocallyNoetherian X] (F : RatEquivFamily X k) (j : F.ι) :
    IsLocallyNoetherian (F.W j) :=
  LocallyOfFiniteType.isLocallyNoetherian (F.i j)

variable [IsLocallyNoetherian X] (F : RatEquivFamily X k)

/-- The `j`-th summand `(i j)_* div (r j)` of the cycle of a family, Mathlib's pushforward of cycles
with height weights. -/
noncomputable def component (j : F.ι) : AlgebraicCycle X ℤ :=
  AlgebraicCycle.map (F.i j) height height (AlgebraicCycle.div (F.r j))

/-- The `j`-th summand is the pushforward `(i j)_* div (r j)`. -/
lemma component_def (j : F.ι) :
    F.component j = AlgebraicCycle.map (F.i j) height height (AlgebraicCycle.div (F.r j)) := by
  rw [component]

/-- At a point of `W j`, the `j`-th summand is the order of vanishing of `r j`. -/
@[simp]
lemma component_apply (j : F.ι) (y : F.W j) :
    F.component j (F.i j y) = (F.W j).ord (F.r j : (F.W j).functionField) y := by
  rw [component, AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply]

/-- Away from `W j`, the `j`-th summand vanishes. -/
lemma component_apply_eq_zero_of_notMem_range (j : F.ι) {x : X} (hx : x ∉ Set.range (F.i j)) :
    F.component j x = 0 :=
  AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx

/-- The `j`-th summand is supported on `W j`. -/
lemma support_component_subset (j : F.ι) : (F.component j).support ⊆ Set.range (F.i j) :=
  AlgebraicCycle.support_map_subset_range _ _ _ _

/-- The supports of the summands form a locally finite family. -/
lemma locallyFinite_support_component : LocallyFinite fun j ↦ (F.component j).support :=
  F.locallyFinite.subset F.support_component_subset

/-- The cycle `Σ_j (i j)_* div (r j)` of a family, a locally finite sum. -/
noncomputable def cycle : AlgebraicCycle X ℤ :=
  Function.locallyFinsupp.locallyFiniteSum F.component F.locallyFinite_support_component

/-- The cycle of a family is the locally finite sum of its summands. -/
lemma cycle_eq_locallyFiniteSum : F.cycle =
    Function.locallyFinsupp.locallyFiniteSum F.component F.locallyFinite_support_component :=
  (rfl)

/-- The coefficients of the cycle of a family are the (finite) sums of the coefficients of its
summands. -/
@[simp]
lemma cycle_apply (x : X) : F.cycle x = ∑ᶠ j, F.component j x :=
  Function.locallyFinsupp.locallyFiniteSum_apply _ _ x

/-- The cycle of a finite family is the sum of its components. -/
lemma cycle_eq_sum [Fintype F.ι] : F.cycle = ∑ j, F.component j :=
  Function.locallyFinsupp.locallyFiniteSum_eq_sum F.component F.locallyFinite_support_component

/-- The family with the single member `(W, r)`, for an integral closed subscheme `i : W ⟶ X` of
dimension `k + 1` and a nonzero rational function `r` on it. Its cycle is `i_* div r`
(`RatEquivFamily.cycle_single`). It is exposed because its index type is `PUnit`: a hypothesis on
the members of a family is checked for it at the single member `(W, r)`. -/
@[expose] def single {W : Scheme.{u}} [IsIntegral W] (i : W ⟶ X) [IsClosedImmersion i]
    (hW : genericPoint W ∈ pointsOfDimension W (k + 1)) (r : W.functionFieldˣ) :
    RatEquivFamily X k where
  ι := PUnit
  W _ := W
  i _ := i
  genericPoint_mem _ := hW
  r _ := r
  locallyFinite := locallyFinite_of_finite _

/-- The only summand of the family with the single member `(W, r)` is the pushforward
`i_* div r`. -/
@[simp]
lemma component_single {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] (i : W ⟶ X)
    [IsClosedImmersion i] (hW : genericPoint W ∈ pointsOfDimension W (k + 1))
    (r : W.functionFieldˣ) (j : (single i hW r).ι) :
    (single i hW r).component j =
      AlgebraicCycle.map i height height (AlgebraicCycle.div r) := by
  rw [component_def]
  -- The fields `i` and `r` of `single i hW r` are by definition the constant families `i` and `r`.
  rfl

/-- The cycle of the family with the single member `(W, r)` is the pushforward `i_* div r`. -/
@[simp]
lemma cycle_single {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] (i : W ⟶ X)
    [IsClosedImmersion i] (hW : genericPoint W ∈ pointsOfDimension W (k + 1))
    (r : W.functionFieldˣ) :
    (single i hW r).cycle = AlgebraicCycle.map i height height (AlgebraicCycle.div r) := by
  ext x
  simp only [cycle_apply, component_single]
  -- The index type of `single i hW r` is `PUnit`, so the sum has one term.
  exact finsum_unique (α := PUnit) _

/-- Families `G j` on `X` whose members lie in the members `s j` of a locally finite family of
sets, glued to one family indexed by `Σ j, (G j).ι`. Its cycle is the sum of the cycles of the
`G j` (`RatEquivFamily.cycle_glue_apply`). It is exposed because its index type is
`Σ j, (G j).ι`: `RatEquivFamily.component_glue` below is stated at its members `⟨j, t⟩`. -/
@[expose] def glue {κ : Type u} (G : κ → RatEquivFamily X k) (s : κ → Set X) (hs : LocallyFinite s)
    (hGs : ∀ j t, Set.range ((G j).i t) ⊆ s j) : RatEquivFamily X k where
  ι := Σ j, (G j).ι
  W p := (G p.1).W p.2
  i p := (G p.1).i p.2
  genericPoint_mem p := (G p.1).genericPoint_mem p.2
  r p := (G p.1).r p.2
  locallyFinite := hs.sigma (fun j ↦ (G j).locallyFinite) hGs

/-- The summand of the glued family at `⟨j, t⟩` is the `t`-th summand of `G j`. -/
@[simp]
lemma component_glue {κ : Type u} (G : κ → RatEquivFamily X k) (s : κ → Set X)
    (hs : LocallyFinite s) (hGs : ∀ j t, Set.range ((G j).i t) ⊆ s j) (j : κ) (t : (G j).ι) :
    (glue G s hs hGs).component ⟨j, t⟩ = (G j).component t :=
  -- The member of `glue G s hs hGs` at `⟨j, t⟩` is by definition the `t`-th member of `G j`.
  (component_def _ _).trans (component_def (G j) t).symm

/-- The cycle of the glued family is the sum of the cycles of the families `G j`; the sum is
finite at every point, since `s` is locally finite. -/
lemma cycle_glue_apply {κ : Type u} (G : κ → RatEquivFamily X k) (s : κ → Set X)
    (hs : LocallyFinite s) (hGs : ∀ j t, Set.range ((G j).i t) ⊆ s j) (x : X) :
    (glue G s hs hGs).cycle x = ∑ᶠ j, (G j).cycle x := by
  -- Only the finitely many members through `x` contribute.
  have hfin : (Function.support fun p ↦ (glue G s hs hGs).component p x).Finite :=
    ((glue G s hs hGs).locallyFinite.point_finite x).subset fun p hp ↦ by
      by_contra hx
      exact hp ((glue G s hs hGs).component_apply_eq_zero_of_notMem_range p hx)
  rw [cycle_apply]
  refine (TauCeti.finsum_sigma (fun p : Σ j, (G j).ι ↦ (glue G s hs hGs).component p x)
    hfin).trans (finsum_congr fun j ↦ ?_)
  rw [cycle_apply]
  exact finsum_congr fun t ↦ congr($(component_glue G s hs hGs j t) x)

/-- The empty family, whose cycle is zero. -/
private def empty (X : Scheme.{u}) (k : ℤ) : RatEquivFamily X k where
  ι := PEmpty
  W := PEmpty.elim
  i := fun j ↦ j.elim
  isClosedImmersion := fun j ↦ j.elim
  isIntegral := fun j ↦ j.elim
  genericPoint_mem := fun j ↦ j.elim
  r := fun j ↦ j.elim
  locallyFinite := locallyFinite_of_finite _

private lemma cycle_empty : (empty X k).cycle = 0 :=
  Function.locallyFinsupp.locallyFiniteSum_of_isEmpty (ι := PEmpty) _ _

/-- The disjoint union of two families, whose cycle is the sum of the two cycles. -/
private noncomputable def sum (G : RatEquivFamily X k) : RatEquivFamily X k where
  ι := F.ι ⊕ G.ι
  W := Sum.elim F.W G.W
  i
    | .inl j => F.i j
    | .inr j => G.i j
  isClosedImmersion
    | .inl j => F.isClosedImmersion j
    | .inr j => G.isClosedImmersion j
  isIntegral
    | .inl j => F.isIntegral j
    | .inr j => G.isIntegral j
  genericPoint_mem
    | .inl j => F.genericPoint_mem j
    | .inr j => G.genericPoint_mem j
  r
    | .inl j => F.r j
    | .inr j => G.r j
  locallyFinite := locallyFinite_sum.mpr ⟨F.locallyFinite, G.locallyFinite⟩

private lemma cycle_sum (G : RatEquivFamily X k) : (F.sum G).cycle = F.cycle + G.cycle := by
  -- The summands of `F.sum G` are those of `F` and of `G`, by unfolding the case split in `sum`.
  have h : (F.sum G).component = Sum.elim F.component G.component := by
    funext j
    rcases j with j | j <;> rfl
  have key : ∀ (c : (F.sum G).ι → AlgebraicCycle X ℤ) (hc : LocallyFinite fun j ↦ (c j).support),
      c = Sum.elim F.component G.component →
        Function.locallyFinsupp.locallyFiniteSum c hc = F.cycle + G.cycle := by
    rintro c hc rfl
    exact Function.locallyFinsupp.locallyFiniteSum_sumElim _ _ _ _ _
  exact key _ _ h

/-- The family with every rational function inverted, whose cycle is the negative. -/
private noncomputable def inv : RatEquivFamily X k where
  __ := F
  r j := (F.r j)⁻¹

private lemma component_inv (j : F.ι) : F.inv.component j = -F.component j := by
  ext x
  by_cases hx : x ∈ Set.range (F.i j)
  · obtain ⟨y, rfl⟩ := hx
    refine (F.inv.component_apply j y).trans ?_
    rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, F.component_apply j y,
      ← AlgebraicGeometry.Scheme.ord_inv, ← Units.val_inv_eq_inv_val]
    -- `F.inv` has the subschemes of `F` and the rational functions `(F.r j)⁻¹`, by definition.
    rfl
  · simp [F.component_apply_eq_zero_of_notMem_range j hx,
      F.inv.component_apply_eq_zero_of_notMem_range j hx]

private lemma cycle_inv : F.inv.cycle = -F.cycle := by
  have h : F.inv.component = fun j ↦ -F.component j := funext F.component_inv
  have key : ∀ (c : F.ι → AlgebraicCycle X ℤ) (hc : LocallyFinite fun j ↦ (c j).support),
      c = (fun j ↦ -F.component j) →
        Function.locallyFinsupp.locallyFiniteSum c hc = -F.cycle := by
    rintro c hc rfl
    exact Function.locallyFinsupp.locallyFiniteSum_neg _ _ _
  exact key _ _ h

end RatEquivFamily

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- The subgroup `RatEquiv X k` of `k`-cycles rationally equivalent to zero: the cycles of the form
`Σ_j (i j)_* div (r j)` for a locally finite family of integral closed subschemes `W j` of
dimension `k + 1` and nonzero rational functions `r j` on them.

Only families whose cycle is itself a `k`-cycle contribute. This is automatic for `X` locally of
finite type over a field, but not in general, because the dimension of a point is that of its
closure. For example, on the affine line over `ℤ_[2]`, which has dimension `2`, the divisor of
`2 * x - 1` is a closed point, of dimension `0`, so it gives no relation between `1`-cycles. In the
definition of the Stacks project, where the grading comes from a dimension function, it gives
one. -/
def RatEquiv (k : ℤ) : AddSubgroup (cyclesOfDimension X k) where
  carrier := {α | ∃ F : RatEquivFamily X k, F.cycle = α}
  zero_mem' := ⟨RatEquivFamily.empty X k, RatEquivFamily.cycle_empty⟩
  add_mem' := by
    rintro _ _ ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F.sum G, by rw [RatEquivFamily.cycle_sum, hF, hG, AddSubgroup.coe_add]⟩
  neg_mem' := by
    rintro _ ⟨F, hF⟩
    exact ⟨F.inv, by rw [RatEquivFamily.cycle_inv, hF, AddSubgroup.coe_neg]⟩

variable {X} in
/-- A `k`-cycle is rationally equivalent to zero exactly when it is the cycle
`Σ_j (i j)_* div (r j)` of a locally finite family of integral closed subschemes of dimension
`k + 1` with nonzero rational functions. -/
lemma mem_ratEquiv_iff {k : ℤ} {α : cyclesOfDimension X k} :
    α ∈ RatEquiv X k ↔ ∃ F : RatEquivFamily X k, F.cycle = α :=
  Iff.rfl

variable {X} in
/-- The pushforward `i_* div r` of the principal cycle of a nonzero rational function `r` on an
integral closed subscheme `i : W ⟶ X` of dimension `k + 1` is rationally equivalent to zero. -/
lemma mem_ratEquiv_of_coe_eq_map_div {k : ℤ} {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (i : W ⟶ X)
    [IsClosedImmersion i] (hW : genericPoint W ∈ pointsOfDimension W (k + 1))
    (r : W.functionFieldˣ) {α : cyclesOfDimension X k}
    (hα : (α : AlgebraicCycle X ℤ) = AlgebraicCycle.map i height height (AlgebraicCycle.div r)) :
    α ∈ RatEquiv X k :=
  ⟨RatEquivFamily.single i hW r, (RatEquivFamily.cycle_single i hW r).trans hα.symm⟩

/-- If `X` has no points of dimension `k + 1`, then no nonzero `k`-cycle is rationally equivalent
to zero. -/
lemma ratEquiv_eq_bot_of_pointsOfDimension_eq_empty {k : ℤ}
    (h : pointsOfDimension X (k + 1) = ∅) : RatEquiv X k = ⊥ := by
  rw [eq_bot_iff]
  rintro α ⟨F, hF⟩
  have : IsEmpty F.ι := ⟨fun j ↦ by
    have hj := F.genericPoint_mem j
    rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height (F.i j)] at hj
    exact (Set.eq_empty_iff_forall_notMem.mp h) _ hj⟩
  rw [AddSubgroup.mem_bot, ← Subtype.coe_inj, AddSubgroup.coe_zero, ← hF]
  exact Function.locallyFinsupp.locallyFiniteSum_of_isEmpty _ _

end RatEquiv

section ChowGroup

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- The Chow group `CH_k(X)` of `k`-cycles modulo rational equivalence. For `X` not locally of
finite type over a field it can differ from the Chow group of the Stacks project; see
`Chow.RatEquiv`. -/
def ChowGroup (k : ℤ) : Type u :=
  cyclesOfDimension X k ⧸ RatEquiv X k

instance (k : ℤ) : AddCommGroup (ChowGroup X k) :=
  inferInstanceAs (AddCommGroup (cyclesOfDimension X k ⧸ RatEquiv X k))

variable {X}

/-- The class in the Chow group of a `k`-cycle. -/
noncomputable def cycleClass {k : ℤ} : cyclesOfDimension X k →+ ChowGroup X k :=
  QuotientAddGroup.mk' (RatEquiv X k)

/-- Every element of the Chow group is the class of a cycle. -/
lemma cycleClass_surjective {k : ℤ} :
    Function.Surjective (cycleClass : cyclesOfDimension X k → ChowGroup X k) :=
  QuotientAddGroup.mk'_surjective _

/-- The class of a cycle vanishes exactly when the cycle is rationally equivalent to zero. -/
@[simp]
lemma cycleClass_eq_zero_iff {k : ℤ} {α : cyclesOfDimension X k} :
    cycleClass α = 0 ↔ α ∈ RatEquiv X k :=
  QuotientAddGroup.eq_zero_iff α

/-- Two cycles have the same class exactly when their difference is rationally equivalent to
zero. -/
lemma cycleClass_eq_cycleClass_iff {k : ℤ} {α β : cyclesOfDimension X k} :
    cycleClass α = cycleClass β ↔ α - β ∈ RatEquiv X k := by
  rw [← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]

namespace ChowGroup

/-- An additive map out of the `k`-cycles which vanishes on cycles rationally equivalent to zero
descends to the Chow group. -/
noncomputable def lift {k : ℤ} {A : Type*} [AddMonoid A] (f : cyclesOfDimension X k →+ A)
    (hf : RatEquiv X k ≤ f.ker) : ChowGroup X k →+ A :=
  QuotientAddGroup.lift (RatEquiv X k) f hf

/-- The descended map agrees with the original map on cycle classes. -/
@[simp]
lemma lift_cycleClass {k : ℤ} {A : Type*} [AddMonoid A] (f : cyclesOfDimension X k →+ A)
    (hf : RatEquiv X k ≤ f.ker) (α : cyclesOfDimension X k) : lift f hf (cycleClass α) = f α :=
  (rfl)

/-- Additive maps out of the Chow group are determined by their values on cycle classes. -/
@[ext]
lemma hom_ext {k : ℤ} {A : Type*} [AddMonoid A] {f g : ChowGroup X k →+ A}
    (h : f.comp cycleClass = g.comp cycleClass) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- **The Chow group as the image of a class map.** A surjective additive map out of the `k`-cycles
whose kernel consists of the cycles rationally equivalent to zero identifies its target with the
Chow group. -/
noncomputable def liftEquiv {k : ℤ} {A : Type*} [AddMonoid A] (f : cyclesOfDimension X k →+ A)
    (hf : f.ker = RatEquiv X k) (hf' : Function.Surjective f) : ChowGroup X k ≃+ A :=
  -- `lift` is by definition `QuotientAddGroup.lift`, so Mathlib's criteria for the latter apply
  .ofBijective (lift f hf.ge) <| show Function.Bijective (lift f hf.ge) from
    ⟨(QuotientAddGroup.injective_lift_iff _ f hf.ge).mpr hf.symm,
      QuotientAddGroup.lift_surjective_of_surjective _ f hf' hf.ge⟩

/-- The identification agrees with the original map on cycle classes. -/
@[simp]
lemma liftEquiv_cycleClass {k : ℤ} {A : Type*} [AddMonoid A] (f : cyclesOfDimension X k →+ A)
    (hf : f.ker = RatEquiv X k) (hf' : Function.Surjective f) (α : cyclesOfDimension X k) :
    liftEquiv f hf hf' (cycleClass α) = f α := by
  rw [liftEquiv, AddEquiv.ofBijective_apply, lift_cycleClass]

/-- The inverse of the identification sends the value of the original map at a cycle to the class of
the cycle. -/
@[simp]
lemma liftEquiv_symm_apply {k : ℤ} {A : Type*} [AddMonoid A] (f : cyclesOfDimension X k →+ A)
    (hf : f.ker = RatEquiv X k) (hf' : Function.Surjective f) (α : cyclesOfDimension X k) :
    (liftEquiv f hf hf').symm (f α) = cycleClass α :=
  (AddEquiv.symm_apply_eq _).mpr (liftEquiv_cycleClass f hf hf' α).symm

/-- The identification of Chow groups in equal dimensions. It compares operations whose targets
have dimensions that are equal but not syntactically so, such as `(m + n) + n'` and
`m + (n + n')`. -/
noncomputable def congr {k k' : ℤ} (h : k = k') : ChowGroup X k ≃+ ChowGroup X k' :=
  QuotientAddGroup.congr _ _ (AddEquiv.addSubgroupCongr (congrArg (cyclesOfDimension X) h)) (by
    subst h
    exact AddSubgroup.map_id _)

/-- `Chow.ChowGroup.congr` sends the class of a cycle to the class of any cycle in the target
dimension with the same underlying cycle. -/
lemma congr_cycleClass {k k' : ℤ} (h : k = k') {α : cyclesOfDimension X k}
    {β : cyclesOfDimension X k'} (hαβ : (α : AlgebraicCycle X ℤ) = β) :
    congr h (cycleClass α) = cycleClass β :=
  congrArg cycleClass (Subtype.ext hαβ)

/-- `Chow.ChowGroup.congr` sends the class of a cycle to the class of the same cycle, regarded in
the target dimension. This is the simp normal form; `Chow.ChowGroup.congr_cycleClass` is the
version for a given target cycle. -/
@[simp]
lemma congr_cycleClass_eq {k k' : ℤ} (h : k = k') (α : cyclesOfDimension X k) :
    congr h (cycleClass α) = cycleClass ⟨(α : AlgebraicCycle X ℤ), h ▸ α.property⟩ :=
  congr_cycleClass h rfl

/-- `Chow.ChowGroup.congr` in a single dimension is the identity. -/
@[simp]
lemma congr_refl {k : ℤ} (h : k = k) : congr h = AddEquiv.refl (ChowGroup X k) := by
  ext a
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  exact congr_cycleClass h rfl

/-- The inverse of `Chow.ChowGroup.congr` is that of the reversed equality. -/
@[simp]
lemma congr_symm {k k' : ℤ} (h : k = k') :
    (congr h).symm = (congr h.symm : ChowGroup X k' ≃+ ChowGroup X k) := by
  subst h
  simp

/-- `Chow.ChowGroup.congr` is compatible with composition of equalities. -/
@[simp]
lemma congr_congr {k k' k'' : ℤ} (h : k = k') (h' : k' = k'') (a : ChowGroup X k) :
    congr h' (congr h a) = congr (h.trans h') a := by
  subst h h'
  simp

variable (X)

/-- The Chow groups vanish in negative dimension. -/
lemma subsingleton_of_neg {k : ℤ} (hk : k < 0) : Subsingleton (ChowGroup X k) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  obtain ⟨β, rfl⟩ := cycleClass_surjective b
  have hbot := cyclesOfDimension_eq_bot_of_neg X hk
  have hα : (α : AlgebraicCycle X ℤ) ∈ (⊥ : AddSubgroup _) := hbot ▸ α.property
  have hβ : (β : AlgebraicCycle X ℤ) ∈ (⊥ : AddSubgroup _) := hbot ▸ β.property
  rw [AddSubgroup.mem_bot] at hα hβ
  rw [Subtype.ext (hα.trans hβ.symm)]

/-- The Chow groups of the empty scheme vanish. -/
instance [IsEmpty X] (k : ℤ) : Subsingleton (ChowGroup X k) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  obtain ⟨β, rfl⟩ := cycleClass_surjective b
  congr 1
  ext x
  exact isEmptyElim x

/-- On a scheme with exactly one point, evaluation of cycles at that point identifies the Chow
group of zero-cycles with `ℤ`: the point has dimension zero, and there are no subschemes of
dimension one to produce rational equivalences. -/
noncomputable def equivIntOfUnique [Unique X] : ChowGroup X 0 ≃+ ℤ :=
  have hdim (x : X) : height x = 0 :=
    height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim x y).le
  have hbot : RatEquiv X 0 = ⊥ := ratEquiv_eq_bot_of_pointsOfDimension_eq_empty X <|
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨n, hn, hn1⟩ ↦ by
      rw [hdim x] at hn
      norm_cast at hn
      omega
  have htop : cyclesOfDimension X 0 = ⊤ :=
    eq_top_iff.mpr fun _ _ x _ ↦ ⟨0, hdim x, rfl⟩
  let eval : AlgebraicCycle X ℤ ≃+ ℤ :=
    { toFun c := c default
      invFun n :=
        { toFun _ := n
          supportWithinDomain' := Set.subset_univ _
          supportLocallyFiniteWithinDomain' _ _ := ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩ }
      left_inv c := by
        ext x
        rw [Subsingleton.elim x default]
        rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  ((QuotientAddGroup.quotientAddEquivOfEq hbot).trans QuotientAddGroup.quotientBot).trans <|
    ((AddEquiv.addSubgroupCongr htop).trans AddSubgroup.topEquiv).trans eval

/-- The identification `CH_0(X) ≃ ℤ` for a one-point scheme sends the class of a zero-cycle to its
coefficient at the point. -/
@[simp]
lemma equivIntOfUnique_cycleClass [Unique X] (α : cyclesOfDimension X 0) :
    equivIntOfUnique X (cycleClass α) = (α : AlgebraicCycle X ℤ) default :=
  (rfl)

/-- On a scheme with exactly one point there are no classes of dimension `k ≠ 0`: the point has
dimension zero. -/
lemma subsingleton_of_ne_zero [Unique X] {k : ℤ} (hk : k ≠ 0) :
    Subsingleton (ChowGroup X k) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  obtain ⟨β, rfl⟩ := cycleClass_surjective b
  have hempty : pointsOfDimension X k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨n, hn, hnk⟩ := mem_pointsOfDimension.mp hx
      rw [height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim x y).le] at hn
      exact hk (by rw [← hnk]; exact_mod_cast hn.symm)
  have hzero (γ : cyclesOfDimension X k) : γ = 0 := by
    have hγ := γ.property
    rw [mem_cyclesOfDimension_iff, hempty, Set.subset_empty_iff, Function.support_eq_empty_iff]
      at hγ
    exact Subtype.ext (DFunLike.coe_injective hγ)
  rw [hzero α, hzero β]

/-- `CH_0(Spec K) ≃ ℤ` for a field `K`. -/
noncomputable example (K : Type u) [Field K] : ChowGroup (Spec (.of K)) 0 ≃+ ℤ :=
  equivIntOfUnique _

end ChowGroup

end ChowGroup

end TauCeti.AlgebraicGeometry.Chow
