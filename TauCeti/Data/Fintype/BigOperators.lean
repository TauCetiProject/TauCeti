/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Logic.Equiv.Sum

/-!
# Products and sums over finite types

`Fintype.prod_sumLex_ne_inl` (`Fintype.sum_sumLex_ne_inl`) splits a product (or sum) over a
lexicographic sum of two finite types with a deleted left index into products over the remaining
left indices and all right indices.

A product (or sum) of values that are all equal to `d` on the indices satisfying `p`, and trivial
elsewhere, is `d` raised to (or scaled by) the number of such indices
(`Fintype.prod_ite_eq_pow_card`, `Fintype.sum_ite_eq_card_nsmul`).

For a finite type `ι` and finite coordinate sets `s i`, a product or sum over maps taking their
`i`th value in `s i` of a quantity depending only on two distinct coordinates counts each pair of
values once for every choice of the remaining coordinates (`Fintype.prod_piFinset_apply_apply`,
`Fintype.sum_piFinset_apply_apply`). Counting arguments use this to reduce a sum over labelled
copies of a pattern to a sum over one pair of its vertices.

More generally, any product or sum over such a box splits at one, two, or three distinct
coordinates (`Fintype.prod_piFinset_eq_prod_filter_prod_update`,
`Fintype.prod_piFinset_eq_prod_filter_prod_prod_update`,
`Fintype.prod_piFinset_eq_prod_filter_prod_prod_prod_update`, and their additive counterparts):
multiply over the maps with prescribed values at those coordinates, and then over all values of
those coordinates, substituted with `Function.update`. Telescoping arguments use this to test a
few coordinates while the others stay fixed.

Prescribing the values of the maps in such a box on a finset `I` of coordinates leaves as many
maps as the volume of the cells outside `I`
(`Fintype.card_filter_piFinset_forall_eq_of_forall_mem`), so the volume of the box is that number
times the volume of the cells on `I` (`Fintype.prod_card_eq_card_filter_piFinset_mul_prod`). The
cases of one, two and three coordinates are stated separately. The box of vectors
`r : Fin n → ℕ` with `r i ≤ i` has `n!` elements (`Fintype.card_piFinset_range_add_one`).

Splitting at a single coordinate `e` averages it out: if `G` does not see the value at `e`, the
sum of `a (f e) * G f` over a finite box (`Fintype.sum_piFinset_apply_mul_eq_zero`) or over all
maps `f` (`Fintype.sum_apply_mul_eq_zero`) vanishes as soon as `a` sums to zero. Second-moment
computations over uniformly random colorings use this to discard every term containing a coordinate
that occurs only once.

When `p` holds, `Fintype.labelDev p i v` is the indicator of `v = i` minus `1 / |ι|`. Otherwise
it is zero (`Fintype.labelDev_eq`). If the label count casts to a nonzero element of the division
ring, the deviations sum to zero over `v` (`Fintype.sum_labelDev`). In a linearly ordered division
ring each deviation has absolute value at most one (`Fintype.abs_labelDev_le_one`).
Quasirandom splitting arguments average it over all labellings.

A product or sum over maps that agree with a fixed map `f` away from `i` reduces to a product
or sum over the value at `i` (`Fintype.prod_ite_eq_update`, `Fintype.sum_ite_eq_update`).
A double sum `∑ i, ∑ k, B (update (update u i (a i)) k (c i k))` splits into its diagonal part
`∑ i, B (update u i (c i i))` and its off-diagonal part (`Fintype.sum_sum_update_update`), in
which the two updating families may be exchanged (`Fintype.sum_sum_ite_update_update_comm`).
Commutator computations for derivations acting on all arguments of a multilinear map use this.

Along the equivalence `Equiv.arrowProdEquivProdArrow` of `ι → X × Y` with `(ι → X) × (ι → Y)`,
a product or sum over the families of pairs subject to a condition on each component is iterated
over the families in each factor satisfying the corresponding condition
(`Fintype.prod_arrow_prod_filter`, `Fintype.sum_arrow_prod_filter`). In particular this holds for
prescribed values at two indices (`Fintype.prod_arrow_prod_filter_apply_eq`,
`Fintype.sum_arrow_prod_filter_apply_eq`). For `ι = Fin (n + 1)` this splits a sum over the paths of
pairs between two pairs into sums over the paths of first components and of second components.

A product or sum over maps on `Fin (n + 1)` splits over their first `n` values and their last value
(`Fintype.prod_fin_snoc`, `Fintype.sum_fin_snoc`). A product or sum over pairs in
`(α × β) × (γ × δ)` whose first coordinates satisfy `r p.1.1 p.2.1` splits over pairs in `α × γ`
satisfying `r` and both second coordinates (`Fintype.prod_filter_fst`, `Fintype.sum_filter_fst`),
and on a lexicographic product `V ×ₗ ι` over an irreflexive base `V`, a product or sum over
strictly increasing pairs `p.1 < p.2` splits into intra-cluster and inter-cluster pairs
(`Fintype.prod_filter_lt_lex`, `Fintype.sum_filter_lt_lex`). A product or sum over strictly
increasing triples of a function of the clusters that is trivial when two consecutive clusters
coincide counts each strictly increasing triple of clusters `(Fintype.card ι) ^ 3` times
(`Fintype.prod_filter_lt_lex_triple`, `Fintype.sum_filter_lt_lex_triple`).

A triple sum `∑ i, ∑ k, ∑ l, c i k l • x i k l` of a coefficient invariant under cyclic
permutations of its indices against a family whose cyclic sums `x i k l + x k l i + x l i k`
vanish is zero (`Fintype.sum_sum_sum_smul_eq_zero_of_cyclic`), in any torsion-free module over a
semiring with cancellation by nonzero scalars in which `3 ≠ 0`.

Multiplying or summing a function of the last nonzero coordinate `j` satisfying a predicate `p`
over all vectors `c : ι → k` that are nonzero on a finset `I` counts each `j` satisfying `p` and
bounding `I` from above `(|k| - 1) ^ #(insert j I) * |k| ^ #{r : ι | r < j ∧ r ∉ I}` times
(`Fintype.prod_by_last_nonzero_coord`, `Fintype.sum_by_last_nonzero_coord`), and
`Fintype.pow_card_mul_pow_card_insert_mul_pow_card_filter_lt_notMem` relates these coefficients for
a finset `I` strictly below `j` to the unconstrained coefficient
`(|k| - 1) * |k| ^ #{r : ι | r < j}`.

Repeating each index `i` of `ι` as often as `Fintype.card (κ i)` via an equivalence
`e : (Σ i, κ i) ≃ α`, the elements whose index satisfies `P` number
`∑ i with P i, Fintype.card (κ i)` (`Fintype.card_filter_equiv_sigma`).

A product over `ι ⊕ ι` of powers of the doubled family `Sum.elim f f` collects the two exponents of
each `f i` (`Fintype.prod_sumElim_pow`, `Fintype.sum_sumElim_nsmul`).
-/

public section

open Finset

namespace Fintype

/-! ### Lexicographic sums and indicator products -/

/-- Deleting a left index from a lexicographic sum of finite types splits the product into
the remaining left indices and the entire right summand. -/
@[to_additive /-- Deleting a left index from a lexicographic sum of finite types splits the sum into
the remaining left indices and the entire right summand. -/]
theorem prod_sumLex_ne_inl {α β S : Type*} [Fintype β] [CommMonoid S] (a : α)
    [Fintype {i : α // i ≠ a}] [Fintype {x : α ⊕ₗ β // x ≠ toLex (Sum.inl a)}]
    (f : {x : α ⊕ₗ β // x ≠ toLex (Sum.inl a)} → S) :
    ∏ x, f x = (∏ i : {i : α // i ≠ a},
        f ⟨toLex (Sum.inl i.val), by simpa using i.property⟩) *
      ∏ j : β, f ⟨toLex (Sum.inr j), by simp⟩ := by
  let e : ({i : α // i ≠ a} ⊕ β) ≃ {x : α ⊕ₗ β // x ≠ toLex (Sum.inl a)} :=
    (Equiv.sumSubtypeNe a).trans (toLex.subtypeEquiv fun _ ↦ by simp)
  have he (x : {i : α // i ≠ a} ⊕ β) :
      (e x).val = toLex (Sum.map Subtype.val id x) := by
    simp only [e, Equiv.trans_apply, Equiv.subtypeEquiv_apply, Equiv.coe_sumSubtypeNe_apply]
  rw [← e.prod_comp f, Fintype.prod_sum_type]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;>
    exact congrArg f (Subtype.ext (by simp only [he, Sum.map_inl, Sum.map_inr, id_eq]))

/-- A product of values `f i` over the indices satisfying `p`, all of which are equal to `d`, is `d`
raised to the number of such indices. -/
@[to_additive sum_ite_eq_card_nsmul /-- A sum of values `f i` over the indices satisfying `p`, all
of which are equal to `d`, is the number of such indices times `d`. -/]
theorem prod_ite_eq_pow_card {ι M : Type*} [Fintype ι] [CommMonoid M] {p : ι → Prop}
    [DecidablePred p] {f : ι → M} {d : M} (hf : ∀ i, p i → f i = d) :
    (∏ i, if p i then f i else 1) = d ^ Fintype.card {i // p i} := by
  rw [Fintype.card_subtype, ← prod_filter]
  exact prod_eq_pow_card fun i hi ↦ hf i (mem_filter.1 hi).2

/-! ### Products and sums over `Fintype.piFinset` boxes -/

/-- Prescribing the values `a m ∈ s m` of the maps in a finite box at the coordinates `m` of a
finset `I` leaves as many maps as the volume of the cells outside `I`. -/
theorem card_filter_piFinset_forall_eq_of_forall_mem {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ m, DecidableEq (κ m)] (s : ∀ m, Finset (κ m)) (I : Finset ι)
    {a : ∀ m ∈ I, κ m} (ha : ∀ m (hm : m ∈ I), a m hm ∈ s m) :
    #{h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} = ∏ m ∈ univ \ I, #(s m) := by
  -- The maps with the prescribed values on `I` form the box with cells `{a m}` on `I`.
  have hbox : {h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} =
      piFinset fun m ↦ if hm : m ∈ I then {a m hm} else s m := by
    grind
  rw [hbox, card_piFinset, ← prod_sdiff (subset_univ I),
    Finset.prod_eq_one (s := I) fun m hm ↦ by simp [hm], mul_one]
  exact Finset.prod_congr rfl fun m hm ↦ by simp [(mem_sdiff.1 hm).2]

/-- The number of functions with prescribed values on a set of coordinates is the size of the
codomain raised to the number of coordinates outside that set. -/
theorem _root_.Finset.card_filter_forall_mem_eq_pow {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (S : Finset ι) (u : ι → α) :
    #{x : ι → α | ∀ i ∈ S, x i = u i} = Fintype.card α ^ (Fintype.card ι - #S) := by
  simpa only [piFinset_univ, Finset.card_univ, Finset.prod_const, Finset.card_univ_sdiff] using
    Fintype.card_filter_piFinset_forall_eq_of_forall_mem
      (fun _ : ι ↦ (univ : Finset α)) S (a := fun i _ ↦ u i) (fun _ _ ↦ mem_univ _)

/-- If every pattern on a fixed coordinate set occurs equally often, its count times
the number of words equals the size of the sample times the size of a cylinder. -/
theorem _root_.Finset.card_filter_mul_card_fun_of_uniform {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (S : Finset ι) (Y : Finset (ι → α))
    (h : ∀ u v : ι → α, #{y ∈ Y | ∀ i ∈ S, y i = u i} = #{y ∈ Y | ∀ i ∈ S, y i = v i})
    (u : ι → α) :
    #{y ∈ Y | ∀ i ∈ S, y i = u i} * Fintype.card (ι → α) =
      #Y * Fintype.card α ^ (Fintype.card ι - #S) := by
  have hc (y : ι → α) :
      #{v : ι → α | ∀ i ∈ S, y i = v i} = Fintype.card α ^ (Fintype.card ι - #S) := by
    simpa only [eq_comm] using S.card_filter_forall_mem_eq_pow y
  rw [Nat.mul_comm, ← card_univ]
  exact card_mul_eq_card_mul (s := univ) (t := Y) (fun (v y : ι → α) ↦ ∀ i ∈ S, y i = v i)
    (fun v _ ↦ h v u) (fun y _ ↦ hc y)

/-- A product of a function of two distinct coordinates over a finite box takes each pair
of values once for every choice of the remaining coordinates. -/
@[to_additive /-- A sum of a function of two distinct coordinates over a finite box counts each pair
of values once for every choice of the remaining coordinates. -/]
theorem prod_piFinset_apply_apply {ι : Type*} {κ : ι → Type*} {M : Type*} [Fintype ι]
    [DecidableEq ι] [CommMonoid M] {i j : ι} (hij : i ≠ j) (s : ∀ m, Finset (κ m))
    (F : κ i → κ j → M) :
    ∏ g ∈ piFinset s, F (g i) (g j) =
      (∏ x ∈ s i, ∏ y ∈ s j, F x y) ^ ∏ k ∈ univ \ {i, j}, #(s k) := by
  classical
  have hfib (p : κ i × κ j) (hp : p ∈ s i ×ˢ s j) :
      #{g ∈ piFinset s | (g i, g j) = p} = ∏ k ∈ univ \ {i, j}, #(s k) := by
    rw [mem_product] at hp
    rw [← card_filter_piFinset_forall_eq_of_forall_mem s {i, j}
      (a := Pi.cons {j} i p.1 fun m hm ↦ (mem_singleton.1 hm).symm ▸ p.2)
      (by grind [Pi.cons_same, Pi.cons_ne])]
    congr 1
    grind [Pi.cons_same, Pi.cons_ne]
  refine (TauCeti.prod_pow_card_filter_eq_prod_comp (s := piFinset s) (t := s i ×ˢ s j)
    (g := fun g ↦ (g i, g j))
    (fun g hg ↦ mem_product.2 ⟨mem_piFinset.1 hg i, mem_piFinset.1 hg j⟩)
    (fun p ↦ F p.1 p.2)).symm.trans ?_
  rw [← prod_product', ← prod_pow]
  exact Finset.prod_congr rfl fun p hp ↦ by rw [hfib p hp]

/-- A product over a finite box splits at one coordinate `i`: for a value `a ∈ s i`, each map in
the box arises exactly once by overwriting the `i`th value of a map in the box taking the value `a`
at `i`. -/
@[to_additive /-- A sum over a finite box splits at one coordinate `i`: for a value `a ∈ s i`, each
map in the box arises exactly once by overwriting the `i`th value of a map in the box taking the
value `a` at `i`. -/]
theorem prod_piFinset_eq_prod_filter_prod_update {ι : Type*} {κ : ι → Type*} {M : Type*}
    [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (s : ∀ m, Finset (κ m)) (i : ι) [DecidableEq (κ i)] {a : κ i} (ha : a ∈ s i)
    (F : (∀ m, κ m) → M) :
    ∏ g ∈ piFinset s, F g =
      ∏ h ∈ piFinset s with h i = a, ∏ x ∈ s i, F (Function.update h i x) := by
  rw [← prod_product']
  refine prod_nbij' (fun g ↦ (Function.update g i a, g i)) (fun q ↦ Function.update q.1 i q.2)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_piFinset, mem_product, mem_filter] at hg ⊢
    exact ⟨⟨fun l ↦ by obtain rfl | h := eq_or_ne l i <;> simp [*, hg l], by simp⟩, hg i⟩
  · rintro ⟨h, x⟩ hq
    simp only [mem_piFinset, mem_product, mem_filter] at hq ⊢
    intro l
    obtain rfl | hl := eq_or_ne l i <;> simp [*, hq.1.1 l]
  · intro g _
    simp
  · rintro ⟨h, x⟩ hq
    simp only [mem_product, mem_filter] at hq
    ext1
    · simp [hq.1.2]
    · simp
  · intro g _
    simp

/-- A product over a finite box splits at two distinct coordinates `i` and `j`: for values
`a ∈ s i` and `b ∈ s j`, each map in the box arises exactly once by overwriting the `i`th and `j`th
values of a map in the box taking the values `a` at `i` and `b` at `j`. -/
@[to_additive /-- A sum over a finite box splits at two distinct coordinates `i` and `j`: for values
`a ∈ s i` and `b ∈ s j`, each map in the box arises exactly once by overwriting the `i`th and `j`th
values of a map in the box taking the values `a` at `i` and `b` at `j`. -/]
theorem prod_piFinset_eq_prod_filter_prod_prod_update {ι : Type*} {κ : ι → Type*} {M : Type*}
    [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {i j : ι} [DecidableEq (κ i)] [DecidableEq (κ j)] (hij : i ≠ j) (s : ∀ m, Finset (κ m))
    {a : κ i} {b : κ j} (ha : a ∈ s i) (hb : b ∈ s j) (F : (∀ m, κ m) → M) :
    ∏ g ∈ piFinset s, F g =
      ∏ h ∈ piFinset s with h i = a ∧ h j = b, ∏ x ∈ s i, ∏ y ∈ s j,
        F (Function.update (Function.update h i x) j y) := by
  have hfib : piFinset (Function.update s j {b}) = {h ∈ piFinset s | h j = b} := by
    classical
    exact (piFinset_update_singleton_eq_filter_piFinset_eq s j hb).trans
      (filter_congr_decidable _ _ _)
  rw [prod_piFinset_eq_prod_filter_prod_update s j hb, ← hfib,
    prod_piFinset_eq_prod_filter_prod_update _ i (a := a) (by simpa [hij]),
    hfib, filter_filter, Function.update_of_ne hij]
  exact Finset.prod_congr (filter_congr fun _ _ ↦ and_comm) fun _ _ ↦ rfl

/-- A product over a finite box splits at three distinct coordinates `i`, `j` and `l`: for values
`a ∈ s i`, `b ∈ s j` and `c ∈ s l`, each map in the box arises exactly once by overwriting the
`i`th, `j`th and `l`th values of a map in the box taking the values `a`, `b` and `c` there. -/
@[to_additive /-- A sum over a finite box splits at three distinct coordinates `i`, `j` and `l`: for
values `a ∈ s i`, `b ∈ s j` and `c ∈ s l`, each map in the box arises exactly once by overwriting
the `i`th, `j`th and `l`th values of a map in the box taking the values `a`, `b` and `c` there. -/]
theorem prod_piFinset_eq_prod_filter_prod_prod_prod_update {ι : Type*} {κ : ι → Type*} {M : Type*}
    [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {i j l : ι} [DecidableEq (κ i)] [DecidableEq (κ j)] [DecidableEq (κ l)] (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (s : ∀ m, Finset (κ m))
    {a : κ i} {b : κ j} {c : κ l} (ha : a ∈ s i) (hb : b ∈ s j) (hc : c ∈ s l)
    (F : (∀ m, κ m) → M) :
    ∏ g ∈ piFinset s, F g =
      ∏ h ∈ piFinset s with h i = a ∧ h j = b ∧ h l = c, ∏ x ∈ s i, ∏ y ∈ s j, ∏ z ∈ s l,
        F (Function.update (Function.update (Function.update h i x) j y) l z) := by
  have hfib : piFinset (Function.update s l {c}) = {h ∈ piFinset s | h l = c} := by
    classical
    exact (piFinset_update_singleton_eq_filter_piFinset_eq s l hc).trans
      (filter_congr_decidable _ _ _)
  rw [prod_piFinset_eq_prod_filter_prod_update s l hc, ← hfib,
    prod_piFinset_eq_prod_filter_prod_prod_update hij _ (a := a) (b := b)
      (by simpa [hil]) (by simpa [hjl]),
    hfib, filter_filter, Function.update_of_ne hil, Function.update_of_ne hjl]
  exact Finset.prod_congr (filter_congr fun _ _ ↦ by tauto) fun _ _ ↦ rfl

/-- The volume of a finite box is the number of maps in the box with prescribed values
`a m ∈ s m` at the coordinates `m` of a finset `I`, times the volume of the cells on `I`. -/
theorem prod_card_eq_card_filter_piFinset_mul_prod {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ m, DecidableEq (κ m)] (s : ∀ m, Finset (κ m)) (I : Finset ι)
    {a : ∀ m ∈ I, κ m} (ha : ∀ m (hm : m ∈ I), a m hm ∈ s m) :
    ∏ m, #(s m) = #{h ∈ piFinset s | ∀ m (hm : m ∈ I), h m = a m hm} * ∏ m ∈ I, #(s m) := by
  rw [card_filter_piFinset_forall_eq_of_forall_mem s I ha, prod_sdiff (subset_univ I)]

/-- The volume of a finite box is the number of maps in the box with a prescribed value `a ∈ s i`
at the coordinate `i`, times the size of the cell at `i`. -/
theorem prod_card_eq_card_filter_piFinset_mul {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] (s : ∀ m, Finset (κ m)) (i : ι) [DecidableEq (κ i)] {a : κ i}
    (ha : a ∈ s i) : ∏ m, #(s m) = #{h ∈ piFinset s | h i = a} * #(s i) := by
  classical
  rw [← prod_erase_mul _ _ (mem_univ i), ← card_filter_piFinset_eq_of_mem s i ha]
  exact congrArg (fun t ↦ #t * #(s i)) (filter_congr_decidable _ _ _)

/-- The volume of a finite box is the number of maps in the box with prescribed values `a ∈ s i`
and `b ∈ s j` at two distinct coordinates `i` and `j`, times the volume of the cells at those
coordinates. -/
theorem prod_card_eq_card_filter_piFinset_mul_mul {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] {i j : ι} [DecidableEq (κ i)] [DecidableEq (κ j)] (hij : i ≠ j)
    (s : ∀ m, Finset (κ m)) {a : κ i} {b : κ j} (ha : a ∈ s i) (hb : b ∈ s j) :
    ∏ m, #(s m) = #{h ∈ piFinset s | h i = a ∧ h j = b} * (#(s i) * #(s j)) := by
  simpa [card_piFinset, mul_assoc] using
    sum_piFinset_eq_sum_filter_sum_sum_update hij s ha hb fun _ ↦ (1 : ℕ)

/-- The volume of a finite box is the number of maps in the box with prescribed values `a ∈ s i`,
`b ∈ s j` and `c ∈ s l` at three distinct coordinates `i`, `j` and `l`, times the volume of the
cells at those coordinates. -/
theorem prod_card_eq_card_filter_piFinset_mul_mul_mul {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [DecidableEq ι] {i j l : ι} [DecidableEq (κ i)] [DecidableEq (κ j)] [DecidableEq (κ l)]
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (s : ∀ m, Finset (κ m)) {a : κ i} {b : κ j}
    {c : κ l} (ha : a ∈ s i) (hb : b ∈ s j) (hc : c ∈ s l) :
    ∏ m, #(s m) =
      #{h ∈ piFinset s | h i = a ∧ h j = b ∧ h l = c} * (#(s i) * #(s j) * #(s l)) := by
  simpa [card_piFinset, mul_assoc] using
    sum_piFinset_eq_sum_filter_sum_sum_sum_update hij hil hjl s ha hb hc fun _ ↦ (1 : ℕ)

/-- **Averaging out one coordinate in a box.** If `a` sums to zero over `s e` and `G` does not
depend on the value of its argument at `e`, then summing `a (f e) * G f` over `piFinset s` gives
zero. -/
theorem sum_piFinset_apply_mul_eq_zero {ι : Type*} {α : ι → Type*} {R : Type*} [Fintype ι]
    [DecidableEq ι] [NonUnitalNonAssocSemiring R] (s : ∀ i, Finset (α i)) (e : ι) {a : α e → R}
    (ha : ∑ v ∈ s e, a v = 0) {G : (∀ i, α i) → R}
    (hG : ∀ f ∈ piFinset s, ∀ v ∈ s e, G (Function.update f e v) = G f) :
    ∑ f ∈ piFinset s, a (f e) * G f = 0 := by
  classical
  rcases (s e).eq_empty_or_nonempty with hse | ⟨w, hw⟩
  · have : piFinset s = ∅ := piFinset_eq_empty.2 ⟨e, hse⟩
    simp [this]
  rw [sum_piFinset_eq_sum_filter_sum_update s e hw]
  refine Finset.sum_eq_zero fun h hh ↦ ?_
  have hh' : h ∈ piFinset s := (mem_filter.1 hh).1
  calc ∑ v ∈ s e, a (Function.update h e v e) * G (Function.update h e v)
      = ∑ v ∈ s e, a v * G h :=
        Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_self, hG h hh' v hv]
    _ = 0 := by rw [← sum_mul, ha, zero_mul]

/-- There are `n!` vectors `r : Fin n → ℕ` with `r i ≤ i` for every `i`. -/
theorem card_piFinset_range_add_one (n : ℕ) :
    #(piFinset fun i : Fin n ↦ range ((i : ℕ) + 1)) = n.factorial := by
  rw [card_piFinset]
  simp only [Finset.card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1), prod_range_add_one_eq_factorial]

/-- **Averaging out one coordinate.** If `a` sums to zero and `G` does not depend on the value of
its argument at `e`, then summing `a (f e) * G f` over all maps `f` gives zero. -/
theorem sum_apply_mul_eq_zero {ι : Type*} {α : ι → Type*} {R : Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [NonUnitalNonAssocSemiring R] (e : ι) {a : α e → R} (ha : ∑ v, a v = 0)
    {G : (∀ i, α i) → R} (hG : ∀ f v, G (Function.update f e v) = G f) :
    ∑ f : ∀ i, α i, a (f e) * G f = 0 := by
  rw [← piFinset_univ]
  exact sum_piFinset_apply_mul_eq_zero (fun _ ↦ univ) e ha fun f _ v _ ↦ hG f v

/-- A product over all maps of the factors at the maps that agree with `f` away from `i`, the
other factors being `1`, is a product over the value at `i`. -/
@[to_additive /-- A sum over all maps of the terms at the maps that agree with `f` away from `i`,
the other terms being `0`, is a sum over the value at `i`. -/]
theorem prod_ite_eq_update {ι : Type*} {α : ι → Type*} {M : Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [DecidableEq (∀ j, α j)] [CommMonoid M] (f : ∀ j, α j) (i : ι)
    (g : (∀ j, α j) → M) :
    ∏ h, (if h = Function.update f i (h i) then g h else 1) = ∏ x, g (Function.update f i x) := by
  rw [← prod_filter]
  have himage : ({h | h = Function.update f i (h i)} : Finset (∀ j, α j)) =
      univ.image (Function.update f i) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hh ↦ ⟨h i, hh.symm⟩, fun ⟨x, hx⟩ ↦ by subst hx; simp⟩
  rw [himage, prod_image fun x _ y _ h ↦ Function.update_injective f i h]

/-! ### Label deviation -/

/-- The deviation, at the label `v`, of the indicator of `v = i` from its mean `1 / |ι|` over
the labels; it is zero unless `p` holds. -/
def labelDev {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing R] (p : Prop)
    [Decidable p] (i v : ι) : R :=
  if p then (if v = i then 1 else 0) - (Fintype.card ι : R)⁻¹ else 0

/-- Where `p` holds, the label deviation is the indicator of `v = i` minus `1 / |ι|`. -/
@[simp]
theorem labelDev_of_pos {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing R] {p : Prop}
    [Decidable p] (hp : p) (i v : ι) :
    labelDev (R := R) p i v = (if v = i then 1 else 0) - (Fintype.card ι : R)⁻¹ :=
  ite_eq_left hp

/-- Where `p` fails, the label deviation vanishes. -/
@[simp]
theorem labelDev_of_neg {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing R] {p : Prop}
    [Decidable p] (hp : ¬p) (i v : ι) : labelDev (R := R) p i v = 0 :=
  ite_eq_right hp

/-- The label deviation is the indicator of `p ∧ v = i` minus a `1 / |ι|` share of the indicator
of `p`. -/
theorem labelDev_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing R] (p : Prop)
    [Decidable p] (i v : ι) :
    labelDev (R := R) p i v =
      (if p ∧ v = i then 1 else 0) - (if p then 1 else 0) / (Fintype.card ι : R) := by
  by_cases hp : p <;> simp [hp, div_eq_mul_inv]

/-- If the label count has nonzero cast, the label deviations sum to zero over the labels. -/
@[simp]
theorem sum_labelDev {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing R]
    [NeZero (Fintype.card ι : R)] (p : Prop) [Decidable p] (i : ι) :
    ∑ v, labelDev (R := R) p i v = 0 := by
  by_cases hp : p
  · simp [hp, sum_sub_distrib, mul_inv_cancel₀ (NeZero.ne (Fintype.card ι : R))]
  · simp [hp]

/-- The label deviation has absolute value at most one. -/
theorem abs_labelDev_le_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing R]
    [LinearOrder R] [IsOrderedRing R] (p : Prop) [Decidable p] (i v : ι) :
    |labelDev (R := R) p i v| ≤ 1 := by
  have : Nonempty ι := ⟨i⟩
  have hq : (1 : R) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h₀ : 0 < (Fintype.card ι : R)⁻¹ := inv_pos.2 (zero_lt_one.trans_le hq)
  have h₁ : (Fintype.card ι : R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  by_cases hp : p
  · rw [labelDev_of_pos hp]
    split_ifs <;> rw [abs_le]
    · exact ⟨le_trans (by simp) (sub_nonneg.2 h₁), sub_le_self 1 h₀.le⟩
    · rw [zero_sub]
      exact ⟨neg_le_neg h₁, (neg_nonpos.2 h₀.le).trans zero_le_one⟩
  · simp [hp]

/-! ### Double sums over coordinate updates -/

open Function in
/-- A double sum of a function of twice updated families splits into its diagonal, where the
second update overwrites the first, and its off-diagonal part. -/
theorem sum_sum_update_update {ι P Q : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid Q]
    (B : (ι → P) → Q) (u a : ι → P) (c : ι → ι → P) :
    ∑ i, ∑ k, B (update (update u i (a i)) k (c i k)) =
      ∑ i, B (update u i (c i i)) +
        ∑ i, ∑ k, if k = i then 0 else B (update (update u i (a i)) k (c i k)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (k : ι) : B (update (update u i (a i)) k (c i k)) =
      (if k = i then B (update (update u i (a i)) k (c i k)) else 0) +
        (if k = i then 0 else B (update (update u i (a i)) k (c i k))) := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

open Function in
/-- In the off-diagonal part of a double sum of a function of twice updated families, the two
families may be exchanged, since updating two different slots does not depend on the order. -/
theorem sum_sum_ite_update_update_comm {ι P Q : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid Q] (B : (ι → P) → Q) (u a b : ι → P) :
    ∑ i, ∑ k, (if k = i then 0 else B (update (update u i (a i)) k (b k))) =
      ∑ i, ∑ k, (if k = i then 0 else B (update (update u i (b i)) k (a k))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k i with rfl | hki
  · simp
  · simp only [hki, hki.symm, ↓reduceIte]
    rw [update_comm hki.symm]

/-! ### Tuples on `Fin (n + 1)` -/

/-- A product over the maps on `Fin (n + 1)` splits as a product over their restrictions to the
first `n` coordinates and over their last values, glued back together with `Fin.snoc`. -/
@[to_additive /-- A sum over the maps on `Fin (n + 1)` splits as a sum over their restrictions to
the first `n` coordinates and over their last values, glued back together with `Fin.snoc`. -/]
theorem prod_fin_snoc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Fintype (α i)] {M : Type*}
    [CommMonoid M] (f : (∀ i, α i) → M) :
    ∏ s, f s = ∏ t : ∀ i : Fin n, α i.castSucc, ∏ y : α (Fin.last n), f (Fin.snoc t y) := by
  rw [← (Fin.snocEquiv α).prod_comp, Fintype.prod_prod_type, prod_comm]
  simp only [Fin.snocEquiv_apply]

/-! ### Filtered products over products and lexicographic products -/

/-- **Families of pairs are pairs of families.** A family `r : ι → X × Y` whose components satisfy
`pX` and `pY` is a family `u : ι → X` satisfying `pX` together with a family `v : ι → Y` satisfying
`pY`, so a product over the former is an iterated product over the latter. -/
@[to_additive sum_arrow_prod_filter /-- **Families of pairs are pairs of families.** A family
`r : ι → X × Y` whose components satisfy `pX` and `pY` is a family `u : ι → X` satisfying `pX`
together with a family `v : ι → Y` satisfying `pY`, so a sum over the former is an iterated sum over
the latter. -/]
theorem prod_arrow_prod_filter {ι X Y M : Type*} [Fintype (ι → X × Y)] [Fintype (ι → X)]
    [Fintype (ι → Y)] [CommMonoid M] (pX : (ι → X) → Prop) (pY : (ι → Y) → Prop)
    [DecidablePred pX] [DecidablePred pY] (g : (ι → X × Y) → M) :
    ∏ r : ι → X × Y with pX (fun t => (r t).1) ∧ pY (fun t => (r t).2), g r =
      ∏ u : ι → X with pX u, ∏ v : ι → Y with pY v, g fun t => (u t, v t) := by
  rw [Finset.prod_filter,
    ← (Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => Y)).symm.prod_comp,
    Fintype.prod_prod_type, Finset.prod_filter]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Finset.prod_filter]
  split_ifs with hu
  · exact Finset.prod_congr rfl fun v _ => if_congr (by simp [hu]) rfl rfl
  · exact Finset.prod_eq_one fun v _ => ite_eq_right fun h => hu (by simpa using h.1)

/-- **Paths of pairs are pairs of paths.** A family `r : ι → X × Y` with prescribed values `p` at
`i` and `q` at `j` is a family `u : ι → X` with values `p.1` and `q.1` there together with a family
`v : ι → Y` with values `p.2` and `q.2`. This is `Fintype.prod_arrow_prod_filter` for conditions on
two values. -/
@[to_additive sum_arrow_prod_filter_apply_eq /-- **Paths of pairs are pairs of paths.** A family
`r : ι → X × Y` with prescribed values `p` at `i` and `q` at `j` is a family `u : ι → X` with values
`p.1` and `q.1` there together with a family `v : ι → Y` with values `p.2` and `q.2`. For
`ι = Fin (n + 1)`, `i = 0` and `j = Fin.last n`, this splits a sum over the paths of pairs from `p`
to `q` into sums over paths in each factor. This is `Fintype.sum_arrow_prod_filter` for conditions
on two values. -/]
theorem prod_arrow_prod_filter_apply_eq {ι X Y M : Type*} [Fintype (ι → X × Y)] [Fintype (ι → X)]
    [Fintype (ι → Y)] [DecidableEq X] [DecidableEq Y] [CommMonoid M] (i j : ι) (p q : X × Y)
    (g : (ι → X × Y) → M) :
    ∏ r : ι → X × Y with r i = p ∧ r j = q, g r =
      ∏ u : ι → X with u i = p.1 ∧ u j = q.1,
        ∏ v : ι → Y with v i = p.2 ∧ v j = q.2, g fun t => (u t, v t) := by
  rw [← prod_arrow_prod_filter (fun u => u i = p.1 ∧ u j = q.1) (fun v => v i = p.2 ∧ v j = q.2)]
  refine Finset.prod_congr (Finset.filter_congr fun r _ => ?_) fun _ _ => rfl
  rw [Prod.ext_iff, Prod.ext_iff, and_and_and_comm]

/-- A product over pairs `(x, y) : (α × β) × (γ × δ)` whose first coordinates satisfy `r x.1 y.1`
splits over pairs `e : α × γ` satisfying `r e.1 e.2` and both second coordinates in `β` and `δ`. -/
@[to_additive /-- A sum over pairs `(x, y) : (α × β) × (γ × δ)` whose first coordinates satisfy
`r x.1 y.1` splits over pairs `e : α × γ` satisfying `r e.1 e.2` and both second coordinates in
`β` and `δ`. -/]
theorem prod_filter_fst {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [CommMonoid M] (r : α → γ → Prop) [DecidableRel r] (f : (α × β) × (γ × δ) → M) :
    (∏ p : (α × β) × (γ × δ) with r p.1.1 p.2.1, f p) =
      ∏ e : α × γ with r e.1 e.2, ∏ b : β, ∏ d : δ, f ((e.1, b), (e.2, d)) := by
  have hbij : (∏ p : (α × β) × (γ × δ) with r p.1.1 p.2.1, f p) =
      ∏ q ∈ ({e : α × γ | r e.1 e.2} : Finset (α × γ)) ×ˢ (univ : Finset (β × δ)),
        f ((q.1.1, q.2.1), (q.1.2, q.2.2)) :=
    Finset.prod_equiv (Equiv.prodProdProdComm α β γ δ) (by simp) (by simp)
  rw [hbij, prod_product]
  exact Finset.prod_congr rfl fun _ _ ↦ Fintype.prod_prod_type _

/-- On a lexicographic product `V ×ₗ ι` over an irreflexive base `V`, a product over strictly
increasing pairs `p.1 < p.2` splits into intra-cluster pairs `(toLex (v, q.1), toLex (v, q.2))`
with `q.1 < q.2` and inter-cluster pairs `(toLex (e.1, a), toLex (e.2, b))` with `e.1 < e.2`. -/
@[to_additive /-- On a lexicographic product `V ×ₗ ι` over an irreflexive base `V`, a sum over
strictly increasing pairs `p.1 < p.2` splits into intra-cluster pairs
`(toLex (v, q.1), toLex (v, q.2))` with `q.1 < q.2` and inter-cluster pairs
`(toLex (e.1, a), toLex (e.2, b))` with `e.1 < e.2`. -/]
theorem prod_filter_lt_lex {V ι M : Type*} [Fintype V] [LT V] [Std.Irrefl (α := V) (· < ·)]
    [DecidableLT V] [Fintype ι] [LT ι] [DecidableLT ι] [DecidableLT (V ×ₗ ι)] [CommMonoid M]
    (f : (V ×ₗ ι) × (V ×ₗ ι) → M) :
    (∏ p : (V ×ₗ ι) × (V ×ₗ ι) with p.1 < p.2, f p) =
      (∏ v : V, ∏ q : ι × ι with q.1 < q.2, f (toLex (v, q.1), toLex (v, q.2))) *
        ∏ e : V × V with e.1 < e.2, ∏ a : ι, ∏ b : ι, f (toLex (e.1, a), toLex (e.2, b)) := by
  classical
  have hsub : ({p : (V ×ₗ ι) × (V ×ₗ ι) | (ofLex p.1).1 < (ofLex p.2).1} :
        Finset ((V ×ₗ ι) × (V ×ₗ ι))) ⊆
      ({p : (V ×ₗ ι) × (V ×ₗ ι) | p.1 < p.2} : Finset ((V ×ₗ ι) × (V ×ₗ ι))) := fun _ hp ↦ by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact Prod.Lex.lt_iff.mpr (Or.inl hp)
  rw [← prod_sdiff hsub]
  congr 1
  · have hintra : (∏ p ∈ ({p : (V ×ₗ ι) × (V ×ₗ ι) | p.1 < p.2} :
          Finset ((V ×ₗ ι) × (V ×ₗ ι))) \
        ({p : (V ×ₗ ι) × (V ×ₗ ι) | (ofLex p.1).1 < (ofLex p.2).1} :
          Finset ((V ×ₗ ι) × (V ×ₗ ι))), f p) =
        ∏ r ∈ (univ : Finset V) ×ˢ ({q : ι × ι | q.1 < q.2} : Finset (ι × ι)),
          f (toLex (r.1, r.2.1), toLex (r.1, r.2.2)) := by
      refine (prod_bij (fun r _ ↦ (toLex (r.1, r.2.1), toLex (r.1, r.2.2)))
        (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [mem_product, mem_filter, mem_univ, true_and, mem_sdiff, Prod.Lex.lt_iff,
          ofLex_toLex, irrefl, false_or, true_and, not_false_eq_true, and_true] at hr ⊢
        exact hr
      · simp only [Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq] at h
        ext <;> simp [h]
      · simp only [mem_sdiff, mem_filter, mem_univ, true_and, Prod.Lex.lt_iff] at hp
        rcases hp with ⟨hlt | ⟨heq, hlt₂⟩, hnot⟩
        · exact absurd hlt hnot
        · refine ⟨((ofLex p.1).1, ((ofLex p.1).2, (ofLex p.2).2)), by simp [hlt₂], ?_⟩
          exact Prod.ext (by simp) (by simp [heq])
    rw [hintra, prod_product]
  · have hinter : (∏ p : (V ×ₗ ι) × (V ×ₗ ι) with (ofLex p.1).1 < (ofLex p.2).1, f p) =
        ∏ p : (V × ι) × (V × ι) with p.1.1 < p.2.1, f (toLex p.1, toLex p.2) :=
      Finset.prod_equiv (Equiv.prodCongr ofLex ofLex) (by simp) (by simp)
    rw [hinter, prod_filter_fst]

/-- On a lexicographic product `V ×ₗ ι`, a product over strictly increasing triples of a function
of the clusters `(ofLex x).1` that is trivial as soon as two consecutive clusters coincide takes
each strictly increasing triple of clusters `(Fintype.card ι) ^ 3` times. -/
@[to_additive /-- On a lexicographic product `V ×ₗ ι`, a sum over strictly increasing triples of a
function of the clusters `(ofLex x).1` that vanishes as soon as two consecutive clusters coincide
counts each strictly increasing triple of clusters `(Fintype.card ι) ^ 3` times. -/]
theorem prod_filter_lt_lex_triple {V ι M : Type*} [Fintype V] [LT V] [DecidableLT V]
    [Fintype ι] [LT ι] [DecidableLT (V ×ₗ ι)] [CommMonoid M] (g : V × V × V → M)
    (hg₁ : ∀ i k, g (i, i, k) = 1) (hg₂ : ∀ i j, g (i, j, j) = 1) :
    ∏ p : (V ×ₗ ι) × (V ×ₗ ι) × (V ×ₗ ι) with p.1 < p.2.1 ∧ p.2.1 < p.2.2,
        g ((ofLex p.1).1, (ofLex p.2.1).1, (ofLex p.2.2).1) =
      (∏ t : V × V × V with t.1 < t.2.1 ∧ t.2.1 < t.2.2, g t) ^ (Fintype.card ι ^ 3) := by
  -- A triple contributes trivially whenever two consecutive clusters coincide.
  have hsub : ({p | (ofLex p.1).1 < (ofLex p.2.1).1 ∧ (ofLex p.2.1).1 < (ofLex p.2.2).1} :
        Finset ((V ×ₗ ι) × (V ×ₗ ι) × (V ×ₗ ι))) ⊆
      ({p | p.1 < p.2.1 ∧ p.2.1 < p.2.2} : Finset ((V ×ₗ ι) × (V ×ₗ ι) × (V ×ₗ ι))) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨Prod.Lex.lt_iff.mpr (Or.inl hp.1), Prod.Lex.lt_iff.mpr (Or.inl hp.2)⟩
  rw [← Finset.prod_subset hsub fun p hp hnot ↦ ?_]
  · -- Split each vertex into its cluster and its position inside the cluster.
    let e : (V ×ₗ ι) × (V ×ₗ ι) × (V ×ₗ ι) ≃ (V × V × V) × (ι × ι × ι) :=
      { toFun p := (((ofLex p.1).1, (ofLex p.2.1).1, (ofLex p.2.2).1),
          (ofLex p.1).2, (ofLex p.2.1).2, (ofLex p.2.2).2)
        invFun q := (toLex (q.1.1, q.2.1), toLex (q.1.2.1, q.2.2.1), toLex (q.1.2.2, q.2.2.2))
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_pow]
    refine (Fintype.prod_equiv e _
      (fun q ↦ if q.1.1 < q.1.2.1 ∧ q.1.2.1 < q.1.2.2 then g q.1 else 1) fun _ ↦ rfl).trans ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, pow_three]
  · simp only [mem_filter, mem_univ, true_and, not_and_or] at hp hnot
    rcases hnot with h | h
    · rw [((Prod.Lex.lt_iff.mp hp.1).resolve_left h).1]; exact hg₁ _ _
    · rw [((Prod.Lex.lt_iff.mp hp.2).resolve_left h).1]; exact hg₂ _ _

/-! ### Cyclic triple sums -/

/-- **Cyclic sums.** If the coefficient `c` is invariant under the cyclic permutation of its three
indices and the family `x` has vanishing cyclic sums, `x i k l + x k l i + x l i k = 0`, then
`∑ i, ∑ k, ∑ l, c i k l • x i k l = 0`. -/
theorem sum_sum_sum_smul_eq_zero_of_cyclic {ι R W : Type*} [Fintype ι] [Semiring R]
    [IsCancelMulZero R] [AddCommMonoid W] [Module R W] [Module.IsTorsionFree R W] [NeZero (3 : R)]
    (c : ι → ι → ι → R) (x : ι → ι → ι → W)
    (hc : ∀ i k l, c k l i = c i k l)
    (hx : ∀ i k l, x i k l + x k l i + x l i k = 0) :
    ∑ i, ∑ k, ∑ l, c i k l • x i k l = 0 := by
  -- Apply the same rotation twice to account for both cyclic shifts of `x`.
  have rotate (y : ι → ι → ι → W) :
      ∑ i, ∑ k, ∑ l, c i k l • y k l i = ∑ i, ∑ k, ∑ l, c i k l • y i k l := by
    calc ∑ i, ∑ k, ∑ l, c i k l • y k l i = ∑ i, ∑ k, ∑ l, c k l i • y k l i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun l _ ↦ by rw [hc i k l]
      _ = ∑ k, ∑ l, ∑ i, c k l i • y k l i := Finset.sum_comm_cycle.symm
  apply (smul_eq_zero_iff_right (NeZero.ne (3 : R))).mp
  have h : ∑ i, ∑ k, ∑ l, c i k l • (x i k l + x k l i + x l i k) = 0 := by simp [hx]
  simpa only [ofNat_smul_eq_nsmul, three_nsmul, add_assoc, smul_add, Finset.sum_add_distrib,
    rotate x, rotate (fun i k l ↦ x k l i)] using h

/-! ### Grouping vectors by last nonzero coordinate -/

/-- Multiplying `a j` over the last nonzero coordinate `j` satisfying `p` of all vectors `c : ι → k`
that are nonzero on a finset `I`: each `j` satisfying `p` and bounding `I` from above occurs
`(|k| - 1) ^ #(insert j I) * |k| ^ #{r : ι | r < j ∧ r ∉ I}` times.

Adapted from `New.sum_by_last_nonzero_coord` in `src/Lib/LocalGL/Iwahori/SphericalExponents.lean`
of `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), generalized to an arbitrary predicate `p` and commutative monoids. -/
@[to_additive /-- Summing `a j` over the last nonzero coordinate `j`
satisfying `p` of all vectors `c : ι → k` that are nonzero on a finset `I`: each `j` satisfying `p`
and bounding `I` from above occurs `(|k| - 1) ^ #(insert j I) * |k| ^ #{r : ι | r < j ∧ r ∉ I}`
times.

Adapted from `New.sum_by_last_nonzero_coord` in `src/Lib/LocalGL/Iwahori/SphericalExponents.lean`
of `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), generalized to an arbitrary predicate `p`. -/]
theorem prod_by_last_nonzero_coord {k ι M : Type*} [Zero k] [Fintype k] [DecidableEq k]
    [Fintype ι] [LinearOrder ι] [CommMonoid M] (p : ι → Prop) [DecidablePred p] (I : Finset ι)
    (a : ι → M) :
    ∏ c : ι → k with ∀ s ∈ I, c s ≠ 0,
      ∏ j : ι with p j ∧ c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∏ j : ι with p j ∧ ∀ s ∈ I, s ≤ j,
        a j ^ ((Fintype.card k - 1) ^ #(insert j I) *
          Fintype.card k ^ #{r : ι | r < j ∧ r ∉ I}) := by
  let allowed (j r : ι) : Finset k :=
    if r ∈ insert j I then univ.erase 0 else if j < r then {0} else univ
  refine (Finset.prod_comm' (s' := fun j ↦ Fintype.piFinset (allowed j)) fun c j ↦ ?_).trans
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed]; grind
  · rw [prod_const, Fintype.card_piFinset]
    congr 1
    let below : Finset ι := univ.filter fun r ↦ r < j ∧ r ∉ I
    have hdisj : Disjoint (insert j I) below := by rw [disjoint_left]; grind
    calc ∏ r : ι, #(allowed j r)
        = ∏ r ∈ insert j I ∪ below, #(allowed j r) := by
          refine (Finset.prod_subset (subset_univ _) fun r _ hr ↦ ?_).symm
          have hr1 : r ∉ insert j I := fun h ↦ hr (mem_union_left _ h)
          have hjr : j < r := by grind
          simp only [allowed, ite_eq_right hr1, ite_eq_left hjr, card_singleton]
      _ = (∏ r ∈ insert j I, #(allowed j r)) * ∏ r ∈ below, #(allowed j r) := prod_union hdisj
      _ = (Fintype.card k - 1) ^ #(insert j I) * Fintype.card k ^ #below := by
          congr 1
          · rw [← prod_const]
            exact Finset.prod_congr rfl fun r hr ↦ by simp only [allowed, ite_eq_left hr,
              card_erase_of_mem (mem_univ (0 : k)), card_univ]
          · rw [← prod_const]
            exact Finset.prod_congr rfl fun r hr ↦ by
              have hlt : r < j := (mem_filter.mp hr).right.left
              have hr1 : r ∉ insert j I := by grind
              simp only [allowed, ite_eq_right hr1, ite_eq_right (not_lt.mpr hlt.le), card_univ]

/-- For a finset `I` of indices strictly below `j` in an irreflexive finite type `ι`, multiplying
the counting coefficient `b ^ #(insert j I) * a ^ #{r | r < j ∧ r ∉ I}` by `a ^ #I` recovers
`b ^ #I * (b * a ^ #{r | r < j})`. -/
@[to_additive card_nsmul_add_card_insert_nsmul_add_card_filter_lt_notMem_nsmul
/-- For a finset `I` of indices strictly below `j` in an irreflexive finite type `ι`,
adding `#I • a` to `#(insert j I) • b + #{r | r < j ∧ r ∉ I} • a` recovers
`#I • b + (b + #{r | r < j} • a)`. -/]
theorem pow_card_mul_pow_card_insert_mul_pow_card_filter_lt_notMem {ι M : Type*} [Fintype ι]
    [LT ι] [Std.Irrefl (α := ι) (· < ·)] [DecidableLT ι] [DecidableEq ι] [CommMonoid M] (a b : M)
    {I : Finset ι} {j : ι} (hI : ∀ s ∈ I, s < j) :
    a ^ #I * (b ^ #(insert j I) * a ^ #{r : ι | r < j ∧ r ∉ I}) =
      b ^ #I * (b * a ^ #{r : ι | r < j}) := by
  have hj : j ∉ I := fun h ↦ irrefl j (hI j h)
  have hsub : (univ.filter fun r : ι ↦ r < j ∧ r ∉ I) = (univ.filter fun r : ι ↦ r < j) \ I := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  have hcard : #{r : ι | r < j ∧ r ∉ I} + #I = #{r : ι | r < j} := by
    rw [hsub]
    exact card_sdiff_add_card_eq_card fun s hs ↦ mem_filter.mpr ⟨mem_univ s, hI s hs⟩
  rw [card_insert_of_notMem hj, pow_succ, ← hcard, pow_add]
  ac_rfl

/-! ### Cardinality along a sigma equivalence -/

/-- Repeating each index `i` of `ι` as often as the cardinality of `κ i`, in some enumeration `e` of
the resulting sigma type, the members `a` whose index satisfies `P` number
`∑ i with P i, Fintype.card (κ i)`. -/
theorem card_filter_equiv_sigma {ι α : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)]
    [Fintype α] (e : (Σ i, κ i) ≃ α) (P : ι → Prop) [DecidablePred P] :
    #{a : α | P (e.symm a).1} = ∑ i ∈ {i | P i}, Fintype.card (κ i) := by
  rw [Finset.card_equiv e.symm (t := {x : (Σ i, κ i) | P x.1}) (by simp), Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-! ### Sums against a weight equal to `1` at one index -/

/-- Summing `f a` against the weight `1` at `a = e` and `W` elsewhere gives `W ∑_a f a` plus
`(1 - W) f e`. -/
theorem sum_mul_ite_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (f : ι → R)
    (e : ι) (W : R) :
    ∑ a, f a * (if a = e then 1 else W) = W * ∑ a, f a + (1 - W) * f e := by
  have h (a : ι) : (if a = e then (1 : R) else W) = W + if a = e then 1 - W else 0 := by
    split_ifs <;> ring
  simp only [h, mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_mul, sum_ite_eq']
  ring

/-! ### Products over a doubled index type -/

/-- A product over `ι ⊕ ι` of powers of the doubled family `Sum.elim f f` is the product over `ι`
of `f i` raised to the sum of the two exponents at `Sum.inl i` and `Sum.inr i`. -/
@[to_additive /-- A sum over `ι ⊕ ι` of multiples of the doubled family `Sum.elim f f` is the sum
over `ι` of `f i` multiplied by the sum of the two coefficients at `Sum.inl i` and `Sum.inr i`. -/]
theorem prod_sumElim_pow {ι M : Type*} [Fintype ι] [CommMonoid M] (f : ι → M)
    (γ : ι ⊕ ι → ℕ) :
    ∏ k, Sum.elim f f k ^ γ k = ∏ i, f i ^ (γ ∘ Sum.inl + γ ∘ Sum.inr) i := by
  simp [Fintype.prod_sum_type, ← prod_mul_distrib, pow_add]

end Fintype
