/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.GroupTheory.Perm.SwapFactors
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Abel
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.Logic.Equiv.Sum

/-!
# The cycles of a permutation acting separately on the two halves of a sum

`Equiv.Perm.sumCongr σ τ` permutes `α ⊕ β` by `σ` on the left summand and by `τ` on the right
one. Every cycle stays inside one of the two halves, so all the cycle data simply concatenates.

## Main results

* `Equiv.Perm.cycleType_sumCongr`, `Equiv.Perm.card_supportFinset_sumCongr`,
  `Equiv.Perm.parts_partition_sumCongr`: the cycle type, the number of moved points and the parts
  of the full, fixed-point-aware partition are additive.
* `Equiv.Perm.orbitCount_sumCongr`: so is the number of orbits, fixed points included, if it is
  finite for both permutations.
* `Equiv.Perm.sameCycleQuotientSumCongrEquiv`: the cycle quotient decomposes as the sum of
  the cycle quotients of the two summands.
* `Equiv.Perm.orbitCount_sumCongr_one_mul_swap_mul_swap_mul_swap_mul_swap`: splicing four
  adjoined fixed points into the orbits of a permutation leaves its number of orbits.
* `Equiv.Perm.isCycleOn_sumCongr_mul_swap_fiber`: one transposition splices a whole finite cycle
  of the right summand into a cycle of the left one.
* `Equiv.Perm.exists_sumCongr_one_eq_iff`, `Equiv.Perm.exists_one_sumCongr_eq_iff`: the permutations
  of the form `sumCongr τ 1` are those that fix the right summand, and likewise for `sumCongr 1 τ`.
* `Equiv.Perm.sumCongr_zpow`, `Equiv.Perm.sumCongr_pow`: powers are taken summandwise.
* `Equiv.Perm.minimalPeriod_sumCongr_inl`, `Equiv.Perm.minimalPeriod_sumCongr_inr`: so are the
  lengths of the cycles.
* `Equiv.Perm.sameCycle_sumCongr_inl`, `Equiv.Perm.sameCycle_sumCongr_inr`: two points of one
  summand share a cycle exactly when they share a cycle of the permutation of that summand.
* `Equiv.Perm.IsCycleOn.sumCongr_inl`, `Equiv.Perm.IsCycleOn.sumCongr_inr`: so a cycle of one
  summand on a set is a cycle of the sum permutation on the copy of that set.
* `Equiv.Perm.isCycleOn_sumCongr_fiber`: adjoining a whole cycle as one new fibre keeps a
  permutation a cycle on every fibre.
* `Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber`: splicing two adjoined fixed points
  after a point `a` keeps a permutation a cycle on every fibre, when both new points join the
  fibre of `a`; `Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self` and its companions
  evaluate the spliced permutation and its inverse.
* `Equiv.Perm.existsUnique_sameCycle_sumCongr`: representatives of the cycles of the two summands
  together represent the cycles of the sum.
* `Equiv.Perm.exists_sumCongr_mul_prodCongrLeft_of_commute_sumSwap`: a permutation of `α ⊕ α`
  commuting with `Sum.swap` factors into `Equiv.Perm.sumCongr π π` and a fibrewise permutation
  along `Equiv.boolProdEquivSum α`.
* `Equiv.Perm.sign_sumComm`: the sign of `Equiv.sumComm α α` is `(-1) ^ Fintype.card α`.
* `Equiv.Perm.finSumPerm`: the same construction read on `Fin (m + n)` through
  `finSumFinEquiv`, with `Equiv.Perm.finSumPermHom` packaging it as a monoid homomorphism from
  `Equiv.Perm (Fin m) × Equiv.Perm (Fin n)`, and with the two cycle-counting results transported.
* `Equiv.Perm.finSumPermHom_injective`: a block permutation determines its two blocks, so
  `Equiv.Perm.finSumPermEquivRange` identifies `Equiv.Perm (Fin m) × Equiv.Perm (Fin n)` with the
  block subgroup, of order `m! n!` (`Equiv.Perm.card_range_finSumPermHom`), whose elements are
  characterized by preserving `{x | (x : ℕ) < m}` (`Equiv.Perm.mem_range_finSumPermHom_iff`).
* `Equiv.Perm.sign_finSumPerm`: its sign is the product of the signs of the two blocks.
* `Equiv.Perm.sum_sum_mul_finSumPerm`: summing over all permutations composed with all block
  permutations counts each permutation `m! n!` times.
* `Equiv.Perm.finRotate_add_eq_swap_mul_finSumPerm`: the cyclic rotation of `Fin (m + n)` is the
  blockwise rotation followed by one transposition between the blocks.
* `Fin.append_comp_finSumPerm`: it permutes the two halves of an appended tuple separately.
-/

public section

namespace Equiv.Perm

open Equiv TauCeti

variable {α β : Type*}

/-! ### Splitting a sum permutation into its two halves -/

/-- A permutation of the left summand, extended by the identity, is the extension of its domain
along `Equiv.sumIsLeft`. -/
theorem sumCongr_one_eq_extendDomain (σ : Perm α) :
    Perm.sumCongr σ (1 : Perm β) =
      σ.extendDomain (Equiv.sumIsLeft (α := α) (β := β)).symm := by
  refine Equiv.ext fun x => ?_
  match x with
  | Sum.inl a =>
    simpa using
      (σ.extendDomain_apply_image (Equiv.sumIsLeft (α := α) (β := β)).symm a).symm
  | Sum.inr b =>
    rw [Perm.extendDomain_apply_not_subtype _ _ (by simp)]
    rfl

/-- A permutation of the right summand, extended by the identity, is the extension of its domain
along `Equiv.sumIsRight`. -/
theorem one_sumCongr_eq_extendDomain (τ : Perm β) :
    Perm.sumCongr (1 : Perm α) τ =
      τ.extendDomain (Equiv.sumIsRight (α := α) (β := β)).symm := by
  refine Equiv.ext fun x => ?_
  match x with
  | Sum.inl a =>
    rw [Perm.extendDomain_apply_not_subtype _ _ (by simp)]
    rfl
  | Sum.inr b =>
    simpa using
      (τ.extendDomain_apply_image (Equiv.sumIsRight (α := α) (β := β)).symm b).symm

/-- A permutation of a sum type extends a permutation of the left summand by the identity iff it
fixes the right summand. -/
theorem exists_sumCongr_one_eq_iff {σ : Perm (α ⊕ β)} :
    (∃ τ : Perm α, Perm.sumCongr τ 1 = σ) ↔ ∀ b, σ (.inr b) = .inr b := by
  refine ⟨by rintro ⟨τ, rfl⟩ b; simp, fun h ↦ ?_⟩
  let e := (sumComm β α).trans (σ.trans (sumComm α β))
  have he (b : β) : e (.inl b) = .inl b := by simp [e, h]
  refine ⟨e.sumRestrictRight he, Equiv.ext ?_⟩
  rintro (a | b)
  · rw [Perm.sumCongr_apply, Sum.map_inl, ← Sum.swap_inr, inr_sumRestrictRight_apply]
    simp [e]
  · simp [h]

/-- A permutation of a sum type extends a permutation of the right summand by the identity iff it
fixes the left summand. -/
theorem exists_one_sumCongr_eq_iff {σ : Perm (α ⊕ β)} :
    (∃ τ : Perm β, Perm.sumCongr 1 τ = σ) ↔ ∀ a, σ (.inl a) = .inl a :=
  ⟨by rintro ⟨τ, rfl⟩ a; simp, fun h ↦
    ⟨σ.sumRestrictRight h, DFunLike.coe_injective (σ.coe_eq_sumMap_sumRestrictRight h).symm⟩⟩

/-- The two halves of a sum permutation are disjoint: each of them fixes everything the other
can move. -/
theorem disjoint_sumCongr_one_one_sumCongr (σ : Perm α) (τ : Perm β) :
    Perm.Disjoint (Perm.sumCongr σ (1 : Perm β)) (Perm.sumCongr (1 : Perm α) τ) := by
  rw [Perm.disjoint_iff_eq_or_eq]
  rintro (a | b)
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The powers of a sum permutation are taken separately on the two summands. -/
@[simp]
theorem sumCongr_zpow (σ : Perm α) (τ : Perm β) (k : ℤ) :
    Perm.sumCongr σ τ ^ k = Perm.sumCongr (σ ^ k) (τ ^ k) := by
  simpa using (map_zpow (Perm.sumCongrHom α β) (σ, τ) k).symm

/-- The natural powers of a sum permutation are taken separately on the two summands. -/
@[simp]
theorem sumCongr_pow (σ : Perm α) (τ : Perm β) (k : ℕ) :
    Perm.sumCongr σ τ ^ k = Perm.sumCongr (σ ^ k) (τ ^ k) := by
  simpa using (map_pow (Perm.sumCongrHom α β) (σ, τ) k).symm

/-- A point of the left summand has the same period under `Equiv.Perm.sumCongr σ τ` as under
`σ`. -/
@[simp]
theorem minimalPeriod_sumCongr_inl (σ : Perm α) (τ : Perm β) (a : α) :
    Function.minimalPeriod (Perm.sumCongr σ τ) (.inl a) = Function.minimalPeriod σ a :=
  Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow]

/-- A point of the right summand has the same period under `Equiv.Perm.sumCongr σ τ` as under
`τ`. -/
@[simp]
theorem minimalPeriod_sumCongr_inr (σ : Perm α) (τ : Perm β) (b : β) :
    Function.minimalPeriod (Perm.sumCongr σ τ) (.inr b) = Function.minimalPeriod τ b :=
  Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow]

/-- Two points of the left summand lie in one cycle of `Equiv.Perm.sumCongr σ τ` exactly when they
lie in one cycle of `σ`. -/
@[simp]
theorem sameCycle_sumCongr_inl {σ : Perm α} {τ : Perm β} {a b : α} :
    (Perm.sumCongr σ τ).SameCycle (.inl a) (.inl b) ↔ σ.SameCycle a b :=
  exists_congr fun k => by
    rw [Perm.sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]

/-- Two points of the right summand lie in one cycle of `Equiv.Perm.sumCongr σ τ` exactly when
they lie in one cycle of `τ`. -/
@[simp]
theorem sameCycle_sumCongr_inr {σ : Perm α} {τ : Perm β} {a b : β} :
    (Perm.sumCongr σ τ).SameCycle (.inr a) (.inr b) ↔ τ.SameCycle a b :=
  exists_congr fun k => by
    rw [Perm.sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]

/-- Points in different summands cannot lie in the same cycle of a sum permutation. -/
@[simp] theorem not_sameCycle_sumCongr_inl_inr
    (σ : Perm α) (τ : Perm β) (a : α) (b : β) :
    ¬ (Perm.sumCongr σ τ).SameCycle (.inl a) (.inr b) := by
  rintro ⟨k, hk⟩
  simp only [Perm.sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl,
    Sum.inl_ne_inr] at hk

/-- A cycle of `σ` on `s` is a cycle of `Equiv.Perm.sumCongr σ τ` on the copy of `s` in the left
summand. -/
theorem IsCycleOn.sumCongr_inl {σ : Perm α} {s : Set α} (h : σ.IsCycleOn s) (τ : Perm β) :
    (Perm.sumCongr σ τ).IsCycleOn (Sum.inl '' s) := by
  refine ⟨(Perm.sumCongr σ τ).bijOn fun x => ?_, ?_⟩
  · rcases x with a | b <;> simp [h.apply_mem_iff]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact sameCycle_sumCongr_inl.mpr (h.2 ha hb)

/-- A cycle of `τ` on `s` is a cycle of `Equiv.Perm.sumCongr σ τ` on the copy of `s` in the right
summand. -/
theorem IsCycleOn.sumCongr_inr {τ : Perm β} {s : Set β} (h : τ.IsCycleOn s) (σ : Perm α) :
    (Perm.sumCongr σ τ).IsCycleOn (Sum.inr '' s) := by
  refine ⟨(Perm.sumCongr σ τ).bijOn fun x => ?_, ?_⟩
  · rcases x with a | b <;> simp [h.apply_mem_iff]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact sameCycle_sumCongr_inr.mpr (h.2 ha hb)

/-- Adjoining a whole cycle as one new fibre: if `σ` is a cycle on every fibre of `f` and `τ` is
one cycle on all of `β`, then `Equiv.Perm.sumCongr σ τ` is a cycle on every fibre of the map
sending `α` to the first `n` labels by `f` and `β` to the last label. -/
theorem isCycleOn_sumCongr_fiber {n : ℕ} {σ : Perm α} {τ : Perm β} {f : α → Fin n}
    (hσ : ∀ i, σ.IsCycleOn {a | f a = i}) (hτ : τ.IsCycleOn _root_.Set.univ) (i : Fin (n + 1)) :
    (Perm.sumCongr σ τ).IsCycleOn
      {p | Sum.elim (fun a => (f a).castSucc) (fun _ => Fin.last n) p = i} := by
  induction i using Fin.lastCases with
  | last =>
    convert hτ.sumCongr_inr σ using 2
    ext (a | b) <;> simp [Fin.castSucc_ne_last]
  | cast i =>
    convert (hσ i).sumCongr_inl _ using 2
    ext (a | b) <;> simp [(Fin.castSucc_ne_last _).symm]

/-- Splice the two adjoined fixed points `Sum.inr 0` and `Sum.inr 1`, in this order, after `a`
into the cycle of `σ` through `a`. If `σ` is one cycle on every fibre of `f`, the result is one
cycle on every fibre of the extension of `f` sending both new points to `f a`. -/
theorem isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber {ι : Type*} [DecidableEq α]
    {σ : Perm α} {f : α → ι} (hσ : ∀ i, σ.IsCycleOn {x | f x = i}) (a : α) (i : ι) :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * Equiv.swap (Sum.inl a) (Sum.inr 1) *
        Equiv.swap (Sum.inl a) (Sum.inr 0)).IsCycleOn {y | Sum.elim f (fun _ => f a) y = i} := by
  have h₀ := (hσ i).sumCongr_inl (1 : Perm (Fin 2))
  by_cases hi : f a = i
  · have hset : {y : α ⊕ Fin 2 | Sum.elim f (fun _ => f a) y = i} =
        insert (Sum.inr 0) (insert (Sum.inr 1) (Sum.inl '' {x | f x = i})) := by
      ext (x | k)
      · simp
      · fin_cases k <;> simp [hi]
    rw [hset]
    have h₁ := h₀.mul_swap_insert (a := .inl a) (p := .inr 1) ⟨a, hi, rfl⟩ (by simp) (by simp)
    exact h₁.mul_swap_insert (Set.mem_insert_of_mem _ ⟨a, hi, rfl⟩)
      (by simp [swap_apply_of_ne_of_ne]) (by simp)
  · have hset : {y : α ⊕ Fin 2 | Sum.elim f (fun _ => f a) y = i} =
        Sum.inl '' {x | f x = i} := by
      ext (x | k) <;> simp [hi]
    rw [hset]
    refine h₀.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxa : x ≠ a := fun h => hi (h ▸ hx)
    simp [swap_apply_of_ne_of_ne, hxa]

/-- **Splicing a whole finite cycle after a point.** If `σ` is one cycle on every fibre of `f` and
the finite type `β` is one cycle of `τ`, then `Equiv.Perm.sumCongr σ τ * swap (.inl a) (.inr b)`,
which follows `a` by `τ b` and the predecessor of `τ b` by `σ a`, is one cycle on every fibre of
the extension of `f` sending all of `β` to `f a`. -/
theorem isCycleOn_sumCongr_mul_swap_fiber {ι : Type*} [DecidableEq α] [DecidableEq β] [Finite β]
    {σ : Perm α} {τ : Perm β} {f : α → ι} (hσ : ∀ i, σ.IsCycleOn {x | f x = i})
    (hτ : ∀ b b', τ.SameCycle b b') (a : α) (b : β) (i : ι) :
    (Perm.sumCongr σ τ * swap (Sum.inl a) (Sum.inr b)).IsCycleOn
      {y | Sum.elim f (fun _ => f a) y = i} := by
  set ρ := Perm.sumCongr σ τ with hρ
  have hf (x : α) : f (σ x) = f x := (hσ (f x)).1.mapsTo rfl
  -- The product merges the cycle of `σ a` with the cycle `β` of `τ`.
  have hswap : ρ * swap (Sum.inl a) (Sum.inr b) = swap (Sum.inl (σ a)) (Sum.inr (τ b)) * ρ := by
    rw [mul_swap_eq_swap_mul]
    simp [hρ]
  have hper : (Sum.inr (τ b) : α ⊕ β) ∈ Function.periodicPts ρ := by
    rw [← Function.minimalPeriod_pos_iff_mem_periodicPts, hρ, minimalPeriod_sumCongr_inr,
      Function.minimalPeriod_pos_iff_mem_periodicPts]
    exact τ.injective.mem_periodicPts _
  have hab : (swap (Sum.inl (σ a)) (Sum.inr (τ b)) * ρ).SameCycle (Sum.inl (σ a)) (Sum.inr (τ b)) :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper
      (not_sameCycle_sumCongr_inl_inr _ _ _ _)
  have hρπ {x y} (hxy : ρ.SameCycle x y) : (ρ * swap (Sum.inl a) (Sum.inr b)).SameCycle x y := by
    rw [hswap]
    exact hab.swap_mul_of_sameCycle hxy
  have hright (c c' : β) : ρ.SameCycle (Sum.inr c) (Sum.inr c') :=
    sameCycle_sumCongr_inr.mpr (hτ c c')
  have hleft {x x'} (hxx' : f x = f x') : ρ.SameCycle (Sum.inl x) (Sum.inl x') :=
    sameCycle_sumCongr_inl.mpr ((hσ (f x)).2 rfl hxx'.symm)
  have hmix (x c) (hx : f x = f a) :
      (ρ * swap (Sum.inl a) (Sum.inr b)).SameCycle (Sum.inl x) (Sum.inr c) := by
    have h₁ := hρπ (hleft (x' := σ a) (hx.trans (hf a).symm))
    rw [hswap] at h₁ ⊢
    exact (h₁.trans hab).trans (hab.swap_mul_of_sameCycle (hright _ _))
  have hgπ (y) : Sum.elim f (fun _ => f a) ((ρ * swap (Sum.inl a) (Sum.inr b)) y) =
      Sum.elim f (fun _ => f a) y := by
    have hgρ (z) : Sum.elim f (fun _ => f a) (ρ z) = Sum.elim f (fun _ => f a) z := by
      rcases z with x | c <;> simp [hρ, hf]
    rw [mul_apply, hgρ]
    rcases eq_or_ne y (Sum.inl a) with rfl | hya
    · simp
    rcases eq_or_ne y (Sum.inr b) with rfl | hyb
    · simp
    rw [swap_apply_of_ne_of_ne hya hyb]
  refine ⟨(ρ * swap (Sum.inl a) (Sum.inr b)).bijOn fun y => by
    simp only [Set.mem_ofPred_eq, hgπ], ?_⟩
  rintro (x | c) hx (x' | c') hy <;>
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hx hy
  · exact hρπ (hleft (hx.trans hy.symm))
  · exact hmix x c' (hx.trans hy.symm)
  · exact (hmix x' c (hy.trans hx.symm)).symm
  · exact hρπ (hright c c')

/-! ### Splicing two adjoined fixed points after a point

`Equiv.Perm.sumCongr σ 1 * swap (.inl a) (.inr 1) * swap (.inl a) (.inr 0)` inserts the two
adjoined points `Sum.inr 0` and then `Sum.inr 1` after `a` into the cycle of `σ` through `a`. -/

section SpliceTwo

variable [DecidableEq α] (σ : Perm α) (a : α)

/-- After splicing, `a` is followed by the first new point. -/
theorem sumCongr_one_mul_swap_mul_swap_apply_inl_self :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0) : Perm (α ⊕ Fin 2)) (Sum.inl a) = Sum.inr 0 := by
  simp [swap_apply_def]

/-- After splicing, the first new point is followed by the second one. -/
theorem sumCongr_one_mul_swap_mul_swap_apply_inr_zero :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0) : Perm (α ⊕ Fin 2)) (Sum.inr 0) = Sum.inr 1 := by
  simp

/-- After splicing, the second new point is followed by the old successor of `a`. -/
theorem sumCongr_one_mul_swap_mul_swap_apply_inr_one :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0) : Perm (α ⊕ Fin 2)) (Sum.inr 1) = Sum.inl (σ a) := by
  simp [swap_apply_def]

/-- Splicing after `a` moves an old point other than `a` as before. -/
theorem sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne {q : α} (hq : q ≠ a) :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0) : Perm (α ⊕ Fin 2)) (Sum.inl q) = Sum.inl (σ q) := by
  simp [swap_apply_def, hq]

/-- After splicing, the predecessor of the first new point is `a`. -/
theorem sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0)).symm (Sum.inr 0) = Sum.inl a := by
  rw [symm_apply_eq, sumCongr_one_mul_swap_mul_swap_apply_inl_self]

/-- After splicing, the predecessor of the second new point is the first one. -/
theorem sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0)).symm (Sum.inr 1) = Sum.inr 0 := by
  rw [symm_apply_eq, sumCongr_one_mul_swap_mul_swap_apply_inr_zero]

/-- After splicing, the predecessor of the old successor of `a` is the second new point. -/
theorem sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0)).symm (Sum.inl (σ a)) = Sum.inr 1 := by
  rw [symm_apply_eq, sumCongr_one_mul_swap_mul_swap_apply_inr_one]

/-- After splicing, an old point other than the old successor of `a` has its old predecessor. -/
theorem sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne {q : α} (hq : q ≠ σ a) :
    (Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0)).symm (Sum.inl q) = Sum.inl (σ.symm q) := by
  have hq' : σ.symm q ≠ a := fun h => hq (by rw [← h, apply_symm_apply])
  rw [symm_apply_eq, sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne σ a hq', apply_symm_apply]

/-- Labels read at the predecessor of an old point after splicing: a labelling `f` of the new
points that agrees with `g` away from `a` and gives the second new point the label of `a` reads
the label of the old predecessor. -/
theorem apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl {X : Type*} {f : α ⊕ Fin 2 → X}
    {g : α → X} (h₁ : f (Sum.inr 1) = g a) (hne : ∀ r, r ≠ a → f (.inl r) = g r) (q : α) :
    f ((Perm.sumCongr σ (1 : Perm (Fin 2)) * swap (Sum.inl a) (Sum.inr 1) *
      swap (Sum.inl a) (Sum.inr 0)).symm (Sum.inl q)) = g (σ.symm q) := by
  by_cases hq : q = σ a
  · subst hq
    rw [sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self, h₁, symm_apply_apply]
  · have hq' : σ.symm q ≠ a := fun h => hq (by rw [← h, apply_symm_apply])
    rw [sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne σ a hq, hne _ hq']

end SpliceTwo

/-- Choices of one point on every cycle of `σ` and of `τ` together choose one point on every
cycle of `Equiv.Perm.sumCongr σ τ`. -/
theorem existsUnique_sameCycle_sumCongr {J K : Type*} {σ : Perm α} {τ : Perm β} {r : J → α}
    {t : K → β} (hr : ∀ x, ∃! j, σ.SameCycle (r j) x) (ht : ∀ y, ∃! k, τ.SameCycle (t k) y) :
    ∀ z, ∃! l, (Perm.sumCongr σ τ).SameCycle (Sum.map r t l) z := by
  rintro (x | y)
  · obtain ⟨j, hj, hu⟩ := hr x
    refine ⟨.inl j, sameCycle_sumCongr_inl.mpr hj, ?_⟩
    rintro (j' | k') h
    · exact congrArg Sum.inl (hu j' (sameCycle_sumCongr_inl.mp h))
    · exact (not_sameCycle_sumCongr_inl_inr σ τ x (t k') h.symm).elim
  · obtain ⟨k, hk, hu⟩ := ht y
    refine ⟨.inr k, sameCycle_sumCongr_inr.mpr hk, ?_⟩
    rintro (j' | k') h
    · exact (not_sameCycle_sumCongr_inl_inr σ τ (r j') y h).elim
    · exact congrArg Sum.inr (hu k' (sameCycle_sumCongr_inr.mp h))

/-- The cycle quotient of a sum permutation is the sum of its two cycle quotients. -/
def sameCycleQuotientSumCongrEquiv (σ : Perm α) (τ : Perm β) :
    Quotient (SameCycle.setoid (Perm.sumCongr σ τ)) ≃
      Quotient (SameCycle.setoid σ) ⊕ Quotient (SameCycle.setoid τ) where
  toFun := Quotient.lift (fun z ↦ z.map (⟦·⟧) (⟦·⟧)) fun z w h ↦ by
    rcases z with z | z <;> rcases w with w | w
    · exact congrArg Sum.inl (Quotient.sound (sameCycle_sumCongr_inl.mp h))
    · exact (not_sameCycle_sumCongr_inl_inr σ τ z w h).elim
    · exact (not_sameCycle_sumCongr_inl_inr σ τ w z h.symm).elim
    · exact congrArg Sum.inr (Quotient.sound (sameCycle_sumCongr_inr.mp h))
  invFun := Sum.elim
    (Quotient.map Sum.inl fun _ _ h ↦ sameCycle_sumCongr_inl.mpr h)
    (Quotient.map Sum.inr fun _ _ h ↦ sameCycle_sumCongr_inr.mpr h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h z => rcases z with z | z <;> rfl
  right_inv := by
    rintro (q | q) <;> induction q using Quotient.inductionOn <;> rfl

/-- A cycle in the left summand stays in the left cycle quotient. -/
@[simp]
theorem sameCycleQuotientSumCongrEquiv_mk_inl (σ : Perm α) (τ : Perm β) (x : α) :
    sameCycleQuotientSumCongrEquiv σ τ ⟦Sum.inl x⟧ = .inl ⟦x⟧ := (rfl)

/-- A cycle in the right summand stays in the right cycle quotient. -/
@[simp]
theorem sameCycleQuotientSumCongrEquiv_mk_inr (σ : Perm α) (τ : Perm β) (y : β) :
    sameCycleQuotientSumCongrEquiv σ τ ⟦Sum.inr y⟧ = .inr ⟦y⟧ := (rfl)

/-- The inverse includes the left cycle quotient by its representatives. -/
@[simp]
theorem sameCycleQuotientSumCongrEquiv_symm_inl_mk (σ : Perm α) (τ : Perm β) (x : α) :
    (sameCycleQuotientSumCongrEquiv σ τ).symm (.inl ⟦x⟧) = ⟦Sum.inl x⟧ := (rfl)

/-- The inverse includes the right cycle quotient by its representatives. -/
@[simp]
theorem sameCycleQuotientSumCongrEquiv_symm_inr_mk (σ : Perm α) (τ : Perm β) (y : β) :
    (sameCycleQuotientSumCongrEquiv σ τ).symm (.inr ⟦y⟧) = ⟦Sum.inr y⟧ := (rfl)

/-! ### Additivity of the cycle data -/

section Finite

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The cycles of `Equiv.Perm.sumCongr σ τ` are those of `σ` together with those of `τ`. -/
@[simp]
theorem cycleType_sumCongr (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).cycleType = σ.cycleType + τ.cycleType := by
  have h : Perm.sumCongr σ τ = Perm.sumCongr σ (1 : Perm β) * Perm.sumCongr (1 : Perm α) τ := by
    rw [Perm.sumCongr_mul, mul_one, one_mul]
  rw [h, (Perm.disjoint_sumCongr_one_one_sumCongr σ τ).cycleType_mul,
    Perm.sumCongr_one_eq_extendDomain, Perm.one_sumCongr_eq_extendDomain,
    cycleType_extendDomain, cycleType_extendDomain]

/-- The points moved by `Equiv.Perm.sumCongr σ τ` are those moved by `σ` together with those
moved by `τ`. -/
@[simp]
theorem card_supportFinset_sumCongr (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).supportFinset.card = σ.supportFinset.card + τ.supportFinset.card := by
  rw [← sum_cycleType, ← sum_cycleType, ← sum_cycleType, cycleType_sumCongr, Multiset.sum_add]

/-- The full, fixed-point-aware cycle partition of a sum permutation is the concatenation of the
two partitions it is assembled from. Unlike `Equiv.Perm.cycleType_sumCongr` this keeps track of
the fixed points, and it is the form the Euler characteristic of a disjoint sum of permutation
triples is computed from. -/
@[simp]
theorem parts_partition_sumCongr (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).partition.parts = σ.partition.parts + τ.partition.parts := by
  have hα : σ.supportFinset.card ≤ Fintype.card α := by simpa using σ.supportFinset.card_le_univ
  have hβ : τ.supportFinset.card ≤ Fintype.card β := by simpa using τ.supportFinset.card_le_univ
  have hsub : Fintype.card α + Fintype.card β - (σ.supportFinset.card + τ.supportFinset.card) =
      (Fintype.card α - σ.supportFinset.card) + (Fintype.card β - τ.supportFinset.card) := by omega
  rw [parts_partition, parts_partition, parts_partition, cycleType_sumCongr,
    card_supportFinset_sumCongr, Fintype.card_sum, hsub, Multiset.replicate_add]
  abel

end Finite

/-- The orbits of `Equiv.Perm.sumCongr σ τ`, fixed points included, are those of `σ` together
with those of `τ`, if both permutations have finitely many orbits. -/
@[simp]
theorem orbitCount_sumCongr (σ : Perm α) (τ : Perm β) [Finite (Quotient (SameCycle.setoid σ))]
    [Finite (Quotient (SameCycle.setoid τ))] :
    orbitCount (Perm.sumCongr σ τ) = orbitCount σ + orbitCount τ := by
  simp only [orbitCount_def]
  exact (Nat.card_congr (sameCycleQuotientSumCongrEquiv σ τ)).trans Nat.card_sum

/-- Attach two distinct cycles of the right summand to cycles of the left summand.
Each attachment removes one orbit, even if the two left endpoints lie in the same cycle. -/
theorem orbitCount_sumCongr_mul_swap_mul_swap_add_two
    [DecidableEq α] [DecidableEq β] [Finite α] [Finite β]
    (σ : Perm α) (τ : Perm β) (a c : α) {b d : β} (hbd : ¬ τ.SameCycle b d) :
    orbitCount (Perm.sumCongr σ τ * swap (Sum.inl a : α ⊕ β) (.inr b) *
      swap (.inl c) (.inr d)) + 2 = orbitCount σ + orbitCount τ := by
  have h₁ := orbitCount_mul_swap_add_one_of_not_sameCycle
    (not_sameCycle_sumCongr_inl_inr σ τ a b)
  have h₂ : ¬ (Perm.sumCongr σ τ * swap (Sum.inl a : α ⊕ β) (.inr b)).SameCycle
      (.inl c) (.inr d) := by
    rw [Equiv.mul_swap_eq_swap_mul]
    intro h
    rcases h.sameCycle_or_of_swap_mul with h | ⟨-, h⟩
    · exact not_sameCycle_sumCongr_inl_inr σ τ c d h
    · rcases h with h | h
      · exact not_sameCycle_sumCongr_inl_inr σ τ (σ a) d h.symm
      · apply hbd
        simpa only [Perm.sumCongr_apply, Sum.map_inr, Perm.sameCycle_sumCongr_inr,
          sameCycle_apply_left] using h.symm
  have h₃ := orbitCount_mul_swap_add_one_of_not_sameCycle h₂
  rw [Perm.orbitCount_sumCongr] at h₁
  omega

/-- **Splicing four adjoined fixed points.** Adjoin four fixed points to `σ` and splice each of
them into an orbit, `i₀` after `x₀`, then `i₁` after `x₁`, `i₂` after `x₂` and `i₃` after `x₃`:
each splice removes one orbit, so as many orbits as `σ` has are left. -/
theorem orbitCount_sumCongr_one_mul_swap_mul_swap_mul_swap_mul_swap
    [DecidableEq α] [Finite α] (σ : Perm α) (x₀ x₁ x₂ x₃ : α) {i₀ i₁ i₂ i₃ : Fin 4}
    (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₀₃ : i₀ ≠ i₃) (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃)
    (h₂₃ : i₂ ≠ i₃) :
    orbitCount (Perm.sumCongr σ 1 * swap (.inl x₀) (.inr i₀) * swap (.inl x₁) (.inr i₁) *
      swap (.inl x₂) (.inr i₂) * swap (.inl x₃) (.inr i₃)) = orbitCount σ := by
  have k₀ := orbitCount_mul_swap_add_one (τ := Perm.sumCongr σ (1 : Perm (Fin 4)))
    (p := .inr i₀) (a := .inl x₀) (by simp) (by simp)
  have k₁ := orbitCount_mul_swap_add_one
    (τ := Perm.sumCongr σ (1 : Perm (Fin 4)) * swap (.inl x₀) (.inr i₀))
    (p := .inr i₁) (a := .inl x₁) (by simp [swap_apply_of_ne_of_ne, Ne.symm h₀₁]) (by simp)
  have k₂ := orbitCount_mul_swap_add_one
    (τ := Perm.sumCongr σ (1 : Perm (Fin 4)) * swap (.inl x₀) (.inr i₀) *
      swap (.inl x₁) (.inr i₁))
    (p := .inr i₂) (a := .inl x₂)
    (by simp [swap_apply_of_ne_of_ne, Ne.symm h₀₂, Ne.symm h₁₂]) (by simp)
  have k₃ := orbitCount_mul_swap_add_one
    (τ := Perm.sumCongr σ (1 : Perm (Fin 4)) * swap (.inl x₀) (.inr i₀) *
      swap (.inl x₁) (.inr i₁) * swap (.inl x₂) (.inr i₂))
    (p := .inr i₃) (a := .inl x₃)
    (by simp [swap_apply_of_ne_of_ne, Ne.symm h₀₃, Ne.symm h₁₃, Ne.symm h₂₃]) (by simp)
  have k : orbitCount (Perm.sumCongr σ (1 : Perm (Fin 4))) = orbitCount σ + 4 := by
    rw [Perm.orbitCount_sumCongr, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-! ### The sum of a permutation of `Fin m` and a permutation of `Fin n` -/

variable {m n : ℕ}

/-- The permutation of `Fin (m + n)` that acts as `σ` on the first `m` labels and as `τ` on the
last `n`, the two blocks being separated by `finSumFinEquiv`. -/
def finSumPerm (σ : Perm (Fin m)) (τ : Perm (Fin n)) : Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr σ τ)

/-- Permuting the first `m` labels and the last `n` labels separately, as a monoid homomorphism.
Its range is the subgroup of `Equiv.Perm (Fin (m + n))` preserving the two blocks. -/
def finSumPermHom (m n : ℕ) :
    Perm (Fin m) × Perm (Fin n) →* Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin m) (Fin n))

@[simp]
theorem finSumPermHom_apply (p : Perm (Fin m) × Perm (Fin n)) :
    finSumPermHom m n p = finSumPerm p.1 p.2 := (rfl)

theorem finSumPerm_apply (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (x : Fin (m + n)) :
    finSumPerm σ τ x = finSumFinEquiv (Sum.map σ τ (finSumFinEquiv.symm x)) := (rfl)

@[simp]
theorem finSumPerm_apply_castAdd (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (i : Fin m) :
    finSumPerm σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  rw [← finSumFinEquiv_apply_left, finSumPerm_apply, Equiv.symm_apply_apply, Sum.map_inl,
    finSumFinEquiv_apply_left]

@[simp]
theorem finSumPerm_apply_natAdd (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (j : Fin n) :
    finSumPerm σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  rw [← finSumFinEquiv_apply_right, finSumPerm_apply, Equiv.symm_apply_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]

/-- The block embedding is injective: a block permutation determines its two blocks. -/
theorem finSumPermHom_injective (m n : ℕ) : Function.Injective (finSumPermHom m n) :=
  finSumFinEquiv.permCongrHom.injective.comp sumCongrHom_injective

/-- `Sₘ × Sₙ` is isomorphic to the block subgroup, the range of the block embedding
`Equiv.Perm.finSumPermHom m n`: the subgroup of permutations of `Fin (m + n)` preserving the first
`m` points. -/
noncomputable def finSumPermEquivRange (m n : ℕ) :
    Perm (Fin m) × Perm (Fin n) ≃* (finSumPermHom m n).range :=
  MonoidHom.ofInjective (finSumPermHom_injective m n)

/-- The image of a pair of permutations in the block subgroup is their block sum. -/
@[simp]
theorem coe_finSumPermEquivRange (p : Perm (Fin m) × Perm (Fin n)) :
    (finSumPermEquivRange m n p : Perm (Fin (m + n))) = finSumPerm p.1 p.2 :=
  (MonoidHom.ofInjective_apply _).trans (finSumPermHom_apply p)

/-- The block sum `σ ⊕ τ`, as an element of the block subgroup, corresponds to the pair `(σ, τ)`. -/
@[simp]
theorem finSumPermEquivRange_symm_mk (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (h : finSumPerm σ τ ∈ (finSumPermHom m n).range) :
    (finSumPermEquivRange m n).symm ⟨finSumPerm σ τ, h⟩ = (σ, τ) :=
  (MulEquiv.symm_apply_eq _).2 (Subtype.ext (coe_finSumPermEquivRange (σ, τ)).symm)

/-- An element of the block subgroup is the block sum of its two blocks. -/
@[simp]
theorem finSumPerm_finSumPermEquivRange_symm (s : (finSumPermHom m n).range) :
    finSumPerm ((finSumPermEquivRange m n).symm s).1 ((finSumPermEquivRange m n).symm s).2 = s := by
  rw [← coe_finSumPermEquivRange, MulEquiv.apply_symm_apply]

/-- The block subgroup `Sₘ × Sₙ` of `S_(m+n)` has order `m! n!`. -/
theorem card_range_finSumPermHom (m n : ℕ) :
    Nat.card (finSumPermHom m n).range = m.factorial * n.factorial := by
  rw [← Nat.card_congr (finSumPermEquivRange m n).toEquiv, Nat.card_prod, Nat.card_perm,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **A permutation lies in `Sₘ × Sₙ` exactly when it preserves the first `m` letters.** -/
theorem mem_range_finSumPermHom_iff {π : Perm (Fin (m + n))} :
    π ∈ (finSumPermHom m n).range ↔ ∀ x : Fin (m + n), (π x : ℕ) < m ↔ (x : ℕ) < m := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨σ, τ⟩, rfl⟩ x
    induction x using Fin.addCases with
    | left i => simp [i.isLt]
    | right j => simp
  · have hmaps : Set.MapsTo (finSumFinEquiv.symm.permCongr π)
        (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨i, rfl⟩
      have hi : (π (Fin.castAdd n i) : ℕ) < m := (h (Fin.castAdd n i)).mpr i.isLt
      refine ⟨⟨π (Fin.castAdd n i), hi⟩, ?_⟩
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left]
    obtain ⟨p, hp⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    refine ⟨p, ?_⟩
    ext x
    simp [finSumPermHom, hp]

@[simp]
theorem finSumPerm_one :
    finSumPerm (1 : Perm (Fin m)) (1 : Perm (Fin n)) = 1 :=
  map_one (finSumPermHom m n)

@[simp]
theorem finSumPerm_inv (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (finSumPerm σ τ)⁻¹ = finSumPerm σ⁻¹ τ⁻¹ :=
  (map_inv (finSumPermHom m n) (σ, τ)).symm

@[simp]
theorem finSumPerm_mul (σ σ' : Perm (Fin m)) (τ τ' : Perm (Fin n)) :
    finSumPerm σ τ * finSumPerm σ' τ' = finSumPerm (σ * σ') (τ * τ') :=
  (map_mul (finSumPermHom m n) (σ, τ) (σ', τ')).symm

/-- Powers of `Equiv.Perm.finSumPerm σ τ` are taken blockwise. -/
@[simp]
theorem finSumPerm_pow (σ : Perm (Fin m)) (τ : Perm (Fin n)) (k : ℕ) :
    finSumPerm σ τ ^ k = finSumPerm (σ ^ k) (τ ^ k) :=
  (map_pow (finSumPermHom m n) (σ, τ) k).symm

/-- The full cycle partition of `Equiv.Perm.finSumPerm σ τ` is the concatenation of those of `σ`
and of `τ`. -/
@[simp]
theorem parts_partition_finSumPerm (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (finSumPerm σ τ).partition.parts = σ.partition.parts + τ.partition.parts := by
  rw [finSumPerm, parts_partition_permCongr, parts_partition_sumCongr]

/-- The number of orbits of `Equiv.Perm.finSumPerm σ τ`, fixed points included, is the sum of the
numbers of orbits of `σ` and of `τ`. -/
@[simp]
theorem orbitCount_finSumPerm (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    orbitCount (finSumPerm σ τ) = orbitCount σ + orbitCount τ := by
  rw [finSumPerm, orbitCount_permCongr, orbitCount_sumCongr]

/-- The sign of `Equiv.Perm.finSumPerm σ τ` is the product of the signs of `σ` and of `τ`. -/
@[simp]
theorem sign_finSumPerm (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    sign (finSumPerm σ τ) = sign σ * sign τ := by
  rw [finSumPerm, sign_permCongr, sign_sumCongr]

/-- Summing `G (σ * finSumPerm τ₁ τ₂)` over all permutations `σ` of `Fin (m + n)` and all block
permutations `(τ₁, τ₂)` gives `m! n!` times the sum of `G`. -/
theorem sum_sum_mul_finSumPerm {M : Type*} [AddCommMonoid M] (G : Perm (Fin (m + n)) → M) :
    ∑ σ, ∑ τ : Perm (Fin m) × Perm (Fin n), G (σ * finSumPerm τ.1 τ.2) =
      (m.factorial * n.factorial) • ∑ σ, G σ := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun τ _ ↦
    Equiv.sum_comp (Equiv.mulRight (finSumPerm τ.1 τ.2)) G, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Under `Equiv.Perm.finSumPerm σ τ`, a point of the first block and a point of the second block
never lie in the same cycle. -/
@[simp]
theorem not_sameCycle_finSumPerm_castAdd_natAdd (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (i : Fin m) (j : Fin n) : ¬ (finSumPerm σ τ).SameCycle (Fin.castAdd n i) (Fin.natAdd m j) := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, finSumPerm, sameCycle_permCongr]
  exact not_sameCycle_sumCongr_inl_inr σ τ i j

/-- **Rotating a split ordinal.** For nonempty blocks, the cyclic rotation of `Fin (m + n)` is the
rotation of each block separately followed by the exchange of the first points of the two blocks,
which joins the two rotations into one cycle. -/
theorem finRotate_add_eq_swap_mul_finSumPerm [NeZero m] [NeZero n] :
    finRotate (m + n) = swap (Fin.castAdd n 0) (Fin.natAdd m 0) *
      finSumPerm (finRotate m) (finRotate n) := by
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  ext x
  induction x using Fin.addCases with
  | left i =>
    have hi := i.isLt
    rw [Perm.mul_apply, finSumPerm_apply_castAdd, swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero,
      Fin.coe_finRotate_eq_ite] at * <;> split_ifs at * <;> omega
  | right j =>
    rw [Perm.mul_apply, finSumPerm_apply_natAdd, swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero,
      Fin.coe_finRotate_eq_ite] at * <;> split_ifs at * <;> omega

/-- **Centralizer of `Sum.swap` in `Equiv.Perm (α ⊕ α)`.** Every permutation of `α ⊕ α` commuting
with `Sum.swap` permutes the `α`-fibres by some `π : Equiv.Perm α` and, within each fibre, acts on
its two elements through `Equiv.boolProdEquivSum α`. -/
theorem exists_sumCongr_mul_prodCongrLeft_of_commute_sumSwap {ψ : Perm (α ⊕ α)}
    (hψ : ∀ x, ψ x.swap = (ψ x).swap) :
    ∃ (π : Perm α) (τ : α → Perm Bool),
      ψ = Perm.sumCongr π π *
        (Equiv.boolProdEquivSum α).permCongr (Equiv.prodCongrLeft τ) := by
  let f : α × Bool ≃ α ⊕ α := (Equiv.prodComm α Bool).trans (Equiv.boolProdEquivSum α)
  have hf_swap (x : α × Bool) : f (x.1, !x.2) = (f x).swap := by
    rcases x with ⟨i, _ | _⟩ <;> rfl
  have hf_symm_swap (z : α ⊕ α) : f.symm z.swap = ((f.symm z).1, !(f.symm z).2) := by
    rcases z with i | i <;> rfl
  obtain ⟨w, hw⟩ :=
    (TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff (σ := f.symm.permCongr ψ)).mpr
      fun x => by simp only [Equiv.permCongr_apply, Equiv.symm_symm, hf_swap, hψ, hf_symm_swap]
  have hmap (c : Bool) (j : α) :
      Perm.sumCongr w.right w.right (Equiv.boolProdEquivSum α (c, j)) =
        Equiv.boolProdEquivSum α (c, w.right j) := by
    cases c <;> rfl
  refine ⟨w.right, fun i => w.left (w.right i), Equiv.ext fun z => ?_⟩
  obtain ⟨⟨i, b⟩, rfl⟩ := f.surjective z
  have hw' := congrArg f (DFunLike.congr_fun hw (i, b))
  rw [TauCeti.WreathProduct.imprimitiveToPerm_apply, Equiv.permCongr_apply, Equiv.symm_symm,
    f.apply_symm_apply] at hw'
  rw [← hw']
  simp only [f, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Perm.mul_apply,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodCongrLeft_apply, hmap,
    Perm.smul_def]

/-- **The sign of `Equiv.sumComm α α`** is `(-1) ^ Fintype.card α`, since it is the product of the
`|α|` disjoint transpositions exchanging `Sum.inl i` with `Sum.inr i`. -/
@[simp]
theorem sign_sumComm (α : Type*) [Fintype α] [DecidableEq α] :
    sign (Equiv.sumComm α α) = (-1 : ℤˣ) ^ Fintype.card α := by
  have heq : Equiv.sumComm α α =
      (Equiv.boolProdEquivSum α).permCongr
        (Equiv.prodCongrLeft fun _ : α => swap false true) := by
    ext (i | i) <;> rfl
  rw [heq, sign_permCongr, sign_prodCongrLeft]
  simp [sign_swap (by decide : false ≠ true)]

end Equiv.Perm

namespace Fin

variable {α : Type*} {m n : ℕ}

/-- Appending two tuples and then permuting the two blocks separately is appending the two
permuted tuples. -/
theorem append_comp_finSumPerm (u : Fin m → α) (v : Fin n → α) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) :
    Fin.append u v ∘ Equiv.Perm.finSumPerm σ τ = Fin.append (u ∘ σ) (v ∘ τ) := by
  funext i
  induction i using Fin.addCases <;> simp

end Fin
