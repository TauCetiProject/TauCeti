/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Definable
public import TauCeti.SetTheory.ZFC.Basic

/-!
# `∈`-recursion in a transitive model of ZF

Let `M` be a transitive set satisfying ZF, and let `F` be a function on sets defined by
`∈`-recursion from a step function `H`: the value of `F` at `y` is `H y C`, where `C` is the set
of values of `F` at the elements of `y`. If `M` is closed under `H` and the graph of `H` is
definable over `M`, then `M` is closed under `F`, and the graph of `F` is definable over `M`
(`ZFSet.IsTransitive.apply_mem_of_recursion`, `ZFSet.IsTransitive.definable_eq_apply_of_recursion`).
This is the internal recursion theorem by which constructions such as the canonical names of
ground sets, defined by recursion in the universe of sets, are shown to belong to a ground model.

The graph of `F` is defined over `M` through *approximations*: sets `R` of ordered pairs
`⟨u, a⟩` satisfying the recursion clause `a = H u C`, `C` being the set of second entries of the
pairs of `R` whose first entry belongs to `u`, whose first entries have all their elements among
the first entries. Over a transitive `M` this property of `R` is definable, and an approximation
in `M` consists of pairs `⟨u, F u⟩`. By `∈`-induction each `y ∈ M` has an approximation in `M`
containing `⟨y, F y⟩`: the least approximations of the elements of `y` are collected by
Replacement, their union is an approximation by Union, and the pair `⟨y, F y⟩` is added to it.
So `w = F y` holds exactly when some approximation in `M` contains `⟨y, w⟩`.

## Main declarations

* `ZFSet.IsTransitive.apply_mem_of_recursion`: a transitive model of ZF is closed under a
  function defined by `∈`-recursion from a definable step function under which it is closed.
* `ZFSet.IsTransitive.definable_eq_apply_of_recursion`: the graph of such a function is definable
  over the model.

## References

* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Theorem I.9.11
  (definitions by well-founded recursion) and Chapter II.4 (absoluteness of functions defined by
  recursion for transitive models).
-/

public section

universe u

open FirstOrder Language

namespace ZFSet

variable {M : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
  {α : Type*}

/-- A set `R` *approximates* `F` when each of its ordered pairs `⟨u, a⟩` has `a = F u`, and every
element of such a first entry `u` is itself the first entry of a pair of `R`. -/
private def IsApprox (F : ZFSet.{u} → ZFSet.{u}) (R : ZFSet.{u}) : Prop :=
  ∀ u a, pair u a ∈ R → a = F u ∧ ∀ x ∈ u, ∃ b, pair x b ∈ R

/-- The property of being an approximation, as `M` sees it, expressed through the step function
`H`: every pair `⟨u, a⟩` of `R` with `u, a ∈ M` has `a = H u C`, with `C ∈ M` the set of second
entries of the pairs of `R` whose first entry belongs to `u`, and every element of `u` is the
first entry of such a pair. -/
private def IsApproxIn (M : ZFSet.{u}) (H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (R : ZFSet.{u}) :
    Prop :=
  ∀ u a : M, pair (u : ZFSet.{u}) a ∈ R →
    (∀ x : M, (x : ZFSet.{u}) ∈ (u : ZFSet.{u}) → ∃ b : M, pair (x : ZFSet.{u}) b ∈ R) ∧
    ∃ C : M, (∀ b : M, (b : ZFSet.{u}) ∈ (C : ZFSet.{u}) ↔
      ∃ x : M, (x : ZFSet.{u}) ∈ (u : ZFSet.{u}) ∧ pair (x : ZFSet.{u}) b ∈ R) ∧
      (a : ZFSet.{u}) = H u C

/-- The least approximation of `F` in `M` whose domain contains `z`: the intersection, taken
inside `M`, of all of them. -/
private noncomputable def leastApprox (M : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) (z : ZFSet.{u}) :
    ZFSet.{u} :=
  M.sep fun p ↦ ∀ R ∈ M, IsApprox F R → (∃ b, pair z b ∈ R) → p ∈ R

/-- The union of a set of approximations is an approximation. -/
private theorem isApprox_sUnion {S : ZFSet.{u}} (hS : ∀ R ∈ S, IsApprox F R) :
    IsApprox F (⋃₀ S) := by
  intro u a hua
  obtain ⟨R, hRS, huaR⟩ := mem_sUnion.1 hua
  refine ⟨(hS R hRS u a huaR).1, fun x hx ↦ ?_⟩
  obtain ⟨b, hb⟩ := (hS R hRS u a huaR).2 x hx
  exact ⟨b, mem_sUnion_of_mem hb hRS⟩

/-- In a transitive set, being an approximation as the set sees it is definable over the set. -/
private theorem definable_isApproxIn (hM : M.IsTransitive)
    (hH : (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = H (v 0) (v 1)}) (i : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M | IsApproxIn M H (v i)} := by
  have hH' := hH.preimage_comp ![(Sum.inl (Sum.inl (Sum.inr ())) : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit),
    Sum.inr (), Sum.inl (Sum.inr ())]
  unfold IsApproxIn
  refine Set.Definable.ofPred_forall (L := Language.set) ?_
  refine Set.Definable.ofPred_forall (L := Language.set) ?_
  refine Set.Definable.ofPred_imp (hM.definable_pair_mem Set.univ _ _ _) ?_
  rw [Set.ofPred_and]
  refine Set.Definable.inter ?_ ?_
  · refine Set.Definable.ofPred_forall (L := Language.set) ?_
    exact (definable_mem Set.univ _ _).ofPred_imp
      (Set.Definable.ofPred_exists (hM.definable_pair_mem Set.univ _ _ _))
  · refine Set.Definable.ofPred_exists (L := Language.set) ?_
    rw [Set.ofPred_and]
    refine Set.Definable.inter ?_ (by simpa using hH')
    refine Set.Definable.ofPred_forall (L := Language.set) ?_
    exact (definable_mem Set.univ _ _).ofPred_iff (Set.Definable.ofPred_exists
      ((definable_mem Set.univ _ _).inter (hM.definable_pair_mem Set.univ _ _ _)))

/-- In a transitive set, the condition that an entry `v j` belongs to every approximation, as the
set sees it, whose domain contains the entry `v i` is definable over the set. -/
private theorem definable_forall_isApproxIn_imp_mem (hM : M.IsTransitive)
    (hH : (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = H (v 0) (v 1)}) (i j : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M | ∀ R : M, IsApproxIn M H R →
      (∃ b : M, pair (v i : ZFSet.{u}) b ∈ (R : ZFSet.{u})) →
        (v j : ZFSet.{u}) ∈ (R : ZFSet.{u})} :=
  Set.Definable.ofPred_forall (L := Language.set) <|
    (definable_isApproxIn hM hH _).ofPred_imp ((Set.Definable.ofPred_exists
      (hM.definable_pair_mem Set.univ _ _ _)).ofPred_imp (definable_mem Set.univ _ _))

section Model

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- The values of `F` at the elements of `y` form an element of `M` when they are the second
entries of pairs of an approximation in `M`. -/
private theorem range_mem_of_isApprox {R y : ZFSet.{u}} (hRM : R ∈ M) (hyM : y ∈ M)
    (hR : IsApprox F R) (hy : ∀ z ∈ y, ∃ b, pair z b ∈ R) : (range fun z : y ↦ F z) ∈ M := by
  -- The values are the second entries `b ∈ ⋃₀ ⋃₀ R` of pairs `⟨x, b⟩ ∈ R` with `x ∈ y`.
  have hsep : (range fun z : y ↦ F z) = (⋃₀ ⋃₀ R).sep fun b ↦ ∃ x ∈ y, pair x b ∈ R := by
    ext b
    simp only [mem_range, Subtype.exists, exists_prop, mem_sep]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, hb⟩ := hy z hz
      obtain rfl := (hR z b hb).1
      exact ⟨mem_sUnion_of_mem (mem_pair.2 (.inr rfl)) (mem_sUnion_of_mem (pair_mem_pair _ _) hb),
        z, hz, hb⟩
    · rintro ⟨-, x, hx, hb⟩
      exact ⟨x, hx, (hR x b hb).1.symm⟩
  rw [hsep]
  have hpair : (Set.univ : Set M).Definable Language.set
      {w : Fin 1 ⊕ Unit → M | pair (w (Sum.inr ()) : ZFSet.{u}) (w (Sum.inl 0)) ∈ R} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (w : Fin 1 ⊕ Unit → M) (Y : M) ↦
      pair (w (Sum.inr ()) : ZFSet.{u}) (w (Sum.inl 0)) ∈ (Y : ZFSet.{u}))
      (hM.definable_pair_mem _ _ _ _) (Set.mem_univ ⟨R, hRM⟩)
  exact hM.sep_mem_of_definable (hM.definable_exists_mem hyM hpair)
    (hM.sUnion_mem (hM.sUnion_mem hRM))

/-- An element of `M` is an approximation of `F` exactly when `M` sees it as an approximation:
the recursion clause `a = H u C` of a pair `⟨u, a⟩` then says `a = F u`, by `∈`-induction on
`u`. -/
private theorem isApproxIn_iff (hF : ∀ y, F y = H y (range fun z : y ↦ F z)) {R : ZFSet.{u}}
    (hRM : R ∈ M) : IsApproxIn M H R ↔ IsApprox F R := by
  have hpair {x b : ZFSet.{u}} (h : pair x b ∈ R) : x ∈ M ∧ b ∈ M :=
    ⟨hM.mem_of_pair_mem_left (hM.mem_trans h hRM), hM.mem_of_pair_mem_right (hM.mem_trans h hRM)⟩
  constructor
  · intro hR
    have hval (u : ZFSet.{u}) : ∀ a, pair u a ∈ R → a = F u := by
      induction u using ZFSet.inductionOn with
      | h u ih =>
        intro a hua
        obtain ⟨hdom, C, hC, ha⟩ := hR ⟨u, (hpair hua).1⟩ ⟨a, (hpair hua).2⟩ hua
        -- The set `C` of the recursion clause is the set of values of `F` on `u`.
        have hCeq : (C : ZFSet.{u}) = range fun z : u ↦ F z := by
          ext b
          simp only [mem_range, Subtype.exists, exists_prop]
          constructor
          · intro hb
            obtain ⟨x, hx, hxb⟩ := (hC ⟨b, hM.mem_trans hb C.prop⟩).1 hb
            exact ⟨x, hx, (ih x hx b hxb).symm⟩
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨b, hb⟩ := hdom ⟨z, hM.mem_trans hz (hpair hua).1⟩ hz
            rw [← ih z hz b hb]
            exact (hC b).2 ⟨_, hz, hb⟩
        exact ha.trans (by rw [hCeq, hF u])
    refine fun u a hua ↦ ⟨hval u a hua, fun x hx ↦ ?_⟩
    obtain ⟨b, hb⟩ := (hR ⟨u, (hpair hua).1⟩ ⟨a, (hpair hua).2⟩ hua).1
      ⟨x, hM.mem_trans hx (hpair hua).1⟩ hx
    exact ⟨b, hb⟩
  · intro hR u a hua
    refine ⟨fun x hx ↦ ?_, ⟨_, range_mem_of_isApprox hM hRM u.prop hR (hR u a hua).2⟩,
      fun b ↦ ?_, (hR u a hua).1.trans (hF u)⟩
    · obtain ⟨b, hb⟩ := (hR u a hua).2 x hx
      exact ⟨⟨b, (hpair hb).2⟩, hb⟩
    · simp only [mem_range, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨z, hz, hzb⟩
        obtain ⟨b', hb'⟩ := (hR u a hua).2 z hz
        rw [(hR z b' hb').1, hzb] at hb'
        exact ⟨z, (hpair hb').1, hz, hb'⟩
      · rintro ⟨x, -, hx, hxb⟩
        exact ⟨x, hx, (hR x b hxb).1.symm⟩

/-- A condition on the approximations of `F` in `M` whose domain contains `z` is the same
condition stated inside `M`. -/
private theorem forall_isApproxIn_iff (hF : ∀ y, F y = H y (range fun z : y ↦ F z))
    {z p : ZFSet.{u}} :
    (∀ R : M, IsApproxIn M H R → (∃ b : M, pair z b ∈ (R : ZFSet.{u})) → p ∈ (R : ZFSet.{u})) ↔
      ∀ R ∈ M, IsApprox F R → (∃ b, pair z b ∈ R) → p ∈ R := by
  refine ⟨fun h R hRM hR ⟨b, hb⟩ ↦ h ⟨R, hRM⟩ ((isApproxIn_iff hM hF hRM).2 hR)
      ⟨⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hb hRM)⟩, hb⟩,
    fun h R hR ⟨b, hb⟩ ↦ h R R.prop ((isApproxIn_iff hM hF R.prop).1 hR) ⟨b, hb⟩⟩

variable (hF : ∀ y, F y = H y (range fun z : y ↦ F z))
  (hH : (Set.univ : Set M).Definable Language.set
    {v : Fin 3 → M | (v 2 : ZFSet.{u}) = H (v 0) (v 1)})
  (hHM : ∀ y ∈ M, ∀ C ∈ M, H y C ∈ M)
include hF hH

/-- The graph of the least approximation is definable over `M`. -/
private theorem definable_eq_leastApprox :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = leastApprox M F (v 0)} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ p : M,
      (p : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔ ∀ R : M, IsApproxIn M H R →
        (∃ b : M, pair (v 0 : ZFSet.{u}) b ∈ (R : ZFSet.{u})) →
          (p : ZFSet.{u}) ∈ (R : ZFSet.{u})} := by
    exact Set.Definable.ofPred_forall (L := Language.set)
      ((definable_mem Set.univ _ _).ofPred_iff (definable_forall_isApproxIn_imp_mem hM hH _ _))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 1) sep_subset, leastApprox, mem_sep,
    forall_isApproxIn_iff hM hF, SetLike.coe_mem, true_and]

/-- If some approximation of `F` in `M` contains `⟨z, F z⟩`, then the least one is an element of
`M`, is an approximation, and contains `⟨z, F z⟩`. -/
private theorem leastApprox_spec {z R : ZFSet.{u}} (hRM : R ∈ M) (hR : IsApprox F R)
    (hzR : pair z (F z) ∈ R) :
    leastApprox M F z ∈ M ∧ IsApprox F (leastApprox M F z) ∧ pair z (F z) ∈ leastApprox M F z := by
  have hzM : z ∈ M := hM.mem_of_pair_mem_left (hM.mem_trans hzR hRM)
  refine ⟨?_, fun u a hua ↦ ?_, mem_sep.2 ⟨hM.mem_trans hzR hRM, fun R' _ hR' ⟨b, hb⟩ ↦
    (hR' z b hb).1 ▸ hb⟩⟩
  · -- Inside `M`, the least approximation is the separation of `R` by a definable condition.
    have hsep : leastApprox M F z =
        R.sep fun p ↦ ∀ R' ∈ M, IsApprox F R' → (∃ b, pair z b ∈ R') → p ∈ R' := by
      ext p
      simp only [leastApprox, mem_sep]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨h R hRM hR ⟨_, hzR⟩, h⟩, fun ⟨hp, h⟩ ↦ ⟨hM.mem_trans hp hRM, h⟩⟩
    rw [hsep]
    refine hM.sep_mem_of_definable ?_ hRM
    have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∀ R : M,
        IsApproxIn M H R → (∃ b : M, pair z b ∈ (R : ZFSet.{u})) →
          (v 0 : ZFSet.{u}) ∈ (R : ZFSet.{u})} :=
      Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (Z : M) ↦
        ∀ R : M, IsApproxIn M H R → (∃ b : M, pair (Z : ZFSet.{u}) b ∈ (R : ZFSet.{u})) →
          (v 0 : ZFSet.{u}) ∈ (R : ZFSet.{u}))
        (definable_forall_isApproxIn_imp_mem hM hH _ _) (Set.mem_univ ⟨z, hzM⟩)
    convert hdef using 1
    ext v
    simp only [Set.mem_ofPred_eq, forall_isApproxIn_iff hM hF]
  · obtain ⟨-, hall⟩ := mem_sep.1 hua
    have huaR : pair u a ∈ R := hall R hRM hR ⟨_, hzR⟩
    refine ⟨(hR u a huaR).1, fun x hx ↦ ⟨F x, mem_sep.2 ⟨?_, fun R' _ hR' hz' ↦ ?_⟩⟩⟩
    · obtain ⟨b, hb⟩ := (hR u a huaR).2 x hx
      rw [(hR x b hb).1] at hb
      exact hM.mem_trans hb hRM
    · obtain ⟨b, hb⟩ := (hR' u a (hall R' ‹_› hR' hz')).2 x hx
      rwa [(hR' x b hb).1] at hb

include hHM in
/-- Each element `y` of `M` has an approximation of `F` in `M` containing `⟨y, F y⟩`. -/
private theorem exists_isApprox {y : ZFSet.{u}} (hy : y ∈ M) :
    ∃ R ∈ M, IsApprox F R ∧ pair y (F y) ∈ R := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    have hG (z : ZFSet.{u}) (hz : z ∈ y) : leastApprox M F z ∈ M ∧
        IsApprox F (leastApprox M F z) ∧ pair z (F z) ∈ leastApprox M F z := by
      obtain ⟨R, hRM, hR, hzR⟩ := ih z hz (hM.mem_trans hz hy)
      exact leastApprox_spec hM hF hH hRM hR hzR
    -- Collect the least approximations of the elements of `y` and take their union `U`.
    set U := ⋃₀ range fun z : y ↦ leastApprox M F z with hU_def
    have hUM : U ∈ M := hM.sUnion_mem (hM.range_mem_of_definable
      (definable_eq_leastApprox hM hF hH) hy fun z hz ↦ (hG z hz).1)
    have hU : IsApprox F U := isApprox_sUnion fun R hR ↦ by
      obtain ⟨⟨z, hz⟩, rfl⟩ := mem_range.1 hR
      exact (hG z hz).2.1
    have hzU (z : ZFSet.{u}) (hz : z ∈ y) : pair z (F z) ∈ U :=
      mem_sUnion_of_mem (hG z hz).2.2 (mem_range_self (⟨z, hz⟩ : y))
    have hFy : F y ∈ M := hF y ▸ hHM y hy _
      (range_mem_of_isApprox hM hUM hy hU fun z hz ↦ ⟨_, hzU z hz⟩)
    -- Adding `⟨y, F y⟩` to `U` gives the approximation sought.
    refine ⟨insert (pair y (F y)) U, hM.insert_mem (hM.pair_mem hy hFy) hUM, fun u a hua ↦ ?_,
      mem_insert _ _⟩
    rcases mem_insert_iff.1 hua with h | h
    · obtain ⟨rfl, rfl⟩ := pair_inj.1 h
      exact ⟨rfl, fun x hx ↦ ⟨F x, mem_insert_of_mem _ (hzU x hx)⟩⟩
    · refine ⟨(hU u a h).1, fun x hx ↦ ?_⟩
      obtain ⟨b, hb⟩ := (hU u a h).2 x hx
      exact ⟨b, mem_insert_of_mem _ hb⟩

include hHM in
/-- **`∈`-recursion in a transitive model of ZF.** Let `F` be defined by `∈`-recursion from `H`:
`F y = H y C`, with `C` the set of values of `F` at the elements of `y`. If a transitive model `M`
of ZF is closed under `H` and the graph of `H` is definable over `M`, then `M` is closed
under `F`. -/
theorem IsTransitive.apply_mem_of_recursion {y : ZFSet.{u}} (hy : y ∈ M) : F y ∈ M := by
  obtain ⟨R, hRM, -, hyR⟩ := exists_isApprox hM hF hH hHM hy
  exact hM.mem_of_pair_mem_right (hM.mem_trans hyR hRM)

include hHM in
/-- **`∈`-recursion in a transitive model of ZF.** Let `F` be defined by `∈`-recursion from `H`:
`F y = H y C`, with `C` the set of values of `F` at the elements of `y`. If a transitive model `M`
of ZF is closed under `H` and the graph of `H` is definable over `M`, then the graph of `F` is
definable over `M`: `w = F y` holds exactly when some approximation of `F` in `M` contains
`⟨y, w⟩`. -/
theorem IsTransitive.definable_eq_apply_of_recursion :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = F (v 0)} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ R : M, IsApproxIn M H R ∧ pair (v 0 : ZFSet.{u}) (v 1) ∈ (R : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set)
      ((definable_isApproxIn hM hH _).inter (hM.definable_pair_mem Set.univ _ _ _))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨R, hRM, hR, hyR⟩ := exists_isApprox hM hF hH hHM (v 0).prop
    exact ⟨⟨R, hRM⟩, (isApproxIn_iff hM hF hRM).2 hR, h ▸ hyR⟩
  · rintro ⟨R, hR, hvR⟩
    exact ((isApproxIn_iff hM hF R.prop).1 hR _ _ hvR).1

end Model

end ZFSet
