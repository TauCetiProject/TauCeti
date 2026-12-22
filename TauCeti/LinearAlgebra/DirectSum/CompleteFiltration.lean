/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.DFinsupp.Module
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# The energy completion of a direct sum

For a family of filtered modules, `TauCeti.filteredDirectSum F` consists of families whose
coordinates lie in the prescribed filtration term outside a finite set, at every natural-number
cutoff. No monotonicity or completeness is needed to construct this submodule. When the
coordinate filtrations are complete and separated, so is its coordinatewise filtration.

`TauCeti.FilteredDirectSum.truncate` retains precisely the coordinates visible at a cutoff,
producing an actual finitely supported family. Over a ring, when the coordinate modules are
additive commutative groups, subtracting the included truncation from the original family gives
an element of the corresponding filtration term. Natural-number cutoffs may represent any chosen
cofinal sequence of energy bounds. For word coalgebras, one can index the coordinate modules by
word length, including zero.
Only finitely many lengths are then visible at each cutoff; finiteness within each coordinate
is a separate property of that coordinate module.
-/

public section

namespace TauCeti

section Semiring

variable {R ι : Type*} {M : ι → Type*}
variable [Semiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Families with only finitely many coordinates outside each filtration term. -/
def filteredDirectSum (F : ∀ i, ℕ → Submodule R (M i)) : Submodule R (∀ i, M i) where
  carrier := {x | ∀ n, {i | x i ∉ F i n}.Finite}
  zero_mem' n := by simp
  add_mem' hx hy n := ((hx n).union (hy n)).subset fun i hi ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (add_mem h.1 h.2)
  smul_mem' c x hx n := (hx n).subset fun i hi hxi ↦ hi ((F i n).smul_mem c hxi)

@[simp]
theorem mem_filteredDirectSum {F : ∀ i, ℕ → Submodule R (M i)} {x : ∀ i, M i} :
    x ∈ filteredDirectSum F ↔ ∀ n, {i | x i ∉ F i n}.Finite := Iff.rfl

namespace FilteredDirectSum

variable (F : ∀ i, ℕ → Submodule R (M i))

instance : CoeFun (filteredDirectSum F) (fun _ ↦ ∀ i, M i) := ⟨Subtype.val⟩

@[simp]
theorem coe_mk (x : ∀ i, M i) (hx : x ∈ filteredDirectSum F) (i : ι) :
    (⟨x, hx⟩ : filteredDirectSum F) i = x i := rfl

/-- Only finitely many coordinates of a completed family are visible at a cutoff. -/
theorem finite_exceptional (x : filteredDirectSum F) (n : ℕ) :
    {i | x i ∉ F i n}.Finite := (mem_filteredDirectSum.1 x.property) n

/-- The canonical inclusion of the algebraic direct sum into its energy completion. -/
def inclusion : (Π₀ i, M i) →ₗ[R] filteredDirectSum F :=
  (DFinsupp.coeFnLinearMap R).codRestrict (filteredDirectSum F) fun x n ↦
    x.finite_support.subset fun i hi hxi ↦ hi (by simp [hxi])

@[simp]
theorem inclusion_apply (x : Π₀ i, M i) (i : ι) : inclusion F x i = x i := by
  unfold inclusion
  exact congrFun ((LinearMap.codRestrict_apply (filteredDirectSum F)
    (DFinsupp.coeFnLinearMap R) x).trans (DFinsupp.coeFnLinearMap_apply x)) i

/-- The canonical direct-sum inclusion is injective. -/
theorem inclusion_injective : Function.Injective (inclusion F) := by
  intro x y h
  exact DFinsupp.ext fun i ↦ congrArg (fun z : filteredDirectSum F ↦ z i) h

/-- The coordinatewise filtration on the completed direct sum. -/
def filtration (n : ℕ) : Submodule R (filteredDirectSum F) :=
  (Submodule.pi Set.univ fun i ↦ F i n).comap (filteredDirectSum F).subtype

@[simp]
theorem mem_filtration {n : ℕ} {x : filteredDirectSum F} :
    x ∈ filtration F n ↔ ∀ i, x i ∈ F i n := by
  simp [filtration, Submodule.mem_pi]

/-- Descending coordinate filtrations induce a descending completion filtration. -/
theorem filtration_antitone (hF : ∀ i, Antitone (F i)) : Antitone (filtration F) :=
  fun _ _ h _ hx ↦ (mem_filtration F).2 fun i ↦ hF i h ((mem_filtration F).1 hx i)

/-- Keep the finitely many coordinates outside the cutoff submodules. This need not be linear. -/
noncomputable def truncate (n : ℕ) (x : filteredDirectSum F) : Π₀ i, M i := by
  classical
  exact DFinsupp.mk (x.property n).toFinset fun i ↦ x i

open Classical in
@[simp]
theorem truncate_apply (n : ℕ) (x : filteredDirectSum F) (i : ι) :
    truncate F n x i = if x i ∈ F i n then 0 else x i := by
  classical
  simp only [truncate, DFinsupp.mk_apply, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs <;> simp_all

/-- The support of the cutoff consists precisely of its visible coordinates. -/
theorem truncate_support (n : ℕ) (x : filteredDirectSum F) :
    {i | truncate F n x i ≠ 0} = {i | x i ∉ F i n} := by
  classical
  ext i
  simp only [Set.mem_ofPred_eq, truncate_apply]
  split_ifs with hi
  · simp [hi]
  · simp only [hi, not_false_eq_true, iff_true]
    exact fun h ↦ hi (h ▸ (F i n).zero_mem)

end FilteredDirectSum
end Semiring

section Ring

variable {R ι : Type*} {M : ι → Type*}
variable [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

namespace FilteredDirectSum

variable (F : ∀ i, ℕ → Submodule R (M i))

/-- Finite cutoff approximations agree with the original family modulo the cutoff. -/
theorem sub_inclusion_truncate_mem_filtration (n : ℕ) (x : filteredDirectSum F) :
    x - inclusion F (truncate F n x) ∈ filtration F n := by
  classical
  rw [mem_filtration]
  intro i
  simp only [Submodule.coe_sub, Pi.sub_apply, inclusion_apply]
  rw [truncate_apply]
  split_ifs with hi
  · simpa using hi
  · simp

/-- Coordinatewise complete separated filtrations give a complete separated energy completion. -/
theorem isCompleteFiltration_filtration (hF : ∀ i, IsCompleteFiltration (F i)) :
    IsCompleteFiltration (filtration F) where
  antitone := filtration_antitone F fun i ↦ (hF i).antitone
  eq_zero_of_forall_mem x hx := Subtype.ext <| funext fun i ↦
    (hF i).eq_zero_of_forall_mem (x i) fun n ↦ (mem_filtration F).1 (hx n) i
  exists_limit x hx := by
    obtain ⟨L, hL⟩ := (IsCompleteFiltration.pi hF).exists_limit (fun n ↦ (x n).val)
      fun n ↦ Submodule.mem_pi.2 fun i _ ↦ (mem_filtration F).1 (hx n) i
    have hfinite : ∀ n, {i | L i ∉ F i n}.Finite := by
      intro n
      refine ((x n).property n).subset fun i hi hxi ↦ hi ?_
      have hdiff := Submodule.mem_pi.1 (hL n) i (Set.mem_univ i)
      simpa using add_mem hdiff hxi
    exact ⟨⟨L, hfinite⟩, fun n ↦ (mem_filtration F).2 fun i ↦
      Submodule.mem_pi.1 (hL n) i (Set.mem_univ i)⟩

end FilteredDirectSum
end Ring
end TauCeti
