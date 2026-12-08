/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
-- `Commute.units_val_iff` transports commutation between units and their values.
public import Mathlib.Algebra.Group.Commute.Units
-- `Subgroup.zpowers` occurs in `Subgroup.zpowers_le_centralizer_singleton`.
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Finite.Basic
-- `Subgroup.centralizer` occurs in the statement below.
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.Zorn
import TauCeti.Algebra.Group.Torsion
-- `group` proves the conjugation identity behind `commute_conj_zpow_of_inv_mul_mem_centralizer`.
import Mathlib.Tactic.Group

/-!
# Centralizers and maximal commutative subgroups

Centralizers of a group of units are computed on the underlying monoid: a unit centralizes another
exactly when their values commute. Mathlib has both halves —
`Subgroup.mem_centralizer_singleton_iff` turns membership into an equation, and
`Commute.units_val_iff` transports that equation between `Mˣ` and `M` — but not their combination,
which is the form every concrete centralizer computation in a matrix group starts from.

## Main results

* `TauCeti.mem_centralizer_singleton_iff_commute_val`: a unit lies in the centralizer of a unit `g`
  exactly when the two commute as elements of the monoid.
* `TauCeti.commute_val_coe_iff`: two elements of a subgroup of units commute exactly when their
  values in the monoid do.
* `Subgroup.zpowers_le_centralizer_singleton`: an element's cyclic subgroup lies in its
  centralizer.
* `Subgroup.mem_centralizer_zpowers_iff`: an element centralizes a cyclic subgroup exactly when it
  commutes with its generator.
* `Subgroup.centralizer_singleton_eq_zpowers_of_centralizer_le`: an element whose cyclic subgroup
  contains the centralizer of some element generates its own centralizer.
* `Subgroup.eq_of_centralizer_eq_self_of_le_of_isMulCommutative`: a self-centralizing subgroup is
  maximal among commutative subgroups.
* `Subgroup.exists_maximal_isMulCommutative`: every commutative subgroup lies in a maximal one.
* `Subgroup.centralizer_zpow_eq` and `Subgroup.centralizer_pow_eq`: nonzero powers have the same
  centralizer as their base in groups with unique roots.
* `Group.commute_conj_zpow_of_inv_mul_mem_centralizer`: conjugates of powers of `u` by `y` and
  `y'` commute when `y⁻¹ * y'` centralizes `u`.
* `Group.infinite_setOf_isConj_of_notMem_center`: in a group with unique roots, every noncentral
  element has an infinite conjugacy class.
-/

public section

namespace TauCeti

/-- Membership in the centralizer of a unit `g`, read on the underlying monoid. -/
theorem mem_centralizer_singleton_iff_commute_val {M : Type*} [Monoid M] {g h : Mˣ} :
    h ∈ Subgroup.centralizer {g} ↔ Commute (g : M) (h : M) :=
  ⟨fun hh => Commute.units_val_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mp hh).symm,
    fun hh => Subgroup.mem_centralizer_singleton_iff.mpr (Commute.units_val_iff.mp hh).symm⟩

/-- Two elements of a subgroup, or of any submonoid, of the units of `M` commute exactly when their
values in `M` do. -/
theorem commute_val_coe_iff {M S : Type*} [Monoid M] [SetLike S Mˣ] [MulMemClass S Mˣ] {s : S}
    {g h : s} : Commute ((g : Mˣ) : M) ((h : Mˣ) : M) ↔ Commute g h :=
  Commute.units_val_iff.trans Submonoid.commute_coe_coe

end TauCeti

namespace Subgroup

/-- An element centralizes the cyclic subgroup `⟨a⟩` exactly when it commutes with `a`. -/
theorem mem_centralizer_zpowers_iff {G : Type*} [Group G] {a g : G} :
    g ∈ centralizer (zpowers a : Set G) ↔ g * a = a * g := by
  rw [zpowers_eq_closure, centralizer_closure, mem_centralizer_singleton_iff, commute_iff_eq]

/-- Every abelian subgroup is contained in a maximal abelian subgroup. -/
theorem exists_maximal_isMulCommutative {G : Type*} [Group G] (H : Subgroup G)
    (hH : IsMulCommutative H) :
    ∃ M : Subgroup G, H ≤ M ∧ Maximal (fun K : Subgroup G => IsMulCommutative K) M := by
  classical
  apply zorn_le_nonempty₀ {K : Subgroup G | IsMulCommutative K} ?_ H hH
  intro c hc hcc y hy
  have : ∀ K : c, IsMulCommutative (K : Subgroup G) := fun K => hc K.property
  have hcomm : IsMulCommutative (sSup c : Subgroup G) := by
    rw [sSup_eq_iSup']
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    exact Subgroup.isMulCommutative_iSup hcc.directedOn.directed_val
  exact ⟨sSup c, hcomm, fun K hK => le_sSup hK⟩

/-- An element whose cyclic subgroup contains the centralizer of some element generates its own
centralizer. -/
theorem centralizer_singleton_eq_zpowers_of_centralizer_le {G : Type*} [Group G] {x c : G}
    (h : centralizer {x} ≤ zpowers c) : centralizer {c} = zpowers c := by
  refine le_antisymm (fun y hy ↦ ?_) (zpowers_le_centralizer_singleton c)
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (h (mem_centralizer_singleton_iff.2 rfl))
  exact h (mem_centralizer_singleton_iff.2
    (Commute.zpow_right (mem_centralizer_singleton_iff.1 hy) k))

/-- A self-centralizing subgroup is maximal among commutative subgroups. -/
theorem eq_of_centralizer_eq_self_of_le_of_isMulCommutative {G : Type*} [Group G]
    {S H : Subgroup G} (hS : Subgroup.centralizer (S : Set G) = S) [IsMulCommutative H]
    (hle : S ≤ H) :
    H = S :=
  le_antisymm
    (by
      rw [← hS]
      exact (Subgroup.le_centralizer (H := H)).trans
        (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hle)))
    hle

end Subgroup

namespace Subgroup

variable {G : Type*} [Group G] [HasUniqueRoots G] (x : G)

/-- Taking a nonzero integer power does not change the centralizer of an element in a group
with unique roots. -/
@[simp]
theorem centralizer_zpow_eq {n : ℤ} (hn : n ≠ 0) :
    centralizer {x ^ n} = centralizer {x} := by
  ext y
  simp only [mem_centralizer_singleton_iff, Commute.zpow_right_iff hn]

/-- Taking a nonzero natural power does not change the centralizer of an element in a group
with unique roots. -/
@[simp]
theorem centralizer_pow_eq {n : ℕ} (hn : n ≠ 0) :
    centralizer {x ^ n} = centralizer {x} := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  simpa only [zpow_natCast] using centralizer_zpow_eq x hn'

end Subgroup

namespace Group

variable {G : Type*} [Group G]

/-- Conjugates of powers of `u` by `y` and `y'` commute when `y⁻¹ * y'` centralizes `u`. -/
theorem commute_conj_zpow_of_inv_mul_mem_centralizer {u y y' : G} (e e' : ℤ)
    (hy : y⁻¹ * y' ∈ Subgroup.centralizer {u}) :
    Commute (y * u ^ e * y⁻¹) (y' * u ^ e' * y'⁻¹) := by
  have hc : Commute (y⁻¹ * y') (u ^ e') :=
    (Commute.zpow_right (Subgroup.mem_centralizer_singleton_iff.1 hy) e')
  have : y' * u ^ e' * y'⁻¹ = y * u ^ e' * y⁻¹ := by
    calc y' * u ^ e' * y'⁻¹ = y * ((y⁻¹ * y') * u ^ e' * (y⁻¹ * y')⁻¹) * y⁻¹ := by group
      _ = y * u ^ e' * y⁻¹ := by rw [hc.eq, mul_inv_cancel_right]
  rw [this, Commute.conj_iff]
  exact Commute.zpow_zpow_self u e e'

/-- In a group with unique roots, every element outside the center has an infinite conjugacy
class. -/
theorem infinite_setOf_isConj_of_notMem_center [HasUniqueRoots G] {g : G}
    (hg : g ∉ Subgroup.center G) : {x : G | IsConj g x}.Infinite := by
  rw [Subgroup.mem_center_iff] at hg
  push Not at hg
  obtain ⟨u, hug⟩ := hg
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => u ^ n * g * (u ^ n)⁻¹)
    (fun m n hmn => ?_) (fun n => isConj_iff.2 ⟨u ^ n, rfl⟩)
  by_contra hne
  dsimp only at hmn
  have hcomm : Commute (u ^ (m - n)) g := by
    rw [Commute, SemiconjBy]
    calc u ^ (m - n) * g = (u ^ n)⁻¹ * ((u ^ m * g * (u ^ m)⁻¹) * u ^ m) := by group
      _ = (u ^ n)⁻¹ * ((u ^ n * g * (u ^ n)⁻¹) * u ^ m) := by rw [hmn]
      _ = g * u ^ (m - n) := by group
  exact hug ((Commute.zpow_left_iff (sub_ne_zero.2 hne)).1 hcomm).eq

end Group
