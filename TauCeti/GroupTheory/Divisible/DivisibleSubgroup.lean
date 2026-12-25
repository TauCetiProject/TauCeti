/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.DFinsupp
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Elements divisible by every positive integer

For an abelian group `A`, `TauCeti.AddCommGroup.divisibleSubgroup A`, written `div A`, is the
subgroup `⋂_{m ≥ 1} m A`: an element `x` lies in it when, for each `m ≥ 1`, some `y ∈ A` has
`m • y = x`. The roots are taken in `A`, with no compatibility between different `m` and no
requirement that they lie in `div A` itself, so `div A` need not be a divisible group: it contains
the largest divisible subgroup of `A` (`TauCeti.AddCommGroup.maxDivisible_le_divisibleSubgroup`) but
may be larger. For a number field `F` and positive even `n`, the finite subgroup `div K_n(F)` is
compared with the wild kernel of `F`.

The subgroup is functorial, identified by isomorphisms, compatible with products and direct sums,
the whole group for a divisible group, and zero for residually finite groups, groups of bounded
exponent and `ℤ`. For a finite set `s`, the intersections `s ∩ m A` equal `s ∩ div A` for every
nonzero multiple `m` of a single positive `m₀`
(`TauCeti.AddCommGroup.exists_inter_range_nsmul_eq_inter_divisibleSubgroup`): finitely many moduli
exclude the finitely many elements of `s` outside `div A`. The same holds for a finite subgroup `T`
in place of `s` (`TauCeti.AddCommGroup.exists_inf_range_nsmul_eq_inf_divisibleSubgroup`). When `T`
contains `div A`, these intersections are `div A` itself. A modulus annihilating `T` need not be
such an `m₀`.

## Main definitions

* `TauCeti.AddCommGroup.divisibleSubgroup A`: the subgroup `⋂_{m ≥ 1} m A`.

## Main results

* `TauCeti.AddCommGroup.mem_divisibleSubgroup_iff`: membership through roots in `A`.
* `TauCeti.AddCommGroup.divisibleSubgroup_le_range_nsmul`,
  `TauCeti.AddCommGroup.le_divisibleSubgroup`: `div A` lies in every `m A` with `m ≠ 0`, and
  contains every subgroup whose elements have roots in `A` of every positive order.
* `TauCeti.AddCommGroup.divisibleSubgroup_eq_top`: `div A = A` for a divisible group.
* `AddMonoidHom.map_divisibleSubgroup_le`, `AddEquiv.map_divisibleSubgroup`: functoriality, and
  identification by additive equivalences.
* `TauCeti.AddCommGroup.divisibleSubgroup_prod`, `TauCeti.AddCommGroup.divisibleSubgroup_pi`,
  `TauCeti.AddCommGroup.mem_divisibleSubgroup_directSum_iff`: products and direct sums.
* `TauCeti.AddCommGroup.divisibleSubgroup_eq_bot_of_exponentExists`,
  `TauCeti.AddCommGroup.divisibleSubgroup_eq_bot_of_residuallyFinite`,
  `TauCeti.AddCommGroup.divisibleSubgroup_int`: `div A = 0` for groups of bounded exponent,
  residually finite groups and `ℤ`.
* `TauCeti.AddCommGroup.exists_inter_range_nsmul_eq_inter_divisibleSubgroup`,
  `TauCeti.AddCommGroup.exists_inf_range_nsmul_eq_inf_divisibleSubgroup`,
  `TauCeti.AddCommGroup.exists_inf_range_nsmul_eq_divisibleSubgroup`: the eventual
  multiplication-intersection theorem, for finite sets and finite subgroups.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), V.6.8.2.
* C. A. Weibel, *Higher wild kernels and divisibility in the K-theory of number fields*, author
  preprint (2004), Introduction and Corollary 4.6.
-/

public section

open Function

namespace TauCeti.AddCommGroup

open AddSubgroup

variable (A : Type*) [AddCommGroup A]

/-- The subgroup `div A = ⋂_{m ≥ 1} m A` of elements of an abelian group `A` divisible by every
positive integer. The roots are taken in `A`, so `div A` need not be a divisible group. -/
def divisibleSubgroup : AddSubgroup A :=
  ⨅ (n : ℕ) (_ : n ≠ 0), (nsmulAddMonoidHom (α := A) n).range

theorem divisibleSubgroup_def :
    divisibleSubgroup A = ⨅ (n : ℕ) (_ : n ≠ 0), (nsmulAddMonoidHom (α := A) n).range :=
  (rfl)

variable {A}

/-- **Ambient roots.** An element lies in `div A` exactly when, for every `n ≠ 0`, it is `n • y`
for some `y ∈ A`. -/
theorem mem_divisibleSubgroup_iff {x : A} :
    x ∈ divisibleSubgroup A ↔ ∀ n : ℕ, n ≠ 0 → ∃ y : A, n • y = x := by
  simp [divisibleSubgroup_def, mem_iInf]

/-- `div A` lies in every subgroup `n A` with `n ≠ 0`. -/
theorem divisibleSubgroup_le_range_nsmul {n : ℕ} (hn : n ≠ 0) :
    divisibleSubgroup A ≤ (nsmulAddMonoidHom (α := A) n).range := fun _ hx ↦
  mem_divisibleSubgroup_iff.1 hx n hn

/-- **Universal containment.** A subgroup whose elements have roots in `A` of every positive order
lies in `div A`. -/
theorem le_divisibleSubgroup {D : AddSubgroup A}
    (hD : ∀ x ∈ D, ∀ n : ℕ, n ≠ 0 → ∃ y : A, n • y = x) : D ≤ divisibleSubgroup A :=
  fun x hx ↦ mem_divisibleSubgroup_iff.2 (hD x hx)

/-- `div A` is the whole group exactly when the group is divisible. -/
theorem divisibleSubgroup_eq_top_iff :
    divisibleSubgroup A = ⊤ ↔ ∀ n : ℕ, n ≠ 0 → Surjective fun x : A ↦ n • x := by
  simp only [eq_top_iff', mem_divisibleSubgroup_iff, Surjective]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_comm)

/-- A group divisible by every nonzero integer is its own `div`. Mathlib provides this
divisibility for `AddCircle p` and for division rings of characteristic zero, such as `ℚ`. -/
@[simp]
theorem divisibleSubgroup_eq_top [IsDivisibleBy A ℤ] : divisibleSubgroup A = ⊤ :=
  divisibleSubgroup_eq_top_iff.2 fun n hn ↦ by
    simpa only [natCast_zsmul] using IsDivisibleBy.surjective_smul A ℤ (Int.natCast_ne_zero.2 hn)

end TauCeti.AddCommGroup

namespace AddMonoidHom

open TauCeti.AddCommGroup

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An additive homomorphism carries elements of `div A` to elements of `div B`. -/
theorem map_mem_divisibleSubgroup (f : A →+ B) {x : A} (hx : x ∈ divisibleSubgroup A) :
    f x ∈ divisibleSubgroup B := by
  refine mem_divisibleSubgroup_iff.2 fun n hn ↦ ?_
  obtain ⟨y, hy⟩ := mem_divisibleSubgroup_iff.1 hx n hn
  exact ⟨f y, by rw [← map_nsmul, hy]⟩

/-- An additive homomorphism carries `div A` into `div B`, stated with preimages. -/
theorem divisibleSubgroup_le_comap (f : A →+ B) :
    divisibleSubgroup A ≤ (divisibleSubgroup B).comap f := fun _ ↦
  f.map_mem_divisibleSubgroup

/-- An additive homomorphism carries `div A` into `div B`. -/
theorem map_divisibleSubgroup_le (f : A →+ B) :
    (divisibleSubgroup A).map f ≤ divisibleSubgroup B :=
  AddSubgroup.map_le_iff_le_comap.2 f.divisibleSubgroup_le_comap

end AddMonoidHom

namespace AddEquiv

open TauCeti.AddCommGroup

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An additive equivalence identifies the subgroups `div`. -/
@[simp]
theorem map_divisibleSubgroup (e : A ≃+ B) :
    (divisibleSubgroup A).map e = divisibleSubgroup B := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨e.symm x, (e.symm : B →+ A).map_mem_divisibleSubgroup hx, by simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact (e : A →+ B).map_mem_divisibleSubgroup hy

end AddEquiv

namespace TauCeti.AddCommGroup

open AddSubgroup

variable {A : Type*} [AddCommGroup A]

section Products

variable {B : Type*} [AddCommGroup B]

/-- `div` of a product is the product of the subgroups `div`. -/
@[simp]
theorem divisibleSubgroup_prod :
    divisibleSubgroup (A × B) = (divisibleSubgroup A).prod (divisibleSubgroup B) := by
  -- Multiplication by `n` acts componentwise, so its range is computed componentwise.
  have hsmul (n : ℕ) : nsmulAddMonoidHom (α := A × B) n =
      (nsmulAddMonoidHom (α := A) n).prodMap (nsmulAddMonoidHom (α := B) n) :=
    AddMonoidHom.ext fun _ ↦ by simp [Prod.ext_iff]
  ext x
  simp only [divisibleSubgroup_def, mem_iInf, hsmul, AddMonoidHom.range_prodMap, mem_prod,
    imp_and, forall_and]

/-- `div` of a product of a family is the product of the subgroups `div`. -/
@[simp]
theorem divisibleSubgroup_pi {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] :
    divisibleSubgroup (∀ i, A i) = AddSubgroup.pi Set.univ fun i ↦ divisibleSubgroup (A i) := by
  ext x
  simp only [mem_pi, Set.mem_univ, true_implies, mem_divisibleSubgroup_iff]
  refine ⟨fun h i n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h n hn
    exact ⟨y i, congrFun hy i⟩
  · choose y hy using fun i ↦ h i n hn
    exact ⟨y, funext hy⟩

/-- An element of a direct sum lies in `div` exactly when each of its components does. -/
@[simp]
theorem mem_divisibleSubgroup_directSum_iff {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] {x : DirectSum ι A} :
    x ∈ divisibleSubgroup (DirectSum ι A) ↔ ∀ i, x i ∈ divisibleSubgroup (A i) := by
  -- Multiplication by `n` acts componentwise, so its range is computed componentwise.
  have hsmul (n : ℕ) : nsmulAddMonoidHom (α := Π₀ i, A i) n =
      DFinsupp.mapRange.addMonoidHom fun i ↦ nsmulAddMonoidHom (α := A i) n :=
    AddMonoidHom.ext fun _ ↦ DFinsupp.ext fun _ ↦ by simp
  -- Mathlib computes such ranges on `Π₀ i, A i` (`DFinsupp.range_mapRangeAddMonoidHom`), which is
  -- by definition the direct sum `⨁ i, A i`; restate the claim there.
  revert x
  change ∀ x : Π₀ i, A i, x ∈ divisibleSubgroup (Π₀ i, A i) ↔ ∀ i, x i ∈ divisibleSubgroup (A i)
  intro x
  simp only [divisibleSubgroup_def, mem_iInf, hsmul, DFinsupp.range_mapRangeAddMonoidHom,
    mem_comap, mem_pi, Set.mem_univ, true_implies, DFinsupp.coeFnAddMonoidHom_apply]
  exact ⟨fun h i n hn ↦ h n hn i, fun h n hn i ↦ h i n hn⟩

end Products

section Exponent

/-- A group of bounded exponent has `div A = 0`. -/
theorem divisibleSubgroup_eq_bot_of_exponentExists (h : AddMonoid.ExponentExists A) :
    divisibleSubgroup A = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := mem_divisibleSubgroup_iff.1 hx _ (AddMonoid.exponent_ne_zero.2 h)
  exact (mem_bot).2 (AddMonoid.exponent_nsmul_eq_zero y)

/-- A residually finite group has `div A = 0`. -/
@[simp]
theorem divisibleSubgroup_eq_bot_of_residuallyFinite [AddGroup.ResiduallyFinite A] :
    divisibleSubgroup A = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx ↦
    AddGroup.ResiduallyFinite.eq_zero_of_forall_exists_nsmul_eq fun n ↦
      mem_divisibleSubgroup_iff.1 hx n n.ne_zero

end Exponent

/-- The integers have `div ℤ = 0`. -/
@[simp]
theorem divisibleSubgroup_int : divisibleSubgroup ℤ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, hy⟩ := mem_divisibleSubgroup_iff.1 hx (x.natAbs + 1) (Nat.add_one_ne_zero _)
  rw [nsmul_eq_mul] at hy
  exact mem_bot.2 <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨y, hy.symm⟩ (by omega)

/-- **Eventual multiplication-intersection.** If `s` is a finite set, there is an `m₀ ≠ 0` with
`s ∩ m A = s ∩ div A` for every `m ≠ 0` divisible by `m₀`. -/
theorem exists_inter_range_nsmul_eq_inter_divisibleSubgroup {s : Set A} (hs : s.Finite) :
    ∃ m₀ : ℕ, m₀ ≠ 0 ∧ ∀ m : ℕ, m ≠ 0 → m₀ ∣ m →
      s ∩ (nsmulAddMonoidHom (α := A) m).range = s ∩ divisibleSubgroup A := by
  classical
  -- Each element outside `div A` is excluded from `n A` by some modulus `n ≠ 0`.
  have hex (t : A) (ht : t ∉ divisibleSubgroup A) : ∃ n : ℕ, n ≠ 0 ∧ ∀ y : A, n • y ≠ t := by
    simpa [mem_divisibleSubgroup_iff] using ht
  choose! f hf0 hf using hex
  -- Take for `m₀` the product of these moduli over the finitely many elements of `s` outside
  -- `div A`.
  let t : Finset A := hs.toFinset.filter (· ∉ divisibleSubgroup A)
  have ht {x : A} : x ∈ t ↔ x ∈ s ∧ x ∉ divisibleSubgroup A := by
    simp [t]
  refine ⟨∏ x ∈ t, f x, Finset.prod_ne_zero_iff.2 fun x hx ↦ hf0 x (ht.1 hx).2,
    fun m hm hdvd ↦ subset_antisymm (fun x hx ↦ ?_)
      (Set.inter_subset_inter_right s (divisibleSubgroup_le_range_nsmul hm))⟩
  obtain ⟨hxs, y, hy⟩ := hx
  refine ⟨hxs, ?_⟩
  by_contra hx'
  obtain ⟨k, hk⟩ := (Finset.dvd_prod_of_mem f (ht.2 ⟨hxs, hx'⟩)).trans hdvd
  refine hf x hx' (k • y) ?_
  rw [smul_smul, ← hk, ← hy, nsmulAddMonoidHom_apply]

/-- **Eventual multiplication-intersection.** If `T` is a finite subgroup, there is an `m₀ ≠ 0`
with `T ⊓ m A = T ⊓ div A` for every `m ≠ 0` divisible by `m₀`. -/
theorem exists_inf_range_nsmul_eq_inf_divisibleSubgroup (T : AddSubgroup A) [Finite T] :
    ∃ m₀ : ℕ, m₀ ≠ 0 ∧ ∀ m : ℕ, m ≠ 0 → m₀ ∣ m →
      T ⊓ (nsmulAddMonoidHom (α := A) m).range = T ⊓ divisibleSubgroup A := by
  obtain ⟨m₀, hm₀, h⟩ := exists_inter_range_nsmul_eq_inter_divisibleSubgroup (T : Set A).toFinite
  exact ⟨m₀, hm₀, fun m hm hdvd ↦ SetLike.coe_injective (by simpa using h m hm hdvd)⟩

/-- **Eventual multiplication-intersection.** If `T` is a finite subgroup containing `div A`, there
is an `m₀ ≠ 0` with `T ⊓ m A = div A` for every `m ≠ 0` divisible by `m₀`. -/
theorem exists_inf_range_nsmul_eq_divisibleSubgroup {T : AddSubgroup A} [Finite T]
    (hT : divisibleSubgroup A ≤ T) :
    ∃ m₀ : ℕ, m₀ ≠ 0 ∧ ∀ m : ℕ, m ≠ 0 → m₀ ∣ m →
      T ⊓ (nsmulAddMonoidHom (α := A) m).range = divisibleSubgroup A := by
  simpa only [inf_eq_right.2 hT] using exists_inf_range_nsmul_eq_inf_divisibleSubgroup T

end TauCeti.AddCommGroup
