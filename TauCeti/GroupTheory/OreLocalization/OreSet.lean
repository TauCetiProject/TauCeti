/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Finset.Insert
public import Mathlib.Order.Directed
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Common left multiples in left Ore sets, transport of Ore sets, and Ore sets in submonoids

The left Ore condition gives every element `s` of a left Ore set `S` and every `t ∈ S` a common
left multiple `s' * s = r * t` with `s' ∈ S`. Iterating, finitely many elements of `S` have a
common left multiple in `S` (`Finset.exists_forall_eq_mul_of_oreSet`). This is how fractions with
finitely many denominators are brought to a common denominator, for instance the coefficients of
a polynomial over an Ore localization.

A monoid isomorphism `e : M ≃* M'` carries left Ore sets of `M` to left Ore sets of `M'`
(`MulEquiv.nonempty_oreSet_map`). This transfers the left Ore condition from a model of a ring,
such as an Ore extension, to an isomorphic subring.

For a submonoid `M` of a monoid `R` and a submonoid `S` of `R`, or more generally a subobject `S`
such as a subring, the elements of `M` lying in `S` form a submonoid of `S`. The left Ore condition
for these submonoids passes to unions of directed families
(`SubmonoidClass.nonempty_oreSet_comap_subtype_of_directedOn`), and for `S` containing all of `R` it
holds exactly when `M` is a left Ore set of `R`
(`SubmonoidClass.nonempty_oreSet_comap_subtype_iff_of_forall_mem`).

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Proposition 2.2, p. 421.
-/

public section

open OreLocalization

namespace Finset

variable {M : Type*} [Monoid M] {S : Submonoid M} [OreSet S]

/-- **Common left multiples in a left Ore set.** For a finite family `s` of elements of a left Ore
set `S`, some `s' ∈ S` is a left multiple `s' = rᵢ * sᵢ` of every member of the family. -/
theorem exists_forall_eq_mul_of_oreSet {ι : Type*} (t : Finset ι) (s : ι → S) :
    ∃ s' : S, ∀ i ∈ t, ∃ r : M, (s' : M) = r * s i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j t _ ih =>
    obtain ⟨s', hs'⟩ := ih
    refine ⟨oreDenom (s' : M) (s j) * s', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨oreNum (s' : M) (s i), by rw [Submonoid.coe_mul, ore_eq]⟩
    · obtain ⟨r, hr⟩ := hs' i hi
      exact ⟨oreDenom (s' : M) (s j) * r, by rw [Submonoid.coe_mul, hr, mul_assoc]⟩

end Finset

namespace MulEquiv

variable {M M' : Type*} [Monoid M] [Monoid M']

/-- **Transport of left Ore sets.** The image of a left Ore set under a monoid isomorphism is a
left Ore set. -/
theorem nonempty_oreSet_map (e : M ≃* M') (S : Submonoid M) [OreSet S] :
    Nonempty (OreSet (S.map e)) := by
  let f (s : S.map e) : S := ⟨e.symm s, by
    obtain ⟨t, ht, hts⟩ := Submonoid.mem_map.1 s.property
    simpa [← hts] using ht⟩
  let g (s : S) : S.map e := ⟨e s, Submonoid.mem_map_of_mem e s.property⟩
  exact ⟨{
    ore_right_cancel r₁ r₂ s h := by
      obtain ⟨u, hu⟩ := ore_right_cancel (e.symm r₁) (e.symm r₂) (f s) <| by
        simpa [f] using congrArg e.symm h
      exact ⟨g u, by simpa [g] using congrArg e hu⟩
    oreNum r s := e (oreNum (e.symm r) (f s))
    oreDenom r s := g (oreDenom (e.symm r) (f s))
    ore_eq r s := by simpa [f, g] using congrArg e (ore_eq (e.symm r) (f s)) }⟩

end MulEquiv

namespace SubmonoidClass

variable {R A : Type*} [Monoid R] [SetLike A R] [SubmonoidClass A R] {M : Submonoid R} {T : A}

/-- **Left Ore sets in a directed union.** Let `T` be the union of a directed family `c` of
submonoids of `R`, or of subobjects such as subrings. If a submonoid `M` of `R` meets every member
`S` of the family in a left Ore set of `S`, then it meets `T` in a left Ore set of `T`. -/
theorem nonempty_oreSet_comap_subtype_of_directedOn [LE A] [IsMemLE A R] {c : Set A}
    (hc : DirectedOn (· ≤ ·) c) (hT : ∀ r, r ∈ T ↔ ∃ S ∈ c, r ∈ S)
    (hM : ∀ S ∈ c, Nonempty (OreSet (M.comap (SubmonoidClass.subtype S)))) :
    Nonempty (OreSet (M.comap (SubmonoidClass.subtype T))) := by
  -- Both Ore conditions involve finitely many elements, which lie in a common member `S` of the
  -- family; the condition in `S` is read in `T`, the products being computed in `R`.
  have key {a b d : R} (ha : a ∈ T) (hb : b ∈ T) (hd : d ∈ T) : ∃ S ∈ c, a ∈ S ∧ b ∈ S ∧ d ∈ S := by
    obtain ⟨S₁, h₁, ha⟩ := (hT a).1 ha
    obtain ⟨S₂, h₂, hb⟩ := (hT b).1 hb
    obtain ⟨S₃, h₃, hd⟩ := (hT d).1 hd
    obtain ⟨S₄, h₄, h₁₄, h₂₄⟩ := hc S₁ h₁ S₂ h₂
    obtain ⟨S, hS, h₄S, h₃S⟩ := hc S₄ h₄ S₃ h₃
    exact ⟨S, hS, mem_of_le_of_mem h₄S (mem_of_le_of_mem h₁₄ ha),
      mem_of_le_of_mem h₄S (mem_of_le_of_mem h₂₄ hb), mem_of_le_of_mem h₃S hd⟩
  refine nonempty_oreSet_iff.2 ⟨fun r₁ r₂ s h ↦ ?_, fun r s ↦ ?_⟩
  · obtain ⟨S, hS, h₁, h₂, h₃⟩ := key r₁.property r₂.property (s : T).property
    obtain ⟨_⟩ := hM S hS
    let t : M.comap (SubmonoidClass.subtype S) := ⟨⟨s, h₃⟩, s.property⟩
    obtain ⟨u, hu⟩ := ore_right_cancel (⟨r₁, h₁⟩ : S) ⟨r₂, h₂⟩ t
      (Subtype.ext (congrArg Subtype.val h :))
    exact ⟨⟨⟨u, (hT _).2 ⟨S, hS, (u : S).property⟩⟩, u.property⟩,
      Subtype.ext (congrArg Subtype.val hu :)⟩
  · obtain ⟨S, hS, h₁, h₂, -⟩ := key r.property (s : T).property r.property
    obtain ⟨_⟩ := hM S hS
    let a : S := ⟨r, h₁⟩
    let t : M.comap (SubmonoidClass.subtype S) := ⟨⟨s, h₂⟩, s.property⟩
    let n : S := oreNum a t
    let d : M.comap (SubmonoidClass.subtype S) := oreDenom a t
    exact ⟨⟨n, (hT _).2 ⟨S, hS, n.property⟩⟩,
      ⟨⟨d, (hT _).2 ⟨S, hS, (d : S).property⟩⟩, d.property⟩,
      Subtype.ext (congrArg Subtype.val (ore_eq a t) :)⟩

/-- If `T` contains every element of `R`, then a submonoid `M` of `R` meets `T` in a left Ore set
of `T` exactly when it is a left Ore set of `R`. -/
theorem nonempty_oreSet_comap_subtype_iff_of_forall_mem (hT : ∀ r, r ∈ T) :
    Nonempty (OreSet (M.comap (SubmonoidClass.subtype T))) ↔ Nonempty (OreSet M) := by
  let e : T ≃* R := MulEquiv.ofBijective (SubmonoidClass.subtype T)
    ⟨SubmonoidClass.subtype_injective T, fun r ↦ ⟨⟨r, hT r⟩, rfl⟩⟩
  refine ⟨fun ⟨_⟩ ↦ ?_, fun ⟨_⟩ ↦ ?_⟩
  · convert e.nonempty_oreSet_map (M.comap (SubmonoidClass.subtype T))
    exact (Submonoid.map_comap_eq_of_surjective e.surjective M).symm
  · convert e.symm.nonempty_oreSet_map M
    exact Submonoid.comap_equiv_eq_map_symm e M

end SubmonoidClass
