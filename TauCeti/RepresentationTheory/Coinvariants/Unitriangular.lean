/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Coinvariants.Semisimple

/-!
# Coinvariants under block unitriangular matrices

This file gives two criteria for a representation to have no nonzero coinvariants under a group of
block unitriangular matrices, that is, under the unipotent radical of a standard parabolic subgroup
of a general linear group.

Over a finite ring in which a prime `p` is nilpotent, that is, a finite ring whose order is a power
of `p`, this group is a finite `p`-group. So for a representation on a vector space, over a field of
any characteristic, it is enough that the group fixes no nonzero vector.

For a valuation ring `O` of a field `F`, the block unitriangular matrices over `O` map onto those
over the residue field. Take a representation, over any commutative ring, of a subgroup of `GL_m(F)`
which contains the block unitriangular matrices over `O`. If its restriction to these matrices is
inflated from the residue field, the vanishing of its coinvariants can be checked over the residue
field.

It also compares the coinvariants of one representation under the unipotent radicals `N_c` of the
standard parabolic subgroups `P_c = M_c N_c` of several rankings `c`. Every nonzero representation
`V` has a minimal standard parabolic subgroup with `V ≠ V(N_c)`, where `V(N_c)` is the span of the
vectors `n v - v` for `n ∈ N_c`: for all standard parabolic subgroups `P_{c'}` strictly contained in
`P_c`, `V = V(N_{c'})`. For a representation of `P_c` that is trivial on `N_c`, the
coinvariants under a unipotent radical are controlled by its intersection with `M_c`.

## Main results

* `Representation.coinvariantsKer_unitriangularSubgroup_eq_top`: the criterion in terms of fixed
  vectors, for a representation of `GL_m` of a finite ring in which a prime is nilpotent on a
  vector space.
* `Representation.coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_surjective`: the
  criterion in terms of the residue field, for any homomorphism `R → S` of commutative rings in
  place of `O ⊆ F`, any quotient of `R`, and any commutative coefficient ring.
* `Representation.coinvariantsKer_unitriangularSubgroup_subgroupOf_le`: for a representation of
  `P_c` trivial on `N_c`, a comparison of the coinvariant kernel of `N_{c'} ∩ P_c` with that of
  `N_e ∩ M_c`.
* `Representation.exists_monotone_coinvariantsKer_unitriangularSubgroup_ne_top`: a monotone ranking
  `c` with `V ≠ V(N_c)` such that `V = V(N_{c'})` for every strictly finer monotone ranking `c'`.
-/

public section

open Matrix TauCeti

namespace Representation

/-- **Coinvariants under block unitriangular matrices over a finite ring.** Let `R` be a finite
commutative ring in which a prime `p` is nilpotent, for instance a finite field of characteristic
`p` or `ℤ/pⁿℤ`. If the block unitriangular matrices over `R` fix no nonzero vector of a
representation of `GL_m(R)` on a vector space, then its coinvariants under these matrices are zero.
There is no condition on the characteristic of the coefficient field. -/
theorem coinvariantsKer_unitriangularSubgroup_eq_top {k V R α m : Type*} [Field k] [AddCommGroup V]
    [Module k V] [CommRing R] [Finite R] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : R))
    [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α} {τ : Representation k (GL m R) V}
    (h : invariants (τ.comp (unitriangularSubgroup b R).subtype) = ⊥) :
    Coinvariants.ker (τ.comp (unitriangularSubgroup b R).subtype) = ⊤ :=
  coinvariantsKer_eq_top_of_isPGroup _ (isPGroup_unitriangularSubgroup b hp) h

/-- **Coinvariants under block unitriangular matrices, tested on a quotient ring.** Let `f : R → S`
be a homomorphism and `q : R → T` a surjective homomorphism of commutative rings, for instance the
inclusion of a valuation ring in its field of fractions and the map to its residue field. Let `H` be
a subgroup of `GL_m(S)` containing the images of the block unitriangular matrices over `R`, and `σ`
a representation of `H` which on these images is inflated from a representation `τ` of `GL_m(T)`. If
the coinvariants of `τ` under the block unitriangular subgroup are zero, then so are those of `σ`
under the intersection of `H` with the block unitriangular subgroup over `S`. -/
theorem coinvariantsKer_unitriangularSubgroup_subgroupOf_eq_top_of_surjective
    {A V R S T α m : Type*} [CommRing A] [AddCommGroup V] [Module A V] [CommRing R] [CommRing S]
    [CommRing T] [Fintype m] [DecidableEq m] [LinearOrder α] {f : R →+* S} {q : R →+* T}
    (hq : Function.Surjective q) {b : m → α} {H : Subgroup (GL m S)}
    (hH : (unitriangularSubgroup b R).map (GeneralLinearGroup.map f) ≤ H)
    {σ : Representation A H V} {τ : Representation A (GL m T) V}
    (hσ : ∀ (g : GL m R) (hg : g ∈ unitriangularSubgroup b R),
      σ ⟨GeneralLinearGroup.map f g, hH (Subgroup.mem_map_of_mem _ hg)⟩ =
        τ (GeneralLinearGroup.map q g))
    (hτ : Coinvariants.ker (τ.comp (unitriangularSubgroup b T).subtype) = ⊤) :
    Coinvariants.ker (σ.comp ((unitriangularSubgroup b S).subgroupOf H).subtype) = ⊤ := by
  rw [eq_top_iff, ← hτ, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨⟨x, hx⟩, v⟩, rfl⟩
  rw [← map_generalLinearGroupMap_unitriangularSubgroup_of_surjective b hq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyH : GeneralLinearGroup.map f y ∈ H := hH (Subgroup.mem_map_of_mem _ hy)
  have hyN : (⟨_, hyH⟩ : H) ∈ (unitriangularSubgroup b S).subgroupOf H := by
    rw [Subgroup.mem_subgroupOf, mem_unitriangularSubgroup, GeneralLinearGroup.val_map_apply]
    exact ((mem_unitriangularSubgroup b).mp hy).map f
  have h := Coinvariants.sub_mem_ker
    (ρ := σ.comp ((unitriangularSubgroup b S).subgroupOf H).subtype) ⟨_, hyN⟩ v
  simpa [hσ y hy] using h

section Parabolic

variable {A V R m : Type*} [CommRing A] [AddCommGroup V] [Module A V] [CommRing R] [Fintype m]
  [DecidableEq m]

/-- **Coinvariants of a representation inflated from the Levi subgroup.** Let `σ` be a
representation of the block triangular group `P_c = M_c N_c` that is trivial on `N_c`. Let `c'` and
`e` be rankings such that, for `i` and `j` in the same block of `c`, `e j ≤ e i` implies
`c' j ≤ c' i`. Then the coinvariant kernel of `σ` for `N_{c'} ∩ P_c` is contained in the one for
`N_e ∩ M_c`. -/
theorem coinvariantsKer_unitriangularSubgroup_subgroupOf_le {α β γ : Type*} [LinearOrder α]
    [LinearOrder β] [LinearOrder γ] {c : m → α} {σ : Representation A (blockTriangularGroup R c) V}
    (hN : ∀ u : blockTriangularGroup R c, (u : GL m R) ∈ unitriangularSubgroup c R → σ u = 1)
    {c' : m → β} {e : m → γ} (he : ∀ i j, c i = c j → e j ≤ e i → c' j ≤ c' i) :
    Coinvariants.ker (σ.comp ((unitriangularSubgroup c' R).subgroupOf
        (blockTriangularGroup R c)).subtype) ≤
      Coinvariants.ker (σ.comp ((unitriangularSubgroup e R ⊓ leviSubgroup c R).subgroupOf
        (blockTriangularGroup R c)).subtype) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨u, w⟩, rfl⟩
  -- The Levi projection of `u` acts in the same way as `u` and lies in `N_e ∩ M_c`.
  let p : blockTriangularGroup R c :=
    Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection c R u)
  have hp : p ∈ (unitriangularSubgroup e R ⊓ leviSubgroup c R).subgroupOf
      (blockTriangularGroup R c) := by
    refine Subgroup.mem_subgroupOf.2 <| Subgroup.mem_inf.2
      ⟨(mem_unitriangularSubgroup _).2 <| blockUnitriangular_iff_forall_le.2 fun i j h ↦ ?_,
        (leviProjection c R u).property⟩
    have hu := blockUnitriangular_iff_forall_le.1
      ((mem_unitriangularSubgroup _).1 (Subgroup.mem_subgroupOf.1 u.property))
    rw [Subgroup.coe_inclusion, coe_leviProjection, blockDiagonalPart_apply]
    split_ifs with hij
    · exact hu i j (he i j hij h)
    · exact (one_apply_ne (ne_of_apply_ne c hij)).symm
  simpa [p, map_inclusion_leviProjection hN] using Coinvariants.sub_mem_ker
    (ρ := σ.comp ((unitriangularSubgroup e R ⊓ leviSubgroup c R).subgroupOf _).subtype) ⟨p, hp⟩ w

/-- **A minimal standard parabolic subgroup with nonzero coinvariants.** For a nonzero
representation `V` of `GL_m(R)` there is a monotone ranking `c` of the indices, with values in any
given nonempty linear order `β`, such that the coinvariants of `V` under the block unitriangular
subgroup of `c` are nonzero, while those for every strictly finer monotone ranking with values in
`β` are zero. -/
theorem exists_monotone_coinvariantsKer_unitriangularSubgroup_ne_top [Preorder m] [Nontrivial V]
    (β : Type*) [LinearOrder β] [Nonempty β] (ρ : Representation A (GL m R) V) :
    ∃ c : m → β, Monotone c ∧ Coinvariants.ker (ρ.comp (unitriangularSubgroup c R).subtype) ≠ ⊤ ∧
      ∀ c' : m → β, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
        (∃ i j, c i = c j ∧ c' i < c' j) →
        Coinvariants.ker (ρ.comp (unitriangularSubgroup c' R).subtype) = ⊤ := by
  obtain ⟨x⟩ := ‹Nonempty β›
  -- Minimize the number of pairs `(i, j)` with `c j ≤ c i`.
  obtain ⟨c, ⟨hc, hctop⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun c : m → β ↦ Monotone c ∧ Coinvariants.ker (ρ.comp (unitriangularSubgroup c R).subtype) ≠ ⊤)
    (fun c ↦ (Finset.univ.filter fun p : m × m ↦ c p.2 ≤ c p.1).card)
    ⟨fun _ ↦ x, monotone_const, by
      -- For a constant ranking, the block unitriangular subgroup is trivial.
      have : IsTrivial (ρ.comp (unitriangularSubgroup (fun _ : m ↦ x) R).subtype) := ⟨fun u ↦ by
        have hu : u = 1 := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦
          blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 u.property) i j le_rfl
        rw [hu, map_one, Module.End.one_eq_id]⟩
      rw [coinvariantsKer_eq_bot]
      exact bot_ne_top⟩
  refine ⟨c, hc, hctop, fun c' hc' hcc' ⟨i, j, hij, hij'⟩ ↦ ?_⟩
  by_contra h
  have hlt : (Finset.univ.filter fun p : m × m ↦ c' p.2 ≤ c' p.1).card <
      (Finset.univ.filter fun p : m × m ↦ c p.2 ≤ c p.1).card := by
    refine Finset.card_lt_card <| Finset.ssubset_iff_of_subset
      (Finset.monotone_filter_right _ fun p _ hp ↦ not_lt.1 fun h ↦ (hcc' _ _ h).not_ge hp) |>.2
      ⟨(i, j), by simp [hij], by simpa using hij'⟩
  exact hlt.not_ge (hmin ⟨hc', h⟩ hlt.le)

end Parabolic

end Representation
