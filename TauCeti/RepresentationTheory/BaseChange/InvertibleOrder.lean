/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Scalar extension of representations of finite groups of invertible order

Let `G` be a finite group whose order is invertible in a commutative ring `R`, and `ρ` a
representation of `G` on an `R`-module `V`. The averaging projection `|G|⁻¹ ∑_g ρ g` exhibits the
invariants `V^G` as a direct summand of `V`, and it commutes with every scalar extension. Hence
for every commutative `R`-algebra `A`, flat or not, the comparison map `A ⊗_R V^G → (A ⊗_R V)^G`
is an isomorphism (`Representation.invariantsBaseChangeEquivOfIsUnit`).

Over a local ring `R` with `V` finite free this makes the invariants a free direct summand, so
their rank can be read after any nonzero scalar extension. Taking for `R` the ring of integers
`𝒪` of a `p`-adic field (or any local ring), for `V` a `G`-stable lattice, and comparing the
residue field `k` with the fraction field `K` of `𝒪`, this is the behaviour of reduction in the
*non-modular case*, when `p` does not divide `|G|`:

* for every subgroup `H`, the reduction `k ⊗_𝒪 V` and the generic fibre `K ⊗_𝒪 V` have
  `H`-invariants of the same dimension
  (`Representation.finrank_invariants_comp_subtype_baseChange`);
* the reduction has the same kernel as `ρ`, so it is faithful when `ρ` is
  (`Representation.ker_baseChange_of_isUnit`): an element of `G` acting trivially on
  `A ⊗_𝒪 V` acts trivially on the invariants of the cyclic group it generates, whose rank is
  then the rank of `V`;
* the spaces of intertwining maps of reductions have the same dimension as those of the generic
  fibres (`Representation.finrank_intertwiningMap_baseChange_of_isUnit`), since intertwiners are
  the invariants of the representation on `Hom(V, W)`;
* consequently, if `Ω ⊗_𝒪 V` is irreducible for an algebraic closure `Ω` of `K`, the reduction to
  every field, in particular to every extension of `k`, is irreducible
  (`Representation.isIrreducible_baseChange_of_isUnit`): by Schur's lemma its equivariant
  endomorphisms form a line, and by Maschke's theorem it is semisimple.

This is how the reductions of an Artin representation behave at primes not dividing the order of
its image: a reduction modulo such a prime is absolutely irreducible when the representation is,
faithful on the image, and has the same invariant dimensions under every subgroup.

## Main definitions

* `Representation.invariantsBaseChangeEquivOfIsUnit`: `A ⊗_R V^G ≃ (A ⊗_R V)^G` when `|G|` is
  invertible in `R`.

## Main statements

* `Representation.invariantsBaseChangeMap_bijective_of_isUnit`: the comparison map of invariants
  is bijective.
* `Representation.free_invariants_of_isUnit`,
  `Representation.finrank_invariants_baseChange_of_isUnit`: over a local ring the invariants of a
  finite free representation are free, of rank unchanged by scalar extension.
* `Representation.finrank_invariants_comp_subtype_baseChange`: the same for invariants under a
  subgroup.
* `Representation.ker_baseChange_of_isUnit`: scalar extension to a nonzero algebra keeps the
  kernel.
* `Representation.finrank_intertwiningMap_baseChange_of_isUnit`: scalar extension keeps the rank
  of the intertwiner space.
* `Representation.isIrreducible_baseChange_of_isUnit`: absolute irreducibility of every
  reduction.

## References

* J.-P. Serre, *Linear representations of finite groups*, GTM 42, Springer (1977), Part III.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178 (2009),
  proof of Theorem 10.1(ii) and Corollary 10.2(ii).
-/

public section

open TensorProduct

namespace Representation

variable {G : Type*} [Group G]
variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
variable {V : Type*} [AddCommGroup V] [Module R V]

section Comparison

/-- A natural number which is a unit of `R` is a unit of every `R`-algebra. -/
private theorem isUnit_natCast_algebraMap {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : A) := by
  simpa using hn.map (algebraMap R A)

/-- The averaging projection onto the invariants, as a linear map with values in them. -/
private noncomputable def averageInvariants [Fintype G] [Invertible (Fintype.card G : R)]
    (ρ : Representation R G V) : V →ₗ[R] ρ.invariants :=
  ρ.averageMap.codRestrict ρ.invariants ρ.averageMap_invariant

private theorem averageInvariants_comp_subtype [Fintype G] [Invertible (Fintype.card G : R)]
    (ρ : Representation R G V) : ρ.averageInvariants ∘ₗ ρ.invariants.subtype = LinearMap.id :=
  LinearMap.ext fun v ↦ Subtype.ext (ρ.averageMap_id v v.property)

private theorem subtype_comp_averageInvariants [Fintype G] [Invertible (Fintype.card G : R)]
    (ρ : Representation R G V) : ρ.invariants.subtype ∘ₗ ρ.averageInvariants = ρ.averageMap :=
  (rfl)

variable [Finite G]

/-- **Invariants commute with every scalar extension when `|G|` is invertible.** The comparison
map `A ⊗_R V^G → (A ⊗_R V)^G` is bijective for every commutative `R`-algebra `A`, flat or not:
the averaging projection splits the inclusion `V^G ⊆ V` and commutes with scalar extension. -/
theorem invariantsBaseChangeMap_bijective_of_isUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let _ : Invertible (Fintype.card G : R) := hG.invertible
  let _ : Invertible (Fintype.card G : A) := (isUnit_natCast_algebraMap (A := A) hG).invertible
  -- The scalar extension of the averaging projection is a retraction of the comparison map.
  have hret (x : A ⊗[R] ρ.invariants) :
      ρ.averageInvariants.lTensor A (ρ.invariantsBaseChangeMap x : A ⊗[R] V) = x := by
    rw [coe_invariantsBaseChangeMap, ← LinearMap.lTensor_comp_apply,
      averageInvariants_comp_subtype, LinearMap.lTensor_id, LinearMap.id_apply]
  refine ⟨fun x y h ↦ by rw [← hret x, ← hret y, h], fun y ↦
    ⟨ρ.averageInvariants.lTensor A (y : A ⊗[R] V), Subtype.ext ?_⟩⟩
  -- An invariant vector is its own average, and averaging factors through `A ⊗_R V^G`.
  rw [coe_invariantsBaseChangeMap, ← LinearMap.lTensor_comp_apply, subtype_comp_averageInvariants,
    ← LinearMap.baseChange_eq_lTensor, ← averageMap_baseChange]
  exact (baseChange A ρ).averageMap_id _ y.property

/-- When `|G|` is invertible in `R`, scalar extension to any commutative `R`-algebra commutes with
taking invariants: `A ⊗_R V^G ≃ (A ⊗_R V)^G`, by the canonical comparison map. -/
noncomputable def invariantsBaseChangeEquivOfIsUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : A ⊗[R] ρ.invariants ≃ₗ[A] (baseChange A ρ).invariants :=
  LinearEquiv.ofBijective _ (ρ.invariantsBaseChangeMap_bijective_of_isUnit hG)

/-- The equivalence `Representation.invariantsBaseChangeEquivOfIsUnit` is the scalar extension of
the inclusion of the invariants. -/
@[simp]
theorem coe_invariantsBaseChangeEquivOfIsUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    (ρ.invariantsBaseChangeEquivOfIsUnit hG x : A ⊗[R] V) = ρ.invariants.subtype.lTensor A x := by
  rw [invariantsBaseChangeEquivOfIsUnit, LinearEquiv.ofBijective_apply,
    coe_invariantsBaseChangeMap]

/-- The invariants are complemented by the kernel of the averaging projection. -/
private theorem isComplemented_invariants (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : IsComplemented ρ.invariants := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let _ : Invertible (Fintype.card G : R) := hG.invertible
  exact ⟨_, ρ.isProj_averageMap.isCompl⟩

end Comparison

/-- The order of a subgroup divides that of the group, so it is a unit with it. -/
private theorem isUnit_natCard_subgroup (hG : IsUnit (Nat.card G : R)) (H : Subgroup G) :
    IsUnit (Nat.card H : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast H.card_subgroup_dvd_card) hG

section LocalRing

variable [Finite G] [IsLocalRing R] [Module.Free R V] [Module.Finite R V]

/-- **The invariants are free.** Over a local ring in which `|G|` is invertible, the invariants of
a representation on a finite free module form a direct summand, hence a free module. -/
theorem free_invariants_of_isUnit (hG : IsUnit (Nat.card G : R)) (ρ : Representation R G V) :
    Module.Free R ρ.invariants :=
  have ⟨_, h⟩ := ρ.isComplemented_invariants hG
  have := Module.Projective.of_isCompl h
  have : Module.Finite R ρ.invariants := .equiv (Submodule.quotientEquivOfIsCompl _ _ h.symm)
  Module.free_of_flat_of_isLocalRing

/-- **The rank of the invariants is unchanged by scalar extension.** Over a local ring in which
`|G|` is invertible, the invariants of the scalar extension of a finite free representation to a
nonzero commutative algebra have the rank of the invariants of the representation. In
particular the reduction to the residue field and the scalar extension to the fraction field of a
local domain have invariants of the same dimension. -/
theorem finrank_invariants_baseChange_of_isUnit [Nontrivial A] (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) :
    Module.finrank A (baseChange A ρ).invariants = Module.finrank R ρ.invariants := by
  have ⟨_, h⟩ := ρ.isComplemented_invariants hG
  have := ρ.free_invariants_of_isUnit hG
  have : Module.Finite R ρ.invariants := .equiv (Submodule.quotientEquivOfIsCompl _ _ h.symm)
  rw [← (ρ.invariantsBaseChangeEquivOfIsUnit (A := A) hG).finrank_eq, Module.finrank_baseChange]

/-- **Invariants under a subgroup have the same rank after scalar extension.** Over a local ring
in which `|G|` is invertible, for every subgroup `H` the `H`-invariants of the scalar extension of
a finite free representation to a nonzero commutative algebra have the rank of the
`H`-invariants of the representation. -/
theorem finrank_invariants_comp_subtype_baseChange [Nontrivial A]
    (hG : IsUnit (Nat.card G : R)) (ρ : Representation R G V) (H : Subgroup G) :
    Module.finrank A (invariants ((baseChange A ρ).comp H.subtype)) =
      Module.finrank R (invariants (ρ.comp H.subtype)) := by
  rw [← baseChange_comp]
  exact finrank_invariants_baseChange_of_isUnit (isUnit_natCard_subgroup hG H) (ρ.comp H.subtype)

/-- **Scalar extension keeps the kernel.** Over a local ring in which `|G|` is invertible, an
element of `G` acting trivially on the scalar extension of a finite free representation to a
nonzero commutative algebra already acts trivially. In particular the reduction of a faithful
representation on a lattice to the residue field is faithful. -/
theorem ker_baseChange_of_isUnit [Nontrivial A] (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : (baseChange A ρ).ker = ρ.ker := by
  refine le_antisymm (fun g hg ↦ ?_) (ker_le_ker_baseChange A ρ)
  let H := Subgroup.zpowers g
  -- The cyclic group `H` generated by `g` fixes all of `A ⊗_R V`.
  have htop : invariants ((baseChange A ρ).comp H.subtype) = ⊤ := by
    refine eq_top_iff.2 fun w _ ↦ (mem_invariants _ w).2 fun ⟨h, hh⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    exact LinearMap.congr_fun (MonoidHom.mem_ker.1 (Subgroup.zpow_mem _ hg n)) w
  -- So its invariants in `V` have full rank, and being a direct summand they are all of `V`.
  have hrank : Module.finrank R (invariants (ρ.comp H.subtype)) = Module.finrank R V := by
    rw [← ρ.finrank_invariants_comp_subtype_baseChange (A := A) hG, htop, finrank_top,
      Module.finrank_baseChange]
  have ⟨_, h⟩ := isComplemented_invariants (isUnit_natCard_subgroup hG H) (ρ.comp H.subtype)
  have hV := Submodule.eq_top_of_isCompl_of_finrank_eq h hrank
  rw [MonoidHom.mem_ker]
  ext v
  exact (mem_invariants _ v).1 (hV ▸ Submodule.mem_top) ⟨g, Subgroup.mem_zpowers g⟩

end LocalRing

section Intertwiner

variable {W : Type*} [AddCommGroup W] [Module R W]

variable [Finite G] [IsLocalRing R] [Module.Free R V] [Module.Finite R V]
  [Module.Free R W] [Module.Finite R W]

/-- **The rank of the intertwiner space is unchanged by scalar extension.** Over a local ring in
which `|G|` is invertible, the intertwining maps between the scalar extensions of two finite free
representations to a nonzero commutative algebra form a space of the same rank as the
intertwining maps between the representations: they are the invariants of the representation on
`Hom(V, W)`. -/
theorem finrank_intertwiningMap_baseChange_of_isUnit [Nontrivial A]
    (hG : IsUnit (Nat.card G : R)) (ρ : Representation R G V) (σ : Representation R G W) :
    Module.finrank A (IntertwiningMap (baseChange A ρ) (baseChange A σ)) =
      Module.finrank R (IntertwiningMap ρ σ) := by
  rw [← (invariantsEquivIntertwiningMap _ _).finrank_eq,
    ← (baseChangeLinHomEquiv ρ σ).invariantsLinearEquiv.finrank_eq,
    finrank_invariants_baseChange_of_isUnit hG, (invariantsEquivIntertwiningMap _ _).finrank_eq]

/-- **Reductions of an absolutely irreducible representation are absolutely irreducible.** Over a
local ring in which `|G|` is invertible, let `ρ` be a finite free representation whose scalar
extension to some algebraically closed field `K` is irreducible. Then its scalar extension to
every field `k` is irreducible. When `K` is an algebraic closure of the fraction field of a local
domain, this applies to `k` the residue field and every extension of it.

Equivariant endomorphisms form a line over `K` by Schur's lemma, hence over `k`
(`Representation.finrank_intertwiningMap_baseChange_of_isUnit`), and `k ⊗_R V` is semisimple by
Maschke's theorem. -/
theorem isIrreducible_baseChange_of_isUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) {K : Type*} [Field K] [IsAlgClosed K] [Algebra R K]
    [(baseChange K ρ).IsIrreducible] (k : Type*) [Field k] [Algebra R k] :
    (baseChange k ρ).IsIrreducible := by
  have : NeZero (Nat.card G : k) := ⟨(isUnit_natCast_algebraMap (A := k) hG).ne_zero⟩
  refine isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  rw [finrank_intertwiningMap_baseChange_of_isUnit hG,
    ← finrank_intertwiningMap_baseChange_of_isUnit (A := K) hG]
  exact IsIrreducible.finrank_intertwiningMap_self _

end Intertwiner

end Representation
