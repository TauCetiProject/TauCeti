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
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.End.CyclicNorm
import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.RepresentationTheory.Invariants.InvertibleOrder
import TauCeti.RingTheory.LocalRing.Module

/-!
# Scalar extension of representations with invertible group or operator orders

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
  (`Representation.finrank_invariants_comp_subtype_baseChange_of_isUnit`);
* the reduction has the same kernel as `ρ`, so it is faithful when `ρ` is
  (`Representation.ker_baseChange_of_isUnit`);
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

The kernel comparison works for arbitrary groups acting on projective modules over a local ring.
If the order of `ρ g` is invertible, the image of `1 - ρ g` is a direct summand. If nonzero, it
contains a vector on which a linear form on `V` takes the value `1`, so it cannot vanish after
scalar extension to a nonzero algebra.

## Main definitions

* `Representation.invariantsBaseChangeEquivOfIsUnit`: `A ⊗_R V^G ≃ (A ⊗_R V)^G` when `|G|` is
  invertible in `R`.

## Main statements

* `Representation.invariantsBaseChangeMap_bijective_of_isUnit`: the comparison map of invariants
  is bijective.
* `Representation.finrank_invariants_baseChange_of_isUnit`: over a local ring the rank of the
  invariants of a finite free representation is unchanged by scalar extension. The invariants are
  free by `Representation.free_invariants_of_isUnit`.
* `Representation.finrank_invariants_comp_subtype_baseChange_of_isUnit`: the same for invariants
  under a subgroup.
* `Representation.ker_baseChange_eq_iff`: the kernel is unchanged exactly when `ρ g` has
  invertible order for every `g` in the kernel after scalar extension.
* `Representation.ker_baseChange_of_isUnit`: the case of invertible group order.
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
variable {R : Type*} [CommRing R]

section Kernel

variable [IsLocalRing R] {A : Type*} [Semiring A] [Algebra R A] [Nontrivial A]
variable {V : Type*} [AddCommMonoid V] [Module R V] [Module.Projective R V]

/-- **Criterion for preservation of the kernel.** Let `G` act on a projective module over a local
ring `R`. Scalar extension to a nonzero algebra preserves the kernel exactly when `orderOf (ρ g)`
is invertible in `R` for every `g` acting trivially after extension. Neither `G` nor its image
need be finite. -/
theorem ker_baseChange_eq_iff (ρ : Representation R G V) :
    (baseChange A ρ).ker = ρ.ker ↔
      ∀ g ∈ (baseChange A ρ).ker, IsUnit (orderOf (ρ g) : R) := by
  constructor
  · intro h g hg
    rw [h, MonoidHom.mem_ker] at hg
    simp [hg]
  intro h
  refine le_antisymm (fun g hg ↦ ?_) (ker_le_ker_baseChange A ρ)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  rw [MonoidHom.mem_ker, eq_comm, ← sub_eq_zero, ← LinearMap.range_eq_bot]
  by_contra hne
  -- The nonzero summand `range (1 - ρ g)` contains a unimodular vector of `V`.
  have hc := Module.End.isCompl_ker_range_one_sub_of_pow_eq_one (ρ g) (h g hg)
    (pow_orderOf_eq_one _)
  have := Module.Projective.of_isCompl hc.symm
  have : Nontrivial (LinearMap.range (1 - ρ g)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨⟨_, v, rfl⟩, φ, hφ⟩ := Module.Projective.exists_dual_apply_eq_one_of_isLocalRing
    (R := R) (M := LinearMap.range (1 - ρ g))
  obtain ⟨ψ, rfl⟩ := Submodule.dualRestrict_surjective_of_isComplemented ⟨_, hc.symm⟩ φ
  rw [Submodule.dualRestrict_apply] at hφ
  have hv : Module.IsUnimodular R ((1 - ρ g) v) :=
    Module.isUnimodular_of_apply_eq_one (f := ψ) hφ
  apply (hv.one_tmul (S := A)).ne_zero
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
  rw [MonoidHom.mem_ker, baseChange_apply] at hg
  rw [LinearMap.sub_apply, one_apply_eq_self, tmul_sub, sub_eq_zero]
  simpa using (LinearMap.congr_fun hg (1 ⊗ₜ[R] v)).symm

/-- **Scalar extension keeps the kernel when the group order is invertible.** In particular,
reduction of a faithful action on a free module over a local ring to the residue field is
faithful. -/
theorem ker_baseChange_of_isUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : (baseChange A ρ).ker = ρ.ker :=
  (ρ.ker_baseChange_eq_iff (A := A)).mpr fun g _ ↦
    hG.natCast_of_dvd ((orderOf_map_dvd ρ g).trans (orderOf_dvd_natCard g))

end Kernel

variable {A : Type*} [CommRing A] [Algebra R A]
variable {V : Type*} [AddCommGroup V] [Module R V]

section Comparison

variable [Finite G]

/-- **Invariants commute with every scalar extension when `|G|` is invertible.** The comparison
map `A ⊗_R V^G → (A ⊗_R V)^G` is bijective for every commutative `R`-algebra `A`, flat or not. -/
theorem invariantsBaseChangeMap_bijective_of_isUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let _ : Invertible (Fintype.card G : R) := hG.invertible
  let _ : Invertible (Fintype.card G : A) := (hG.natCast_of_algebra (L := A)).invertible
  -- The scalar extension of the averaging projection onto `V^G` is the averaging projection onto
  -- `(A ⊗_R V)^G`.
  have hA : LinearMap.IsProj (baseChange A ρ).invariants (ρ.averageMap.baseChange A) := by
    rw [← averageMap_baseChange]
    exact (baseChange A ρ).isProj_averageMap
  exact ρ.invariantsBaseChangeMap_bijective_of_isProj ρ.isProj_averageMap hA

/-- When `|G|` is invertible in `R`, scalar extension to any commutative `R`-algebra commutes with
taking invariants: `A ⊗_R V^G ≃ (A ⊗_R V)^G`, by the canonical comparison map. -/
noncomputable def invariantsBaseChangeEquivOfIsUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) : A ⊗[R] ρ.invariants ≃ₗ[A] (baseChange A ρ).invariants :=
  LinearEquiv.ofBijective _ (ρ.invariantsBaseChangeMap_bijective_of_isUnit hG)

/-- The equivalence `Representation.invariantsBaseChangeEquivOfIsUnit` is the comparison map. -/
@[simp]
theorem toLinearMap_invariantsBaseChangeEquivOfIsUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) :
    (ρ.invariantsBaseChangeEquivOfIsUnit (A := A) hG).toLinearMap = ρ.invariantsBaseChangeMap :=
  LinearMap.ext fun _ ↦ LinearEquiv.ofBijective_apply _ _

/-- The equivalence `Representation.invariantsBaseChangeEquivOfIsUnit` is the scalar extension of
the inclusion of the invariants. -/
@[simp]
theorem coe_invariantsBaseChangeEquivOfIsUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    (ρ.invariantsBaseChangeEquivOfIsUnit hG x : A ⊗[R] V) = ρ.invariants.subtype.lTensor A x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfIsUnit,
    coe_invariantsBaseChangeMap]

end Comparison

section LocalRing

variable [Finite G] [IsLocalRing R] [Module.Free R V] [Module.Finite R V]

/-- **The rank of the invariants is unchanged by scalar extension.** Over a local ring in which
`|G|` is invertible, the invariants of the scalar extension of a finite free representation to a
nonzero commutative algebra have the rank of the invariants of the representation. In
particular the reduction to the residue field and the scalar extension to the fraction field of a
local domain have invariants of the same dimension. -/
theorem finrank_invariants_baseChange_of_isUnit [Nontrivial A] (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) :
    Module.finrank A (baseChange A ρ).invariants = Module.finrank R ρ.invariants := by
  have ⟨_, h⟩ := isComplemented_invariants_of_isUnit hG ρ
  obtain ⟨_, _⟩ := ρ.invariants.finite_free_of_isCompl h
  rw [← (ρ.invariantsBaseChangeEquivOfIsUnit (A := A) hG).finrank_eq, Module.finrank_baseChange]

/-- **Invariants under a subgroup have the same rank after scalar extension.** Over a local ring
in which `|G|` is invertible, for every subgroup `H` the `H`-invariants of the scalar extension of
a finite free representation to a nonzero commutative algebra have the rank of the
`H`-invariants of the representation. -/
theorem finrank_invariants_comp_subtype_baseChange_of_isUnit [Nontrivial A]
    (hG : IsUnit (Nat.card G : R)) (ρ : Representation R G V) (H : Subgroup G) :
    Module.finrank A (invariants ((baseChange A ρ).comp H.subtype)) =
      Module.finrank R (invariants (ρ.comp H.subtype)) := by
  rw [← baseChange_comp]
  exact finrank_invariants_baseChange_of_isUnit (TauCeti.isUnit_natCard_subgroup H hG)
    (ρ.comp H.subtype)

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
domain, this applies to `k` the residue field and every extension of it. -/
theorem isIrreducible_baseChange_of_isUnit (hG : IsUnit (Nat.card G : R))
    (ρ : Representation R G V) {K : Type*} [Field K] [IsAlgClosed K] [Algebra R K]
    (hK : (baseChange K ρ).IsIrreducible) (k : Type*) [Field k] [Algebra R k] :
    (baseChange k ρ).IsIrreducible := by
  -- By Maschke's theorem `k ⊗_R V` is semisimple, so it suffices that its equivariant
  -- endomorphisms form a line, as they do over `K` by Schur's lemma.
  have : NeZero (Nat.card G : k) := ⟨hG.natCast_ne_zero_of_algebra⟩
  refine isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  rw [finrank_intertwiningMap_baseChange_of_isUnit hG,
    ← finrank_intertwiningMap_baseChange_of_isUnit (A := K) hG]
  have := hK
  exact IsIrreducible.finrank_intertwiningMap_self _

end Intertwiner

end Representation
