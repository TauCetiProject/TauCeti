/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.MonoidAlgebra.Cyclic
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.RepresentationTheory.Character.LinearIndependent
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity

/-!
# Linear independence of the irreducible Brauer characters

Let `k` be a field of characteristic `p` containing a primitive `m`-th root of unity, `G` a finite
group, and `τ : rootsOfUnity m k ≃* rootsOfUnity m L` an identification of the `m`-th roots of
unity of `k` with those of a field `L` of characteristic zero (the case of interest is `L = ℂ`),
where `m` is divisible by the order of every `p`-regular element of `G`. The field `k` need not be
algebraically closed: it is a splitting field for `G`
(`Representation.IsIrreducible.isAbsolutelyIrreducible_of_hasEnoughRootsOfUnity`), and it contains
the eigenvalues of the `p`-regular elements. Then the Brauer characters of pairwise inequivalent
irreducible representations of `G` over `k` are linearly independent over `L` as functions on the
`p`-regular elements (`TauCeti.linearIndependent_brauerCharacter`).

The proof compares the Brauer character with the ordinary trace over `k`. Both are images of one
element of the integral group ring `ℤ[μ_m(k)]` of the roots of unity: at a `p`-regular `g`, the sum
of the classes of the eigenvalues of `ρ g`. The Brauer character is its image under the ring
homomorphism `ℤ[μ_m(k)] → L` induced by `τ`, and the trace its image under the homomorphism
`ℤ[μ_m(k)] → k` induced by the inclusion. Every element killed by the first is killed by the second
(`TauCeti.ker_lift_rootsOfUnity_le`): an integral polynomial vanishing at the primitive root
`τ ζ` of characteristic zero is divisible by the cyclotomic polynomial, which vanishes at `ζ`. In
characteristic `p` the traces of the irreducibles are linearly independent on the `p`-regular
elements (`TauCeti.linearIndependent_character_pRegular`), and linear independence passes from the
reductions to the lifts along homomorphisms with nested kernels
(`LinearIndependent.map_of_ker_le`).

## Main results

* `TauCeti.ker_lift_rootsOfUnity_le`: an integral combination of `m`-th roots of unity of `k`
  whose `τ`-lift vanishes in a field of characteristic zero already vanishes in `k`.
* `TauCeti.linearIndependent_brauerCharacter`: **the irreducible Brauer characters are linearly
  independent.**

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 10.2.2, p. 176.
-/

public section

open MonoidAlgebra Polynomial

namespace TauCeti

variable {k L : Type*} [Field k] [Field L] {m : ℕ} [NeZero m]

/-- **Relations among lifted roots of unity reduce.** Let `τ` identify the `m`-th roots of unity
of a field `k` with those of a field `L` of characteristic zero. An integral combination of `m`-th
roots of unity of `k` whose image under `τ` vanishes in `L` already vanishes in `k`: the kernel of
`ℤ[μ_m(k)] → L`, induced by `τ`, lies in the kernel of `ℤ[μ_m(k)] → k`, induced by the
inclusion. -/
theorem ker_lift_rootsOfUnity_le [CharZero L] (τ : rootsOfUnity m k ≃* rootsOfUnity m L) :
    RingHom.ker (MonoidAlgebra.lift ℤ L (rootsOfUnity m k)
        ((Units.coeHom L).comp ((rootsOfUnity m L).subtype.comp τ.toMonoidHom)) :
          MonoidAlgebra ℤ (rootsOfUnity m k) →+* L) ≤
      RingHom.ker (MonoidAlgebra.lift ℤ k (rootsOfUnity m k)
        ((Units.coeHom k).comp (rootsOfUnity m k).subtype) :
          MonoidAlgebra ℤ (rootsOfUnity m k) →+* k) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.coe_coe] at hx ⊢
  -- A generator `ζ` of the cyclic group of `m`-th roots of unity of `k`; it and `τ ζ` are
  -- primitive roots of unity of the same order `n`.
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := rootsOfUnity m k)
  set n := orderOf ζ
  have hn : 0 < n := orderOf_pos ζ
  have hζk : IsPrimitiveRoot ((ζ : kˣ) : k) n :=
    IsPrimitiveRoot.coe_units_iff.mpr
      (IsPrimitiveRoot.coe_submonoidClass_iff.mpr (IsPrimitiveRoot.orderOf ζ))
  have hζL : IsPrimitiveRoot ((τ ζ : Lˣ) : L) n :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.coe_submonoidClass_iff.mpr
      (IsPrimitiveRoot.iff_orderOf.mpr (MulEquiv.orderOf_eq τ ζ)))
  -- Every element of `ℤ[μ_m(k)]` is an integral polynomial in the class of `ζ`.
  obtain ⟨P, rfl⟩ := TauCeti.MonoidAlgebra.aeval_of_surjective (R := ℤ) hζ x
  rw [← aeval_algHom_apply, lift_of] at hx ⊢
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom] at hx ⊢
  -- `P` vanishes at `τ ζ`, so it is a multiple of the cyclotomic polynomial, which vanishes at `ζ`.
  obtain ⟨Q, rfl⟩ : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hζL hn]
    exact minpoly.isIntegrallyClosed_dvd (hζL.isIntegral hn) hx
  rw [map_mul, aeval_def, eval₂_eq_eval_map, map_cyclotomic, (hζk.isRoot_cyclotomic hn).eq_zero,
    zero_mul]

/-- **The irreducible Brauer characters are linearly independent.** Let `k` be a field of
characteristic `p` containing a primitive `m`-th root of unity, `G` a finite group, and `τ` an
identification of the `m`-th roots of unity of `k` with those of a field `L` of characteristic
zero, where the order of every `p`-regular element of `G` divides `m`. Then the Brauer characters
of pairwise inequivalent irreducible representations of `G` over `k` are linearly independent over
`L` as functions on the `p`-regular elements of `G`. -/
theorem linearIndependent_brauerCharacter {G : Type*} [Group G] [Finite G]
    [HasEnoughRootsOfUnity k m] [CharZero L] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent L fun i (g : {g : G // p.Coprime (orderOf g)}) ↦
      (ρ i).brauerCharacter p τ g := by
  classical
  -- The class in `ℤ[μ_m(k)]` of the roots of the characteristic polynomial that are `m`-th roots
  -- of unity, and its images in `k` and in `L`.
  let red : k → MonoidAlgebra ℤ (rootsOfUnity m k) := fun x ↦
    if hx : x ^ m = 1 then of ℤ _ (rootsOfUnity.mkOfPowEq x hx) else 0
  let Φ (i : ι) (g : {g : G // p.Coprime (orderOf g)}) : MonoidAlgebra ℤ (rootsOfUnity m k) :=
    ((ρ i g).charpoly.roots.map red).sum
  let f := (MonoidAlgebra.lift ℤ k (rootsOfUnity m k)
    ((Units.coeHom k).comp (rootsOfUnity m k).subtype)).toRingHom
  let f' := (MonoidAlgebra.lift ℤ L (rootsOfUnity m k)
    ((Units.coeHom L).comp ((rootsOfUnity m L).subtype.comp τ.toMonoidHom))).toRingHom
  -- The image in `L` is the Brauer character.
  have hf' (i : ι) (g : {g : G // p.Coprime (orderOf g)}) :
      f' (Φ i g) = (ρ i).brauerCharacter p τ g := by
    rw [Representation.brauerCharacter_of_coprime p τ _ g.property, map_multiset_sum,
      Multiset.map_map]
    congr 2
    funext x
    by_cases hx : x ^ m = 1
    · simp [red, f', hx, rootsOfUnityLift_of_pow_eq_one τ hx]
    · simp [red, f', hx, rootsOfUnityLift_of_pow_ne_one τ hx]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  have hsplit {i : ι} (g : {g : G // p.Coprime (orderOf g)}) : (ρ i g).charpoly.Splits :=
    Module.End.splits_charpoly_of_pow_eq_one hζ (by
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (hdvd g g.property), map_one])
  -- The image in `k` is the trace: every root of the characteristic polynomial is an `m`-th root
  -- of unity, and the characteristic polynomial splits.
  have hf (i : ι) (g : {g : G // p.Coprime (orderOf g)}) : f (Φ i g) = (ρ i).character g := by
    have hred (x : k) (hx : x ∈ (ρ i g).charpoly.roots) : f (red x) = x := by
      have hxm : x ^ m = 1 := (ρ i).pow_eq_one_of_mem_roots_charpoly
        (orderOf_dvd_iff_pow_eq_one.mp (hdvd g g.property)) hx
      simp [red, f, hxm]
    rw [map_multiset_sum, Multiset.map_map,
      Multiset.map_congr rfl fun x hx ↦ by rw [Function.comp_apply, hred x hx],
      Multiset.map_id', Representation.character,
      Module.End.trace_eq_sum_roots_charpoly_of_splits (hsplit g)]
  have hk : LinearIndependent k fun i g ↦ f (Φ i g) := by
    simpa only [hf] using linearIndependent_character_pRegular p ρ (fun i ↦
      Representation.IsIrreducible.isAbsolutelyIrreducible_of_hasEnoughRootsOfUnity p hdvd
        inferInstance) h
  simpa only [hf'] using hk.map_of_ker_le (f' := f') (ker_lift_rootsOfUnity_le τ)

end TauCeti
