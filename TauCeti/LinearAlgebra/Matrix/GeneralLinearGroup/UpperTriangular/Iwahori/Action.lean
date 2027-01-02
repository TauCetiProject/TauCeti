/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.SubgroupSum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Data.Finset.Inversions
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.PGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.SimpleReflection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Sums over the pro-`p` Iwahori subgroup acting on a set

Let `R` be a local ring, let `I₁` be the pro-`p` Iwahori subgroup of `GL_n(R)`, and let `GL_n(R)`
act on a set `X` such that `I₁` acts through a finite group of permutations. This file studies the
sums `A x` over `I₁` (`Subgroup.actionSum`) of a function `f` on `X` which is invariant under the
upper unitriangular matrices.

Let `s` be the permutation matrix of an adjacent transposition `(i j)`, and suppose that the
translate of `f` by `s` has the same sums over `I₁` as `f`. If `x` is fixed by the transvections at
`(i, j)`, then `A (s x) = A x`. If this holds for all adjacent transpositions and `x₀` is fixed by
the lower triangular matrices, it follows that `A (w x₀) = A x₀` for every permutation matrix `w`,
and by the decomposition of `GL_n(R)` into the sets `I₁ w B⁻`, with `B⁻` the lower triangular
matrices, that `A` is constant on the orbit of `x₀`.

If the action is transitive and a point is fixed by a principal congruence subgroup of a level whose
radical contains the maximal ideal, then the permutations which come from `I₁` form a `p`-group, for
`p` the characteristic of the residue field.

## Main results

* `TauCeti.actionSum_iwahoriOne_permutationGL_swap_smul`: `A (s x) = A x`.
* `TauCeti.actionSum_iwahoriOne_smul_eq`: `A` is constant on the orbit of `x₀`.
* `TauCeti.isPGroup_map_toPermHom_iwahoriOne`: the permutations which come from `I₁` form a
  `p`-group.
* `TauCeti.isUnit_natCast_card_map_toPermHom_iwahoriOne`: their number is a unit in every semiring
  in which the residue cardinality is a unit.
-/

public section

open Matrix IsLocalRing MulAction

namespace TauCeti

variable {R V X : Type*} [CommRing R] [IsLocalRing R]

section General

variable {m : Type*} [Fintype m] [LinearOrder m] [MulAction (GL m R) X]

/-- The step at an adjacent pair `i ⋖ j`. Let `f` be a function on a `GL_m(R)`-set, invariant under
the transvections at `(i, j)`, and let `x` be fixed by these transvections. If the translate of `f`
by the permutation matrix `s` of the transposition of `i` and `j` has the same sum over the pro-`p`
Iwahori subgroup at `x` as `f`, then the sums of `f` at `s x` and at `x` agree. -/
theorem actionSum_iwahoriOne_permutationGL_swap_smul [AddCommMonoid V]
    [Finite ((iwahoriOne m R).map (toPermHom (GL m R) X))] {f : X → V} {i j : m}
    (hij : i ⋖ j) (hf : ∀ (c : R) (x : X), f (transvectionUnit hij.1.ne c • x) = f x)
    {x : X} (hx : ∀ c : R, transvectionUnit hij.1.ne c • x = x)
    (hswap : (iwahoriOne m R).actionSum
      (fun y ↦ f (permutationGL (k := R) (Equiv.swap i j) • y)) x =
        (iwahoriOne m R).actionSum f x) :
    (iwahoriOne m R).actionSum f (permutationGL (k := R) (Equiv.swap i j) • x) =
      (iwahoriOne m R).actionSum f x := by
  set s := permutationGL (k := R) (Equiv.swap i j)
  have hs : s⁻¹ = s := permutationGL_swap_inv
  refine Subgroup.actionSum_smul_eq_of_forall_exists_eq_mul
    (J := mackeySubgroup s (iwahoriOne m R) (iwahoriOne m R)) mackeySubgroup_le_right
      (Subgroup.mem_normalizer_iff.2 fun g ↦ ?_) (fun h hh ↦ ?_) hswap
  · -- conjugation by the involution `s` exchanges the two conditions
    have hg : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [mem_mackeySubgroup_iff, mem_mackeySubgroup_iff, hg, and_comm]
    simp only [hs]
  · obtain ⟨y, hy, hys, c, rfl⟩ :=
      exists_eq_mul_transvectionUnit_of_mem_upperUnitriangularCongruenceSubgroup_of_covBy hij hh
    exact ⟨y, mem_mackeySubgroup_iff.2 ⟨hy, by rwa [hs]⟩, _, rfl, hx c, hf c⟩

/-- Let `GL_m(R)` act transitively on `X`, and let a point `x₀` be fixed by the principal congruence
subgroup of a level `J` whose radical contains the maximal ideal. This subgroup is normal, so it
acts trivially on `X`, and the permutations of `X` which come from the pro-`p` Iwahori subgroup form
a `p`-group, for a natural number `p` in the maximal ideal. -/
theorem isPGroup_map_toPermHom_iwahoriOne [IsPretransitive (GL m R) X] {p : ℕ}
    (hp : (p : R) ∈ maximalIdeal R) {J : Ideal R} (hJ : maximalIdeal R ≤ J.radical) {x₀ : X}
    (hx₀ : ∀ g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker, g • x₀ = x₀) :
    IsPGroup p ((iwahoriOne m R).map (toPermHom (GL m R) X)) := by
  rintro ⟨_, g, hg, rfl⟩
  obtain ⟨e, he⟩ := isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup hJ (hJ hp)
    ⟨_, Subgroup.mem_map_of_mem _ hg⟩
  refine ⟨e, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
  have hker : g ^ p ^ e ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker := by
    simpa [MonoidHom.mem_ker, Subtype.ext_iff] using he
  obtain ⟨h, rfl⟩ := exists_smul_eq (GL m R) x₀ x
  have key := hx₀ _ ((MonoidHom.normal_ker _).conj_mem _ hker h⁻¹)
  rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at key
  rw [Subgroup.coe_pow, ← map_pow, toPermHom_apply, toPerm_apply, OneMemClass.coe_one,
    Equiv.Perm.one_apply, key]

/-- In the situation of `TauCeti.isPGroup_map_toPermHom_iwahoriOne`, if the permutations which come
from the pro-`p` Iwahori subgroup are finitely many, then their number is a unit in every semiring
in which the number of elements of the residue field is a unit. -/
theorem isUnit_natCast_card_map_toPermHom_iwahoriOne [Semiring V]
    (hq : IsUnit (Nat.card (ResidueField R) : V)) [IsPretransitive (GL m R) X]
    [Finite ((iwahoriOne m R).map (toPermHom (GL m R) X))] {J : Ideal R}
    (hJ : maximalIdeal R ≤ J.radical) {x₀ : X}
    (hx₀ : ∀ g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker, g • x₀ = x₀) :
    IsUnit (Nat.card ((iwahoriOne m R).map (toPermHom (GL m R) X)) : V) := by
  cases finite_or_infinite (ResidueField R) with
  | inr h =>
    have : Subsingleton V :=
      subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hq))
    exact isUnit_of_subsingleton _
  | inl h =>
    have := Fintype.ofFinite (ResidueField R)
    obtain ⟨p, hp⟩ := CharP.exists (ResidueField R)
    obtain ⟨k, hprime, hk⟩ := FiniteField.card (ResidueField R) p
    have := Fact.mk hprime
    have hpR : (p : R) ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    rw [Nat.card_eq_fintype_card, hk, Nat.cast_pow, isUnit_pow_iff k.ne_zero] at hq
    exact (isPGroup_map_toPermHom_iwahoriOne hpR hJ hx₀).isUnit_natCard hq

end General

section Fin

variable {n : ℕ} [AddCommMonoid V] [MulAction (GL (Fin n) R) X]

/-- Let `f` be a function on a `GL_n(R)`-set, invariant under the upper unitriangular matrices,
whose translates by the permutation matrices of adjacent transpositions have the same sums over the
pro-`p` Iwahori subgroup as `f`. If `x₀` is fixed by the lower triangular matrices, then these sums
are constant on the orbit of `x₀`. -/
theorem actionSum_iwahoriOne_smul_eq
    [Finite ((iwahoriOne (Fin n) R).map (toPermHom (GL (Fin n) R) X))] {f : X → V} {x₀ : X}
    (hfu : ∀ u ∈ upperUnitriangularGroup (Fin n) R, ∀ x, f (u • x) = f x)
    (hswap : ∀ i j : Fin n, i ⋖ j → ∀ x, (iwahoriOne (Fin n) R).actionSum
      (fun y ↦ f (permutationGL (k := R) (Equiv.swap i j) • y)) x =
        (iwahoriOne (Fin n) R).actionSum f x)
    (hx₀ : ∀ l : GL (Fin n) R, (l : Matrix (Fin n) (Fin n) R).IsLowerTriangular → l • x₀ = x₀)
    (g : GL (Fin n) R) :
    (iwahoriOne (Fin n) R).actionSum f (g • x₀) = (iwahoriOne (Fin n) R).actionSum f x₀ := by
  -- the transvection at `(a, b)` fixes `σ x₀` if `σ⁻¹ b < σ⁻¹ a`
  have hfix (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (h : σ.symm b < σ.symm a) (c : R) :
      transvectionUnit hab c • permutationGL (k := R) σ • x₀ = permutationGL (k := R) σ • x₀ := by
    rw [← mul_smul, transvectionUnit_mul_permutationGL, mul_smul, hx₀]
    refine isLowerTriangular_iff.2 fun k l hkl ↦ ?_
    rw [coe_transvectionUnit_apply_of_ne _ hkl.ne, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hkl
  have hf {i j : Fin n} (hij : i ⋖ j) (c : R) (x : X) :
      f (transvectionUnit hij.1.ne c • x) = f x :=
    hfu _ (transvectionUnit_mem_upperUnitriangularGroup hij.1 c) x
  have hstep (τ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ⋖ j) :
      (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) (τ * Equiv.swap i j)⁻¹ • x₀) =
        (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) τ⁻¹ • x₀) := by
    rw [_root_.mul_inv_rev, Equiv.swap_inv, map_mul, mul_smul]
    rcases (τ.injective.ne hij.1.ne).lt_or_gt with h | h
    · -- here the transvections at `(i, j)` fix `s τ⁻¹ x₀`
      have key := actionSum_iwahoriOne_permutationGL_swap_smul hij (hf hij)
        (x := permutationGL (k := R) (Equiv.swap i j) • permutationGL (k := R) τ⁻¹ • x₀)
        (fun c ↦ ?_) (hswap i j hij _)
      · rw [← mul_smul, permutationGL_swap_mul_self, one_smul] at key
        exact key.symm
      · rw [← mul_smul (permutationGL _), ← map_mul]
        exact hfix _ _ (by simpa [← Equiv.Perm.inv_def] using h) c
    · exact actionSum_iwahoriOne_permutationGL_swap_smul hij (hf hij)
        (fun c ↦ hfix _ _ (by simpa [← Equiv.Perm.inv_def] using h) c) (hswap i j hij _)
  have hperm (σ : Equiv.Perm (Fin n)) : (iwahoriOne (Fin n) R).actionSum f
      (permutationGL (k := R) σ • x₀) = (iwahoriOne (Fin n) R).actionSum f x₀ := by
    obtain ⟨τ, hτ, hmono⟩ := exists_strictMono_of_covBy_swap (f := id) Function.injective_id
      (fun τ : Equiv.Perm (Fin n) ↦ (iwahoriOne (Fin n) R).actionSum f
        (permutationGL (k := R) τ⁻¹ • x₀) =
          (iwahoriOne (Fin n) R).actionSum f (permutationGL (k := R) σ • x₀))
      ⟨σ⁻¹, by rw [inv_inv]⟩ fun τ i j hij _ hτ ↦ (hstep τ hij).trans hτ
    have hτ₁ : τ = 1 := τ.eq_one_of_monotone hmono.monotone
    rw [← hτ, hτ₁, inv_one, map_one, one_smul]
  -- write `g w₀ = h σ b` with `b` upper triangular, for the longest permutation `w₀`
  obtain ⟨h, hh, σ, b, hb, hg⟩ :=
    GeneralLinearGroup.exists_mem_iwahoriOne_eq_mul_permutationGL_mul
      (g * permutationGL Fin.revPerm)
  have hg' : g = h * (permutationGL (σ * Fin.revPerm⁻¹) *
      (permutationGL Fin.revPerm * b * (permutationGL Fin.revPerm)⁻¹)) := by
    rw [eq_mul_inv_of_mul_eq hg, map_mul, map_inv]
    group
  rw [hg', mul_smul, Subgroup.actionSum_smul _ _ hh, mul_smul, hx₀, hperm]
  refine isLowerTriangular_iff.2 fun k l hkl ↦ ?_
  rw [permutationGL_mul_mul_inv, Equiv.coe_reindexGL, submatrix_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.revPerm_apply]
  exact (UpperTriangularGroup.mem_iff.1 hb) (Fin.rev_lt_rev.2 hkl)

end Fin

end TauCeti
