/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Homogenization
public import TauCeti.Geometry.Convex.Cone.LatticePoints
import TauCeti.Algebra.Module.ZLattice.LiftBaseChange
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Lattice points in the dilates of a set

Let `i : N →+ V` be an additive map, such as the inclusion of `ℤ^ι` in `ℝ^ι`. For a set `S` in `V`
and a natural number `m`, we count the lattice points of the dilate `m S`, that is, the `n : N` for
which `i n` is `m` times a point of `S`. For a rational polytope `P` in `ℝ^ι` this is the function
`L_P(m)` of Ehrhart theory, and for the relative interior `intrinsicInterior ℝ P` it is the
function `L_(relint P)(m)`.

For a bounded set and an integral lattice there are finitely many such `n`. Their number does not
change when the set is translated by a lattice vector. If `i` is injective, then at `m = 0` the
number is `1` for every nonempty set.

Let `P` be a nonempty bounded closed convex set. Then `Set.homogenization P` is the cone over `P`,
the set of the pairs `(x, t)` with `0 ≤ t` and `x ∈ t • P`. Its lattice points for the lattice
`N × ℤ` form the monoid of the pairs `(n, m)` with `m ≥ 0` and `i n ∈ m • P`. So the numbers of
lattice points of the dilates of `P` count the elements of a monoid by their last coordinate.

## Main definitions

* `Set.latticeCount S i m`: the number of lattice points of the dilate `m S`.

## Main statements

* `Set.latticeCount_eq_card_smul`: the dilate as the pointwise product `(m : 𝕜) • S`.
* `Set.latticeCount_zero`: a nonempty set has one lattice point in its dilate by `0`, if the
  lattice map is injective.
* `Set.latticeCount_vadd`: invariance under translation by a lattice vector. With
  `TauCeti.intrinsicInterior_vadd` it also gives the invariance for the relative interior.
* `Bornology.IsBounded.finite_setOf_exists_nsmul_eq`: the dilates of a bounded set contain finitely
  many lattice points.
* `Convex.mem_latticePoints_homogenization_iff`, `Convex.latticeCount_eq_card_homogenization`: the
  lattice points of the cone over a nonempty bounded closed convex set.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 4.6.2. For nonempty `P` in the nonnegative orthant of `ℝ^ι` and the lattice `ℤ^ι`, the
  monoid of the lattice points of the cone over `P` is the monoid `E_P` of Lemma 4.6.6.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015,
  Section 3.4, for the cone over a polytope.
* The translation invariance, the value at `0` and the finiteness were formalized before for `ℤ^ι`
  in `ℝ^ι` by Colin Defant: `EnumerativeCombinatorics.ehrhartCount_intVec_vadd`,
  `EnumerativeCombinatorics.interiorEhrhartCount_intVec_vadd`,
  `EnumerativeCombinatorics.ehrhartCount_zero` and
  `EnumerativeCombinatorics.finite_latticePoints_smul`, in
  `EnumerativeCombinatorics/Polyhedral/RationalPolytope.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The statements here are adapted
  from these to an arbitrary lattice map. That file also has the description of the lattice points
  of the cone, as `EnumerativeCombinatorics.mem_ehrhartMonoid_iff`, for the solution sets of
  finitely many rational inequalities.
-/

public section

open scoped Pointwise

namespace Set

section Monoid

variable {N V : Type*} [AddMonoid N] [AddMonoid V] {i : N →+ V} {S T : Set V} {m : ℕ}

/-- The number of lattice points, for the lattice map `i : N →+ V`, in the dilate of `S` by the
natural number `m`: the number of `n : N` such that `i n = m • x` for some `x ∈ S`. It is `0` if
there are infinitely many. Over a semiring `𝕜` acting on `V`, the dilate is `(m : 𝕜) • S`; see
`Set.latticeCount_eq_card_smul`. -/
noncomputable def latticeCount (S : Set V) (i : N →+ V) (m : ℕ) : ℕ :=
  Nat.card {n : N // ∃ x ∈ S, m • x = i n}

/-- The defining formula of `Set.latticeCount`. -/
theorem latticeCount_def (S : Set V) (i : N →+ V) (m : ℕ) :
    S.latticeCount i m = Nat.card {n : N // ∃ x ∈ S, m • x = i n} := (rfl)

/-- The dilates of the empty set have no lattice points. -/
@[simp]
theorem latticeCount_empty (i : N →+ V) (m : ℕ) : (∅ : Set V).latticeCount i m = 0 := by
  simp [latticeCount_def]

/-- The dilate by `0` of a nonempty set has one lattice point, if the lattice map is injective. -/
@[simp]
theorem latticeCount_zero (hS : S.Nonempty) (hi : Function.Injective i) :
    S.latticeCount i 0 = 1 := by
  simp [latticeCount_def, ← Set.nonempty_def, hS, map_eq_zero_iff i hi, eq_comm (a := (0 : V))]

/-- The dilate of a set by `1` is the set. -/
@[simp]
theorem latticeCount_one (S : Set V) (i : N →+ V) :
    S.latticeCount i 1 = Nat.card {n : N // i n ∈ S} := by
  simp [latticeCount_def]

/-- Every dilate of a lattice point has one lattice point, if the lattice map is injective. -/
@[simp]
theorem latticeCount_singleton (hi : Function.Injective i) (n : N) (m : ℕ) :
    ({i n} : Set V).latticeCount i m = 1 := by
  simp [latticeCount_def, ← map_nsmul, hi.eq_iff]

/-- A larger set has at least as many lattice points in its dilates, if their number is finite. -/
theorem latticeCount_mono (h : S ⊆ T) (hT : {n | ∃ x ∈ T, m • x = i n}.Finite) :
    S.latticeCount i m ≤ T.latticeCount i m :=
  Nat.card_mono (s := {n | ∃ x ∈ S, m • x = i n}) hT fun _ ⟨x, hx, hxn⟩ => ⟨x, h hx, hxn⟩

end Monoid

/-- The number of lattice points of the dilate of `S` by `m`, in terms of the pointwise product
`(m : 𝕜) • S`. -/
theorem latticeCount_eq_card_smul (𝕜 : Type*) {N V : Type*} [Semiring 𝕜] [AddMonoid N]
    [AddCommMonoid V] [Module 𝕜 V] (S : Set V) (i : N →+ V) (m : ℕ) :
    S.latticeCount i m = Nat.card {n : N // i n ∈ (m : 𝕜) • S} := by
  simp [latticeCount_def, mem_smul_set, Nat.cast_smul_eq_nsmul]

/-- The number of integer points of `m P`, for `P` in `ℝ^ι`. -/
example {ι : Type*} (P : Set (ι → ℝ)) (m : ℕ) :
    P.latticeCount ((Int.castAddHom ℝ).compLeft ι) m =
      Nat.card {z : ι → ℤ // (fun j => (z j : ℝ)) ∈ (m : ℝ) • P} :=
  P.latticeCount_eq_card_smul ℝ _ m

section Group

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] (i : N →+ V)

/-- Translation by a lattice vector does not change the number of lattice points of the dilates. -/
@[simp]
theorem latticeCount_vadd (n : N) (S : Set V) (m : ℕ) :
    (i n +ᵥ S).latticeCount i m = S.latticeCount i m := by
  simp only [latticeCount_def]
  refine Nat.card_congr ((Equiv.subRight (m • n)).subtypeEquiv fun k => ?_)
  simp [mem_vadd_set, eq_sub_iff_add_eq', smul_add]

/-- Translation by a lattice vector does not change the number of lattice points of the dilates of
the relative interior. -/
example {𝕜 : Type*} [Ring 𝕜] [Module 𝕜 V] [TopologicalSpace V] [ContinuousConstVAdd V V] (n : N)
    (S : Set V) (m : ℕ) :
    (intrinsicInterior 𝕜 (i n +ᵥ S)).latticeCount i m =
      (intrinsicInterior 𝕜 S).latticeCount i m := by
  simp

end Group

end Set

/-- The dilates of a bounded set contain finitely many lattice points. The lattice map `i` may be
any map from a finitely generated group with injective real extension `ℝ ⊗[ℤ] N → V`. An integral
lattice `h : TauCeti.Toric.IsIntegralLattice i` has this property, by
`h.isBaseChange.liftBaseChange_injective`. -/
theorem Bornology.IsBounded.finite_setOf_exists_nsmul_eq {N V : Type*} [AddCommGroup N]
    [AddGroup.FG N] [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
    (hS : Bornology.IsBounded S) {i : N →+ V}
    (hi : Function.Injective (i.toIntLinearMap.liftBaseChange ℝ)) (m : ℕ) :
    {n | ∃ x ∈ S, m • x = i n}.Finite := by
  convert i.toIntLinearMap.finite_preimage_of_injective_liftBaseChange hi (hS.smul₀ (m : ℝ))
    using 1
  ext n
  simp [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]

namespace Convex

variable {N V : Type*} [AddCommMonoid N] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] [T2Space V] {P : Set V}

/-- The lattice points of the cone over a nonempty bounded closed convex set `P` are the pairs
`(n, m)` with `m` a natural number and `i n` in the dilate `m • P`. -/
theorem mem_latticePoints_homogenization_iff (hP : Convex ℝ P) (hne : P.Nonempty)
    (hclosed : IsClosed P) (hb : Bornology.IsVonNBounded ℝ P) {i : N →+ V} {z : N × ℤ} :
    z ∈ P.homogenization.latticePoints (i.prodMap (Int.castAddHom ℝ)) ↔
      ∃ m : ℕ, (m : ℤ) = z.2 ∧ i z.1 ∈ (m : ℝ) • P := by
  obtain ⟨n, t⟩ := z
  rw [PointedCone.mem_latticePoints, AddMonoidHom.coe_prodMap, Prod.map_apply,
    Int.coe_castAddHom, hP.mem_homogenization_iff_mem_smul hne hclosed hb, Int.cast_nonneg_iff]
  refine ⟨fun ⟨ht, hn⟩ => ?_, ?_⟩
  · lift t to ℕ using ht
    exact ⟨t, rfl, by simpa using hn⟩
  · rintro ⟨m, rfl, hn⟩
    exact ⟨m.cast_nonneg, by simpa using hn⟩

/-- The number of lattice points of the dilate by `m` of a nonempty bounded closed convex set is the
number of lattice points of height `m` in the cone over the set. -/
theorem latticeCount_eq_card_homogenization (hP : Convex ℝ P) (hne : P.Nonempty)
    (hclosed : IsClosed P) (hb : Bornology.IsVonNBounded ℝ P) (i : N →+ V) (m : ℕ) :
    P.latticeCount i m = Nat.card
      {n : N // (n, (m : ℤ)) ∈ P.homogenization.latticePoints (i.prodMap (Int.castAddHom ℝ))} := by
  simp [P.latticeCount_eq_card_smul ℝ, hP.mem_latticePoints_homogenization_iff hne hclosed hb,
    -PointedCone.mem_latticePoints]

end Convex
