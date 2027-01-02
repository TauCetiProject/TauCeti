/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.Algebra.Lie.Weights.WeightLattice
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The Weyl vector and dominance through the coroot pairings

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, let `H` be a splitting Cartan subalgebra and let `b` be a base of its root
system. `TauCeti/Algebra/Lie/Weights/WeightLattice.lean` builds the integral weight lattice
`TauCeti.integralWeightLattice H` and the integer coroot pairings
`TauCeti.coweightPairing lam i = ⟨lam, αᵢ^∨⟩`; this file adds what the highest-weight theory needs
of them, namely the Weyl vector `ρ` of `b`, the integrality of the positive root cone and of the
translates of a weight under the Weyl group, the reading of dominance through those integers, and
the value of an integral weight at the sum of the positive coroots.

The Weyl vector pairs to `1` with every simple coroot, so it is a dominant integral weight and in
particular lies in the lattice. Dominance itself becomes an inequality *between integers*:
`TauCeti.IsDominantIntegral b lam` says exactly that `lam` is integral and that every simple coroot
pairing `⟨lam, αᵢ^∨⟩` is nonnegative. That reformulation is what makes the `ρ`-shift usable: the
pairings of `lam + ρ` are those of `lam` raised by one, hence *strictly* positive. Over a field
with no order none of this can be said about the values in `K` at all.

## Main results

* `TauCeti.isDominantIntegral_weylVector` and `TauCeti.weylVector_mem_integralWeightLattice`: the
  Weyl vector `ρ` is a dominant integral weight, and so lies in the integral weight lattice.
* `TauCeti.coweightPairing_weylVector`: `⟨ρ, αᵢ^∨⟩ = 1` for a simple root `αᵢ`, as an integer,
  and `TauCeti.coweightPairing_weylVector_ne_zero`: `⟨ρ, α^∨⟩ ≠ 0` for every root `α`.
* `TauCeti.coweightPairing_add_weylVector`: the `ρ`-shift raises every simple coroot pairing by
  one.
* `TauCeti.isIntegralWeight_of_mem_posRootCone`: the positive root cone consists of integral
  weights.
* `TauCeti.IsIntegralWeight.weylGroup_smul` and `TauCeti.IsIntegralWeight.dotAction`: the Weyl
  group preserves integral weights, through its linear action and through its dot action.
* `TauCeti.isDominantIntegral_iff_isIntegralWeight_and_forall_coweightPairing_nonneg`: a weight
  is dominant exactly when it is integral and its simple coroot pairings are nonnegative
  integers.
* `TauCeti.IsDominantIntegral.coweightPairing_add_weylVector_pos`: the `ρ`-shift of a dominant
  integral weight has *strictly* positive simple coroot pairings.
* `TauCeti.IsIntegralWeight.apply_twoWeylVector_flip_eq_sum` and
  `TauCeti.IsDominantIntegral.exists_nat_apply_twoWeylVector_flip`: the value of an integral weight
  at the sum `2ρ^∨` of the positive coroots is the sum of its pairings with them, and it is a
  natural number for a dominant integral weight.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §13.2.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base}

/-! ### The Weyl vector -/

section WeylVector

variable [Invertible (2 : K)]

/-- **The Weyl vector is dominant integral**: it pairs to `1` with every simple coroot. -/
theorem isDominantIntegral_weylVector :
    IsDominantIntegral b (weylVector (IsKilling.rootSystem H) b) :=
  isDominantIntegral_iff.mpr fun i hi =>
    ⟨1, by rw [← rootSystem_coroot'_apply, coroot'_weylVector (IsKilling.rootSystem H) b hi,
      Nat.cast_one]⟩

/-- **The Weyl vector lies in the integral weight lattice.** Dominance gives its values on the
simple coroots, and `TauCeti.IsDominantIntegral.isIntegralWeight` propagates integrality to all of
them. -/
theorem weylVector_mem_integralWeightLattice :
    weylVector (IsKilling.rootSystem H) b ∈ integralWeightLattice H :=
  mem_integralWeightLattice_iff.mpr isDominantIntegral_weylVector.isIntegralWeight

/-- **The Weyl vector pairs to one with every simple coroot**, `⟨ρ, αᵢ^∨⟩ = 1`, as an integer. -/
@[simp]
theorem coweightPairing_weylVector {i : H.root} (hi : i ∈ b.support) :
    coweightPairing (weylVector (IsKilling.rootSystem H) b) i = 1 :=
  coweightPairing_eq_of_apply_coroot_eq_intCast <| by
    rw [← rootSystem_coroot'_apply, coroot'_weylVector (IsKilling.rootSystem H) b hi, Int.cast_one]

/-- **The Weyl vector pairs to a nonzero integer with every coroot**, simple or not: the pairing
is the height of the coroot (`TauCeti.coroot'_weylVector_eq_height_flip`). These are the
denominators of the Weyl dimension formula. -/
theorem coweightPairing_weylVector_ne_zero (i : H.root) :
    coweightPairing (weylVector (IsKilling.rootSystem H) b) i ≠ 0 := by
  have h := coroot'_weylVector_ne_zero (IsKilling.rootSystem H) b i
  rw [rootSystem_coroot'_apply,
    ← intCast_coweightPairing isDominantIntegral_weylVector.isIntegralWeight] at h
  exact_mod_cast h

/-- **The `ρ`-shift raises every simple coroot pairing by one**, as an identity of integers. -/
@[simp]
theorem coweightPairing_add_weylVector {lam : Dual K H} (hlam : IsIntegralWeight lam)
    {i : H.root} (hi : i ∈ b.support) :
    coweightPairing (lam + weylVector (IsKilling.rootSystem H) b) i =
      coweightPairing lam i + 1 := by
  rw [coweightPairing_add hlam isDominantIntegral_weylVector.isIntegralWeight,
    coweightPairing_weylVector hi]

end WeylVector

/-! ### The positive root cone -/

/-- **The positive root cone consists of integral weights.** -/
theorem isIntegralWeight_of_mem_posRootCone {u : Dual K H}
    (hu : u ∈ posRootCone (IsKilling.rootSystem H) b) : IsIntegralWeight u := by
  obtain ⟨f, rfl⟩ := (mem_posRootCone (IsKilling.rootSystem H) b).mp hu
  rw [← mem_integralWeightLattice_iff]
  exact sum_mem fun i _ ↦ nsmul_mem (root_mem_integralWeightLattice i) _

/-! ### The Weyl group and the dot action -/

/-- **The Weyl group preserves integral weights.** A simple reflection moves an integral weight by
an integer multiple of a root, and the reflections generate the Weyl group. -/
theorem IsIntegralWeight.weylGroup_smul {lam : Dual K H} (hlam : IsIntegralWeight lam)
    (w : (IsKilling.rootSystem H).weylGroup) : IsIntegralWeight (w • lam) := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction generalizing lam with
  | mem i =>
    obtain ⟨n, hn⟩ := hlam.exists_int_apply_coroot (i : Weight K H L)
    rw [Subgroup.smul_def, RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply,
      rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hn, Int.cast_smul_eq_zsmul K]
    exact hlam.sub ((mem_integralWeightLattice_iff.mp (root_mem_integralWeightLattice i)).zsmul n)
  | one => simpa using hlam
  | mul a c ha hc iha ihc =>
    rw [← Submonoid.mk_mul_mk _ _ _ ha hc, mul_smul]
    exact iha (ihc hlam)

/-- **The dot translates of an integral weight are integral**: `w·lam` is `w lam` minus a sum of
roots (`TauCeti.dotAction_eq_smul_sub_sum`). -/
theorem IsIntegralWeight.dotAction {lam : Dual K H} (hlam : IsIntegralWeight lam)
    (w : (IsKilling.rootSystem H).weylGroup) :
    IsIntegralWeight (dotAction (IsKilling.rootSystem H) b w lam) := by
  rw [dotAction_eq_smul_sub_sum]
  exact (hlam.weylGroup_smul w).sub
    (mem_integralWeightLattice_iff.mp (sum_mem fun i _ ↦ root_mem_integralWeightLattice i))

/-! ### Dominance through the coroot pairings -/

/-- **A dominant integral weight has nonnegative pairings against every positive coroot**, not
only the simple ones. -/
theorem IsDominantIntegral.coweightPairing_nonneg_of_mem_posRoots {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) {i : H.root}
    (hi : i ∈ posRoots (IsKilling.rootSystem H) b) : 0 ≤ coweightPairing lam i := by
  obtain ⟨n, hn⟩ := hlam.exists_nat_apply_coroot hi
  rw [coweightPairing_eq_of_apply_coroot_eq_intCast (n := (n : ℤ)) (by rw [hn, Int.cast_natCast])]
  exact Int.natCast_nonneg n

/-- **A dominant integral weight has nonnegative simple coroot pairings**, a simple root being
positive. -/
theorem IsDominantIntegral.coweightPairing_nonneg {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) {i : H.root} (hi : i ∈ b.support) :
    0 ≤ coweightPairing lam i :=
  hlam.coweightPairing_nonneg_of_mem_posRoots
    (support_subset_posRoots (IsKilling.rootSystem H) b hi)

/-- **Dominance is integrality together with nonnegativity of the simple coroot pairings.** The
dominance condition of `TauCeti.IsDominantIntegral` is exactly an inequality between integers,
dominance supplying the integrality that makes those integers meaningful. -/
theorem isDominantIntegral_iff_isIntegralWeight_and_forall_coweightPairing_nonneg {lam : Dual K H} :
    IsDominantIntegral b lam ↔
      IsIntegralWeight lam ∧ ∀ i ∈ b.support, 0 ≤ coweightPairing lam i := by
  refine ⟨fun h ↦ ⟨h.isIntegralWeight, fun i hi ↦ h.coweightPairing_nonneg hi⟩, fun h ↦ ?_⟩
  refine isDominantIntegral_iff.mpr fun i hi ↦ ⟨(coweightPairing lam i).toNat, ?_⟩
  rw [← intCast_coweightPairing h.1 i]
  exact_mod_cast (Int.toNat_of_nonneg (h.2 i hi)).symm

/-- **The `ρ`-shift of a dominant integral weight is strictly dominant.** This is the role of `ρ`
in the highest-weight theory, and it is an inequality between integers: over a field with no order
it cannot be stated about the values in `K` at all. -/
theorem IsDominantIntegral.coweightPairing_add_weylVector_pos [Invertible (2 : K)] {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) {i : H.root} (hi : i ∈ b.support) :
    0 < coweightPairing (lam + weylVector (IsKilling.rootSystem H) b) i := by
  rw [coweightPairing_add_weylVector hlam.isIntegralWeight hi]
  exact Int.lt_add_one_iff.mpr (hlam.coweightPairing_nonneg hi)

end TauCeti

/-! ### The value of a weight at the sum of the positive coroots -/

namespace TauCeti

open LieAlgebra LieModule LieAlgebra.IsKilling Module

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the
-- finiteness instance that the root-system API takes.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L] {lam : Dual K H}

/-- **The value of an integral weight at `2ρ^∨`** is the sum of its integer pairings with the
positive coroots. -/
theorem IsIntegralWeight.apply_twoWeylVector_flip_eq_sum (hlam : IsIntegralWeight lam)
    (b : (rootSystem H).Base) :
    lam (twoWeylVector (rootSystem H).flip b.flip) =
      ((∑ i ∈ posRootsFinset (rootSystem H) b, coweightPairing lam i : ℤ) : K) := by
  rw [twoWeylVector_flip, map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (intCast_coweightPairing hlam i).symm

/-- A dominant integral weight takes a natural number as value at `2ρ^∨`, the sum of the positive
coroots. -/
theorem IsDominantIntegral.exists_nat_apply_twoWeylVector_flip {b : (rootSystem H).Base}
    (hlam : IsDominantIntegral b lam) :
    ∃ n : ℕ, lam (twoWeylVector (rootSystem H).flip b.flip) = n := by
  have h0 : 0 ≤ ∑ i ∈ posRootsFinset (rootSystem H) b, coweightPairing lam i :=
    Finset.sum_nonneg fun i hi ↦
      hlam.coweightPairing_nonneg_of_mem_posRoots ((mem_posRootsFinset _ b i).mp hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  exact ⟨n, by rw [hlam.isIntegralWeight.apply_twoWeylVector_flip_eq_sum, hn, Int.cast_natCast]⟩

end TauCeti
