/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
public import TauCeti.Order.Grade.FlagVector
import Mathlib.Data.Fintype.Shrink
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.Order.Interval.Finset.Basic

/-!
# The linear and affine spans of the flag h-vectors of Eulerian posets

A finite bounded graded poset is *Eulerian* (`TauCeti.IsEulerian`) if `μ(s, t) = (-1)^(ρ(t) - ρ(s))`
for all `s ≤ t`, where `ρ` is the grade. The flag h-vector of an Eulerian poset of rank `n` is
regarded here as the function on finite sets of naturals that is `β(S)` for `S ⊆ {1, …, n - 1}` and
`0` for every other `S`. The set of these functions is `TauCeti.eulerianFlagHVectors n`. Bayer and
Billera determined the dimensions of its linear span and of its affine span over `ℚ`.

This file shows that the two dimensions determine each other: the linear span has exactly one more
dimension than the affine span. Every vector in the set has the value `1` at `∅`, so the affine span
does not contain `0`; the set is nonempty, because the boolean algebras are Eulerian; and both spans
are finite-dimensional, because the vectors vanish outside the finitely many subsets of
`{1, …, n - 1}`.

## Main definitions

* `TauCeti.eulerianFlagHVectors n`: the flag h-vectors of the Eulerian posets of rank `n`.

## Main results

* `TauCeti.flagH_mem_eulerianFlagHVectors`: the flag h-vector of an Eulerian poset, in any universe,
  is in the set.
* `TauCeti.apply_empty_of_mem_eulerianFlagHVectors` and
  `TauCeti.apply_Ioo_of_mem_eulerianFlagHVectors`: `β(∅) = β({1, …, n - 1}) = 1` for an Eulerian
  poset of rank `n`.
* `TauCeti.eulerianFlagHVectors_of_le_two`: for `n ≤ 2` there is only one such vector.
* `TauCeti.finrank_span_eulerianFlagHVectors_eq_finrank_direction_add_one`: the linear span has one
  more dimension than the affine span.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, the discussion
  before Theorem 3.17.2.
* M. M. Bayer and L. J. Billera, *Generalized Dehn–Sommerville relations for polytopes, spheres and
  Eulerian partially ordered sets*, Invent. Math. 79 (1985), 143–157.
* The set of flag h-vectors and the comparison of the two dimensions are adapted from
  `eulerianFlagH` in `EnumerativeCombinatorics/Definitions.lean` and
  `finrank_vectorSpan_eulerianFlagH_add_one` in
  `EnumerativeCombinatorics/Poset/Eulerian/FlagHSpan.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache 2.0, by Colin Defant), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace TauCeti

open Finset

/-- The flag h-vectors of the Eulerian posets of rank `n`, as functions on the finite sets of
naturals: the value at `S` is `β(S)` if `S ⊆ {1, …, n - 1}` and `0` otherwise. The posets range
over `Type`; by `flagH_mem_eulerianFlagHVectors` this loses no vectors. -/
def eulerianFlagHVectors (n : ℕ) : Set (Finset ℕ → ℚ) :=
  {v | ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : DecidableEq P)
      (_ : LocallyFiniteOrder P) (_ : BoundedOrder P) (_ : GradeMinOrder ℕ P),
      IsEulerian P ∧ grade ℕ (⊤ : P) = n ∧
        v = fun S => if S ⊆ Ioo 0 n then (flagH P S : ℚ) else 0}

/-- A function is in `eulerianFlagHVectors n` if and only if it is the flag h-vector, extended by
zero, of an Eulerian poset of rank `n`. -/
theorem mem_eulerianFlagHVectors_iff {n : ℕ} {v : Finset ℕ → ℚ} :
    v ∈ eulerianFlagHVectors n ↔
      ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : DecidableEq P)
        (_ : LocallyFiniteOrder P) (_ : BoundedOrder P) (_ : GradeMinOrder ℕ P),
        IsEulerian P ∧ grade ℕ (⊤ : P) = n ∧
          v = fun S => if S ⊆ Ioo 0 n then (flagH P S : ℚ) else 0 := by
  rw [eulerianFlagHVectors, Set.mem_ofPred_eq]

/-- The flag h-vector of an Eulerian poset, extended by zero, is in `eulerianFlagHVectors`. The
poset can be in any universe. -/
theorem flagH_mem_eulerianFlagHVectors {P : Type*} [PartialOrder P] [DecidableEq P]
    [LocallyFiniteOrder P] [BoundedOrder P] [GradeMinOrder ℕ P]
    (hP : IsEulerian P) :
    (fun S => if S ⊆ Ioo 0 (grade ℕ (⊤ : P)) then (flagH P S : ℚ) else 0) ∈
      eulerianFlagHVectors (grade ℕ (⊤ : P)) := by
  have : Finite P := .of_locallyFiniteOrder_of_boundedOrder
  -- Transport the grading of `P` to the copy `Shrink P` of `P` in `Type`.
  let e : Shrink.{0} P ≃o P := (orderIsoShrink.{0} P).symm
  let : Fintype (Shrink.{0} P) := Fintype.ofFinite _
  let : DecidableEq (Shrink.{0} P) := Classical.decEq _
  let : LocallyFiniteOrder (Shrink.{0} P) := e.locallyFiniteOrder
  let : BoundedOrder (Shrink.{0} P) := { }
  let : GradeMinOrder ℕ (Shrink.{0} P) := GradeMinOrder.liftRight e e.strictMono
    (fun _ _ => (apply_covBy_apply_iff e).2) fun _ ha => by
      rw [isMin_iff_eq_bot.1 ha, e.map_bot]
      exact isMin_bot
  -- This is the definition of the lifted grading.
  have he (x : Shrink.{0} P) : grade ℕ (e x) = grade ℕ x := rfl
  have htop : grade ℕ (⊤ : Shrink.{0} P) = grade ℕ (⊤ : P) := by rw [← he, e.map_top]
  refine mem_eulerianFlagHVectors_iff.2
    ⟨Shrink.{0} P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, isEulerian_def.2 fun s t hst => ?_, htop, ?_⟩
  · rw [← e.mu_map, hP.mu_eq ℤ (e.monotone hst), he, he]
  · simp only [e.flagH_eq he]

variable {n : ℕ} {v : Finset ℕ → ℚ}

/-- The flag h-vector of an Eulerian poset has the value `β(∅) = 1` at the empty set. -/
theorem apply_empty_of_mem_eulerianFlagHVectors (hv : v ∈ eulerianFlagHVectors n) : v ∅ = 1 := by
  obtain ⟨P, _, _, _, _, _, _, -, -, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
  simp

/-- The functions in `eulerianFlagHVectors n` vanish outside the subsets of `{1, …, n - 1}`. -/
theorem apply_eq_zero_of_mem_eulerianFlagHVectors (hv : v ∈ eulerianFlagHVectors n)
    {S : Finset ℕ} (hS : ¬S ⊆ Ioo 0 n) : v S = 0 := by
  obtain ⟨P, _, _, _, _, _, _, -, -, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
  simp [hS]

/-- Linear combinations of Eulerian flag h-vectors vanish outside the interior rank sets. -/
theorem apply_eq_zero_of_mem_span_eulerianFlagHVectors
    (hv : v ∈ Submodule.span ℚ (eulerianFlagHVectors n))
    {S : Finset ℕ} (hS : ¬S ⊆ Ioo 0 n) : v S = 0 := by
  have hker : v ∈ LinearMap.ker (LinearMap.proj S) :=
    ((Submodule.span_le (p := LinearMap.ker (LinearMap.proj S))).2 fun u hu =>
      LinearMap.mem_ker.2 (by
        rw [LinearMap.proj_apply]
        exact apply_eq_zero_of_mem_eulerianFlagHVectors hu hS)) hv
  simpa only [LinearMap.proj_apply] using LinearMap.mem_ker.1 hker

/-- The flag h-vector of an Eulerian poset of rank `n` has the value `β({1, …, n - 1}) = 1` at the
largest set of grades. This is `(-1)^n μ(⊥, ⊤)`. -/
theorem apply_Ioo_of_mem_eulerianFlagHVectors (hv : v ∈ eulerianFlagHVectors n) :
    v (Ioo 0 n) = 1 := by
  obtain ⟨P, _, _, _, _, _, _, hP, rfl, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
  simp [← neg_one_pow_mul_mu_eq_flagH_Ioo, hP.mu_eq ℤ (bot_le (a := ⊤)), ← mul_pow]

/-- There are Eulerian posets of every rank `n`, for example the boolean algebra of the subsets of
an `n`-element set. -/
theorem eulerianFlagHVectors_nonempty (n : ℕ) : (eulerianFlagHVectors n).Nonempty := by
  have h := flagH_mem_eulerianFlagHVectors (isEulerian_finset (Fin n))
  rw [Finset.grade_eq, Finset.top_eq_univ, Finset.card_univ, Fintype.card_fin] at h
  exact ⟨_, h⟩

/-- For `n ≤ 2` all Eulerian posets of rank `n` have the same flag h-vector: `β(S) = 1` for every
`S ⊆ {1, …, n - 1}`. -/
theorem eulerianFlagHVectors_of_le_two (hn : n ≤ 2) :
    eulerianFlagHVectors n = {fun S => if S ⊆ Ioo 0 n then 1 else 0} := by
  refine (eulerianFlagHVectors_nonempty n).subset_singleton_iff.1 fun v hv => funext fun S => ?_
  split_ifs with hS
  · have hcard : #(Ioo 0 n) ≤ 1 := by rw [Nat.card_Ioo]; omega
    obtain rfl | hne := S.eq_empty_or_nonempty
    · exact apply_empty_of_mem_eulerianFlagHVectors hv
    · rw [eq_of_subset_of_card_le hS (hcard.trans hne.card_pos)]
      exact apply_Ioo_of_mem_eulerianFlagHVectors hv
  · exact apply_eq_zero_of_mem_eulerianFlagHVectors hv hS

/-- The flag h-vectors of the Eulerian posets of rank `n` span a finite-dimensional space, because
they vanish outside the finitely many subsets of `{1, …, n - 1}`. -/
instance finiteDimensional_span_eulerianFlagHVectors (n : ℕ) :
    FiniteDimensional ℚ (Submodule.span ℚ (eulerianFlagHVectors n)) := by
  let ext := Function.ExtendByZero.linearMap ℚ ℚ ((↑) : (Ioo 0 n).powerset → Finset ℕ)
  refine Submodule.finiteDimensional_of_le (S₂ := ext.range) (Submodule.span_le.2 fun v hv => ?_)
  exact (Function.ExtendByZero.mem_range_linearMap_iff ℚ).2 fun S hS =>
    apply_eq_zero_of_mem_eulerianFlagHVectors hv fun h => hS ⟨⟨S, mem_powerset.2 h⟩, rfl⟩

/-- The affine span of the flag h-vectors of the Eulerian posets of rank `n` does not contain `0`:
every element of it has the value `1` at the empty set. -/
theorem zero_notMem_affineSpan_eulerianFlagHVectors (n : ℕ) :
    (0 : Finset ℕ → ℚ) ∉ affineSpan ℚ (eulerianFlagHVectors n) := by
  intro h
  have h1 := AffineMap.eqOn_affineSpan
    (f := (LinearMap.proj (R := ℚ) (φ := fun _ : Finset ℕ => ℚ) ∅).toAffineMap)
    (g := AffineMap.const ℚ _ 1) (fun v hv => apply_empty_of_mem_eulerianFlagHVectors hv) h
  simp at h1

/-- **The linear and affine spans of the flag h-vectors of Eulerian posets.** The linear span of the
flag h-vectors of the Eulerian posets of rank `n` has exactly one more dimension than their affine
span. -/
theorem finrank_span_eulerianFlagHVectors_eq_finrank_direction_add_one (n : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (eulerianFlagHVectors n)) =
      Module.finrank ℚ (affineSpan ℚ (eulerianFlagHVectors n)).direction + 1 := by
  have hle := AffineSubspace.direction_le
    (affineSpan_le_toAffineSubspace_span (k := ℚ) (s := eulerianFlagHVectors n))
  rw [Submodule.toAffineSubspace_direction, direction_affineSpan] at hle
  have := Submodule.finiteDimensional_of_le hle
  rw [direction_affineSpan]
  exact (eulerianFlagHVectors_nonempty n).finrank_span_eq_finrank_vectorSpan_add_one
    (zero_notMem_affineSpan_eulerianFlagHVectors n)

end TauCeti
