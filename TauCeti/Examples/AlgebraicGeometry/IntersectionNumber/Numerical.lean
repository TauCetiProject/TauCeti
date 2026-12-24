/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Examples: numerical intersection numbers

On the projective line the number of `𝒪(n)` is `n`, for negative `n` as well, and two classes have
number zero. On the spectrum of a finite field extension `K / k`, a closed point of residue degree
`[K : k]`, the empty intersection number is `[K : k]`.
-/

public section

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry LineBundleClass

universe u

variable (k : Type u) [Field k]

/-- The numerical intersection number of `𝒪(n)` on `ℙ¹` is `n`, for every integer `n`. -/
example (n : ℤ) :
    eulerIntersectionNumber k (fun _ : Unit ↦ projectiveLine.twistingSheafClass k n) = n := by
  have := isNoetherian_of_finiteType (projectiveLine k ↘ Spec (.of k))
  have : (projectiveLine k).IsSeparated := .of_isSeparated (projectiveLine k ↘ Spec (.of k))
  rw [eulerIntersectionNumber_eq_eulerDegree k
    (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- Two line bundles on `ℙ¹` have numerical intersection number zero. -/
example (a : Fin 2 → LineBundleClass (projectiveLine k)) : eulerIntersectionNumber k a = 0 :=
  eulerIntersectionNumber_eq_zero_of_lt k (by
    rw [(projectiveLine.isCurveOver k).topologicalKrullDim_eq_one, Fintype.card_fin]
    exact_mod_cast Nat.one_lt_two) a

/-- The empty intersection number on `Spec K` is the degree of `K` over `k`. For `K = k`, a
rational point, it is `1`. -/
example (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (a : Empty → LineBundleClass (Spec (.of K))) :
    eulerIntersectionNumber k a = Module.finrank k K := by
  rw [eulerIntersectionNumber_of_isEmpty]
  exact (Scheme.Modules.lengthEulerChar_trivial_spec k (.of K)).trans (by
    rw [Module.length_eq_finrank, ENat.toNat_natCast])
