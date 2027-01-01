/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.CentralSimple.MaximalEtale.Representatives
import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Finite

/-!
# Finitely many conjugacy classes of maximal tori over a local field

Let `A` be a central simple algebra of degree `n` over a nonarchimedean local field `K`, and suppose
that `n!` is nonzero in `K`, which always holds in characteristic zero. Then the maximal étale
subalgebras of `A` fall into finitely many conjugacy classes under the units of `A`
(`Subalgebra.exists_finite_isMaximalEtaleTransversal`). Their unit groups are the maximal tori of
`Aˣ`, so `Aˣ` has finitely many conjugacy classes of maximal tori. This applies to `GL_n(K)` and to
the unit groups of division algebras.

Maximal étale subalgebras are conjugate exactly when they are isomorphic, so the finiteness follows
from the finiteness of the set of extensions of `K` of each degree at most `n`. In equal
characteristic `p ≤ n` the algebra of `n × n` matrices does not have this finiteness: every étale
algebra of degree `n` embeds into it, and there are infinitely many of them
(`TauCeti.infinite_galoisSet_iff`).

Almost every element of `A` is conjugate into exactly one member of a set of representatives, by
`Subalgebra.IsMaximalEtaleTransversal.ae_existsUnique`. The two facts are inputs of the Weyl
integration formula for `Aˣ`, which writes an integral over `Aˣ` as a finite sum over the conjugacy
classes of maximal tori.

## References

* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, Section 6.4, for reductive groups
  over a local field of characteristic zero.
-/

public section

open TauCeti TauCeti.Algebra

namespace Subalgebra

variable {K A : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- Let `A` be a central simple algebra of degree `n` over a nonarchimedean local field `K` in which
`n!` is nonzero. Every transversal for the maximal étale subalgebras of `A` is finite. -/
theorem IsMaximalEtaleTransversal.finite_of_factorial_ne_zero {S : Set (Subalgebra K A)}
    (hS : IsMaximalEtaleTransversal S) (hn : ((deg K A).factorial : K) ≠ 0) : S.Finite :=
  have := finite_galoisSet_of_factorial_ne_zero hn
  hS.finite

variable (K A) in
/-- **Finitely many conjugacy classes of maximal tori.** Let `A` be a central simple algebra of
degree `n` over a nonarchimedean local field `K` in which `n!` is nonzero, for example a local field
of characteristic zero. There is a finite set of maximal étale subalgebras of `A` such that every
maximal étale subalgebra of `A` is conjugate, by a unit of `A`, to exactly one member of the set. -/
theorem exists_finite_isMaximalEtaleTransversal (hn : ((deg K A).factorial : K) ≠ 0) :
    ∃ S : Set (Subalgebra K A), S.Finite ∧ IsMaximalEtaleTransversal S :=
  let ⟨S, hS⟩ := exists_isMaximalEtaleTransversal K A
  ⟨S, hS.finite_of_factorial_ne_zero hn, hS⟩

end Subalgebra
