/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Closed
public import TauCeti.Topology.Algebra.Group.Perm
public import TauCeti.Topology.Algebra.Group.Profinite.Pronilpotent
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component

/-!
# Examples for the product decomposition of pronilpotent groups

`TauCeti.IsPronilpotent.continuousMulEquivPiMaximalProPQuotient` decomposes a pronilpotent
profinite group as the product of its maximal pro-`p` quotients. We check it on three kinds of
groups.

* The profinite integers `ℤ̂` are commutative, hence pronilpotent. Under the identification of the
  maximal pro-`ℓ` quotient of `ℤ̂` with `ℤ_ℓ`, the decomposition is `ℤ̂ ≅ ∏ ℓ, ℤ_ℓ`, given by the
  `ℓ`-adic components.
* The symmetric group `S₃` is not nilpotent, and it is not isomorphic to the product of its maximal
  pro-`p` quotients (`not_nonempty_continuousMulEquiv_pi_maximalProPQuotient_perm_fin_three`), so
  pronilpotence cannot be dropped.
* For every profinite group `G`, in particular for the absolute Galois group of a field, the
  quotient of `G` by a term of its closed lower central series is nilpotent, so it decomposes.
-/

public section

namespace TauCeti

/-! ### The profinite integers -/

/-- The profinite integers are pronilpotent. -/
example : IsPronilpotent zHat :=
  (CommGroup.isNilpotent (G := zHat)).isPronilpotent

/-- The coordinate at `ℓ` of the decomposition of `ℤ̂` is the `ℓ`-adic component. -/
example (h : IsPronilpotent zHat) (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime] (a : Additive zHat) :
    zHat.maximalProPQuotientEquivPadicInt ℓ
        (h.continuousMulEquivPiMaximalProPQuotient a.toMul ℓ) =
      Multiplicative.ofAdd (zHat.component ℓ a) := by
  rw [IsPronilpotent.continuousMulEquivPiMaximalProPQuotient_apply,
    zHat.maximalProPQuotientEquivPadicInt_mk_eq_component]

/-! ### The symmetric group on three letters -/

/-- The symmetric group `S₃` is not nilpotent: a transposition and a `3`-cycle have coprime orders
but do not commute. -/
theorem not_isNilpotent_perm_fin_three : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun _ ↦ by
  have h2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
  have h3 : orderOf (finRotate 3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have h : Commute (Equiv.swap (0 : Fin 3) 1) (finRotate 3) :=
    Group.IsNilpotent.commute_of_orderOf_coprime (by rw [h2, h3]; decide)
  exact absurd h.eq (by decide)

/-- The finite group `S₃` is not isomorphic to the product of its maximal pro-`p` quotients. -/
theorem not_nonempty_continuousMulEquiv_pi_maximalProPQuotient_perm_fin_three :
    ¬ Nonempty (Equiv.Perm (Fin 3) ≃ₜ*
      ∀ p : Nat.Primes, maximalProPQuotient p (Equiv.Perm (Fin 3))) := by
  rw [← isPronilpotent_iff_nonempty_continuousMulEquiv_pi_maximalProPQuotient,
    isPronilpotent_iff_isNilpotent]
  exact not_isNilpotent_perm_fin_three

/-! ### Quotients by the closed lower central series -/

/-- The quotient of an absolute Galois group by the term `γ₂` of its closed lower central series, a
group of nilpotency class at most two, is the product of its maximal pro-`p` quotients. -/
noncomputable example (K : Type*) [Field K] :
    (Field.absoluteGaloisGroup K ⧸ closedLowerCentralSeries (Field.absoluteGaloisGroup K) 2) ≃ₜ*
      ∀ p : Nat.Primes, maximalProPQuotient p
        (Field.absoluteGaloisGroup K ⧸ closedLowerCentralSeries (Field.absoluteGaloisGroup K) 2) :=
  (isNilpotent_quotient_closedLowerCentralSeries 2).isPronilpotent
    |>.continuousMulEquivPiMaximalProPQuotient

/-- The quotients of two profinite groups by the terms `γ_k` of their closed lower central series
are isomorphic exactly when their maximal pro-`p` quotients are, for every prime `p`. -/
example (G H : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (k : ℕ) :
    Nonempty ((G ⧸ closedLowerCentralSeries G k) ≃ₜ* (H ⧸ closedLowerCentralSeries H k)) ↔
      ∀ p : Nat.Primes, Nonempty (maximalProPQuotient p (G ⧸ closedLowerCentralSeries G k) ≃ₜ*
        maximalProPQuotient p (H ⧸ closedLowerCentralSeries H k)) :=
  (isNilpotent_quotient_closedLowerCentralSeries k).isPronilpotent.nonempty_continuousMulEquiv_iff
    (isNilpotent_quotient_closedLowerCentralSeries k).isPronilpotent

end TauCeti
