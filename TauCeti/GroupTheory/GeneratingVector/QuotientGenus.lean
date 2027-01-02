/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic

/-!
# The quotient genus as an invariant of a generating vector

For a finite group `G`, a hyperbolic signature `σ` and a generating vector `v : GenVector G σ`,
the signature determines the quotient genus `g₀ v = σ.h` and the number of branch points
`r v = σ.r`: the entries `σ.m j ≥ 2` are the orders of the stabilizers over the branch points,
and `σ.h` is the genus of the quotient.

The main result is that the quotient genus of the action equals the genus
`g = genusOfOrder σ |G|` of the surface if and only if `G` is trivial.  Equivalently, for a
nontrivial finite group, the quotient genus is strictly smaller than the genus of the surface
by `Signature.h_lt_genusOfOrder`, which compares `σ.h` with `σ.genusOfOrder n` for `1 < n`.
Riemann–Hurwitz relates the two genera:
`2g - 2 = |G| μ(σ)`, so `g = 1 + |G| μ(σ)/2`; since `μ(σ) ≥ 2h - 2`, the quotient genus `h` is
at most `g`, strictly when `|G| ≥ 2` and `σ` is hyperbolic.

The geometric statements `g₀ = 0 ↔ X/G ≅ ℙ¹` and the identification with `X` for the trivial
action are not part of this file.
-/

public section

open TauCeti

namespace TauCeti.GenVector

variable {G : Type*} [Group G] {σ : Signature}

/-- The genus of the quotient `X/G`, read off from the signature of `v`. -/
public def quotientGenus (_v : GenVector G σ) : ℕ := σ.h

/-- The number of branch points of the action, read off from the signature of `v`. -/
public def numberBranchPoints (_v : GenVector G σ) : ℕ := σ.r

@[simp]
public theorem quotientGenus_def (v : GenVector G σ) : v.quotientGenus = σ.h := (rfl)

@[simp]
public theorem numberBranchPoints_def (v : GenVector G σ) : v.numberBranchPoints = σ.r := (rfl)

/-- **The quotient genus equals the genus of the surface only for the trivial group.**  For a
finite group `G`, a hyperbolic signature `σ` and a generating vector `v : GenVector G σ`, the
genus `genusOfOrder σ |G|` of the surface equals the quotient genus `σ.h` if and only if
`|G| = 1`. -/
public theorem genusOfOrder_eq_quotientGenus_iff_natCard_eq_one [Finite G] (v : GenVector G σ)
    (hσ : σ.IsHyperbolic) :
    σ.genusOfOrder (Nat.card G) = σ.h ↔ Nat.card G = 1 := by
  constructor
  · intro hg
    by_contra hn1
    have hn : 1 < Nat.card G := by
      have hnpos : 0 < Nat.card G := Nat.card_pos
      omega
    exact (Signature.h_lt_genusOfOrder hσ hn).ne' hg
  · intro hn
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hn).1
    have hr : σ.r = 0 := (GenVector.nonempty_iff_r_eq_zero (G := G) (σ := σ)).mp ⟨v⟩
    have hmu : σ.mu = 2 * (σ.h : ℚ) - 2 := by
      simp [Signature.mu_def, hr]
    rw [Signature.genusOfOrder_def, hmu, hn]
    ring

end TauCeti.GenVector
