/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Descent
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Borel subgroups over a field and rational cocharacters

Let `G` be a reductive group over a field `k` of characteristic zero, let `B` be a Borel subgroup of
`G` defined over `k`, and let `T ⊆ B` be a torus over `k` which is a maximal torus over the
algebraic closure. The torus `T` need not be split. This file proves that `B = P(λ)` and `T = Z(λ)`
for a cocharacter `λ` of `T` defined over `k`.

Over the algebraic closure `B` is the dynamic subgroup of a regular cocharacter of `T`
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter`), and the
sum of the Galois conjugates of this cocharacter is defined over `k` and has the same dynamic
subgroup and the same centralizer
(`TauCeti.HopfIdeal.IsMaximalTorus.exists_parabolicDefiningHopfIdeal_eq`).

## Main results

* `TauCeti.HopfIdeal.IsBorel.exists_parabolicDefiningHopfIdeal_eq`: the cocharacter over `k`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, Proposition 2.2.9.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 21.
-/

public section

open TauCeti.Cocharacter

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A Borel subgroup over `k` is the dynamic subgroup of a cocharacter over `k`.** Let `G` be a
reductive group over a field `k` of characteristic zero, let `B` cut out a Borel subgroup of `G`,
and let `J` cut out a torus in it which is a maximal torus over the algebraic closure of `k`. Then
there is a cocharacter `l` over `k` of this torus such that the Borel subgroup is `P(l)` and the
torus is `Z(l)`. In Hopf ideal order, `B ≤ J` says that the Borel subgroup contains the torus. -/
theorem IsBorel.exists_parabolicDefiningHopfIdeal_eq [CharZero k]
    (hH : reductiveCommHopfAlgProperty k H) {B J : HopfIdeal k H} (hB : IsBorel k H.obj B)
    (hJ : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal J)) (hBJ : B ≤ J) :
    ∃ l : H →ₐc[k] LaurentPolynomial k,
      parabolicDefiningHopfIdeal l = B ∧ leviDefiningHopfIdeal l = J := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  have : CharZero (AlgebraicClosure k) := charZero_of_injective_algebraMap
    (algebraMap k (AlgebraicClosure k)).injective
  have hHK := hH.baseChange (K := AlgebraicClosure k)
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  obtain ⟨ψ, hψ, hBψ⟩ := ((isBorel_iff_isBorelOverAlgClosed_baseChange k H.obj B).mp hB
    |>.exists_eq_parabolicDefiningHopfIdeal_cocharacter hHK T
      ((CommHopfAlgCat.baseChangeHopfIdeal_mono hBJ).trans hT.ge))
  obtain ⟨l, -, hP, hZ⟩ := hJ.exists_parabolicDefiningHopfIdeal_eq hBJ _ hBψ
  refine ⟨l, hP, hZ ?_⟩
  rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hHK hψ, hT]
  exact hJ

end TauCeti.HopfIdeal
