/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.MinimalParabolic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Cocharacter

/-!
# The dynamic parabolic subgroups of a reductive group are parabolic

Let `G` be a reductive group over a field `k` of characteristic zero, and let `λ : 𝔾ₘ → G` be a
cocharacter over `k`. This file proves that the dynamic subgroup `P(λ)` is a parabolic subgroup of
`G`. The group `G` need not be split, and `λ` need not lie in a split maximal torus.

Parabolicity is checked over an algebraic closure. There `P(λ)` contains a minimal dynamic parabolic
subgroup `P(μ)` (`TauCeti.HopfIdeal.exists_isMinimalDynamicParabolic_ge`). The cocharacter `μ` is a
cocharacter of some maximal torus `T`, and it is regular because `P(μ)` is minimal: `⟨α, μ⟩ ≠ 0` for
every root `α` of `T` (`TauCeti.HopfIdeal.IsMinimalDynamicParabolic.pairing_ne_zero`, whose proof
perturbs a cocharacter by a regular one, as in Milne, Theorem 25.1). So `P(μ)` is a Borel subgroup
(`TauCeti.SplitMaximalTorus.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter`), and the
smooth group `P(λ)` contains it.

The Levi decomposition `P(λ) = U(λ) ⋊ Z(λ)`, with `U(λ)` the unipotent radical and `Z(λ)` reductive,
is in `TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive`.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.isParabolicOverAlgClosed_parabolicDefiningHopfIdeal`:
  `P(λ)` is a parabolic subgroup, over an algebraically closed field of characteristic zero.
* `TauCeti.reductiveCommHopfAlgProperty.isParabolic_parabolicDefiningHopfIdeal`: the same over any
  field of characteristic zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21 and Theorem 25.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§8.4 and 15.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §§2.1–2.2.
-/

public section

open CategoryTheory TauCeti.Cocharacter

universe u

namespace TauCeti.reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The dynamic parabolic subgroup `P(λ)` of a cocharacter of a reductive group is a parabolic
subgroup**, over an algebraically closed field of characteristic zero. -/
theorem isParabolicOverAlgClosed_parabolicDefiningHopfIdeal [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k H) (l : H →ₐc[k] LaurentPolynomial k) :
    HopfIdeal.IsParabolicOverAlgClosed k H (parabolicDefiningHopfIdeal l) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨m, hle, hm⟩ := HopfIdeal.exists_isMinimalDynamicParabolic_ge l
  obtain ⟨r, T, ψ, rfl⟩ := m.exists_splitMaximalTorus_cocharacter_eq (H := H.obj)
  exact (T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH
    fun _ hα ↦ hm.pairing_ne_zero hα).isParabolicOverAlgClosed.of_le hle
      (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal l)

/-- **The dynamic parabolic subgroup `P(λ)` of a cocharacter of a reductive group is a parabolic
subgroup**, over a field of characteristic zero. -/
theorem isParabolic_parabolicDefiningHopfIdeal (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) :
    HopfIdeal.IsParabolic k H.obj (parabolicDefiningHopfIdeal l) := by
  refine (HopfIdeal.isParabolic_iff_isParabolicOverAlgClosed_baseChange k H.obj _).mpr ?_
  rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  exact isParabolicOverAlgClosed_parabolicDefiningHopfIdeal
    (hH.baseChange (K := AlgebraicClosure k)) _

end TauCeti.reductiveCommHopfAlgProperty
