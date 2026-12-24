/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Center
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FormallySmooth

/-!
# Induction along the centre of the unipotent radical

Let `G` be a reduced affine group of finite type over an algebraically closed field, with unipotent
radical `U = R_u(G)`, and let `N` be the reduced connected centre of `U`. Then `N` is a connected
normal smooth unipotent subgroup of `G`, and it is trivial exactly when `U` is. So if `U` is
nontrivial, the Lie algebra of `G ⧸ N` has smaller dimension than that of `G`, and a property of
reduced affine groups can be proved by induction: for groups with trivial unipotent radical, and by
passing from `G ⧸ N` to `G`. In characteristic zero `N` is a vector group, so this reduces questions
about the unipotent radical to questions about vector groups.

Over a field of characteristic zero that need not be algebraically closed, the same induction runs
along the centre `Z(U)` of `U` itself: it is a connected normal smooth unipotent subgroup of `G`,
trivial exactly when `U` is, and a vector group. Every group is reduced there, so the principle
applies to all affine groups of finite type.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenter_induction_of_charZero`: the induction
  principle over a field of characteristic zero, along the centre of the unipotent radical.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenter_induction`: the induction principle
  over an algebraically closed field, along the reduced connected centre.

## References

* J. S. Milne, *Algebraic Groups* (2017), the proof of Theorem 16.33, pp. 335–336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace FiniteTypeCommHopfAlgCat

/-- **Induction along the centre of the unipotent radical in characteristic zero.** Over a field
of characteristic zero, a property of affine groups of finite type holds for all of them if it
holds for those with trivial unipotent radical, and if it passes from the quotient `Q = G ⧸ N` to
`G` whenever `R_u(G)` is nontrivial and `N` is its centre. The quotient is given by a faithfully
flat homomorphism `G → Q` with kernel `N`, in coordinates `p : O(Q) ⟶ O(G)`. -/
theorem unipotentRadicalCenter_induction_of_charZero [CharZero k]
    {motive : FiniteTypeCommHopfAlgCat.{u, u} k → Prop}
    (trivial : ∀ G : FiniteTypeCommHopfAlgCat.{u, u} k,
      unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G → motive G)
    (extension : ∀ (Q G : FiniteTypeCommHopfAlgCat.{u, u} k) (p : Q.obj ⟶ G.obj),
      unipotentRadicalDefiningIdeal G ≠ HopfIdeal.augmentation k G →
      p.hom.toAlgHom.toRingHom.FaithfullyFlat →
      CommHopfAlgCat.kernelHopfIdeal p = (unipotentRadicalDefiningIdeal G).center →
      motive Q → motive G)
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) : motive G := by
  induction hn : Module.finrank k (Derivation k G (Bialgebra.CounitAlgebra k G k)) using
    Nat.strong_induction_on generalizing G with | _ n ih
  by_cases hU : unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G
  · exact trivial G hU
  have hN := isUnipotentRadicalCandidate_center_unipotentRadicalDefiningIdeal G
  let _ := hN.isNormal.isHopfSubalgebra_coinvariants.hopfAlgebra
  let Q : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨CommHopfAlgCat.coinvariants hN.isNormal,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.isNormal.finiteType_coinvariants⟩
  let p : Q.obj ⟶ G.obj := CommHopfAlgCat.coinvariantsι hN.isNormal
  have hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat :=
    CommHopfAlgCat.faithfullyFlat_coinvariantsι hN.isNormal
  have hker : CommHopfAlgCat.kernelHopfIdeal p = _ :=
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN.isNormal
  refine extension Q G p hU hp hker (ih _ ?_ Q rfl)
  rw [← hn]
  rw [← hker] at hN
  refine CommHopfAlgCat.finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation p hp
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hN.smoothUnipotent).1
    hN.geometricallyConnected fun h ↦ hU ?_
  exact (center_unipotentRadicalDefiningIdeal_eq_augmentation_iff G).mp (hker.symm.trans h)

variable [IsAlgClosed k]

/-- **Induction along the centre of the unipotent radical.** Over an algebraically closed field, a
property of reduced affine groups of finite type holds for all of them if it holds for those with
trivial unipotent radical, and if it passes from the quotient `Q = G ⧸ N` to `G` whenever `R_u(G)`
is nontrivial and `N` is its reduced connected centre. The quotient is given by a faithfully flat
homomorphism `G → Q` with kernel `N`, in coordinates `p : O(Q) ⟶ O(G)`. -/
theorem unipotentRadicalCenter_induction {motive : FiniteTypeCommHopfAlgCat.{u, u} k → Prop}
    (trivial : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G],
      unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G → motive G)
    (extension : ∀ (Q G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced Q] [IsReduced G]
      (p : Q.obj ⟶ G.obj), unipotentRadicalDefiningIdeal G ≠ HopfIdeal.augmentation k G →
      p.hom.toAlgHom.toRingHom.FaithfullyFlat →
      CommHopfAlgCat.kernelHopfIdeal p = (unipotentRadicalDefiningIdeal G).reducedConnectedCenter →
      motive Q → motive G)
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G] : motive G := by
  induction hn : Module.finrank k (Derivation k G (Bialgebra.CounitAlgebra k G k)) using
    Nat.strong_induction_on generalizing G with | _ n ih
  by_cases hU : unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G
  · exact trivial G hU
  have hN := isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal G
  let _ := hN.isNormal.isHopfSubalgebra_coinvariants.hopfAlgebra
  let Q : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨CommHopfAlgCat.coinvariants hN.isNormal,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.isNormal.finiteType_coinvariants⟩
  let p : Q.obj ⟶ G.obj := CommHopfAlgCat.coinvariantsι hN.isNormal
  have hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat :=
    CommHopfAlgCat.faithfullyFlat_coinvariantsι hN.isNormal
  have hker : CommHopfAlgCat.kernelHopfIdeal p = _ :=
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq_of_isGeometricallyReduced hN.isNormal
  have : IsReduced Q := isReduced_of_injective p.hom.toAlgHom.toRingHom hp.injective
  refine extension Q G p hU hp hker (ih _ ?_ Q rfl)
  rw [← hn]
  rw [← hker] at hN
  refine CommHopfAlgCat.finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation p hp
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hN.smoothUnipotent).1
    hN.geometricallyConnected fun h ↦ hU ?_
  exact (reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff G).mp
    (hker.symm.trans h)

end FiniteTypeCommHopfAlgCat

end TauCeti
