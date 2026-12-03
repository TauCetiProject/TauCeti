/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Center
import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Tangent.Zero
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Induction along the centre of the unipotent radical

Let `G` be a reduced affine group of finite type over an algebraically closed field, with unipotent
radical `U = R_u(G)`, and let `N` be the reduced connected centre of `U`. Then `N` is a connected
normal smooth unipotent subgroup of `G`, and it is trivial exactly when `U` is. So if `U` is
nontrivial, the Lie algebra of `G ⧸ N` has smaller dimension than that of `G`, and a property of
reduced affine groups can be proved by induction: for groups with trivial unipotent radical, and by
passing from `G ⧸ N` to `G`. In characteristic zero `N` is a vector group, so this reduces questions
about the unipotent radical to questions about vector groups.

## Main declarations

* `TauCeti.CommHopfAlgCat.finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation`: the Lie algebra of the
  quotient by a nontrivial smooth connected normal subgroup has smaller dimension.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal`: the reduced
  connected centre of the unipotent radical is a connected normal smooth unipotent subgroup.
* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenter_induction`: the induction principle.

## References

* J. S. Milne, *Algebraic Groups* (2017), the proof of Theorem 16.33, pp. 335–336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- **A quotient by a nontrivial smooth connected subgroup has smaller Lie algebra.** If `G → Q` is
a faithfully flat homomorphism of affine groups, `G` is of finite type, and the kernel is smooth,
geometrically connected and nontrivial, then `dim Lie(Q) < dim Lie(G)`. -/
theorem CommHopfAlgCat.finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation
    {Q G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
    (p : Q ⟶ G) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hsmooth : Algebra.Smooth k (G ⧸ (CommHopfAlgCat.kernelHopfIdeal p).toIdeal))
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)))
    (hne : CommHopfAlgCat.kernelHopfIdeal p ≠ HopfIdeal.augmentation k G) :
    Module.finrank k (Derivation k Q (Bialgebra.CounitAlgebra k Q k)) <
      Module.finrank k (Derivation k G (Bialgebra.CounitAlgebra k G k)) := by
  have hformally : p.hom.toAlgHom.toRingHom.FormallySmooth :=
    ((_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal p hp).mpr
      hsmooth).formallySmooth
  rw [← CommHopfAlgCat.finrank_kernelLie_add_finrank_lie_of_formallySmooth p hformally]
  refine Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero fun h0 ↦ hne ?_)
  exact (HopfIdeal.augmentation_quotient_eq_bot_iff _).mp
    (hconn.augmentation_eq_bot_of_finrank_lie_eq_zero h0)

namespace FiniteTypeCommHopfAlgCat

variable [IsAlgClosed k]

/-- The reduced connected centre of the unipotent radical of a reduced affine group `G` is a
connected normal smooth unipotent subgroup of `G`. -/
theorem isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G] :
    HopfIdeal.IsUnipotentRadicalCandidate G
      (unipotentRadicalDefiningIdeal G).reducedConnectedCenter :=
  .mk (isNormal_reducedConnectedCenter_unipotentRadicalDefiningIdeal G)
    (HopfIdeal.geometricallyConnected_reducedConnectedCenter _)
    (HopfIdeal.smoothUnipotent_reducedConnectedCenter (geometricallyUnipotent_unipotentRadical G))

/-- **Induction along the centre of the unipotent radical.** Over an algebraically closed field, a
property of reduced affine groups of finite type holds for all of them if it holds for those with
trivial unipotent radical, and if it passes from the quotient `Q = G ⧸ N` to `G` whenever `R_u(G)`
is nontrivial and `N` is its reduced connected centre. The quotient is given by a faithfully flat
homomorphism `G → Q` with kernel `N`, in coordinates `p : O(Q) ⟶ O(G)`. -/
theorem unipotentRadicalCenter_induction {motive : FiniteTypeCommHopfAlgCat.{u, u} k → Prop}
    (trivial : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G],
      unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation k G → motive G)
    (extension : ∀ (Q G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced Q] [IsReduced G]
      (p : Q.obj ⟶ G.obj), p.hom.toAlgHom.toRingHom.FaithfullyFlat →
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
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq hN.isNormal
  have : IsReduced Q := isReduced_of_injective p.hom.toAlgHom.toRingHom hp.injective
  refine extension Q G p hp hker (ih _ ?_ Q rfl)
  rw [← hn]
  rw [← hker] at hN
  refine CommHopfAlgCat.finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation p hp
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hN.smoothUnipotent).1
    hN.geometricallyConnected fun h ↦ hU ?_
  exact (reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff G).mp
    (hker.symm.trans h)

end FiniteTypeCommHopfAlgCat

end TauCeti
