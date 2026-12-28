/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Tangent.Zero
import TauCeti.Algebra.Lie.Submodule.Finrank

/-!
# Lie dimensions of kernels of formally smooth group morphisms

For a formally smooth affine group morphism `G → H` with finite-dimensional tangent space
at the identity of `G`, the dimensions satisfy `dim Lie(ker f) + dim Lie(H) = dim Lie(G)`.
The groups themselves need not be smooth. Formal smoothness gives the surjectivity of the
differential, and `CommHopfAlgCat.kernelLieEquiv` identifies its kernel.

A faithfully flat morphism with smooth kernel is formally smooth, and a connected group of finite
type with zero Lie algebra is trivial. So the quotient by a nontrivial smooth connected subgroup has
a Lie algebra of smaller dimension.

## Main declarations

In the `TauCeti.CommHopfAlgCat` namespace:

* `finrank_kernelLie_add_finrank_lie_of_formallySmooth`: the dimension formula.
* `finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation`: the Lie algebra of the quotient by a
  nontrivial smooth connected normal subgroup has smaller dimension.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.e, Proposition 1.63, for the relation between
  smoothness, differential surjectivity, and kernel dimensions for group varieties;
  §10.b, 10.6, and Appendix A.51 for the dual-number description of Lie and tangent spaces.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}

/-- For a formally smooth affine group morphism, the Lie dimensions of its kernel and target
add to the Lie dimension of its source. Only the source tangent space must be finite-dimensional.
The coordinate morphism `f : H ⟶ K` represents the group morphism `Spec K → Spec H`. -/
theorem finrank_kernelLie_add_finrank_lie_of_formallySmooth
    [Module.Finite k (Derivation k K (Bialgebra.CounitAlgebra k K k))]
    (f : H ⟶ K) (hf : f.hom.toAlgHom.toRingHom.FormallySmooth) :
    Module.finrank k (Derivation k (K ⧸ (kernelHopfIdeal f).toIdeal)
        (Bialgebra.CounitAlgebra k (K ⧸ (kernelHopfIdeal f).toIdeal) k)) +
      Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) =
        Module.finrank k (Derivation k K (Bialgebra.CounitAlgebra k K k)) := by
  let df := (derivationCompLieHom (B := k) f.hom).toLinearMap
  have hdf : Function.Surjective df :=
    derivationCompLieHom_surjective_of_formallySmooth f.hom hf
  have hrank := df.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hdf, finrank_top] at hrank
  rw [finrank_kernelLie, ← LieSubmodule.finrank_toSubmodule, LieHom.ker_toSubmodule, add_comm]
  exact hrank

/-- **A quotient by a nontrivial smooth connected subgroup has smaller Lie algebra.** If `G → Q` is
a faithfully flat homomorphism of affine groups, `G` is of finite type, and the kernel is smooth,
geometrically connected and nontrivial, then `dim Lie(Q) < dim Lie(G)`. The homomorphism is given
in coordinates by `p : O(Q) ⟶ O(G)`. -/
theorem finrank_lie_lt_of_kernelHopfIdeal_ne_augmentation
    {Q G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
    (p : Q ⟶ G) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hsmooth : Algebra.Smooth k (G ⧸ (kernelHopfIdeal p).toIdeal))
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient G (kernelHopfIdeal p)))
    (hne : kernelHopfIdeal p ≠ HopfIdeal.augmentation k G) :
    Module.finrank k (Derivation k Q (Bialgebra.CounitAlgebra k Q k)) <
      Module.finrank k (Derivation k G (Bialgebra.CounitAlgebra k G k)) := by
  have hformally : p.hom.toAlgHom.toRingHom.FormallySmooth :=
    ((_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal p hp).mpr
      hsmooth).formallySmooth
  rw [← finrank_kernelLie_add_finrank_lie_of_formallySmooth p hformally]
  refine Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero fun h0 ↦ hne ?_)
  exact (HopfIdeal.augmentation_quotient_eq_bot_iff _).mp
    (hconn.augmentation_eq_bot_of_finrank_lie_eq_zero h0)

end TauCeti.CommHopfAlgCat
