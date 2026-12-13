/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Zero

/-!
# Connected closed subgroups with zero Lie algebra

Let `I` be a Hopf ideal of a commutative Hopf algebra `H` over a field `k`, cutting out a closed
subgroup `N` of the affine group `G = Spec H`. The Lie algebra of `N` is the Lie subalgebra
`I.lieSubalgebra` of `Lie G`. If `N` is connected and of finite type, then `Lie N = 0` exactly when
`N` is the trivial subgroup, that is, when `I` is the augmentation ideal of `H`.

This is the closed-subgroup form of the fact that a connected affine group of finite type with zero
tangent space is trivial (`TauCeti.HopfIdeal.augmentation_eq_bot_iff_finrank_lie_eq_zero`), applied
to the coordinate ring `H ⧸ I` of `N`. Neither `N` nor `G` is assumed smooth or reduced, and `G`
need not be connected or of finite type. It complements the criterion
`TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top` for smooth closed subgroups with the full Lie
algebra.

## Main declarations

* `TauCeti.HopfIdeal.lieSubalgebra_eq_bot_iff`: a closed subgroup with connected spectrum and
  finitely generated augmentation ideal has zero Lie algebra exactly when it is trivial.
* `TauCeti.HopfIdeal.lieSubalgebra_eq_bot_iff_of_geometricallyConnected`: the specialization to
  geometrically connected closed subgroups of finite type.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§2.15--2.17 and Chapter 10.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k]

/-- **A connected closed subgroup with finitely generated augmentation ideal has zero Lie algebra
exactly when it is trivial.** The closed subgroup cut out by `I` has coordinate ring `H ⧸ I`, and
it is trivial when `I` is the augmentation ideal. -/
theorem lieSubalgebra_eq_bot_iff {H : Type v} [CommRing H] [HopfAlgebra k H] (I : HopfIdeal k H)
    [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))]
    (hfg : (Bialgebra.AugmentationIdeal k (H ⧸ I.toIdeal)).FG) :
    I.lieSubalgebra (B := k) = ⊥ ↔ I = augmentation k H := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ by rw [hI, lieSubalgebra_augmentation]⟩
  have : Subsingleton (I.lieSubalgebra (B := k)) := hI ▸ LieSubalgebra.subsingleton_bot
  have : Subsingleton (Derivation k (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) :=
    (quotientLieEquiv (B := k) I).toLinearEquiv.toEquiv.subsingleton
  exact (augmentation_quotient_eq_bot_iff I).mp
    ((augmentation_eq_bot_iff_finrank_lie_eq_zero hfg).mpr Module.finrank_zero_of_subsingleton)

/-- **A geometrically connected closed subgroup of finite type has zero Lie algebra exactly when
it is trivial.** No smoothness is assumed, and the ambient group need not be connected or of
finite type. -/
theorem lieSubalgebra_eq_bot_iff_of_geometricallyConnected {K : _root_.CommHopfAlgCat.{v} k}
    (I : HopfIdeal k K) [Algebra.FiniteType k (K ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K I)) :
    I.lieSubalgebra (B := k) = ⊥ ↔ I = augmentation k K := by
  let _ : IsNoetherianRing (K ⧸ I.toIdeal) := Algebra.FiniteType.isNoetherianRing k _
  let _ : ConnectedSpace (PrimeSpectrum (K ⧸ I.toIdeal)) := hI.connectedSpace
  exact I.lieSubalgebra_eq_bot_iff (Ideal.fg_of_isNoetherianRing _)

end TauCeti.HopfIdeal
