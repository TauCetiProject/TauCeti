/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction

/-!
# Differentials on reduced Hopf-algebra quotients

Over a reduced commutative ring `R`, for commutative Hopf algebras `H` and `H'` whose reduced
quotients have reduced tensor squares `(H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H)` and
`(H' ⧸ nilradical H') ⊗[R] (H' ⧸ nilradical H')`, the quotient morphism
`H →ₐc[R] H ⧸ (TauCeti.HopfIdeal.reduction R H).toIdeal` is surjective, so precomposition on
counit-valued derivations along it is injective. Consequently, under the reduction hypotheses of
`TauCeti.HopfIdeal.reductionBialgHom`, any bialgebra morphism `φ : H →ₐc[R] H'` whose differential
at the identity vanishes induces a reduced morphism whose differential at the identity also
vanishes.

## Main results

* `TauCeti.derivationComp_reductionBialgHom_eq_zero`: vanishing of the differential passes to
  `TauCeti.HopfIdeal.reductionBialgHom`.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

/-- Under the reduction hypotheses of `TauCeti.HopfIdeal.reductionBialgHom` (a reduced base `R`,
commutative Hopf algebras `H` and `H'`, and reduced tensor squares
`(H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H)` and `(H' ⧸ nilradical H') ⊗[R] (H' ⧸ nilradical H')`),
a bialgebra morphism `φ : H →ₐc[R] H'` with zero differential at the identity induces a reduced
morphism with zero differential at the identity. -/
theorem derivationComp_reductionBialgHom_eq_zero
    {R : Type u} [CommRing R] [IsReduced R]
    {H : Type v} [CommRing H] [_root_.HopfAlgebra R H]
    [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]
    {H' : Type w} [CommRing H'] [_root_.HopfAlgebra R H']
    [IsReduced ((H' ⧸ nilradical H') ⊗[R] (H' ⧸ nilradical H'))]
    {B : Type*} [Semiring B] [Algebra R B]
    (φ : H →ₐc[R] H') (hφ : derivationComp (B := B) φ = 0) :
    derivationComp (B := B) (HopfIdeal.reductionBialgHom φ) = 0 := by
  let q : H →ₐc[R] H ⧸ (HopfIdeal.reduction R H).toIdeal :=
    Bialgebra.Quotient.mkBialgHom (HopfIdeal.reduction R H).toIdeal
  ext d : 1
  apply derivationComp_injective_of_surjective q
    (Bialgebra.Quotient.mkBialgHom_surjective (HopfIdeal.reduction R H).toIdeal)
  rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply, ← derivationComp_comp,
    HopfIdeal.reductionBialgHom_comp_mkBialgHom, derivationComp_comp, hφ, LinearMap.comp_apply,
    LinearMap.zero_apply]

end TauCeti
