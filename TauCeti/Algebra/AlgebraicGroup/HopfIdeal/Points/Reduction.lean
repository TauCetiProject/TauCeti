/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction

/-!
# Points of the reduction of a commutative Hopf algebra

Every algebra-valued point of a commutative Hopf algebra `H` valued in a reduced algebra `A`
kills all nilpotent elements, and hence factors uniquely as an algebra homomorphism through the
nilradical quotient `H ⧸ nilradical H`. Over a reduced commutative ring `R`, when the tensor square
`(H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H)` is also reduced, `TauCeti.HopfIdeal.reduction R H`
packages the nilradical as a Hopf ideal and equips `H ⧸ (TauCeti.HopfIdeal.reduction R H).toIdeal`
with its quotient Hopf algebra structure; the factorization then becomes a group isomorphism on
convolution groups (`TauCeti.HopfIdeal.reductionPointsMulEquiv`), natural with respect to
`TauCeti.HopfIdeal.reductionBialgHom`.

## Main declarations

* `TauCeti.HopfIdeal.reductionPointsMulEquiv`: the multiplicative equivalence between reduced-valued
  points of the reduced quotient and of `H`.
* `TauCeti.HopfIdeal.reductionPointsMulEquiv_apply`: evaluation as `BialgHom.mapDomain` along the
  quotient morphism.
* `TauCeti.HopfIdeal.reductionPointsMulEquiv_symm_apply`: inverse evaluation via
  `TauCeti.HopfIdeal.liftQuotientPoint`.
* `TauCeti.HopfIdeal.reductionPointsMulEquiv_mapDomain_reductionBialgHom`: naturality with respect
  to `TauCeti.HopfIdeal.reductionBialgHom`.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w x

variable (R : Type u) [CommRing R] [IsReduced R]
variable (H : Type v) [CommRing H] [_root_.HopfAlgebra R H]
variable [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]
variable (A : Type w) [CommSemiring A] [IsReduced A] [Algebra R A]

/-- Over a reduced base `R`, assuming `(H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H)` is reduced so
that `H ⧸ (HopfIdeal.reduction R H).toIdeal` carries its quotient Hopf algebra structure, every
point of `H` valued in a reduced `R`-algebra factors uniquely through
`H ⧸ (HopfIdeal.reduction R H).toIdeal` as an isomorphism of convolution groups. -/
noncomputable def reductionPointsMulEquiv :
    WithConv ((H ⧸ (reduction R H).toIdeal) →ₐ[R] A) ≃* WithConv (H →ₐ[R] A) :=
  let I := reduction R H
  let q := Bialgebra.Quotient.mkBialgHom I.toIdeal
  MulEquiv.ofBijective (BialgHom.mapDomain (A := A) q)
    ⟨BialgHom.mapDomain_injective_of_surjective q (Bialgebra.Quotient.mkBialgHom_surjective _),
      fun a =>
        ⟨liftQuotientPoint I a fun _ hx =>
          map_eq_zero_of_mem_reduction a.ofConv.toRingHom (mem_toIdeal.mpr hx),
          mapDomain_mkBialgHom_liftQuotientPoint I a _⟩⟩

/-- `reductionPointsMulEquiv` acts by precomposition with the quotient bialgebra morphism. -/
@[simp]
theorem reductionPointsMulEquiv_apply
    (g : WithConv ((H ⧸ (reduction R H).toIdeal) →ₐ[R] A)) :
    reductionPointsMulEquiv R H A g =
      BialgHom.mapDomain (A := A) (Bialgebra.Quotient.mkBialgHom (reduction R H).toIdeal) g :=
  (rfl)

/-- The inverse of `reductionPointsMulEquiv` lifts a reduced-valued point of `H` through the
reduced quotient `H ⧸ (HopfIdeal.reduction R H).toIdeal`. -/
@[simp]
theorem reductionPointsMulEquiv_symm_apply (a : WithConv (H →ₐ[R] A)) :
    (reductionPointsMulEquiv R H A).symm a =
      liftQuotientPoint (reduction R H) a fun _ hx =>
        map_eq_zero_of_mem_reduction a.ofConv.toRingHom (mem_toIdeal.mpr hx) := by
  apply (reductionPointsMulEquiv R H A).injective
  rw [MulEquiv.apply_symm_apply, reductionPointsMulEquiv_apply]
  exact (mapDomain_mkBialgHom_liftQuotientPoint (reduction R H) a _).symm

variable {R H A}

/-- Naturality of `reductionPointsMulEquiv` with respect to `reductionBialgHom`. -/
theorem reductionPointsMulEquiv_mapDomain_reductionBialgHom
    {H' : Type x} [CommRing H'] [_root_.HopfAlgebra R H']
    [IsReduced ((H' ⧸ nilradical H') ⊗[R] (H' ⧸ nilradical H'))]
    (φ : H →ₐc[R] H')
    (g : WithConv ((H' ⧸ (reduction R H').toIdeal) →ₐ[R] A)) :
    reductionPointsMulEquiv R H A (BialgHom.mapDomain (reductionBialgHom φ) g) =
      BialgHom.mapDomain φ (reductionPointsMulEquiv R H' A g) := by
  rw [reductionPointsMulEquiv_apply, reductionPointsMulEquiv_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, reductionBialgHom_comp_mkBialgHom, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]

end TauCeti.HopfIdeal
