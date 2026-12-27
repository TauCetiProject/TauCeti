/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity

/-!
# Dynamic Levi subgroups and centralizers of cocharacter differentials

Let `l : H →ₐc[R] R[T;T⁻¹]` be a cocharacter of an affine group scheme `G = Spec H`. Differentiating
`l` at a tangent vector `b` of `𝔾ₘ` yields a tangent vector of `G` whose associated dual-number
point is `l(1 + ε b)`
(`BialgHom.derivationMulEquivTangentKer_derivationComp_tangentLinearEquiv_symm` in
`MultiplicativeGroup.Tangent`).

Over a field `k` where `H` has finite-dimensional augmentation cotangent space, this tangent-point
compatibility shows that every algebra-valued point of the dynamic Levi subgroup `Z_G(l)` commutes
with the dual-number point of the unit tangent differential `h = dl(1)`, so `Z_G(l)` is a closed
subgroup scheme of the centralizer `C_G(h)`
(`BialgHom.centralizerHopfIdeal_le_leviDefiningHopfIdeal`), without requiring characteristic zero.
In characteristic zero, both closed subgroup schemes have the same Lie algebra `ker (ad h)`
(`BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`).
Moreover, in characteristic zero a cocharacter is determined by its unit tangent differential, so a
rational point `g` centralizes `l` exactly when `Ad(g)` fixes `h`
(`BialgHom.conjCocharacter_eq_self_iff_adDerivation`). No finiteness of `H` is needed for this.

## Main declarations

* `BialgHom.centralizerHopfIdeal_le_leviDefiningHopfIdeal`: the dynamic Levi subgroup `Z_G(l)` is a
  closed subgroup scheme of the centralizer `C_G(dl(1))`.
* `BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`: in characteristic zero,
  `Z_G(l)` and `C_G(dl(1))` have the same tangent Lie algebra.
* `BialgHom.eq_of_derivationComp_eq`: in characteristic zero, a cocharacter is determined by its
  unit tangent differential.
* `BialgHom.conjCocharacter_eq_self_iff_adDerivation`: in characteristic zero, a rational point
  centralizes `l` exactly when it fixes `dl(1)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 13.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

section Differential

/-- The differential of the conjugate `g l g⁻¹` of a cocharacter is `Ad(g)` applied to the
differential of `l`. -/
theorem derivationComp_conjCocharacter {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    (d : Derivation R (LaurentPolynomial R) (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    derivationComp (B := R) (l.conjCocharacter g) d =
      Derivation.adDerivation R (Derivation.pointInCounitAlgebra R g)
        (derivationComp (B := R) l d) := by
  rw [conjCocharacter_def, derivationComp_comp, LinearMap.comp_apply,
    derivationComp_pointConjugationBialgEquiv, Derivation.mapValue_ofId_eq_pointInCounitAlgebra]

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **In characteristic zero, a cocharacter is determined by its unit tangent differential.** -/
theorem eq_of_derivationComp_eq [CharZero k] {l l' : H →ₐc[k] LaurentPolynomial k}
    (h : derivationComp (B := k) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) =
      derivationComp (B := k) l'
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)) : l = l' := by
  refine congrArg _root_.CommHopfAlgCat.Hom.hom
    (_root_.CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
      (_root_.CommHopfAlgCat.ofHom l) (_root_.CommHopfAlgCat.ofHom l') (LieHom.ext fun d ↦ ?_))
  have hd : d = MultiplicativeGroup.tangentLinearEquiv d •
      (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [_root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom,
    derivationCompLieHom_apply, derivationCompLieHom_apply, hd, map_smul, map_smul, h]

/-- **In characteristic zero, a rational point centralizes a cocharacter `l` exactly when its
adjoint action fixes the unit tangent differential `dl(1)`.** -/
theorem conjCocharacter_eq_self_iff_adDerivation [CharZero k] {l : H →ₐc[k] LaurentPolynomial k}
    {g : WithConv (H →ₐ[k] k)} : l.conjCocharacter g = l ↔
      Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g)
        (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)) =
        derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) := by
  rw [← derivationComp_conjCocharacter]
  exact ⟨fun h ↦ by rw [h], eq_of_derivationComp_eq⟩

end Differential

section Centralizer

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

/-- **In characteristic zero, the dynamic Levi subgroup `Z_G(l)` of a cocharacter `l` and the
centralizer `C_G(dl(1))` of its unit tangent differential have the same tangent Lie algebra.** -/
theorem lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal [CharZero k]
    (l : H →ₐc[k] LaurentPolynomial k) : (leviDefiningHopfIdeal l).lieSubalgebra (B := k) =
      (TauCeti.centralizerHopfIdeal H
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).lieSubalgebra
        (B := k) := by
  apply LieSubalgebra.toSubmodule_injective
  rw [l.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace, Module.End.eigenspace_zero,
    TauCeti.lieSubalgebra_centralizerHopfIdeal, LieEquiv.apply_symm_apply]

/-- **The dynamic Levi subgroup `Z_G(l)` of a cocharacter `l` is a closed subgroup scheme of the
centralizer `C_G(dl(1))` of its unit tangent differential** (contravariantly, the centralizer ideal
lies in the Levi ideal). This holds in arbitrary characteristic. -/
theorem centralizerHopfIdeal_le_leviDefiningHopfIdeal (l : H →ₐc[k] LaurentPolynomial k) :
    TauCeti.centralizerHopfIdeal H ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
        (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1))) ≤
      leviDefiningHopfIdeal l := by
  rw [HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := _root_.CommHopfAlgCat.of k H)]
  intro A g hg; rw [quotientPointsSubgroup_leviDefiningHopfIdeal] at hg
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  suffices hker : (TauCeti.centralizerHopfIdeal H
      ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm (derivationComp (B := k) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).toIdeal ≤
      RingHom.ker (g.ofConv : H →+* A) from fun a ha ↦ hker (HopfIdeal.mem_toIdeal.mpr ha)
  rw [TauCeti.centralizerHopfIdeal_le_ker_iff, ← Derivation.cotangentDualLieEquiv_apply,
    LieEquiv.apply_symm_apply,
    MultiplicativeGroup.mapValue_derivationComp_tangentLinearEquiv_symm_one,
    Derivation.adDerivation_eq_self_iff_commute_tangentPoint]
  let C := Bialgebra.CounitAlgebra k H A
  let φ : A →ₐ[k] DualNumber C := (TrivSqZeroExt.inlAlgHom k C C).comp
    (Bialgebra.CounitAlgebra.algEquivSelf k H A).symm.toAlgHom
  have hgφ : dualNumberConstantPoint k H A
      (Derivation.pointInCounitAlgebra A g) = AlgHom.mapValue φ g := by
    rw [dualNumberConstantPoint_def]
    apply ofConv_injective; apply AlgHom.ext; intro a
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Derivation.pointInCounitAlgebra_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
  rw [l.derivationMulEquivTangentKer_derivationComp_tangentLinearEquiv_symm (1 : A)]
  have hcomm := l.commute_pointsHom_of_mem_levi (Cocharacter.levi_le_comap φ hg)
    (dualNumberUnit ((Bialgebra.CounitAlgebra.algEquivSelf k H A).symm 1))
  -- `hgφ` turns the point `φ.mapValue g` of the Levi statement into the constant lift.
  rw [← hgφ] at hcomm
  exact hcomm

end Centralizer

end BialgHom
