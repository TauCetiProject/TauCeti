/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Adjoint.Standard
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Product
public import TauCeti.Algebra.Lie.Symplectic.UnipotentPair
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Connected
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance

/-!
# An unbalanced unipotent pair in a product of symplectic groups

For two homomorphisms to a symplectic group with surjective differentials,
an unbalanced unipotent pair rules out the graph case for the joint differential.
For a closed subgroup of the square in characteristic zero, surjectivity on
geometric points suffices and the defining Hopf ideal is then zero. The unipotent
pair is required at a rational point over the base field.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  §2.7, Lemma 2.12 (the two-factor argument).
-/

public section

open Function WithConv Matrix.GeneralLinearGroup Module
open scoped TensorProduct

namespace TauCeti.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {m : ℕ} {R H : Type*} {K : Type u} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

private theorem conjugate_differential {A : Type*} [CommRing A] [Algebra R A]
    (f : coordinateHopfAlgebra R m →ₐc[R] H) (x : H →ₐ[R] A) {a : GLSymplecticFin m A}
    (hx : pointsMulEquiv R m (A := A) (toConv (x.comp f.toAlgHom)) = a)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    (tangentLieEquivSkewAdjoint m (derivationCompLieHom (B := A) f
      (Derivation.adDerivation A (Derivation.pointInCounitAlgebra A (toConv x)) d))).val =
      (GLSymplecticFin.toIsometryEquiv a).toLinearEquiv.lieConj
        (tangentLieEquivSkewAdjoint m (derivationCompLieHom (B := A) f d)).val := by
  let g := Derivation.pointInCounitAlgebra A (toConv x)
  let g' := BialgHom.mapDomain (A := Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A) f g
  let d' := derivationCompLieHom (B := A) f d
  have hDifferential : derivationCompLieHom (B := A) f (Derivation.adDerivation A g d) =
      Derivation.adDerivation A g' d' := by
    simpa only [g', d', derivationCompLieHom_apply] using derivationComp_adDerivation f g d
  have hPoint : Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebra R m) A g' =
      toConv (x.comp f.toAlgHom) := by
    dsimp only [g', g]
    rw [← Derivation.pointInCounitAlgebra_comp,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, MulEquiv.apply_symm_apply]
  calc
    _ = (tangentLieEquivSkewAdjoint m (Derivation.adDerivation A g' d')).val := by
      rw [hDifferential]
    _ = _ := by
      simpa only [hPoint, hx, d'] using tangentLieEquivSkewAdjoint_adDerivation m g' d'

variable [Field K]

/-- For two maps to the standard symplectic group with surjective differentials, if a
point has unipotent images whose fixed spaces have unequal dimensions, their joint
differential is surjective. -/
theorem surjective_derivationCompLieHom_prod_of_unipotent_pair [NeZero (2 : K)] [Algebra R K]
    (f g : coordinateHopfAlgebra R m →ₐc[R] H)
    (hf : Surjective (derivationCompLieHom (B := K) f))
    (hg : Surjective (derivationCompLieHom (B := K) g))
    (x : H →ₐ[R] K) {a b : GLSymplecticFin m K}
    (hxa : pointsMulEquiv R m (A := K) (toConv (x.comp f.toAlgHom)) = a)
    (hxb : pointsMulEquiv R m (A := K) (toConv (x.comp g.toAlgHom)) = b)
    (ha : (toLin a.val).IsUnipotent) (hb : (toLin b.val).IsUnipotent)
    (hne : finrank K (toLin a.val).toLinearEquiv.toLinearMap.fixedSubmodule ≠
      finrank K (toLin b.val).toLinearEquiv.toLinearMap.fixedSubmodule) :
    Surjective ((derivationCompLieHom (B := K) f).prod (derivationCompLieHom (B := K) g)) := by
  have hB : (Matrix.toBilin' (JFin m K)).IsAlt := by
    intro v
    rw [Matrix.toBilin'_apply', dotProduct_JFin_mulVec_self]
  refine hB.surjective_prod_of_unipotent_pair nondegenerate_JFin.toBilin'
    (tangentLieEquivSkewAdjoint m) _ _ hf hg (a := GLSymplecticFin.toIsometryEquiv a)
    (b := GLSymplecticFin.toIsometryEquiv b) ?_ ?_ ?_ ?_
  · rw [GLSymplecticFin.toIsometryEquiv_toLinearEquiv]
    exact ha
  · rw [GLSymplecticFin.toIsometryEquiv_toLinearEquiv]
    exact hb
  · rw [GLSymplecticFin.toIsometryEquiv_toLinearEquiv,
      GLSymplecticFin.toIsometryEquiv_toLinearEquiv]
    exact hne
  · intro d
    exact ⟨Derivation.adDerivation K (Derivation.pointInCounitAlgebra K (toConv x)) d,
      conjugate_differential f x hxa d, conjugate_differential g x hxb d⟩

/-- **An unbalanced unipotent pair forces the full product.** Let a closed subgroup of
the square of the standard symplectic group project surjectively on geometric points
to each factor. If the subgroup contains a rational point with
unipotent projections having fixed spaces of different dimensions, its Lie algebra
is the full product and its defining Hopf ideal is zero. -/
theorem lieSubalgebra_eq_top_and_hopfIdeal_eq_bot_of_unipotent_pair [CharZero K]
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (I : HopfIdeal K (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m))
    (hf : Surjective (BialgHom.mapDomain (A := L)
      ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp (Bialgebra.TensorProduct.includeLeft
        (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m)))))
    (hg : Surjective (BialgHom.mapDomain (A := L)
      ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp (Bialgebra.TensorProduct.includeRight
        (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m)))))
    (x : (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m) ⧸ I.toIdeal →ₐ[K] K)
    {a b : GLSymplecticFin m K}
    (hxa : pointsMulEquiv K m (A := K) (toConv (x.comp
      ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp (Bialgebra.TensorProduct.includeLeft
        (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m))).toAlgHom)) = a)
    (hxb : pointsMulEquiv K m (A := K) (toConv (x.comp
      ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp (Bialgebra.TensorProduct.includeRight
        (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m))).toAlgHom)) = b)
    (ha : (toLin a.val).IsUnipotent) (hb : (toLin b.val).IsUnipotent)
    (hne : finrank K (toLin a.val).toLinearEquiv.toLinearMap.fixedSubmodule ≠
      finrank K (toLin b.val).toLinearEquiv.toLinearMap.fixedSubmodule) :
    I.lieSubalgebra (B := K) = ⊤ ∧ I = ⊥ := by
  let q := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  let f := q.comp (Bialgebra.TensorProduct.includeLeft
    (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m))
  let g := q.comp (Bialgebra.TensorProduct.includeRight
    (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m))
  have : Algebra.FiniteType K (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  have hLie : I.lieSubalgebra (B := K) = ⊤ := by
    apply I.lieSubalgebra_eq_top_of_surjective_prod
    let A := (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m) ⧸ I.toIdeal
    have hp := surjective_derivationCompLieHom_prod_of_unipotent_pair (R := K) (K := K) (m := m)
      (H := A) f g
    have d {T : Type u} [CommRing T] [_root_.HopfAlgebra K T]
        (p : coordinateHopfAlgebra K m →ₐc[K] T)
        (hs : Surjective (BialgHom.mapDomain (A := L) p)) :
        Surjective (derivationCompLieHom (B := K) p) :=
      _root_.CommHopfAlgCat.Hom.derivationCompLieHom_surjective_of_surjective_geometricPoints
        (_root_.CommHopfAlgCat.ofHom p) (L := L) hs K
    exact hp (d (T := A) f hf) (d (T := A) g hg) x hxa hxb ha hb hne
  have hc := geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra K m
  exact ⟨hLie, HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero
    (geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _ hc hc) I hLie⟩

end TauCeti.Symplectic
