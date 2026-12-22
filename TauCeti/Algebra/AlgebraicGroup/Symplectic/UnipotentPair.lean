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
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant

/-!
# An unbalanced unipotent pair in a product of symplectic groups

For two homomorphisms to a symplectic group with surjective differentials over a coefficient
field of characteristic different from two, an unbalanced unipotent pair rules out
the graph case for the joint differential.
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

variable [Field K]

/-- For two maps to the standard symplectic group with surjective differentials over a coefficient
field of characteristic different from two, if a point has unipotent images whose fixed
spaces have unequal dimensions, their joint differential is surjective. -/
theorem _root_.BialgHom.derivationCompLieHom_prod_surjective_of_unbalanced_unipotent_pair
    [NeZero (2 : K)] [Algebra R K]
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
  have hB := isAlt_toBilin'_JFin m K
  have hRoundTrip (c : GLSymplecticFin m K) :
      LinearMap.GeneralLinearGroup.ofLinearEquiv (toLin c.val).toLinearEquiv = toLin c.val :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm_apply_apply _
  refine hB.prod_surjective_of_unbalanced_unipotent_pair nondegenerate_JFin.toBilin'
    (tangentLieEquivSkewAdjoint m) _ _ hf hg (a := (toLin a.val).toLinearEquiv)
    (b := (toLin b.val).toLinearEquiv) ?_ ?_ hne ?_
  · rwa [hRoundTrip]
  · rwa [hRoundTrip]
  · intro d
    exact ⟨Derivation.adDerivation K (Derivation.pointInCounitAlgebra K (toConv x)) d,
      by simpa only [hxa, GLSymplecticFin.toIsometryEquiv_toLinearEquiv] using
        f.tangentLieEquivSkewAdjoint_derivationCompLieHom_adDerivation x d,
      by simpa only [hxb, GLSymplecticFin.toIsometryEquiv_toLinearEquiv] using
        g.tangentLieEquivSkewAdjoint_derivationCompLieHom_adDerivation x d⟩

/-- **An unbalanced unipotent pair forces the full product.** Over a field of characteristic
zero, let a closed subgroup of
the square of the standard symplectic group project surjectively on geometric points
to each factor. If the subgroup contains a rational point with
unipotent projections having fixed spaces of different dimensions, its Lie algebra
is the full product and its defining Hopf ideal is zero. -/
theorem lieSubalgebra_eq_top_and_hopfIdeal_eq_bot_of_unbalanced_unipotent_pair [CharZero K]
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
    have hp := f.derivationCompLieHom_prod_surjective_of_unbalanced_unipotent_pair
      (R := K) (K := K) (m := m) (H := A) g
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
