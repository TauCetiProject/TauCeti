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
This uses the hypothesis that Lie automorphisms are realized by isometries.
For a closed subgroup of the square in characteristic zero, surjectivity on
geometric points suffices and the defining Hopf ideal is then zero.
-/

public section

open Function WithConv Matrix.GeneralLinearGroup Module
open scoped TensorProduct

namespace TauCeti.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {m : ℕ} {R H : Type*} {K : Type u} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

private noncomputable def standardIsometry {A : Type*} [CommRing A] (a : GLSymplecticFin m A) :
    (Matrix.toBilin' (JFin m A)).IsometryEquiv (Matrix.toBilin' (JFin m A)) where
  toLinearEquiv := (toLin a.val).toLinearEquiv
  map_app' v w := by
    change ((Matrix.toBilin' (JFin m A)).comp a.val.val.mulVecLin a.val.val.mulVecLin) v w = _
    rw [Matrix.toBilin'_comp, GLSymplecticFin.mem_iff'.mp a.property]

private theorem conjugate_differential {A : Type*} [CommRing A] [Algebra R A]
    (f : coordinateHopfAlgebra R m →ₐc[R] H) (x : H →ₐ[R] A) {a : GLSymplecticFin m A}
    (hx : pointsMulEquiv R m (A := A) (toConv (x.comp f.toAlgHom)) = a)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    (tangentLieEquivSkewAdjoint m (derivationCompLieHom (B := A) f
      (Derivation.adDerivation A (Derivation.pointInCounitAlgebra A (toConv x)) d))).val =
      (standardIsometry a).toLinearEquiv.lieConj
        (tangentLieEquivSkewAdjoint m (derivationCompLieHom (B := A) f d)).val := by
  rw [derivationCompLieHom_apply, derivationCompLieHom_apply, derivationComp_adDerivation,
    tangentLieEquivSkewAdjoint_adDerivation, ← Derivation.pointInCounitAlgebra_comp,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, MulEquiv.apply_symm_apply, hx]
  rfl

variable [Field K]

/-- Joint surjectivity from an unbalanced unipotent pair, with the adjoint
stability of the image supplied by equivariance of the differentials. -/
theorem surjective_tangent_pair_of_unipotent_pair [NeZero (2 : K)] [Algebra R K]
    (hinner : ∀ φ : skewAdjointLieSubalgebra (Matrix.toBilin' (JFin m K)) ≃ₗ⁅K⁆
        skewAdjointLieSubalgebra (Matrix.toBilin' (JFin m K)),
      ∃ h : (Matrix.toBilin' (JFin m K)).IsometryEquiv (Matrix.toBilin' (JFin m K)),
        ∀ X, (φ X).val = h.toLinearEquiv.lieConj X.val)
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
  refine hB.surjective_prod_of_unipotent_pair nondegenerate_JFin.toBilin' hinner
    (tangentLieEquivSkewAdjoint m) _ _ hf hg (a := standardIsometry a)
    (b := standardIsometry b) ha hb hne ?_
  intro d
  exact ⟨Derivation.adDerivation K (Derivation.pointInCounitAlgebra K (toConv x)) d,
    conjugate_differential f x hxa d, conjugate_differential g x hxb d⟩

/-- **An unbalanced unipotent pair forces the full product.** Let a closed subgroup of
the square of the standard symplectic group project surjectively on geometric points
to each factor. Assume every automorphism of the symplectic Lie algebra over the base
field is realized by an isometry. If the subgroup contains a rational point with
unipotent projections having fixed spaces of different dimensions, its Lie algebra
is the full product and its defining Hopf ideal is zero. -/
theorem eq_bot_of_unipotent_pair [CharZero K] {L : Type*} [Field L] [Algebra K L]
    [IsAlgClosed L]
    (hinner : ∀ φ : skewAdjointLieSubalgebra (Matrix.toBilin' (JFin m K)) ≃ₗ⁅K⁆
        skewAdjointLieSubalgebra (Matrix.toBilin' (JFin m K)),
      ∃ h : (Matrix.toBilin' (JFin m K)).IsometryEquiv (Matrix.toBilin' (JFin m K)),
        ∀ X, (φ X).val = h.toLinearEquiv.lieConj X.val)
    (I : HopfIdeal K (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m)) :
    let q := Bialgebra.Quotient.mkBialgHom I.toIdeal
    let f := q.comp (Bialgebra.TensorProduct.includeLeft
      (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m))
    let g := q.comp (Bialgebra.TensorProduct.includeRight
      (H₁ := coordinateHopfAlgebra K m) (H₂ := coordinateHopfAlgebra K m))
    Surjective (BialgHom.mapDomain (A := L) f) →
    Surjective (BialgHom.mapDomain (A := L) g) →
    ∀ x : (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m) ⧸ I.toIdeal →ₐ[K] K,
    ∀ {a b : GLSymplecticFin m K},
    pointsMulEquiv K m (A := K) (toConv (x.comp f.toAlgHom)) = a →
    pointsMulEquiv K m (A := K) (toConv (x.comp g.toAlgHom)) = b →
    (toLin a.val).IsUnipotent → (toLin b.val).IsUnipotent →
    finrank K (toLin a.val).toLinearEquiv.toLinearMap.fixedSubmodule ≠
      finrank K (toLin b.val).toLinearEquiv.toLinearMap.fixedSubmodule →
    I.lieSubalgebra (B := K) = ⊤ ∧ I = ⊥ := by
  intro q f g hf hg x a b hxa hxb ha hb hne
  have : Algebra.FiniteType K (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  have hLie : I.lieSubalgebra (B := K) = ⊤ := by
    apply I.lieSubalgebra_eq_top_of_surjective_prod
    let A := (coordinateHopfAlgebra K m ⊗[K] coordinateHopfAlgebra K m) ⧸ I.toIdeal
    have hp := surjective_tangent_pair_of_unipotent_pair (R := K) (K := K) (m := m)
      (H := A) hinner f g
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
