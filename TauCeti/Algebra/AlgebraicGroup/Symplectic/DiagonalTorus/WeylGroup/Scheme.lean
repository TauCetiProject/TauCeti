/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.WeylGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Weyl

/-!
# Simple reflections in the scheme-theoretic Weyl group of the symplectic diagonal torus

Let `R` be a commutative ring with connected spectrum. The Weyl group `BialgHom.weylGroup` of the
diagonal torus of `Sp₂ₘ` over `R` consists of the automorphisms of the character lattice `ℤᵐ`
induced by the `R`-points of `Sp₂ₘ` normalizing the torus. This file shows that it contains the
reflections in the long roots `2eᵢ` and in the short roots `eᵢ - eⱼ` of the root datum
`TauCeti.Symplectic.diagonalRootDatum`, by the Weyl representatives `n_{2eᵢ}` and `n_{eᵢ-eⱼ}`. Among
them are the reflections in all simple roots.

The identification of the Weyl group of the root datum with the hyperoctahedral group, and with the
quotient of the groups of points `N(T)(k) / T(k)`, is in
`TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.WeylGroup.Basic`.

## Main results

* `TauCeti.Symplectic.mem_weylGroup_diagonalTorusCoordinateMap`: a criterion by a matrix identity
  for the generic diagonal matrix.
* `TauCeti.Symplectic.reflection_positiveLong_mem_weylGroup` and
  `TauCeti.Symplectic.reflection_difference_mem_weylGroup`: the reflections in `2eᵢ` and `eᵢ - eⱼ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and §21.1.
-/

public section

open WithConv

namespace TauCeti.Symplectic

open GLSymplecticFin

universe u

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {m : ℕ}

/-- **A criterion for the Weyl group of the symplectic diagonal torus.** An automorphism `w` of the
character lattice lies in the Weyl group if inverse conjugation by some symplectic matrix `n` over
`R` carries the generic diagonal matrix, whose first `m` entries are the characters `eᵢ`, to the
diagonal matrix with entries `w eᵢ`. -/
theorem mem_weylGroup_diagonalTorusCoordinateMap (n : GLSymplecticFin m R)
    (w : MulAut (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)))
    (h : (GLSymplecticFin.map m R
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)))) n)⁻¹ *
        diagonal (fun i ↦ DiagonalizableGroup.charOfPoint (AlgHom.id R _)
          (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1))) *
        GLSymplecticFin.map m R
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)))) n =
      diagonal (fun i ↦ DiagonalizableGroup.charOfPoint (AlgHom.id R _)
        (w (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1))))) :
    w ∈ BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (m := m)).hom
      diagonalTorusCoordinateMap_surjective := by
  let K := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin m) →₀ ℤ))
  refine (BialgHom.mem_weylGroup_iff _ _).mpr
    ⟨(pointsMulEquiv (R := R) (A := R) m).symm n, toConv_injective ?_⟩
  apply (pointsMulEquiv (R := R) (A := K) m).injective
  -- Composing a point of the split torus with the coordinate map gives a diagonal matrix.
  have hdiag (f : K →ₐ[R] K) : pointsMulEquiv (R := R) (A := K) m
      (toConv (f.comp (diagonalTorusCoordinateMap (R := R) (m := m)).hom.toAlgHom)) =
        diagonal (fun i ↦ DiagonalizableGroup.charOfPoint f
          (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1))) := by
    have hf := mapPointsFunctor_diagonalTorusCoordinateMap_app (R := R) (m := m)
      (CommAlgCat.of R K) (toConv f)
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv] at hf
    rw [hf, pointsMulEquiv_diagonalTorusPoints]
    refine congrArg diagonal (funext fun i ↦ Units.ext ?_)
    rw [GeneralLinear.diagonalTorusCoordinates_apply, SplitTorus.pointsMulEquiv_apply_coe,
      ofConv_toConv, DiagonalizableGroup.charOfPoint_apply_coe]
  have hid := hdiag (AlgHom.id R K)
  rw [AlgHom.id_comp] at hid
  -- The left side is the generic diagonal matrix conjugated by the image of `n`.
  have hconj := HopfAlgebra.comp_pointConjugationAlgHom
    ((pointsMulEquiv (R := R) (A := R) m).symm n)⁻¹
    (toConv (diagonalTorusCoordinateMap (R := R) (m := m)).hom.toAlgHom)
  rw [ofConv_toConv] at hconj
  have hn := pointsMulEquiv_mapValue (R := R) (A := R) (B := K) (m := m) (Algebra.ofId R K)
    ((pointsMulEquiv (R := R) (A := R) m).symm n)
  rw [MulEquiv.apply_symm_apply] at hn
  rw [hconj, map_mul, map_mul, hid, hdiag, map_inv, inv_inv, map_inv, hn]
  refine h.trans (congrArg diagonal (funext fun i ↦ Units.ext ?_))
  rw [DiagonalizableGroup.charOfPoint_apply_coe, DiagonalizableGroup.charOfPoint_apply_coe,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_single]

/-- **The reflection in the long root `2eᵢ` is induced by a rational point** normalizing the
diagonal torus of `Sp₂ₘ`, the Weyl representative `n_{2eᵢ}`. -/
theorem reflection_positiveLong_mem_weylGroup (i : Fin m) :
    AddEquiv.toMultiplicative ((diagonalRootDatum.{u} m).reflection (.positiveLong i)).toAddEquiv ∈
      BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (m := m)).hom
        diagonalTorusCoordinateMap_surjective := by
  classical
  refine mem_weylGroup_diagonalTorusCoordinateMap (positiveLongRootWeylElement i) _ ?_
  rw [map_positiveLongRootWeylElement, positiveLongRootWeylElement_inv_mul_diagonal_mul]
  refine congrArg diagonal (funext fun a ↦ ?_)
  have ha : (diagonalRootDatum.{u} m).reflection (.positiveLong i)
      (Finsupp.single (ULift.up a) 1) =
        if a = i then -Finsupp.single (ULift.up a) 1 else Finsupp.single (ULift.up a) 1 := by
    rw [← RootPairing.Equiv.reflection_smul, ← RootPairing.weylGroup.ofIdx_smul,
      ← diagonalWreathProductMulEquivWeylGroup_inl_mulSingle_swap,
      diagonalWreathProductMulEquivWeylGroup_smul_single]
    by_cases h : a = i <;> simp [h]
  rw [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, ha]
  by_cases h : a = i
  · subst h
    simp [ofAdd_neg]
  · simp [h]

/-- **The reflection in the short root `eᵢ - eⱼ` is induced by a rational point** normalizing the
diagonal torus of `Sp₂ₘ`, the Weyl representative `n_{eⱼ-eᵢ}`. -/
theorem reflection_difference_mem_weylGroup {i j : Fin m} (hij : i ≠ j) :
    AddEquiv.toMultiplicative
        ((diagonalRootDatum.{u} m).reflection (.difference i j hij)).toAddEquiv ∈
      BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (m := m)).hom
        diagonalTorusCoordinateMap_surjective := by
  refine mem_weylGroup_diagonalTorusCoordinateMap (differenceShortRootWeylElement hij.symm) _ ?_
  rw [map_differenceShortRootWeylElement, differenceShortRootWeylElement_inv,
    differenceShortRootWeylElement_mul_diagonal_mul_inv]
  refine congrArg diagonal (funext fun a ↦ ?_)
  have ha : (diagonalRootDatum.{u} m).reflection (.difference i j hij)
      (Finsupp.single (ULift.up a) 1) = Finsupp.single (ULift.up (Equiv.swap i j a)) 1 := by
    rw [← RootPairing.Equiv.reflection_smul, ← RootPairing.weylGroup.ofIdx_smul,
      ← diagonalWreathProductMulEquivWeylGroup_inr_swap,
      diagonalWreathProductMulEquivWeylGroup_smul_single]
    simp
  rw [Function.comp_apply, AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, ha]

end TauCeti.Symplectic
