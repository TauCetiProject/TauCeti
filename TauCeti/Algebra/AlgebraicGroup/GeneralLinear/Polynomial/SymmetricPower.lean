/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.SymmetricAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective

/-!
# Homogeneous polynomials in the matrix entries as symmetric powers

Let `Std` be the standard representation of `GLₙ` on `Rⁿ`. The entries of row `i` of the generic
matrix span a copy of `Std` for the action of `GLₙ` by right translation, with `X (i, j)`
corresponding to the `j`-th standard basis vector. Hence the polynomial ring in the matrix entries
is the symmetric algebra of the direct sum `Stdⁿ` of `n` copies of `Std`, which is
`TauCeti.GeneralLinear.piStandardComodule R n (Fin n)`, and its homogeneous part of degree `d` is
the symmetric power `Sym^d (Stdⁿ)`. This file proves both statements as identifications compatible
with the coactions of the coordinate ring of `GLₙ`, over an arbitrary commutative ring. It follows
that the representation `TauCeti.GeneralLinear.twistedPolynomialComodule R n d m` is
`Sym^d (Stdⁿ) ⊗ det ^ m`.

## Main definitions

* `TauCeti.GeneralLinear.polynomialEquivSymmetricPower`: the restriction to degree `d` of the
  identification `TauCeti.MatrixMonoid.polynomialEquivSymmetricAlgebra`.
* `TauCeti.GeneralLinear.twistedPolynomialComoduleZeroIso`: the resulting isomorphism of comodules.
* `TauCeti.GeneralLinear.twistedPolynomialComoduleSymmetricPowerIso`: the isomorphism of
  `Sym^d (Stdⁿ) ⊗ det ^ m` with the representation on homogeneous polynomials twisted by `det ^ m`.

## Main results

* `TauCeti.GeneralLinear.polynomialEquivSymmetricAlgebra_coact`: the identification respects the
  coactions.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] piStandardComodule Comodule.symmetricAlgebra

/-- The identification of polynomials in the matrix entries with the symmetric algebra of `n` copies
of the standard comodule carries the comultiplication to the coaction. -/
theorem polynomialEquivSymmetricAlgebra_coact :
    TensorProduct.map (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap
        (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ Coalgebra.comul =
      (Comodule.symmetricAlgebraCoact R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R)).toLinearMap ∘ₗ
          (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap := by
  suffices h : (Algebra.TensorProduct.map
      (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toAlgHom
      (polynomialCoordinateBialgHom R n).toAlgHom).comp (Bialgebra.comulAlgHom R _) =
      (Comodule.symmetricAlgebraCoact R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)).comp
        (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toAlgHom from
    LinearMap.ext fun p ↦ AlgHom.congr_fun h p
  refine MatrixMonoid.coordinateBialgebra_algHom_ext R (Fin n) fun i j ↦ ?_
  simp

/-- Homogeneous polynomials of degree `d` in the matrix entries are the `d`-th symmetric power of
`n` copies of the standard comodule. -/
noncomputable def polynomialEquivSymmetricPower (d : ℕ) :
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule ≃ₗ[R]
      (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R) d).toSubmodule :=
  (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearEquiv.ofSubmodules _ _ <| by
    ext x
    rw [Submodule.mem_map_equiv, AlgEquiv.coe_symm_toLinearEquiv, Subcoalgebra.mem_toSubmodule,
      Comodule.symmetricPowerSubcomodule_toSubmodule,
      ← MatrixMonoid.polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule_iff,
      AlgEquiv.apply_symm_apply]

/-- The identification in degree `d` is the restriction of the one on all polynomials. -/
@[simp]
theorem coe_polynomialEquivSymmetricPower_apply (d : ℕ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (polynomialEquivSymmetricPower R n d p : SymmetricAlgebra R (Fin n → Fin n → R)) =
      MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n) p :=
  LinearEquiv.ofSubmodules_apply _ _ p

/-- The inverse identification in degree `d` is the restriction of the one on the symmetric
algebra. -/
@[simp]
theorem coe_polynomialEquivSymmetricPower_symm_apply (d : ℕ)
    (x : (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
      (Fin n → Fin n → R) d).toSubmodule) :
    ((polynomialEquivSymmetricPower R n d).symm x : MatrixMonoid.coordinateBialgebra R (Fin n)) =
      (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).symm x :=
  LinearEquiv.ofSubmodules_symm_apply _ _ x

/-- The identification of homogeneous polynomials with the symmetric power respects the
coactions. -/
theorem polynomialEquivSymmetricPower_coact (d : ℕ) :
    letI := Comodule.Corestrict
      (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)
      (twistedPolynomialCoalgHom R n d 0)
    TensorProduct.map (polynomialEquivSymmetricPower R n d).toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) =
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n)
        (M := Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
          (Fin n → Fin n → R) d) ∘ₗ (polynomialEquivSymmetricPower R n d).toLinearMap := by
  let := Comodule.Corestrict (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)
    (twistedPolynomialCoalgHom R n d 0)
  let i := MatrixMonoid.homogeneousSubcoalgebraInclusion R (Fin n) d
  let p := (polynomialCoordinateBialgHom R n).toCoalgHom
  let e := (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap
  let f : Comodule.Hom R (coordinateHopfAlgebra R n)
      (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule
      (SymmetricAlgebra R (Fin n → Fin n → R)) :=
    { toLinearMap := e ∘ₗ i.toLinearMap
      map_coact := calc
        _ = TensorProduct.map (e ∘ₗ i.toLinearMap) LinearMap.id ∘ₗ
              TensorProduct.map LinearMap.id (p.comp i).toLinearMap ∘ₗ Coalgebra.comul := by
          rw [Comodule.corestrict_coact, Comodule.corestrictCoact, Comodule.instSelf_coact,
            twistedPolynomialCoalgHom_zero]
        _ = TensorProduct.map e p.toLinearMap ∘ₗ
              TensorProduct.map i.toLinearMap i.toLinearMap ∘ₗ Coalgebra.comul := by
          have h : (p.comp i).toLinearMap = p.toLinearMap ∘ₗ i.toLinearMap :=
            CoalgHom.comp_toLinearMap p i
          simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id,
            LinearMap.id_comp, h]
        -- The inclusion of the homogeneous part is a map of coalgebras.
        _ = (TensorProduct.map e p.toLinearMap ∘ₗ Coalgebra.comul) ∘ₗ i.toLinearMap := by
          rw [i.map_comp_comul, LinearMap.comp_assoc]
        _ = _ := by
          rw [polynomialEquivSymmetricAlgebra_coact, Comodule.symmetricAlgebra_coact,
            LinearMap.comp_assoc] }
  have hf (p) : f p = polynomialEquivSymmetricPower R n d p := by simp [f, e, i]
  let g := f.codRestrict (Comodule.symmetricPowerSubcomodule R _ _ d) fun p ↦
    hf p ▸ Subcomodule.mem_toSubmodule.mp (polynomialEquivSymmetricPower R n d p).property
  have hg : g.toLinearMap = (polynomialEquivSymmetricPower R n d).toLinearMap :=
    LinearMap.ext fun p ↦ Subtype.ext ((f.codRestrict_apply _ _ p).trans (hf p))
  rw [← hg]
  exact g.map_coact

/-- The representation of `GLₙ` on homogeneous polynomials of degree `d` in the matrix entries is
the `d`-th symmetric power of `n` copies of the standard representation. -/
noncomputable def twistedPolynomialComoduleZeroIso (d : ℕ) :
    (twistedPolynomialComodule R n d 0).obj ≅ ComoduleCat.of R (coordinateHopfAlgebra R n)
      (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d) :=
  -- By definition, `FGComoduleCat.corestrict` keeps the module and has the coaction of
  -- `Comodule.Corestrict` (`corestrict_obj_coe`, `corestrict_obj_coact`). So
  -- `polynomialEquivSymmetricPower_coact` is the compatibility for `twistedPolynomialComodule`.
  ComoduleCat.isoOfLinearEquiv R (coordinateHopfAlgebra R n)
    (M := (twistedPolynomialComodule R n d 0).obj)
    (N := ComoduleCat.of R _ (Comodule.symmetricPowerSubcomodule R _ _ d))
    (polynomialEquivSymmetricPower R n d) (polynomialEquivSymmetricPower_coact R n d)

/-- The isomorphism with the symmetric power is `MatrixMonoid.polynomialEquivSymmetricAlgebra` on
elements. -/
theorem coe_twistedPolynomialComoduleZeroIso_hom_apply (d : ℕ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    ((twistedPolynomialComoduleZeroIso R n d).hom p : SymmetricAlgebra R (Fin n → Fin n → R)) =
      MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n) p :=
  -- The module underlying `twistedPolynomialComodule` is the one of homogeneous polynomials, as in
  -- the definition of `twistedPolynomialComoduleZeroIso`.
  have h : (twistedPolynomialComoduleZeroIso R n d).hom p = polynomialEquivSymmetricPower R n d p :=
    ComoduleCat.isoOfLinearEquiv_hom_apply R (coordinateHopfAlgebra R n)
      (M := (twistedPolynomialComodule R n d 0).obj)
      (N := ComoduleCat.of R (coordinateHopfAlgebra R n) (Comodule.symmetricPowerSubcomodule R
        (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d))
      (polynomialEquivSymmetricPower R n d) (polynomialEquivSymmetricPower_coact R n d) p
  (congrArg Subtype.val h).trans (coe_polynomialEquivSymmetricPower_apply R n d p)

/-- The inverse of the isomorphism with the symmetric power is the inverse of
`MatrixMonoid.polynomialEquivSymmetricAlgebra` on elements. -/
theorem coe_twistedPolynomialComoduleZeroIso_inv_apply (d : ℕ)
    (x : (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
      (Fin n → Fin n → R) d).toSubmodule) :
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype
        ((twistedPolynomialComoduleZeroIso R n d).inv x) =
      (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).symm x :=
  -- As in `coe_twistedPolynomialComoduleZeroIso_hom_apply`, `twistedPolynomialComodule` has the
  -- homogeneous polynomials as underlying module.
  have h : (twistedPolynomialComoduleZeroIso R n d).inv x =
      (polynomialEquivSymmetricPower R n d).symm x :=
    ComoduleCat.isoOfLinearEquiv_inv_apply R (coordinateHopfAlgebra R n)
      (M := (twistedPolynomialComodule R n d 0).obj)
      (N := ComoduleCat.of R (coordinateHopfAlgebra R n) (Comodule.symmetricPowerSubcomodule R
        (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d))
      (polynomialEquivSymmetricPower R n d) (polynomialEquivSymmetricPower_coact R n d) x
  (congrArg (Submodule.subtype _) h).trans <| (Submodule.subtype_apply _).trans
    (coe_polynomialEquivSymmetricPower_symm_apply R n d x)

section Twist

open FGComoduleCat

attribute [local instance] Comodule.symmetricPower

/-- `polynomialEquivSymmetricPower`, with values in the homogeneous part of the symmetric algebra,
respects the coactions. -/
private theorem polynomialEquivSymmetricPower_trans_ofEq_coact (d : ℕ) :
    letI := Comodule.Corestrict
      (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)
      (twistedPolynomialCoalgHom R n d 0)
    let L := polynomialEquivSymmetricPower R n d ≪≫ₗ
      .ofEq _ _ (Comodule.symmetricPowerSubcomodule_toSubmodule d)
    TensorProduct.map L.toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) =
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) ∘ₗ L.toLinearMap := by
  let := Comodule.Corestrict (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)
    (twistedPolynomialCoalgHom R n d 0)
  let S := Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d
  let e : Comodule.Hom R (coordinateHopfAlgebra R n)
      (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule S :=
    ⟨(polynomialEquivSymmetricPower R n d).toLinearMap, polynomialEquivSymmetricPower_coact R n d⟩
  refine Comodule.Hom.map_coact_of_comp_eq (S.subtype.comp e)
    (Comodule.Hom.symmetricPowerSubtype R (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d) ?_ ?_
  · rw [Comodule.Hom.symmetricPowerSubtype_toLinearMap]
    exact DirectSum.subtype_rTensor_injective _ _ d
  · refine LinearMap.ext fun p ↦ ?_
    trans MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n) p
    · simp
    · exact ((S.subtype_apply _).trans (coe_polynomialEquivSymmetricPower_apply R n d p)).symm

/-- The representation of `GLₙ` on homogeneous polynomials of degree `d` in the matrix entries,
twisted by `det ^ m`, is the tensor product of the `d`-th symmetric power of `n` copies of the
standard representation with the character `det ^ m`. -/
noncomputable def twistedPolynomialComoduleSymmetricPowerIso (d : ℕ) (m : ℤ) :
    of (SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d) ⊗
      (determinantGroupLike R n ^ m).line ≅ twistedPolynomialComodule R n d m :=
  -- As for `twistedPolynomialComoduleZeroIso`, the module and the coaction of
  -- `twistedPolynomialComodule R n d 0` are by definition the ones which appear in
  -- `polynomialEquivSymmetricPower_trans_ofEq_coact`.
  whiskerRightIso (isoOfLinearEquiv (M := twistedPolynomialComodule R n d 0)
    (N := of (SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d))
      (polynomialEquivSymmetricPower R n d ≪≫ₗ
        .ofEq _ _ (Comodule.symmetricPowerSubcomodule_toSubmodule d))
      (polynomialEquivSymmetricPower_trans_ofEq_coact R n d)).symm _ ≪≫
    GroupLike.corestrictTensorLineIso (f := twistedPolynomialCoalgHom R n d 0)
      (f' := twistedPolynomialCoalgHom R n d m) (fun p ↦ by simp) _

-- The next two lemmas are not `@[simp]`: in their left-hand sides, `simp` rewrites the carrier of
-- `twistedPolynomialComodule` (`FGComoduleCat.corestrict_obj_coe`).

/-- On elements, `twistedPolynomialComoduleSymmetricPowerIso` sends `x ⊗ r` to `r • p`, for the
polynomial `p` which corresponds to `x` under `MatrixMonoid.polynomialEquivSymmetricAlgebra`. -/
theorem coe_twistedPolynomialComoduleSymmetricPowerIso_hom_tmul (d : ℕ) (m : ℤ)
    (x : SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d) (r : R) :
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype
        ((twistedPolynomialComoduleSymmetricPowerIso R n d m).hom (x ⊗ₜ r)) =
      r • (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).symm x := by
  let L := polynomialEquivSymmetricPower R n d ≪≫ₗ
    .ofEq _ _ (Comodule.symmetricPowerSubcomodule_toSubmodule d)
  -- The modules underlying `twistedPolynomialComodule` and `GroupLike.line` are the homogeneous
  -- polynomials and `R`, so the lemmas on the two factors of the isomorphism apply to elements of
  -- these modules.
  let i := isoOfLinearEquiv (M := twistedPolynomialComodule R n d 0)
    (N := of (SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d)) L
      (polynomialEquivSymmetricPower_trans_ofEq_coact R n d)
  have hi : i.inv x = L.symm x :=
    isoOfLinearEquiv_inv_apply (M := twistedPolynomialComodule R n d 0)
      (N := of (SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d)) L _ x
  have h : (twistedPolynomialComoduleSymmetricPowerIso R n d m).hom (x ⊗ₜ r) = r • L.symm x := by
    rw [twistedPolynomialComoduleSymmetricPowerIso, Iso.trans_hom, whiskerRightIso_hom,
      Iso.symm_hom, ConcreteCategory.comp_apply]
    refine (congrArg _ <|
      whiskerRight_tmul (N := (determinantGroupLike R n ^ m).line) i.inv x r).trans ?_
    rw [hi]
    exact GroupLike.corestrictTensorLineIso_hom_tmul (f := twistedPolynomialCoalgHom R n d 0)
      (f' := twistedPolynomialCoalgHom R n d m) _
      (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) (L.symm x) r
  refine (congrArg _ h).trans <| (map_smul _ r _).trans <| congrArg (r • ·) ?_
  exact coe_polynomialEquivSymmetricPower_symm_apply R n d _

/-- On elements, the inverse of `twistedPolynomialComoduleSymmetricPowerIso` sends `p` to `x ⊗ 1`,
where `x` is the image of `p` under `MatrixMonoid.polynomialEquivSymmetricAlgebra`. -/
theorem twistedPolynomialComoduleSymmetricPowerIso_inv_apply (d : ℕ) (m : ℤ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (twistedPolynomialComoduleSymmetricPowerIso R n d m).inv p =
      (⟨MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n) p,
        (MatrixMonoid.polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule_iff R (Fin n)).mpr
          p.property⟩ :
          SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d) ⊗ₜ (1 : R) := by
  have h := coe_twistedPolynomialComoduleSymmetricPowerIso_hom_tmul R n d m
    ⟨MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n) p,
      (MatrixMonoid.polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule_iff R (Fin n)).mpr
        p.property⟩ 1
  rw [one_smul, AlgEquiv.symm_apply_apply] at h
  -- As in the previous proof, the module underlying `twistedPolynomialComodule` is the one of
  -- homogeneous polynomials, where `h` can be checked on the underlying polynomials.
  exact (congrArg _ (Subtype.ext h).symm).trans
    (ConcreteCategory.congr_hom (twistedPolynomialComoduleSymmetricPowerIso R n d m).hom_inv_id _)

end Twist

end TauCeti.GeneralLinear
