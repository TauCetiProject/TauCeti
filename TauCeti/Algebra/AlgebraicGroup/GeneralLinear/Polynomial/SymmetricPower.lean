/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.SymmetricAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic

/-!
# Homogeneous polynomials in the matrix entries as symmetric powers

Let `Std` be the standard representation of `GLₙ` on `Rⁿ`. The entries of row `i` of the generic
matrix span a copy of `Std` for the action of `GLₙ` by right translation, with `X (i, j)`
corresponding to the `j`-th standard basis vector. Hence the polynomial ring in the matrix entries
is the symmetric algebra of the direct sum `Stdⁿ` of `n` copies of `Std`, and its homogeneous part
of degree `d` is the symmetric power `Sym^d (Stdⁿ)`. This file proves both statements as
identifications compatible with the coactions of the coordinate ring of `GLₙ`, over an arbitrary
commutative ring.

Together with `TauCeti.GeneralLinear.twistedPolynomialComoduleTensorIso` this identifies the
representation `TauCeti.GeneralLinear.twistedPolynomialComodule R n d m` with
`Sym^d (Stdⁿ) ⊗ det ^ m`.

## Main definitions

* `TauCeti.GeneralLinear.polynomialEquivSymmetricPower`: the restriction to degree `d` of the
  identification `TauCeti.MatrixMonoid.polynomialEquivSymmetricAlgebra`.
* `TauCeti.GeneralLinear.twistedPolynomialComoduleZeroIso`: the resulting isomorphism of comodules.

## Main results

* `TauCeti.GeneralLinear.polynomialEquivSymmetricAlgebra_coact`: the identification respects the
  coactions.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] standardComodule

/-- The identification of polynomials in the matrix entries with the symmetric algebra of `n` copies
of the standard comodule carries the comultiplication to the coaction. -/
theorem polynomialEquivSymmetricAlgebra_coact :
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    TensorProduct.map (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap
        (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ Coalgebra.comul =
      (Comodule.symmetricAlgebraCoact R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R)).toLinearMap ∘ₗ
          (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap := by
  let := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
  suffices h : (Algebra.TensorProduct.map
      (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toAlgHom
      (polynomialCoordinateBialgHom R n).toAlgHom).comp (Bialgebra.comulAlgHom R _) =
      (Comodule.symmetricAlgebraCoact R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)).comp
        (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toAlgHom from
    LinearMap.ext fun p ↦ AlgHom.congr_fun h p
  rw [← AlgHom.cancel_right (f := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).toAlgHom)
    (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective]
  refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
  have h : Comodule.coact (R := R) (C := coordinateHopfAlgebra R n)
      (Pi.single i (Pi.single j 1) : Fin n → Fin n → R) =
      ∑ k, Pi.single i (Pi.single k 1) ⊗ₜ[R]
        coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (k, j))) := by
    rw [Comodule.pi_coact]
    refine (Comodule.piCoact_single _ _ i _).trans ?_
    simp [standardComodule_coact]
  simp [h, -Comodule.pi_coact]

/-- Homogeneous polynomials of degree `d` in the matrix entries are the `d`-th symmetric power of
`n` copies of the standard comodule. -/
noncomputable def polynomialEquivSymmetricPower (d : ℕ) :
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule ≃ₗ[R]
      (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R) d).toSubmodule :=
  letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
    fun _ ↦ standardComodule R n
  (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).toLinearEquiv.ofSubmodules _ _ <| by
    ext x
    rw [Submodule.mem_map_equiv, Subcoalgebra.mem_toSubmodule,
      Comodule.symmetricPowerSubcomodule_toSubmodule,
      ← MatrixMonoid.polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule_iff]
    exact iff_of_eq (congrArg (· ∈ _)
      ((MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).apply_symm_apply x))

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
theorem coe_polynomialEquivSymmetricPower_symm_apply (d : ℕ) :
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
    ∀ x : (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R) d).toSubmodule,
      ((polynomialEquivSymmetricPower R n d).symm x : MatrixMonoid.coordinateBialgebra R (Fin n)) =
        (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).symm x :=
  fun x ↦ LinearEquiv.ofSubmodules_symm_apply _ _ x

/-- The identification of homogeneous polynomials with the symmetric power respects the
coactions. -/
theorem polynomialEquivSymmetricPower_coact (d : ℕ) :
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
    letI := Comodule.Corestrict
      (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)
      (twistedPolynomialCoalgHom R n d 0)
    TensorProduct.map (polynomialEquivSymmetricPower R n d).toLinearMap LinearMap.id ∘ₗ
        Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) =
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n)
        (M := Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
          (Fin n → Fin n → R) d) ∘ₗ (polynomialEquivSymmetricPower R n d).toLinearMap := by
  let := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
    fun _ ↦ standardComodule R n
  let := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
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
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
    (twistedPolynomialComodule R n d 0).obj ≅ ComoduleCat.of R (coordinateHopfAlgebra R n)
      (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d) :=
  letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
    fun _ ↦ standardComodule R n
  letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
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
  letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
    fun _ ↦ standardComodule R n
  letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
  have h : (twistedPolynomialComoduleZeroIso R n d).hom p = polynomialEquivSymmetricPower R n d p :=
    ComoduleCat.isoOfLinearEquiv_hom_apply R (coordinateHopfAlgebra R n)
      (M := (twistedPolynomialComodule R n d 0).obj)
      (N := ComoduleCat.of R (coordinateHopfAlgebra R n) (Comodule.symmetricPowerSubcomodule R
        (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d))
      (polynomialEquivSymmetricPower R n d) (polynomialEquivSymmetricPower_coact R n d) p
  (congrArg Subtype.val h).trans (coe_polynomialEquivSymmetricPower_apply R n d p)

/-- The inverse of the isomorphism with the symmetric power is the inverse of
`MatrixMonoid.polynomialEquivSymmetricAlgebra` on elements. -/
theorem coe_twistedPolynomialComoduleZeroIso_inv_apply (d : ℕ) :
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
    ∀ x : (Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R) d).toSubmodule,
      (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype
          ((twistedPolynomialComoduleZeroIso R n d).inv x) =
        (MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n)).symm x :=
  letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
    fun _ ↦ standardComodule R n
  letI := Comodule.symmetricAlgebra R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)
  fun x ↦
  have h : (twistedPolynomialComoduleZeroIso R n d).inv x =
      (polynomialEquivSymmetricPower R n d).symm x :=
    ComoduleCat.isoOfLinearEquiv_inv_apply R (coordinateHopfAlgebra R n)
      (M := (twistedPolynomialComodule R n d 0).obj)
      (N := ComoduleCat.of R (coordinateHopfAlgebra R n) (Comodule.symmetricPowerSubcomodule R
        (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d))
      (polynomialEquivSymmetricPower R n d) (polynomialEquivSymmetricPower_coact R n d) x
  (congrArg (Submodule.subtype _) h).trans <| (Submodule.subtype_apply _).trans
    (coe_polynomialEquivSymmetricPower_symm_apply R n d x)

end TauCeti.GeneralLinear
