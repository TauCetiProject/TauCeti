/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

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

* `TauCeti.GeneralLinear.polynomialEquivSymmetricAlgebra`: polynomials in the matrix entries are the
  symmetric algebra of `Stdⁿ`.
* `TauCeti.GeneralLinear.polynomialEquivSymmetricPower`: its restriction to degree `d`.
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

universe u v

section Coordinates

variable (R : Type u) [CommRing R] (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- Polynomials in the entries of a square matrix with rows and columns indexed by a finite type `ι`
are the symmetric algebra of the direct sum of copies of `ι → R` indexed by `ι`: the entry `(i, j)`
is the `j`-th basis vector of the `i`-th copy. -/
noncomputable def polynomialEquivSymmetricAlgebra :
    MatrixMonoid.coordinateBialgebra R ι ≃ₐ[R] SymmetricAlgebra R (ι → ι → R) :=
  (MatrixMonoid.coordinateBialgebraAlgEquiv R ι).symm.trans
    (SymmetricAlgebra.equivMvPolynomial ((Pi.basis fun _ : ι ↦ Pi.basisFun R ι).reindex
      (Equiv.sigmaEquivProd ι ι))).symm

/-- The matrix entry `(i, j)` corresponds to the `j`-th basis vector of the `i`-th copy of
`ι → R`. -/
@[simp]
theorem polynomialEquivSymmetricAlgebra_X (i j : ι) :
    polynomialEquivSymmetricAlgebra R ι
        (MatrixMonoid.coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j))) =
      SymmetricAlgebra.ι R _ (Pi.single i (Pi.single j 1)) := by
  simp [polynomialEquivSymmetricAlgebra]

/-- The `j`-th basis vector of the `i`-th copy of `ι → R` corresponds to the matrix entry
`(i, j)`. -/
@[simp]
theorem polynomialEquivSymmetricAlgebra_symm_ι_single (i j : ι) :
    (polynomialEquivSymmetricAlgebra R ι).symm
        (SymmetricAlgebra.ι R _ (Pi.single i (Pi.single j 1))) =
      MatrixMonoid.coordinateBialgebraAlgEquiv R ι (MvPolynomial.X (i, j)) :=
  (AlgEquiv.symm_apply_eq _).mpr (polynomialEquivSymmetricAlgebra_X R ι i j).symm

/-- The identification with the symmetric algebra preserves homogeneous degrees. -/
theorem polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule {d : ℕ}
    {p : MatrixMonoid.coordinateBialgebra R ι} :
    polynomialEquivSymmetricAlgebra R ι p ∈
        SymmetricAlgebra.homogeneousSubmodule R (ι → ι → R) d ↔
      p ∈ MatrixMonoid.homogeneousSubcoalgebra R ι d := by
  obtain ⟨p, rfl⟩ := (MatrixMonoid.coordinateBialgebraAlgEquiv R ι).surjective p
  rw [MatrixMonoid.mem_homogeneousSubcoalgebra, polynomialEquivSymmetricAlgebra,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    ← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff, AlgEquiv.apply_symm_apply]

end Coordinates

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] standardComodule

/-- The identification of polynomials in the matrix entries with the symmetric algebra of `n` copies
of the standard comodule carries the comultiplication to the coaction. -/
theorem polynomialEquivSymmetricAlgebra_coact :
    letI := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
    TensorProduct.map (polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap
        (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ Coalgebra.comul =
      (Comodule.symmetricAlgebraCoact R (coordinateHopfAlgebra R n)
        (Fin n → Fin n → R)).toLinearMap ∘ₗ
          (polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap := by
  let := Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : Fin n ↦ Fin n → R)
      fun _ ↦ standardComodule R n
  suffices h : (Algebra.TensorProduct.map (polynomialEquivSymmetricAlgebra R (Fin n)).toAlgHom
      (polynomialCoordinateBialgHom R n).toAlgHom).comp (Bialgebra.comulAlgHom R _) =
      (Comodule.symmetricAlgebraCoact R (coordinateHopfAlgebra R n) (Fin n → Fin n → R)).comp
        (polynomialEquivSymmetricAlgebra R (Fin n)).toAlgHom from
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
  (polynomialEquivSymmetricAlgebra R (Fin n)).toLinearEquiv.ofSubmodules _ _ <| by
    ext x
    rw [Submodule.mem_map_equiv, Subcoalgebra.mem_toSubmodule,
      Comodule.symmetricPowerSubcomodule_toSubmodule,
      ← polynomialEquivSymmetricAlgebra_mem_homogeneousSubmodule]
    exact iff_of_eq
      (congrArg (· ∈ _) ((polynomialEquivSymmetricAlgebra R (Fin n)).apply_symm_apply x))

/-- The identification in degree `d` is the restriction of the one on all polynomials. -/
@[simp]
theorem coe_polynomialEquivSymmetricPower_apply (d : ℕ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (polynomialEquivSymmetricPower R n d p : SymmetricAlgebra R (Fin n → Fin n → R)) =
      polynomialEquivSymmetricAlgebra R (Fin n) p :=
  LinearEquiv.ofSubmodules_apply _ _ p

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
  let e := (polynomialEquivSymmetricAlgebra R (Fin n)).toLinearMap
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

/-- The isomorphism with the symmetric power is `polynomialEquivSymmetricAlgebra` on elements. -/
theorem coe_twistedPolynomialComoduleZeroIso_hom_apply (d : ℕ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    ((twistedPolynomialComoduleZeroIso R n d).hom p : SymmetricAlgebra R (Fin n → Fin n → R)) =
      polynomialEquivSymmetricAlgebra R (Fin n) p :=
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

end TauCeti.GeneralLinear
