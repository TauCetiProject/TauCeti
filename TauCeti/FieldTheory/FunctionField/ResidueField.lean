/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Function fields as residue fields, and their points on affine schemes

Let `S` be a finite type algebra over a field `k`. If `S` is a domain, its fraction field is a
function field of one variable over `k` exactly when `S` has dimension one. So the residue field of
a prime `p` of `S` is a function field of one variable over `k` exactly when `V(p)` is a curve.

Let `F` be a function field of one variable over `k`. An affine scheme of finite type over `F` which
is nonempty has a closed point, and the residue field of that point is a finite extension of `F`,
hence again a function field of one variable over `k`. We apply this to the fibres of a morphism
`Spec A → Spec S` of finite type: a point of `Spec S` in the image, whose residue field is a
function field of one variable, lifts to a point of `Spec A` with values in a function field of one
variable.

## Main results

* `TauCeti.isFunctionField_iff_ringKrullDim_eq_one`: the fraction field of a domain of finite type
  over `k` is a function field of one variable exactly when the domain has dimension one.
* `Ideal.isFunctionField_residueField_iff`: the residue field of `p` is a function field of one
  variable exactly when `S ⧸ p` has dimension one.
* `TauCeti.IsFunctionField.exists_algHom_of_nontrivial_tensorProduct`: a nonempty fibre `F ⊗[S] A`
  has a point with values in a function field of one variable.
* `TauCeti.IsFunctionField.exists_ker_comp_eq_of_mem_range_comap`: lifting points whose residue
  field is a function field of one variable.
-/

public section

open TensorProduct

universe u v w

/-- The fraction field `K` of a domain `S` of finite type over a field `k` is a function field of
one variable over `k` exactly when `S` has Krull dimension one. -/
theorem TauCeti.isFunctionField_iff_ringKrullDim_eq_one {k : Type*} (S : Type*) {K : Type*}
    [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [Field K] [Algebra k K]
    [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K] :
    IsFunctionField k K ↔ ringKrullDim S = 1 := by
  have : Algebra.EssFiniteType S K := .of_isLocalization K (nonZeroDivisors S)
  have : Algebra.EssFiniteType k K := .comp k S K
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing k S K, isFunctionField_iff_trdeg_eq_one,
    ← Cardinal.toNat_eq_one]
  norm_cast

/-- The residue field of a prime `p` of a finite type algebra over a field is a function field of
one variable exactly when the quotient by `p` has Krull dimension one. -/
theorem Ideal.isFunctionField_residueField_iff {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (p : Ideal S) [p.IsPrime] :
    TauCeti.IsFunctionField k p.ResidueField ↔ ringKrullDim (S ⧸ p) = 1 :=
  TauCeti.isFunctionField_iff_ringKrullDim_eq_one (S ⧸ p)

namespace TauCeti.IsFunctionField

variable {k : Type*} [Field k] {A : Type v} [CommRing A] [Algebra k A]

/-- Let `F` be a function field of one variable over `k`, and let `F` and `A` be algebras over a
`k`-algebra `S`, with `A` of finite type. If the fibre `F ⊗[S] A` is nonzero, then `A` and `F` map
compatibly to some function field of one variable over `k`. -/
theorem exists_algHom_of_nontrivial_tensorProduct {F : Type u} [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (S : Type*) [CommRing S] [Algebra k S] [Algebra S F]
    [IsScalarTower k S F] [Algebra S A] [IsScalarTower k S A] [Algebra.FiniteType S A]
    [Nontrivial (F ⊗[S] A)] :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra k L), IsFunctionField k L ∧
      ∃ (i : F →ₐ[k] L) (q : A →ₐ[k] L), ∀ s, q (algebraMap S A s) = i (algebraMap S F s) := by
  -- Take the residue field of a closed point of the fibre.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (F ⊗[S] A)
  let L := (F ⊗[S] A) ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  let q : A →ₐ[S] L := (Ideal.Quotient.mkₐ S m).comp Algebra.TensorProduct.includeRight
  exact ⟨L, inferInstance, inferInstance, hF.finite_extension, IsScalarTower.toAlgHom k F L,
    q.restrictScalars k, fun s ↦ (q.commutes s).trans (IsScalarTower.algebraMap_apply S F L s)⟩

/-- Let `f : S → A` be a map of `k`-algebras making `A` a finite type `S`-algebra, and let `p` be a
point of `Spec S` in the image of `Spec A` whose residue field is a function field of one variable
over `k`. Then some point of `Spec A` with values in a function field of one variable over `k` lies
over `p`. -/
theorem exists_ker_comp_eq_of_mem_range_comap {S : Type w} [CommRing S] [Algebra k S]
    {p : PrimeSpectrum S} (hF : IsFunctionField k p.asIdeal.ResidueField) {f : S →ₐ[k] A}
    (hf : f.FiniteType) (hp : p ∈ Set.range (PrimeSpectrum.comap (f : S →+* A))) :
    ∃ (L : Type (max v w)) (_ : Field L) (_ : Algebra k L), IsFunctionField k L ∧
      ∃ q : A →ₐ[k] L, RingHom.ker ((q.comp f : S →ₐ[k] L) : S →+* L) = p.asIdeal := by
  let : Algebra S A := (f : S →+* A).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : Algebra.FiniteType S A := hf
  have : Nontrivial (p.asIdeal.ResidueField ⊗[S] A) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).mpr hp
  obtain ⟨L, _, _, hL, i, q, hq⟩ := hF.exists_algHom_of_nontrivial_tensorProduct (A := A) S
  have h : ((q.comp f : S →ₐ[k] L) : S →+* L) =
      (i : p.asIdeal.ResidueField →+* L).comp (algebraMap S p.asIdeal.ResidueField) :=
    RingHom.ext hq
  exact ⟨L, _, _, hL, q, by
    rw [h, RingHom.ker_comp_of_injective _ (RingHom.injective _),
      Ideal.ker_algebraMap_residueField]⟩

end TauCeti.IsFunctionField
