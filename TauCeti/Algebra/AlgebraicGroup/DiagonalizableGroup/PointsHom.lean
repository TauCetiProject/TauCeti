/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Homomorphisms from a diagonalizable group over an extension, on points

Let `L` be an algebra over a commutative ring `E`, let `G` be an affine monoid over `E` with
coordinate ring `H`, and let `D(X)` be the diagonalizable group over `E` with character group `X`. A
homomorphism `ν : D(X)_L → G_L` over `L`, given by a morphism `L ⊗[E] H →ₐc[L] L[X]` of coordinate
rings, has no value at a point of `D(X)` with values in an `E`-algebra `B`. It has one as soon as a
homomorphism `φ : L → B` is chosen, since `D(X)(B)` and `G(B)` are then also the groups of points of
`D(X)_L` and `G_L`.

This file defines the resulting homomorphism `D(X)(B) → G(B)`. The homomorphism `φ` is an argument,
rather than an `L`-algebra structure on `B`, because `B` is often a tensor product `A ⊗[E] L`, on
which there are several such structures.

## Main definitions

* `TauCeti.DiagonalizableGroup.pointsHomOfBaseChange ν φ`: the homomorphism `D(X)(B) → G(B)`.

## Main results

* `TauCeti.DiagonalizableGroup.mapValue_pointsHomOfBaseChange`: naturality in `B`.
* `TauCeti.DiagonalizableGroup.pointsHomOfBaseChange_eq_of_forall_eq_mapAlgHom`: change of the base
  `L` along a homomorphism `L → L'`.
* `TauCeti.DiagonalizableGroup.pointsHomOfBaseChange_monoidAlgebraBaseChange`: if `ν` is defined
  over `E`, then `D(X)(B) → G(B)` is the map which it induces on points.
* `TauCeti.DiagonalizableGroup.mapDomain_pointsHomOfBaseChange`: functoriality in `G`.
* `TauCeti.DiagonalizableGroup.pointsHomOfBaseChange_mapDomainBialgHom_comp`: functoriality in `X`.
* `TauCeti.DiagonalizableGroup.pointsHomOfBaseChange_toAlgHom`: for an `L`-algebra `B`, the
  description through the points of the scalar extensions to `L`.
* `TauCeti.DiagonalizableGroup.pointsHomOfBaseChange_comp_pointConjugationBialgEquiv`: compatibility
  with conjugation by an element of `G(L)`.
* `TauCeti.DiagonalizableGroup.endOfPoint_pointsHomOfBaseChange_rTensor`: for a representation `V`
  of `G`, the value at `z` acts on the image in `B ⊗[E] V` of a vector of weight `x` by `z(x)`.

## References

* M. Demazure, A. Grothendieck, *SGA 3*, Exposé I, §4.4 (diagonalizable groups).
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

variable {E L H X B B' : Type*} [CommSemiring E] [CommSemiring L] [Algebra E L] [Semiring H]
  [Bialgebra E H] [CommGroup X] [CommSemiring B] [Algebra E B] [CommSemiring B'] [Algebra E B']

/-- The homomorphism `D(X)(B) → G(B)` given by a homomorphism `ν : D(X)_L → G_L` over `L` and a
homomorphism `φ : L → B` of `E`-algebras. The latter identifies `D(X)(B)` and `G(B)` with the groups
of points of `D(X)_L` and `G_L` with values in the `L`-algebra `B`. -/
noncomputable def pointsHomOfBaseChange (ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X) (φ : L →ₐ[E] B) :
    WithConv (MonoidAlgebra E X →ₐ[E] B) →* WithConv (H →ₐ[E] B) :=
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower E L B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  (AlgHom.baseChangePointsMulEquiv (k := E) (K := L) (A := H) (R := B)).symm.toMonoidHom.comp <|
    (BialgHom.mapDomain ν).comp <|
      ((pointsMulEquiv (R := E)).trans (pointsMulEquiv (R := L)).symm).toMonoidHom

variable (ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X)

/-- The value of `pointsHomOfBaseChange ν φ z` at a function `h` on `G`: if `ν(1 ⊗ h) = ∑ aₓ [x]`,
it is `∑ φ(aₓ) z(x)`. -/
theorem pointsHomOfBaseChange_apply (φ : L →ₐ[E] B) (z : WithConv (MonoidAlgebra E X →ₐ[E] B))
    (h : H) : (pointsHomOfBaseChange ν φ z).ofConv h =
      (ν (1 ⊗ₜ h)).coeff.sum fun x a ↦ φ a * z.ofConv (MonoidAlgebra.single x 1) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower E L B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  -- The structure map of the algebra structure given by `φ` is `φ`.
  have hφ (a : L) : φ a = algebraMap L B a := rfl
  refine (AlgHom.baseChangePointsMulEquiv_symm_apply _ h).trans ?_
  simp [point_apply, hφ]

/-- For an `L`-algebra `B`, the homomorphism `D(X)(B) → G(B)` is the map induced by `ν` on the
points of `D(X)_L` and `G_L`. -/
theorem pointsHomOfBaseChange_toAlgHom [Algebra L B] [IsScalarTower E L B]
    (z : WithConv (MonoidAlgebra E X →ₐ[E] B)) :
    pointsHomOfBaseChange ν (IsScalarTower.toAlgHom E L B) z =
      (AlgHom.baseChangePointsMulEquiv (K := L)).symm
        (BialgHom.mapDomain ν ((pointsMulEquiv (R := L)).symm (pointsMulEquiv (R := E) z))) := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [pointsHomOfBaseChange_apply, point_apply]

/-- **Change of the base.** Let `ν'` be a homomorphism over `L'` which is obtained from `ν` along
`f : L → L'`, in the sense that its coefficients are the images under `f` of those of `ν`. Then the
homomorphism `D(X)(B) → G(B)` given by `ν'` and `φ : L' → B` is the one given by `ν` and
`φ ∘ f`. -/
theorem pointsHomOfBaseChange_eq_of_forall_eq_mapAlgHom {L' : Type*} [CommSemiring L']
    [Algebra E L'] (ν' : L' ⊗[E] H →ₐc[L'] MonoidAlgebra L' X) (f : L →ₐ[E] L')
    (hf : ∀ h, ν' (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom X f (ν (1 ⊗ₜ h))) (φ : L' →ₐ[E] B) :
    pointsHomOfBaseChange ν' φ = pointsHomOfBaseChange ν (φ.comp f) := by
  refine MonoidHom.ext fun z ↦ ofConv_injective (AlgHom.ext fun h ↦ ?_)
  have hc (a : MonoidAlgebra L X) :
      (MonoidAlgebra.mapAlgHom X f a).coeff = a.coeff.mapRange f (map_zero f) :=
    Finsupp.ext fun x ↦ by simp
  simp only [pointsHomOfBaseChange_apply, hf, hc, AlgHom.comp_apply]
  exact Finsupp.sum_mapRange_index fun _ ↦ by simp

/-- If `ν` is the base change of a homomorphism `ν₀ : D(X) → G` over `E`, then `D(X)(B) → G(B)` is
the map induced by `ν₀`, whatever `φ` is. -/
@[simp]
theorem pointsHomOfBaseChange_monoidAlgebraBaseChange (ν₀ : H →ₐc[E] MonoidAlgebra E X)
    (φ : L →ₐ[E] B) :
    pointsHomOfBaseChange (ν₀.monoidAlgebraBaseChange L) φ = BialgHom.mapDomain ν₀ := by
  refine MonoidHom.ext fun z ↦ ofConv_injective (AlgHom.ext fun h ↦ ?_)
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower E L B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  -- The point `z` is the evaluation of `E[X]` at a character `χ`, which extends to `L[X]`.
  obtain ⟨χ, hχ⟩ := (MonoidAlgebra.lift E B X).surjective z.ofConv
  have hz (x : X) : z.ofConv (MonoidAlgebra.single x 1) = χ x := by simp [← hχ]
  have hφ (a : L) : φ a = algebraMap L B a := by simp [RingHom.algebraMap_toAlgebra]
  have key := MonoidAlgebra.lift_mapRingHom_algebraMap (S := L) χ (ν₀ h)
  rw [MonoidAlgebra.lift_apply', hχ, ← MonoidAlgebra.mapAlgHom_ofId_apply] at key
  simpa [pointsHomOfBaseChange_apply, hz, hφ] using key

/-- **Naturality in the value algebra**: `ψ : B → B'` carries the value at `z` of the homomorphism
for `φ` to the value at `ψ(z)` of the homomorphism for `ψ ∘ φ`. -/
theorem mapValue_pointsHomOfBaseChange (φ : L →ₐ[E] B) (ψ : B →ₐ[E] B')
    (z : WithConv (MonoidAlgebra E X →ₐ[E] B)) :
    AlgHom.mapValue ψ (pointsHomOfBaseChange ν φ z) =
      pointsHomOfBaseChange ν (ψ.comp φ) (AlgHom.mapValue ψ z) := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [pointsHomOfBaseChange_apply, map_finsuppSum]

/-- **Functoriality in the group**: the composite of `D(X)(B) → G(B)` with the homomorphism
`G(B) → G'(B)` given by a morphism `f : H' → H` of coordinate rings is the homomorphism given by the
composite of `ν` with the scalar extension of `f`. -/
theorem mapDomain_pointsHomOfBaseChange {H' : Type*} [Semiring H'] [Bialgebra E H']
    (f : H' →ₐc[E] H) (φ : L →ₐ[E] B) (z : WithConv (MonoidAlgebra E X →ₐ[E] B)) :
    BialgHom.mapDomain f (pointsHomOfBaseChange ν φ z) =
      pointsHomOfBaseChange (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f)) φ z := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [pointsHomOfBaseChange_apply]

/-- **Functoriality in the character group**: for `ν : D(Y)_L → G_L` and `f : Y → X`, the
homomorphism `D(X)(B) → G(B)` given by the composite `D(X)_L → D(Y)_L → G_L` is the homomorphism
`D(X)(B) → D(Y)(B)` induced by `f`, followed by the homomorphism `D(Y)(B) → G(B)` given by `ν`. -/
theorem pointsHomOfBaseChange_mapDomainBialgHom_comp {Y : Type*} [CommGroup Y] (f : Y →* X)
    (ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L Y) (φ : L →ₐ[E] B)
    (z : WithConv (MonoidAlgebra E X →ₐ[E] B)) :
    pointsHomOfBaseChange ((MonoidAlgebra.mapDomainBialgHom L f).comp ν) φ z =
      pointsHomOfBaseChange ν φ (BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom E f) z) := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [pointsHomOfBaseChange_apply, pointsHomOfBaseChange_apply, BialgHom.comp_apply,
    MonoidAlgebra.coeff_mapDomainBialgHom_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp

/-- The trivial homomorphism `D(X)_L → G_L` gives the trivial homomorphism on points. -/
@[simp]
theorem pointsHomOfBaseChange_unitBialgHom_comp_counitBialgHom (φ : L →ₐ[E] B) :
    pointsHomOfBaseChange ((Bialgebra.unitBialgHom L (MonoidAlgebra L X)).comp
      (Bialgebra.counitBialgHom L (L ⊗[E] H))) φ = 1 := by
  refine MonoidHom.ext fun z ↦ ofConv_injective (AlgHom.ext fun h ↦ ?_)
  have hunit (a : L) : Bialgebra.unitBialgHom L (MonoidAlgebra L X) a = MonoidAlgebra.single 1 a :=
    (Bialgebra.unitBialgHom_apply a).trans (by simp [MonoidAlgebra.coe_algebraMap])
  have hone : z.ofConv (MonoidAlgebra.single 1 1) = 1 := by
    rw [← MonoidAlgebra.one_def, map_one]
  rw [pointsHomOfBaseChange_apply, BialgHom.comp_apply, hunit]
  simp [hone, Algebra.smul_def]

/-- **The action on weight vectors.** For a representation `V` of `G` and a vector `v` of weight `x`
in `L ⊗[E] V` for `ν`, the value at `z` acts on the image of `v` in `B ⊗[E] V` by the scalar
`z(x)`. -/
theorem endOfPoint_pointsHomOfBaseChange_rTensor {V : Type*} [AddCommMonoid V] [Module E V]
    [Comodule E H V] (φ : L →ₐ[E] B) (z : WithConv (MonoidAlgebra E X →ₐ[E] B)) {x : X}
    {v : L ⊗[E] V}
    (hv : letI := Comodule.baseChange (R := E) (H := H) (M := V) L
      v ∈ weightSpace (L ⊗[E] V) ν.toCoalgHom x) :
    Comodule.endOfPoint V (pointsHomOfBaseChange ν φ z).ofConv (φ.toLinearMap.rTensor V v) =
      z.ofConv (MonoidAlgebra.single x 1) • φ.toLinearMap.rTensor V v := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) L
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower E L B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  -- The structure map of the algebra structure given by `φ` is `φ`.
  have hφ : IsScalarTower.toAlgHom E L B = φ := AlgHom.ext fun _ ↦ rfl
  have hν : AlgHom.liftEquiv E L H B
      (pointsHomOfBaseChange ν (IsScalarTower.toAlgHom E L B) z).ofConv =
        (point (pointsMulEquiv (R := E) z)).comp (ν : L ⊗[E] H →ₐ[L] MonoidAlgebra L X) := by
    rw [← AlgHom.baseChangePointsMulEquiv_apply_ofConv, pointsHomOfBaseChange_toAlgHom,
      MulEquiv.apply_symm_apply, pointsMulEquiv_symm_apply, BialgHom.mapDomain_apply, ofConv_toConv,
      ofConv_toConv]
  -- Compare the actions on `B ⊗[E] V` and on `B ⊗[L] (L ⊗[E] V)`.
  rw [← hφ, ← Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff, hν,
    endOfPoint_tmul_of_mem_weightSpace _ ν _ _ hv]
  simp

section Conjugation

variable {H : Type*} [CommSemiring H] [HopfAlgebra E H] (ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X)

/-- **Conjugation**: for `g ∈ G(L)`, the homomorphism on points given by `g ν g⁻¹` is the conjugate
by the image of `g` in `G(B)` of the homomorphism given by `ν`. -/
theorem pointsHomOfBaseChange_comp_pointConjugationBialgEquiv (g : WithConv (H →ₐ[E] L))
    (φ : L →ₐ[E] B) (z : WithConv (MonoidAlgebra E X →ₐ[E] B)) :
    pointsHomOfBaseChange (ν.comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := L) g)).toBialgHom) φ z =
      AlgHom.mapValue φ g * pointsHomOfBaseChange ν φ z * (AlgHom.mapValue φ g)⁻¹ := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower E L B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  -- The structure map of the algebra structure given by `φ` is `φ`.
  have hφ : IsScalarTower.toAlgHom E L B = φ := AlgHom.ext fun _ ↦ rfl
  have hg : AlgHom.mapValue (Algebra.ofId L B) (AlgHom.baseChangePointsMulEquiv (K := L) g) =
      AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue φ g) :=
    AlgHom.mapValue_baseChangePointsMulEquiv _ g
  -- Both homomorphisms are maps on points over `L`, where conjugation is known.
  have hpts (ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X) :=
    hφ ▸ pointsHomOfBaseChange_toAlgHom (B := B) ν z
  rw [hpts, hpts, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv, hg]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]

end Conjugation

end TauCeti.DiagonalizableGroup
