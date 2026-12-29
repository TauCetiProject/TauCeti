/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
import TauCeti.Algebra.Polynomial.Laurent.Smooth
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The exact sequence `1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1`

Over every commutative ring `R`, the multiplier `ν : GSp₂ₘ → 𝔾_m` of the symplectic similitude
group scheme is faithfully flat, and its scheme-theoretic kernel is `Sp₂ₘ`, so that

```text
1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1
```

is a short exact sequence of affine groups over `R`
(`TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`). The kernel is identified in
general for the similitudes of any constant form
(`TauCeti.ConstantFormSimilitude.multiplierKernelCoordinateIso`); this file proves that `ν` is a
quotient map.

The multiplier has a section on points, `r ↦ (μ(r), r)` for the Siegel cocharacter `μ`
(`TauCeti.SymplecticSimilitude.siegelCocharacterPoints`). Hence `(h, r) ↦ (r, h μ(r)⁻¹)` is an
isomorphism of `R`-schemes `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` over `𝔾_m`, with inverse `(r, g) ↦ (g μ(r), r)`.
It is not a homomorphism of groups. On coordinate rings it is an `R`-algebra isomorphism

```text
R[T, T⁻¹] ⊗[R] O(Sp₂ₘ) ≃ O(GSp₂ₘ)
```

restricting to the multiplier coordinate morphism on the first factor
(`TauCeti.SymplecticSimilitude.tensorCoordinateAlgEquiv`). Since `O(Sp₂ₘ)` is faithfully flat
over `R` (`TauCeti.Symplectic.instFaithfullyFlatCoordinateHopfAlgebra`), base change makes
`R[T, T⁻¹] ⊗[R] O(Sp₂ₘ)` faithfully flat over `R[T, T⁻¹]`, and so `ν` is faithfully flat.

## Main declarations

* `TauCeti.SymplecticSimilitude.tensorCoordinateAlgEquiv`: `R[T, T⁻¹] ⊗[R] O(Sp₂ₘ) ≃ O(GSp₂ₘ)`,
  with its inverse computed on points by `pointsMulEquiv_comp_tensorCoordinateAlgEquiv_symm`.
* `TauCeti.SymplecticSimilitude.symplecticPartAlgHom`: the coordinate morphism of the morphism of
  schemes `GSp₂ₘ → Sp₂ₘ`, `(h, r) ↦ h μ(r)⁻¹`, computed on points by
  `coe_pointsMulEquiv_comp_symplecticPartAlgHom`. It is the `Sp₂ₘ` component of the isomorphism
  (`tensorCoordinateAlgEquiv_comp_includeRight`), and a retraction of the inclusion of `Sp₂ₘ`
  (`kernelInclusionCoordinateMap_comp_symplecticPartAlgHom`).
* `TauCeti.SymplecticSimilitude.instSmoothCoordinateHopfAlgebra`: `GSp₂ₘ` is smooth over `R`.
* `TauCeti.SymplecticSimilitude.faithfullyFlat_multiplierCoordinateMap`: `ν` is faithfully flat.
* `TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`: the exact sequence
  `1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1`.
* `TauCeti.SymplecticSimilitude.coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap`: on
  points the inclusion of `Sp₂ₘ` is `h ↦ (h, 1)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c for exact sequences of algebraic groups.
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open scoped LaurentPolynomial
open TauCeti.ConstantFormSimilitude (multiplierCoordinateMap kernelInclusionCoordinateMap)
open TauCeti.GSp (siegelCocharacterFin map_siegelCocharacterFin)

namespace TauCeti.SymplecticSimilitude

universe u

/-! ### The coordinate ring of `GSp₂ₘ` as a tensor product -/

section Coordinate

variable (R : Type u) [CommRing R] (m : ℕ)

variable {R m} in
/-- `(h, r) ↦ h μ(r)⁻¹` sends `GSp₂ₘ(A)` to `Sp₂ₘ(A)`. -/
private theorem fst_mul_siegelCocharacter_inv_mem {A : Type*} [CommRing A] [Algebra R A]
    (p : pointsSubgroup R m A) :
    (p : GL (Fin (m + m)) A × Aˣ).1 * siegelCocharacterFin m (p : GL (Fin (m + m)) A × Aˣ).2⁻¹ ∈
      GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A := by
  -- `p (μ(r), r)⁻¹` is a similitude with multiplier `1`, whose matrix is `h μ(r)⁻¹`.
  have hq := (p * (siegelCocharacterPoints R m A (p : GL (Fin (m + m)) A × Aˣ).2)⁻¹).property
  have hcoe : ((p * (siegelCocharacterPoints R m A (p : GL (Fin (m + m)) A × Aˣ).2)⁻¹ :
      pointsSubgroup R m A) : GL (Fin (m + m)) A × Aˣ) =
      ((p : GL (Fin (m + m)) A × Aˣ).1 * siegelCocharacterFin m (p : GL (Fin (m + m)) A × Aˣ).2⁻¹,
        1) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_siegelCocharacterPoints, Prod.inv_mk, ← map_inv]
    exact Prod.ext rfl (mul_inv_cancel _)
  rw [hcoe, ConstantFormSimilitude.mk_one_mem_pointsSubgroup_iff] at hq
  rwa [ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal]

variable {R m} in
/-- `(g, r) ↦ (g μ(r), r)` sends `Sp₂ₘ(A) × Aˣ` to `GSp₂ₘ(A)`. -/
private theorem mul_siegelCocharacter_mem {A : Type*} [CommRing A] [Algebra R A]
    {g : GL (Fin (m + m)) A}
    (hg : g ∈ GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A)
    (r : Aˣ) : (g * siegelCocharacterFin m r, r) ∈ pointsSubgroup R m A := by
  rw [ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal,
    ← ConstantFormSimilitude.mk_one_mem_pointsSubgroup_iff (R := R)] at hg
  have h := (pointsSubgroup R m A).mul_mem hg (siegelCocharacterPoints R m A r).property
  rwa [coe_siegelCocharacterPoints, Prod.mk_mul_mk, one_mul] at h

/-- The universal point of `GSp₂ₘ`: the similitude `(h, r)` with values in `O(GSp₂ₘ)` given by the
identity of `O(GSp₂ₘ)`. -/
private noncomputable abbrev universalPoint :
    pointsSubgroup R m (coordinateHopfAlgebra R m) :=
  pointsMulEquiv R m (coordinateHopfAlgebra R m) (toConv (AlgHom.id R (coordinateHopfAlgebra R m)))

/-- The coordinate morphism of the morphism of schemes `GSp₂ₘ → Sp₂ₘ`, `(h, r) ↦ h μ(r)⁻¹`. It is
not a homomorphism of groups. -/
noncomputable def symplecticPartAlgHom :
    Symplectic.coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m :=
  ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
      (CommAlgCat.of R (coordinateHopfAlgebra R m))).symm
    ⟨_, fst_mul_siegelCocharacter_inv_mem (universalPoint R m)⟩).ofConv

variable {R m} in
/-- **On points, the `Sp₂ₘ` component of `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` is `(h, r) ↦ h μ(r)⁻¹`**, for value
algebras in any universe. -/
-- Simplify before `HopfAlgebra.points` is unfolded in the type of `Symplectic.pointsMulEquiv`.
@[simp↓]
theorem coe_pointsMulEquiv_comp_symplecticPartAlgHom {A : Type*} [CommRing A] [Algebra R A]
    (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (Symplectic.pointsMulEquiv R m (A := A) (toConv (f.comp (symplecticPartAlgHom R m))) :
        GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacterFin m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  -- Both sides are the images under `f` of their values at the universal point.
  have h : (Symplectic.pointsMulEquiv R m (A := coordinateHopfAlgebra R m)
      (toConv (symplecticPartAlgHom R m)) : GL (Fin (m + m)) (coordinateHopfAlgebra R m)) =
        (universalPoint R m).val.1 * siegelCocharacterFin m (universalPoint R m).val.2⁻¹ := by
    rw [← Symplectic.pointsMulEquiv_coe, ← GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply,
      symplecticPartAlgHom, toConv_ofConv, MulEquiv.apply_symm_apply]
  have hs := congrArg Subtype.val
    (Symplectic.pointsMulEquiv_mapValue (R := R) (m := m) (A := coordinateHopfAlgebra R m) (B := A)
      f (toConv (symplecticPartAlgHom R m)))
  have hf := ConstantFormSimilitude.pointsMulEquiv_comp R (m + m) (JFin m R) f (AlgHom.id R _)
  rw [AlgHom.comp_id] at hf
  rw [AlgHom.mapValue_apply, ofConv_toConv] at hs
  rw [hs, GLSymplecticFin.coe_map, h, hf]
  simp [map_siegelCocharacterFin]

/-- `coe_pointsMulEquiv_comp_symplecticPartAlgHom`, for the matrix of a point of the closed subgroup
`Sp₂ₘ` of `GL₂ₘ`. -/
private theorem hopfIdealPointsSubgroupMulEquiv_comp_symplecticPartAlgHom {A : Type*} [CommRing A]
    [Algebra R A] (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv (f.comp (symplecticPartAlgHom R m))) : GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacterFin m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  rw [← coe_pointsMulEquiv_comp_symplecticPartAlgHom, ← Symplectic.pointsMulEquiv_coe,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]

/-- The universal unit of `R[T, T⁻¹] ⊗[R] O(Sp₂ₘ)`, the image of `T`. -/
private noncomputable abbrev tensorUnit :
    (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)ˣ :=
  laurentEvalEquiv.symm (Algebra.TensorProduct.includeLeft (S := R))

/-- The coordinate morphism of `𝔾_m × Sp₂ₘ → GSp₂ₘ`, `(r, g) ↦ (g μ(r), r)`. -/
private noncomputable def fromTensor :
    coordinateHopfAlgebra R m →ₐ[R] R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m :=
  ((pointsMulEquiv R m (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)).symm
    ⟨_, mul_siegelCocharacter_mem
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
      (CommAlgCat.of R (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m))
      (toConv Algebra.TensorProduct.includeRight)).property
    (tensorUnit R m)⟩).ofConv

/-- The coordinate morphism of `GSp₂ₘ → 𝔾_m × Sp₂ₘ`, `(h, r) ↦ (r, h μ(r)⁻¹)`. -/
private noncomputable def toTensor :
    R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m :=
  Algebra.TensorProduct.productMap
    (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom
    (symplecticPartAlgHom R m)

/-- On points, `fromTensor` is `(r, g) ↦ (g μ(r), r)`. -/
private theorem pointsMulEquiv_comp_fromTensor {A : Type u} [CommRing A] [Algebra R A]
    (f : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m A (toConv (f.comp (fromTensor R m))) : GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
          (CommAlgCat.of R A) (toConv (f.comp Algebra.TensorProduct.includeRight)) *
        siegelCocharacterFin m (laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)),
        laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)) := by
  rw [ConstantFormSimilitude.pointsMulEquiv_comp, fromTensor, toConv_ofConv,
    MulEquiv.apply_symm_apply, GeneralLinear.hopfIdealPointsSubgroupMulEquiv_comp,
    laurentEvalEquiv_symm_comp]
  simp only [Prod.map_apply, map_mul, map_siegelCocharacterFin, AlgHom.toRingHom_toMonoidHom]

/-- The multiplier coordinate morphism, read as a unit of `O(GSp₂ₘ)`, is the multiplier of the
universal point. -/
private theorem laurentEvalEquiv_symm_multiplierCoordinateMap :
    laurentEvalEquiv.symm (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom =
      (universalPoint R m : GL (Fin (m + m)) (coordinateHopfAlgebra R m) ×
        (coordinateHopfAlgebra R m)ˣ).2 := by
  have h := multiplierPoints_pointsMulEquiv (toConv (AlgHom.id R (coordinateHopfAlgebra R m)))
  rw [multiplierPoints_apply, ofConv_toConv, AlgHom.id_apply] at h
  ext
  rw [laurentEvalEquiv_symm_apply, BialgHom.coe_toAlgHom, ← h]

/-- `GSp₂ₘ → 𝔾_m × Sp₂ₘ → GSp₂ₘ` is the identity. -/
private theorem toTensor_comp_fromTensor :
    (toTensor R m).comp (fromTensor R m) = AlgHom.id R _ := by
  apply ConstantFormSimilitude.coordinateHopfAlgebra_algHom_ext
  rw [pointsMulEquiv_comp_fromTensor, toTensor, Algebra.TensorProduct.productMap_right,
    Algebra.TensorProduct.productMap_left, ← AlgHom.id_comp (symplecticPartAlgHom R m),
    hopfIdealPointsSubgroupMulEquiv_comp_symplecticPartAlgHom,
    laurentEvalEquiv_symm_multiplierCoordinateMap, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    mul_one]

/-- `𝔾_m × Sp₂ₘ → GSp₂ₘ → 𝔾_m × Sp₂ₘ` is the identity. -/
private theorem fromTensor_comp_toTensor :
    (fromTensor R m).comp (toTensor R m) = AlgHom.id R _ := by
  have hL : ((fromTensor R m).comp (toTensor R m)).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft := by
    apply LaurentPolynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toTensor, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.productMap_left_apply, BialgHom.coe_toAlgHom,
      ← ofConv_toConv (fromTensor R m), ← multiplierPoints_pointsMulEquiv, multiplierPoints_apply,
      fromTensor, toConv_ofConv, MulEquiv.apply_symm_apply]
    simp
  have hR : ((fromTensor R m).comp (toTensor R m)).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
    apply GeneralLinear.quotient_algHom_ext
    rw [AlgHom.comp_assoc, toTensor, Algebra.TensorProduct.productMap_right,
      hopfIdealPointsSubgroupMulEquiv_comp_symplecticPartAlgHom, fromTensor, toConv_ofConv,
      MulEquiv.apply_symm_apply, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  -- `Algebra.TensorProduct.ext` states its second hypothesis after `AlgHom.restrictScalars R`,
  -- which does not change the underlying function, so `hR` is used pointwise.
  refine Algebra.TensorProduct.ext hL (AlgHom.ext fun x ↦ ?_)
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply] using
    DFunLike.congr_fun hR x

/-- **The coordinate ring of `GSp₂ₘ` is `R[T, T⁻¹] ⊗[R] O(Sp₂ₘ)`**: the coordinate isomorphism of
the isomorphism of `R`-schemes `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ`, `(h, r) ↦ (r, h μ(r)⁻¹)`, whose inverse is
`(r, g) ↦ (g μ(r), r)`. It is not an isomorphism of groups. On the first factor it is the
multiplier coordinate morphism (`tensorCoordinateAlgEquiv_comp_includeLeft`). -/
noncomputable def tensorCoordinateAlgEquiv :
    R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m ≃ₐ[R] coordinateHopfAlgebra R m :=
  AlgEquiv.ofAlgHom (toTensor R m) (fromTensor R m) (toTensor_comp_fromTensor R m)
    (fromTensor_comp_toTensor R m)

/-- On the Laurent factor, `tensorCoordinateAlgEquiv` is the multiplier coordinate morphism: the
isomorphism `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` lies over `𝔾_m`. -/
@[simp]
theorem tensorCoordinateAlgEquiv_comp_includeLeft :
    (tensorCoordinateAlgEquiv R m).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      ((multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom :
        R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R m) := by
  rw [tensorCoordinateAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, toTensor,
    Algebra.TensorProduct.productMap_left]

/-- On the `Sp₂ₘ` factor, `tensorCoordinateAlgEquiv` is the coordinate morphism of
`(h, r) ↦ h μ(r)⁻¹`. -/
@[simp]
theorem tensorCoordinateAlgEquiv_comp_includeRight :
    (tensorCoordinateAlgEquiv R m).toAlgHom.comp Algebra.TensorProduct.includeRight =
      symplecticPartAlgHom R m := by
  rw [tensorCoordinateAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, toTensor,
    Algebra.TensorProduct.productMap_right]

/-- **On points, the inverse of `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` is `(r, g) ↦ (g μ(r), r)`**, for `r` the unit
given by the Laurent factor and `g` the symplectic matrix given by the `Sp₂ₘ` factor. -/
theorem pointsMulEquiv_comp_tensorCoordinateAlgEquiv_symm {A : Type u} [CommRing A] [Algebra R A]
    (f : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m A (toConv (f.comp (tensorCoordinateAlgEquiv R m).symm.toAlgHom)) :
        GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
          (CommAlgCat.of R A) (toConv (f.comp Algebra.TensorProduct.includeRight)) *
        siegelCocharacterFin m (laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)),
        laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)) := by
  rw [tensorCoordinateAlgEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.toAlgHom_ofAlgHom]
  exact pointsMulEquiv_comp_fromTensor R m f

/-- `GSp₂ₘ` is smooth over every commutative ring, since it is `𝔾_m × Sp₂ₘ` as a scheme. -/
instance instSmoothCoordinateHopfAlgebra : Algebra.Smooth R (coordinateHopfAlgebra R m) :=
  have : Algebra.Smooth R (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m) :=
    .comp R R[T;T⁻¹] _
  .of_equiv (tensorCoordinateAlgEquiv R m)

/-- **The multiplier `ν : GSp₂ₘ → 𝔾_m` is faithfully flat**, over every commutative ring. -/
theorem faithfullyFlat_multiplierCoordinateMap :
    (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hL : (algebraMap R[T;T⁻¹]
      (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have hν :
      (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom.toRingHom =
      (tensorCoordinateAlgEquiv R m).toAlgHom.toRingHom.comp
        (algebraMap R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)) := by
    rw [← tensorCoordinateAlgEquiv_comp_includeLeft]
    exact RingHom.ext fun x ↦ by simp [Algebra.TensorProduct.algebraMap_apply]
  rw [hν]
  exact hL.comp (RingHom.FaithfullyFlat.of_bijective (tensorCoordinateAlgEquiv R m).bijective)

/-- **The exact sequence `1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1`**: over every commutative ring, the
multiplier `ν : GSp₂ₘ → 𝔾_m` is faithfully flat and the inclusion `h ↦ (h, 1)` identifies `Sp₂ₘ`
with its scheme-theoretic kernel. -/
theorem isShortExact_multiplierCoordinateMap :
    CommHopfAlgCat.IsShortExact (multiplierCoordinateMap R (m + m) (JFin m R))
      (kernelInclusionCoordinateMap R (m + m) (JFin m R)) :=
  (ConstantFormSimilitude.isShortExact_multiplierCoordinateMap_iff R _ _).mpr
    (faithfullyFlat_multiplierCoordinateMap R m)

variable {R m} in
/-- **On points the inclusion `Sp₂ₘ → GSp₂ₘ` is `h ↦ (h, 1)`**, for the matrices of symplectic
points given by `TauCeti.Symplectic.pointsMulEquiv` and value algebras in any universe. -/
-- Simplify before `BialgHom.mapDomain` is unfolded.
@[simp↓]
theorem coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap {A : Type*} [CommRing A]
    [Algebra R A] (q : WithConv (Symplectic.coordinateHopfAlgebra R m →ₐ[R] A)) :
    (pointsMulEquiv R m A
        (BialgHom.mapDomain (kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom q) :
      GL (Fin (m + m)) A × Aˣ) =
      ((Symplectic.pointsMulEquiv R m (A := A) q : GL (Fin (m + m)) A), 1) := by
  rw [← Symplectic.pointsMulEquiv_coe, ← GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]
  exact ConstantFormSimilitude.coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap q

/-- **`(h, r) ↦ h μ(r)⁻¹` is a retraction of the inclusion `Sp₂ₘ → GSp₂ₘ`**: the inclusion followed
by it is the identity of `Sp₂ₘ`. -/
@[simp]
theorem kernelInclusionCoordinateMap_comp_symplecticPartAlgHom :
    ((kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom :
        coordinateHopfAlgebra R m →ₐ[R] Symplectic.coordinateHopfAlgebra R m).comp
          (symplecticPartAlgHom R m) = AlgHom.id R _ := by
  apply toConv_injective
  apply (Symplectic.pointsMulEquiv R m (A := Symplectic.coordinateHopfAlgebra R m)).injective
  apply Subtype.ext
  have h := coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap (R := R) (m := m)
    (toConv (AlgHom.id R (Symplectic.coordinateHopfAlgebra R m)))
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] at h
  rw [coe_pointsMulEquiv_comp_symplecticPartAlgHom, h, inv_one, map_one, mul_one]

end Coordinate

end TauCeti.SymplecticSimilitude
