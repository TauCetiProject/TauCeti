/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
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

The multiplier has a section: the Siegel cocharacter `μ(r) = diag(1, …, 1, r, …, r)`
(`TauCeti.GSp.siegelCocharacter`, read in `Fin (m + m)` coordinates as
`TauCeti.SymplecticSimilitude.siegelCocharacter`), with `m` entries `1` followed by `m` entries
`r`, satisfies `μ(r) Jₘ μ(r)ᵀ = r Jₘ`
(`TauCeti.SymplecticSimilitude.siegelCocharacter_mul_JFin_mul_transpose`), so `r ↦ (μ(r), r)`
splits `ν` on points (`TauCeti.SymplecticSimilitude.siegelCocharacterPoints`).
Hence `(h, r) ↦ (r, h μ(r)⁻¹)` is an isomorphism of `R`-schemes `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` over
`𝔾_m`, with inverse `(r, g) ↦ (g μ(r), r)`. It is not a homomorphism of groups. On coordinate
rings it is an `R`-algebra isomorphism

```text
R[T, T⁻¹] ⊗[R] O(Sp₂ₘ) ≃ O(GSp₂ₘ)
```

restricting to the multiplier coordinate morphism on the first factor
(`TauCeti.SymplecticSimilitude.tensorCoordinateAlgEquiv`). Since `O(Sp₂ₘ)` is smooth, hence flat,
over `R` and has the counit as a retraction, it is faithfully flat over `R`; base change makes
`R[T, T⁻¹] ⊗[R] O(Sp₂ₘ)` faithfully flat over `R[T, T⁻¹]`, and so `ν` is faithfully flat.

## Main declarations

* `TauCeti.SymplecticSimilitude.siegelCocharacter`: the Siegel cocharacter `r ↦ μ(r)` in
  `Fin (m + m)` coordinates.
* `TauCeti.SymplecticSimilitude.siegelCocharacterPoints`: the section `r ↦ (μ(r), r)` of the
  multiplier on points, with `multiplierPoints_siegelCocharacterPoints`.
* `TauCeti.SymplecticSimilitude.tensorCoordinateAlgEquiv`: `R[T, T⁻¹] ⊗[R] O(Sp₂ₘ) ≃ O(GSp₂ₘ)`.
* `TauCeti.SymplecticSimilitude.faithfullyFlat_multiplierCoordinateMap`: `ν` is faithfully flat.
* `TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`: the exact sequence
  `1 → Sp₂ₘ → GSp₂ₘ → 𝔾_m → 1`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c for exact sequences of algebraic groups.
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open scoped LaurentPolynomial
open TauCeti.ConstantFormSimilitude (multiplierCoordinateMap kernelInclusionCoordinateMap)

namespace TauCeti.SymplecticSimilitude

universe u

/-! ### The section of the multiplier -/

section Section

variable (m : ℕ) {A : Type*} [CommRing A]

/-- **The Siegel cocharacter in `Fin (m + m)` coordinates**: `TauCeti.GSp.siegelCocharacter`,
`c ↦ diag(1, c)` with blocks `1` and `c • 1`, reindexed along `finSumFinEquiv` as `TauCeti.JFin`
is. Its matrix is `diag(1, …, 1, c, …, c)`, with `m` entries `1` followed by `m` entries `c`. -/
def siegelCocharacter : Aˣ →* GL (Fin (m + m)) A :=
  (Equiv.reindexGL finSumFinEquiv A).toMonoidHom.comp
    ((GSp (Fin m) A).subtype.comp (GSp.siegelCocharacter (Fin m) A))

variable {m}

/-- The matrix of the Siegel cocharacter is the reindexed block matrix `diag(1, c • 1)`. -/
@[simp]
theorem coe_siegelCocharacter (c : Aˣ) :
    (siegelCocharacter m c : Matrix (Fin (m + m)) (Fin (m + m)) A) =
      (Matrix.fromBlocks 1 0 0 ((c : A) • 1)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
  simp only [siegelCocharacter, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    Subgroup.coe_subtype, Equiv.coe_reindexGL, GSp.coe_siegelCocharacter]

/-- **The Siegel cocharacter scales `Jₘ` by `c`**: `μ(c) Jₘ μ(c)ᵀ = c Jₘ`. -/
theorem siegelCocharacter_mul_JFin_mul_transpose (c : Aˣ) :
    (siegelCocharacter m c : Matrix (Fin (m + m)) (Fin (m + m)) A) * JFin m A *
        (siegelCocharacter m c : Matrix (Fin (m + m)) (Fin (m + m)) A)ᵀ = (c : A) • JFin m A := by
  rw [coe_siegelCocharacter, JFin_eq_submatrix, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_one_smul_one_mul_J_mul_transpose]
  -- `(c • X).submatrix e e` is `c • X.submatrix e e`.
  exact congrFun (congrFun (Matrix.submatrix_smul (c : A) (J (Fin m) A)) _) _

/-- The Siegel cocharacter commutes with ring homomorphisms. -/
@[simp]
theorem map_siegelCocharacter {B : Type*} [CommRing B] (φ : A →+* B) (c : Aˣ) :
    Matrix.GeneralLinearGroup.map φ (siegelCocharacter m c) =
      siegelCocharacter m (Units.map (φ : A →* B) c) := by
  ext i j
  have h := congrArg (fun M : GSp (Fin m) B ↦ ((M : GL (Fin m ⊕ Fin m) B) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) B) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    (GSp.map_siegelCocharacter (l := Fin m) φ c)
  simp only [GSp.coe_map, Matrix.GeneralLinearGroup.map_apply] at h
  simpa only [Matrix.GeneralLinearGroup.map_apply, siegelCocharacter, MonoidHom.coe_comp,
    Function.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Equiv.coe_reindexGL,
    Matrix.submatrix_apply] using h

end Section

section SectionPoints

variable (R : Type u) [CommRing R] (m : ℕ) (A : Type*) [CommRing A] [Algebra R A]

/-- **The section of the multiplier on points**: `c ↦ (μ(c), c)`, a homomorphism
`Aˣ → GSp₂ₘ(A)` for the Siegel cocharacter `μ`. -/
def siegelCocharacterPoints : Aˣ →* pointsSubgroup R m A :=
  ((MonoidHom.prod (siegelCocharacter m) (MonoidHom.id _)).codRestrict _ fun c ↦ by
    rw [mem_pointsSubgroup_iff]
    exact siegelCocharacter_mul_JFin_mul_transpose c)

variable {R m A}

/-- The similitude `siegelCocharacterPoints r` is `(μ(r), r)`. -/
@[simp]
theorem coe_siegelCocharacterPoints (r : Aˣ) :
    (siegelCocharacterPoints R m A r : GL (Fin (m + m)) A × Aˣ) = (siegelCocharacter m r, r) :=
  (rfl)

/-- **`siegelCocharacterPoints` splits the multiplier**: `ν(μ(r), r) = r`. -/
theorem multiplierPoints_siegelCocharacterPoints (r : Aˣ) :
    multiplierPoints R m A (siegelCocharacterPoints R m A r) = r := by
  rw [multiplierPoints_apply, coe_siegelCocharacterPoints]

end SectionPoints

/-! ### The coordinate ring of `GSp₂ₘ` as a tensor product -/

section Coordinate

variable (R : Type u) [CommRing R] (m : ℕ)

variable {R m} in
/-- The symplectic matrices, read in the matrix group cut out by the defining Hopf ideal of
`Sp₂ₘ`. -/
private theorem mem_hopfIdealPointsSubgroup_iff {A : Type*} [CommRing A] [Algebra R A]
    (g : GL (Fin (m + m)) A) :
    g ∈ GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A ↔
      g ∈ ConstantForm.pointsSubgroup ((JFin m R).map (algebraMap R A)) := by
  rw [ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal]

variable {R m} in
/-- `(h, r) ↦ h μ(r)⁻¹` sends `GSp₂ₘ(A)` to `Sp₂ₘ(A)`. -/
private theorem fst_mul_siegelCocharacter_inv_mem {A : Type*} [CommRing A] [Algebra R A]
    (p : pointsSubgroup R m A) :
    (p : GL (Fin (m + m)) A × Aˣ).1 * siegelCocharacter m (p : GL (Fin (m + m)) A × Aˣ).2⁻¹ ∈
      GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A := by
  -- `p (μ(r), r)⁻¹` is a similitude with multiplier `1`, whose matrix is `h μ(r)⁻¹`.
  have hq := (p * (siegelCocharacterPoints R m A (p : GL (Fin (m + m)) A × Aˣ).2)⁻¹).property
  have hcoe : ((p * (siegelCocharacterPoints R m A (p : GL (Fin (m + m)) A × Aˣ).2)⁻¹ :
      pointsSubgroup R m A) : GL (Fin (m + m)) A × Aˣ) =
      ((p : GL (Fin (m + m)) A × Aˣ).1 * siegelCocharacter m (p : GL (Fin (m + m)) A × Aˣ).2⁻¹,
        1) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_siegelCocharacterPoints, Prod.inv_mk, ← map_inv]
    exact Prod.ext rfl (mul_inv_cancel _)
  rw [hcoe, ConstantFormSimilitude.mk_one_mem_pointsSubgroup_iff] at hq
  rwa [mem_hopfIdealPointsSubgroup_iff]

variable {R m} in
/-- `(g, r) ↦ (g μ(r), r)` sends `Sp₂ₘ(A) × Aˣ` to `GSp₂ₘ(A)`. -/
private theorem mul_siegelCocharacter_mem {A : Type*} [CommRing A] [Algebra R A]
    {g : GL (Fin (m + m)) A}
    (hg : g ∈ GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A)
    (r : Aˣ) : (g * siegelCocharacter m r, r) ∈ pointsSubgroup R m A := by
  rw [mem_hopfIdealPointsSubgroup_iff,
    ← ConstantFormSimilitude.mk_one_mem_pointsSubgroup_iff (R := R)] at hg
  have h := (pointsSubgroup R m A).mul_mem hg (siegelCocharacterPoints R m A r).property
  rwa [coe_siegelCocharacterPoints, Prod.mk_mul_mk, one_mul] at h

/-- Points of `Sp₂ₘ` are determined by their matrices. -/
private theorem algHom_ext_symplectic {A : Type u} [CommRing A] [Algebra R A]
    {f g : Symplectic.coordinateHopfAlgebra R m →ₐ[R] A}
    (h : (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv f) : GL (Fin (m + m)) A) =
      GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv g)) : f = g :=
  toConv_injective ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv _ _ _).injective
    (Subtype.ext h))

/-- Points of `GSp₂ₘ` are determined by their similitudes. -/
private theorem algHom_ext_similitude {A : Type u} [CommRing A] [Algebra R A]
    {f g : coordinateHopfAlgebra R m →ₐ[R] A}
    (h : (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ) =
      pointsMulEquiv R m A (toConv g)) : f = g :=
  toConv_injective ((pointsMulEquiv R m A).injective (Subtype.ext h))

/-- The matrix of a point of `Sp₂ₘ`, mapped along an algebra homomorphism: the naturality
`GeneralLinear.hopfIdealPointsSubgroupMulEquiv_mapPoints`, read for algebra homomorphisms
`f : O(Sp₂ₘ) →ₐ[R] A` rather than for points. -/
private theorem hopfIdealPointsSubgroupMulEquiv_comp {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (f : Symplectic.coordinateHopfAlgebra R m →ₐ[R] A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R B) (toConv (φ.comp f)) : GL (Fin (m + m)) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B)
        (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
          (CommAlgCat.of R A) (toConv f)) := by
  have h := congrArg Subtype.val (GeneralLinear.hopfIdealPointsSubgroupMulEquiv_mapPoints (m + m)
    (Symplectic.definingHopfIdeal R m) (CommAlgCat.ofHom φ) (toConv f))
  rw [HopfAlgebra.mapPoints_apply, GeneralLinear.coe_mapHopfIdealPointsSubgroup] at h
  exact h

/-- The similitude of a point of `GSp₂ₘ`, mapped along an algebra homomorphism: the naturality
`TauCeti.SymplecticSimilitude.pointsMulEquiv_mapValue`, read for algebra homomorphisms
`f : O(GSp₂ₘ) →ₐ[R] A` rather than for points. -/
private theorem pointsMulEquiv_comp {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m B (toConv (φ.comp f)) : GL (Fin (m + m)) B × Bˣ) =
      Prod.map (Matrix.GeneralLinearGroup.map (φ : A →+* B)) (Units.map (φ : A →* B))
        (pointsMulEquiv R m A (toConv f)) := by
  rw [← ConstantFormSimilitude.coe_pointsSubgroupMap, ← pointsMulEquiv_mapValue,
    AlgHom.mapValue_apply]

/-- The universal point of `GSp₂ₘ`: the similitude `(h, r)` with values in `O(GSp₂ₘ)` given by the
identity of `O(GSp₂ₘ)`. -/
private noncomputable abbrev universalPoint :
    pointsSubgroup R m (coordinateHopfAlgebra R m) :=
  pointsMulEquiv R m (coordinateHopfAlgebra R m) (toConv (AlgHom.id R (coordinateHopfAlgebra R m)))

/-- The coordinate morphism of `GSp₂ₘ → Sp₂ₘ`, `(h, r) ↦ h μ(r)⁻¹`. -/
private noncomputable def toSymplectic :
    Symplectic.coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m :=
  ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
      (CommAlgCat.of R (coordinateHopfAlgebra R m))).symm
    ⟨_, fst_mul_siegelCocharacter_inv_mem (universalPoint R m)⟩).ofConv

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
    (toSymplectic R m)

/-- On points, `toSymplectic` is `(h, r) ↦ h μ(r)⁻¹`. -/
private theorem hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic {A : Type u} [CommRing A]
    [Algebra R A] (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv (f.comp (toSymplectic R m))) : GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacter m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  have hf := pointsMulEquiv_comp R m f (AlgHom.id R _)
  rw [AlgHom.comp_id] at hf
  rw [hopfIdealPointsSubgroupMulEquiv_comp, toSymplectic, toConv_ofConv, MulEquiv.apply_symm_apply,
    hf, map_mul, map_siegelCocharacter, Prod.map_fst, Prod.map_snd, map_inv]
  -- The sides differ only in how `f` is coerced to a monoid homomorphism, directly or through
  -- `A →+* B`; the two coercions agree by definition.
  rfl

/-- On points, `fromTensor` is `(r, g) ↦ (g μ(r), r)`. -/
private theorem pointsMulEquiv_comp_fromTensor {A : Type u} [CommRing A] [Algebra R A]
    (f : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m A (toConv (f.comp (fromTensor R m))) : GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
          (CommAlgCat.of R A) (toConv (f.comp Algebra.TensorProduct.includeRight)) *
        siegelCocharacter m (laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)),
        laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)) := by
  rw [pointsMulEquiv_comp, fromTensor, toConv_ofConv, MulEquiv.apply_symm_apply,
    hopfIdealPointsSubgroupMulEquiv_comp, laurentEvalEquiv_symm_comp]
  simp only [Prod.map_apply, map_mul, map_siegelCocharacter]
  -- As above, the sides differ only in the coercion of `f` to a monoid homomorphism.
  rfl

/-- The value of the multiplier coordinate at a point of `GSp₂ₘ` is its multiplier. -/
private theorem apply_multiplierCoordinateMap_T {A : Type u} [CommRing A] [Algebra R A]
    (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    f ((multiplierCoordinateMap R (m + m) (JFin m R)).hom
        (LaurentPolynomial.T 1)) =
      ((pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2 : A) := by
  rw [← multiplierPoints_apply, multiplierPoints_pointsMulEquiv, ofConv_toConv]

/-- `GSp₂ₘ → 𝔾_m × Sp₂ₘ → GSp₂ₘ` is the identity. -/
private theorem toTensor_comp_fromTensor :
    (toTensor R m).comp (fromTensor R m) = AlgHom.id R _ := by
  apply algHom_ext_similitude
  rw [pointsMulEquiv_comp_fromTensor, toTensor, Algebra.TensorProduct.productMap_right,
    Algebra.TensorProduct.productMap_left, ← AlgHom.id_comp (toSymplectic R m),
    hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic]
  have ht : laurentEvalEquiv.symm
      (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom =
        (universalPoint R m : GL (Fin (m + m)) (coordinateHopfAlgebra R m) ×
          (coordinateHopfAlgebra R m)ˣ).2 := by
    ext
    rw [laurentEvalEquiv_symm_apply, BialgHom.coe_toAlgHom, ← AlgHom.id_apply (R := R)
      ((multiplierCoordinateMap R (m + m) (JFin m R)).hom _),
      apply_multiplierCoordinateMap_T]
  rw [ht, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- `𝔾_m × Sp₂ₘ → GSp₂ₘ → 𝔾_m × Sp₂ₘ` is the identity. -/
private theorem fromTensor_comp_toTensor :
    (fromTensor R m).comp (toTensor R m) = AlgHom.id R _ := by
  have hL : ((fromTensor R m).comp (toTensor R m)).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft := by
    apply LaurentPolynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toTensor, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.productMap_left_apply, BialgHom.coe_toAlgHom,
      apply_multiplierCoordinateMap_T, fromTensor, toConv_ofConv, MulEquiv.apply_symm_apply]
    simp
  have hR : ((fromTensor R m).comp (toTensor R m)).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
    apply algHom_ext_symplectic
    rw [AlgHom.comp_assoc, toTensor, Algebra.TensorProduct.productMap_right,
      hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic, fromTensor, toConv_ofConv,
      MulEquiv.apply_symm_apply, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  exact Algebra.TensorProduct.ext hL (AlgHom.ext fun x ↦ DFunLike.congr_fun hR x)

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
        R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R m) :=
  Algebra.TensorProduct.productMap_left _ _

/-- **On points, the `Sp₂ₘ` component of `GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` is `(h, r) ↦ h μ(r)⁻¹`.** -/
theorem hopfIdealPointsSubgroupMulEquiv_comp_tensorCoordinateAlgEquiv_includeRight
    {A : Type u} [CommRing A] [Algebra R A] (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv ((f.comp (tensorCoordinateAlgEquiv R m).toAlgHom).comp
          Algebra.TensorProduct.includeRight)) : GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacter m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  rw [AlgHom.comp_assoc]
  -- `tensorCoordinateAlgEquiv` is by definition `toTensor`, whose restriction to `O(Sp₂ₘ)` is
  -- `toSymplectic`.
  exact (congrArg (fun φ ↦ (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m)
    (Symplectic.definingHopfIdeal R m) (CommAlgCat.of R A) (toConv (f.comp φ)) :
      GL (Fin (m + m)) A)) (Algebra.TensorProduct.productMap_right _ _)).trans
    (hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic R m f)

/-- **The multiplier `ν : GSp₂ₘ → 𝔾_m` is faithfully flat**, over every commutative ring. -/
theorem faithfullyFlat_multiplierCoordinateMap :
    (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  -- `O(Sp₂ₘ)` is smooth, hence flat, over `R`, and the counit is a retraction of `R → O(Sp₂ₘ)`.
  have hS : (algebraMap R (Symplectic.coordinateHopfAlgebra R m)).FaithfullyFlat := by
    refine RingHom.FaithfullyFlat.of_flat_of_comap_comp_surjective
      (g := (Bialgebra.counitAlgHom R (Symplectic.coordinateHopfAlgebra R m)).toRingHom)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) ?_
    have hid : (Bialgebra.counitAlgHom R (Symplectic.coordinateHopfAlgebra R m)).toRingHom.comp
        (algebraMap R (Symplectic.coordinateHopfAlgebra R m)) = RingHom.id R :=
      RingHom.ext fun x ↦ by simp
    rw [hid, PrimeSpectrum.comap_id]
    exact Function.surjective_id
  have := RingHom.faithfullyFlat_algebraMap_iff.mp hS
  have hL : (algebraMap R[T;T⁻¹]
      (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have hν :
      (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom.toRingHom =
      (tensorCoordinateAlgEquiv R m).toAlgHom.toRingHom.comp
        (algebraMap R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)) := by
    rw [← tensorCoordinateAlgEquiv_comp_includeLeft]
    -- `Algebra.TensorProduct.includeLeft` is by definition `algebraMap` as a ring homomorphism.
    rfl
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

end Coordinate

end TauCeti.SymplecticSimilitude
