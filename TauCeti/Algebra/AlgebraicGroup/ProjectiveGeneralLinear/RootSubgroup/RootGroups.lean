/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.InnerAut

/-!
# The root groups of `PGL_{r+1}`

Conjugation by the elementary matrices `1 + a E_ij` gives homomorphisms `x_ij : 𝔾ₐ → PGL_{r+1}`.
This file shows that they form a system of root groups
(`TauCeti.SplitMaximalTorus.RootGroups`) for the diagonal torus of `PGL_{r+1}` and its root datum
`TauCeti.ProjectiveGeneralLinear.diagonalRootDatum`, over every commutative ring.

The relations are the images of those of `GL_{r+1}` under the projection
`GL_{r+1} → PGL_{r+1}`. The torus of `PGL_{r+1}` has coordinates normalized by the last diagonal
entry, so the main point is to compare cocharacters: the projection takes the cocharacter
`c ↦ diag(c ^ y₀, …, c ^ y_r)` of `GL_{r+1}` to the cocharacter of the projective torus with
exponents `y_i - y_r`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.rootGroups`: the system of root groups of `PGL_{r+1}`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm`: the
  cocharacters of the projective torus as images of diagonal cocharacters of `GL_{r+1}`.
* `TauCeti.ProjectiveGeneralLinear.corootPoints_splitMaximalTorus`: the coroots of `PGL_{r+1}` on
  points.
* `TauCeti.ProjectiveGeneralLinear.hasConjugationWeight_rootSubgroupCoordinateMap`: the torus acts
  on `x_ij` through the root `ε_i - ε_j`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3.
* The construction follows that for `GL_n` in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups`.
-/

public section

open WithConv TauCeti.AdditiveGroup
open scoped TensorProduct

universe u v

namespace TauCeti.ProjectiveGeneralLinear

noncomputable section

variable {R : Type u} [CommRing R] {r : ℕ}

/-- On points, `GL_n → PGL_n` sends an invertible matrix to conjugation by it. This is
`pointsMulEquiv_conjugationMap`, stated with `BialgHom.mapDomain`. -/
private theorem pointsMulEquiv_mapDomain_conjugationMap {n : ℕ} {A : Type v} [CommRing A]
    [Algebra R A] (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] A)) :
    pointsMulEquiv n R (CommAlgCat.of R A) ((conjugationMap n R).hom.mapDomain g) =
      Matrix.GeneralLinearGroup.innerAut (GeneralLinear.pointsMulEquiv n g) := by
  rw [BialgHom.mapDomain_apply]
  exact pointsMulEquiv_conjugationMap n R (CommAlgCat.of R A) g

/-- **The cocharacters of the diagonal torus of `PGL_{r+1}`.** The projection
`GL_{r+1} → PGL_{r+1}` takes the cocharacter `c ↦ diag(c ^ y₀, …, c ^ y_r)` to the cocharacter of
the projective diagonal torus with exponents `y_i - y_r`. -/
theorem cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm (y : Fin (r + 1) → ℤ) :
    (diagonalTorusCoordinateMap r R).hom.cocharacter (SplitTorus.cocharEquiv.symm fun k ↦
        y k.down.castSucc - y (Fin.last r)) =
      (GeneralLinear.weightCocharacter (R := R) y).comp (conjugationMap (r + 1) R).hom := by
  -- Compare the generic points of the two cocharacters.
  suffices h : Cocharacter.genericPoint R ((diagonalTorusCoordinateMap r R).hom.cocharacter _) =
      Cocharacter.genericPoint R
        ((GeneralLinear.weightCocharacter (R := R) y).comp (conjugationMap (r + 1) R).hom) by
    rw [BialgHom.genericPoint_self, BialgHom.genericPoint_self] at h
    exact BialgHom.ext fun x ↦ DFunLike.congr_fun (toConv_injective h) x
  rw [Cocharacter.genericPoint_eq_pointsHom, Cocharacter.genericPoint_eq_pointsHom]
  apply (pointsMulEquiv (r + 1) R (CommAlgCat.of R (LaurentPolynomial R))).injective
  set T := LaurentPolynomial.genericUnit R
  rw [BialgHom.pointsHom_cocharacter, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← Cocharacter.pointsHom_apply, pointsMulEquiv_mapDomain_conjugationMap,
    GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter,
    Matrix.GeneralLinearGroup.innerAut_diagGL_normalize]
  refine (pointsMulEquiv_mapPointsFunctor_diagonalTorusCoordinateMap r R _ _).trans ?_
  congr 3
  funext k
  congr 1
  funext i
  rw [SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
    DiagonalizableGroup.pairing_def, ← SplitTorus.cocharEquiv_apply, Equiv.apply_symm_apply,
    GeneralLinear.weightDiagonalUnits_apply, GeneralLinear.weightDiagonalUnits_apply, zpow_sub,
    div_eq_mul_inv]

/-- **The coroots of `PGL_{r+1}` on points**: the coroot of `ε_i - ε_j` sends `c` to the class of
the diagonal matrix with `c` at `i`, `c⁻¹` at `j` and `1` elsewhere. -/
theorem corootPoints_splitMaximalTorus {A : Type v} [CommRing A] [Algebra R A]
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) (c : Aˣ) :
    (splitMaximalTorus r R).corootPoints (diagonalRootDatum.{u} r) p c =
      (conjugationMap (r + 1) R).hom.mapDomain (GeneralLinear.diagonalPoint fun k ↦
        c ^ ((if k = p.val.1 then 1 else 0) - if k = p.val.2 then 1 else 0 : ℤ)) := by
  have h : (diagonalRootDatum.{u} r).toLinearMap.coweightCocharacter
      ((diagonalRootDatum.{u} r).coroot p) = SplitTorus.cocharEquiv.symm fun k ↦
        (fun k ↦ (if k = p.val.1 then 1 else 0) - if k = p.val.2 then 1 else 0 : Fin (r + 1) → ℤ)
          k.down.castSucc -
        (fun k ↦ (if k = p.val.1 then 1 else 0) - if k = p.val.2 then 1 else 0 : Fin (r + 1) → ℤ)
          (Fin.last r) := by
    rw [Equiv.eq_symm_apply, diagonalRootDatum_toLinearMap,
      SplitTorus.cocharEquiv_coweightCocharacter_dotPairing]
    ext k
    simp only [diagonalRootDatum_coroot_apply, eq_comm]
  rw [SplitMaximalTorus.corootPoints_def, SplitMaximalTorus.cocharacter_def,
    splitMaximalTorus_coordinateMap, h, cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm
      fun k ↦ (if k = p.val.1 then 1 else 0) - if k = p.val.2 then 1 else 0,
    Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← Cocharacter.pointsHom_apply]
  congr 1
  apply (GeneralLinear.pointsMulEquiv (r + 1)).injective
  rw [GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter,
    GeneralLinear.pointsMulEquiv_diagonalPoint]
  exact congrArg _ (funext fun k ↦ GeneralLinear.weightDiagonalUnits_apply _ c k)

/-- **The diagonal torus of `PGL_{r+1}` normalizes the root subgroup `x_ij` through the root
`ε_i - ε_j`.** -/
theorem hasConjugationWeight_rootSubgroupCoordinateMap
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    BialgHom.HasConjugationWeight (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (rootSubgroupCoordinateMap (R := R) p.property).hom (diagonalTorusCoordinateMap r R).hom
      (.ofAdd ((diagonalRootDatum.{u} r).root p)) := by
  rw [BialgHom.hasConjugationWeight_iff]
  set S := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) ⊗[R] SymmetricAlgebra R R
  have hx (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] S)) :
      rootSubgroupPoints (CommAlgCat.of R S) p.property f =
        (rootSubgroupCoordinateMap (R := R) p.property).hom.mapDomain f := by
    rw [← mapPointsFunctor_rootSubgroupCoordinateMap_app, BialgHom.mapDomain_apply]
    exact CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ (CommAlgCat.of R S) f
  have h := diagonalTorus_mul_rootSubgroupPoints_mul_inv_eq_root (CommAlgCat.of R S) p
    (toConv Algebra.TensorProduct.includeLeft) (toConv Algebra.TensorProduct.includeRight)
  rw [mul_inv_eq_iff_eq_mul, hx, hx] at h
  refine h.trans ?_
  congr 5
  have hc := DiagonalizableGroup.charOfPoint_apply_coe (Algebra.TensorProduct.includeLeft :
    MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] S)
    (.ofAdd ((diagonalRootDatum.{u} r).root p))
  rw [toAdd_gaPointsMulEquiv, Units.smul_def, smul_eq_mul]
  refine (congrArg (· * _) hc).trans ?_
  rw [ofConv_toConv, Algebra.TensorProduct.includeLeft_apply]
  refine (congrArg (_ * ·) (Algebra.TensorProduct.includeRight_apply _)).trans ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The tangent vector of a diagonal matrix unit is in the image of the differential of the diagonal
torus. -/
private theorem tangentOfMatrix_single_self_mem_range_dualCotangentMap (i : Fin (r + 1)) :
    (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
        (tangentOfMatrix (r + 1) (Matrix.single i i 1)) ∈
      LinearMap.range (Derivation.dualCotangentMap (diagonalTorusCoordinateMap r R).hom) := by
  -- It is the image of the tangent vector `1` of `𝔾ₘ` under the cocharacter with weight `1` at `i`.
  have h := cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm (R := R) (Pi.single i 1)
  set ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ :=
    SplitTorus.cocharEquiv.symm _
  rw [← BialgHom.cocharacter_id_comp] at h
  set d := (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1
  have hd : GeneralLinear.tangentMatrix (r + 1) (derivationComp (B := R)
      (GeneralLinear.weightCocharacter (R := R) (Pi.single i 1)) d) = Matrix.single i i 1 := by
    rw [GeneralLinear.tangentMatrix_derivationComp_weightCocharacter, LinearEquiv.apply_symm_apply,
      ← Matrix.diagonal_single]
    exact congrArg Matrix.diagonal (funext fun b ↦ by simp [Pi.single_apply])
  refine ⟨(Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
    (derivationComp (B := R) ((BialgHom.id R _).cocharacter ψ) d), ?_⟩
  rw [Derivation.dualCotangentMap_cotangentLinearEquiv_symm, ← LinearMap.comp_apply,
    ← derivationComp_comp, h, derivationComp_comp, LinearMap.comp_apply,
    ← tangentOfMatrix_tangentMatrix, hd]

/-- **The system of root groups of `PGL_{r+1}`** for its diagonal torus, over every commutative
ring: `x_ij(a)` is conjugation by `1 + a E_ij`. -/
def rootGroups (r : ℕ) (R : Type u) [CommRing R] :
    (splitMaximalTorus r R).RootGroups (diagonalRootDatum.{u} r) where
  rootHom p := rootSubgroupCoordinateMap p.property
  rootHom_surjective p := rootSubgroupCoordinateMap_surjective p.property
  hasConjugationWeight p := by
    rw [splitMaximalTorus_coordinateMap]
    exact hasConjugationWeight_rootSubgroupCoordinateMap p
  range_sup_iSup_range_eq_top := by
    rw [splitMaximalTorus_coordinateMap, eq_top_iff]
    intro x _
    obtain ⟨X, hX⟩ := tangentOfMatrix_surjective (r + 1) (Derivation.cotangentLinearEquiv x)
    rw [← LinearEquiv.symm_apply_eq] at hX
    rw [← hX, Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    have hs : Matrix.single i j (X i j) = X i j • Matrix.single i j 1 := by simp
    rw [hs, map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain rfl | hij := eq_or_ne i j
    · exact Submodule.mem_sup_left (tangentOfMatrix_single_self_mem_range_dualCotangentMap i)
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨(i, j), hij⟩ ?_)
    rw [← cotangentLinearEquiv_rootVector ⟨(i, j), hij⟩, LinearEquiv.symm_apply_apply]
    refine ⟨(Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
      ((gaTangentLinearEquiv (R := R) (B := R)).symm 1), ?_⟩
    rw [Derivation.dualCotangentMap_cotangentLinearEquiv_symm,
      cotangentLinearEquiv_symm_derivationComp_rootSubgroup ⟨(i, j), hij⟩,
      LinearEquiv.apply_symm_apply, one_smul]
  mapDomain_mul_opposite p A _ _ a b c hc := by
    have hroot {i j : Fin (r + 1)} (hij : i ≠ j) (x : A) :
        (rootSubgroupCoordinateMap (R := R) hij).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd x)) =
          (conjugationMap (r + 1) R).hom.mapDomain
            (GeneralLinear.rootSubgroupPoints hij (gaPointsMulEquiv.symm (.ofAdd x))) := by
      rw [rootSubgroupCoordinateMap_def, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
        MonoidHom.comp_apply, GeneralLinear.mapDomain_rootSubgroupCoordinateMap]
    have hp : (diagonalRootDatum.{u} r).reflectionPerm p p =
        ⟨(p.val.2, p.val.1), p.property.symm⟩ := by
      ext <;> simp
    rw [hp, hroot, hroot, hroot, hroot, corootPoints_splitMaximalTorus, ← map_mul, ← map_mul,
      ← map_mul, GeneralLinear.rootSubgroupPoints_mul_opposite p.property a b c hc]
    simp only [GeneralLinear.diagonalCoroot_apply, ULift.up_inj]

variable (r R) in
/-- The root group of `PGL_{r+1}` for the root `ε_i - ε_j` is conjugation by `1 + a E_ij`. -/
@[simp]
theorem rootGroups_rootHom (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    (rootGroups r R).rootHom p = rootSubgroupCoordinateMap p.property :=
  (rfl)

end

end TauCeti.ProjectiveGeneralLinear
