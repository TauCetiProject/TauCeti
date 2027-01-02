/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups

/-!
# The root groups of `PGL_{r+1}`

Conjugation by the elementary matrices `1 + a E_ij` gives homomorphisms `x_ij : 𝔾ₐ → PGL_{r+1}`.
This file shows that they form a system of root groups
(`TauCeti.SplitMaximalTorus.RootGroups`) for the diagonal torus of `PGL_{r+1}` and its root datum
`TauCeti.ProjectiveGeneralLinear.diagonalRootDatum`, over every commutative ring.

The relations are the images of those of `GL_{r+1}` under the projection
`GL_{r+1} → PGL_{r+1}`, with the coroots compared in
`TauCeti.ProjectiveGeneralLinear.corootPoints_splitMaximalTorus`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.rootGroups`: the system of root groups of `PGL_{r+1}`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.rootGroups_rootPoints`: the root groups on points.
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

/-- **The diagonal torus of `PGL_{r+1}` normalizes the root subgroup `x_ij` through the root
`ε_i - ε_j`.** -/
theorem hasConjugationWeight_rootSubgroupCoordinateMap
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    BialgHom.HasConjugationWeight (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (rootSubgroupCoordinateMap (R := R) p.property).hom (diagonalTorusCoordinateMap r R).hom
      (.ofAdd ((diagonalRootDatum.{u} r).root p)) := by
  rw [BialgHom.hasConjugationWeight_iff]
  set S := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) ⊗[R] SymmetricAlgebra R R
  -- The root at the generic point of the torus, times the universal parameter of `𝔾ₐ`.
  have hc : DiagonalizableGroup.charOfPoint (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] S)
        (.ofAdd ((diagonalRootDatum.{u} r).root p)) •
      (gaPointsMulEquiv (R := R) (A := S) (toConv Algebra.TensorProduct.includeRight)).toAdd =
        MonoidAlgebra.single (.ofAdd ((diagonalRootDatum.{u} r).root p)) 1 ⊗ₜ[R]
          SymmetricAlgebra.ι R R 1 := by
    rw [toAdd_gaPointsMulEquiv, Units.smul_def, smul_eq_mul,
      DiagonalizableGroup.charOfPoint_apply_coe, ofConv_toConv,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h := diagonalTorus_mul_rootSubgroupPoints_mul_inv_eq_root (CommAlgCat.of R S) p
    (toConv Algebra.TensorProduct.includeLeft) (toConv Algebra.TensorProduct.includeRight)
  rw [mul_inv_eq_iff_eq_mul, ofConv_toConv] at h
  rw [mapDomain_rootSubgroupCoordinateMap, mapDomain_rootSubgroupCoordinateMap]
  -- `rw [hc] at h` fails: in `h` the lattice is the carrier of the object
  -- `SplitTorus.characterGroup`, which agrees with the lattice in `hc` only by definition.
  exact h.trans (congrArg (fun a ↦ rootSubgroupPoints (CommAlgCat.of R S) p.property
    (gaPointsMulEquiv.symm (.ofAdd a)) * _) hc)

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

/-- On points, the root group of `PGL_{r+1}` for the root `ε_i - ε_j` is the elementary root
homomorphism `a ↦ x_ij(a)`. -/
@[simp]
theorem rootGroups_rootPoints (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) {A : Type v}
    [CommRing A] [Algebra R A] (a : A) :
    (rootGroups r R).rootPoints p (.ofAdd a) =
      rootSubgroupPoints (CommAlgCat.of R A) p.property (gaPointsMulEquiv.symm (.ofAdd a)) := by
  rw [SplitMaximalTorus.RootGroups.rootPoints_ofAdd, rootGroups_rootHom,
    mapDomain_rootSubgroupCoordinateMap]

end

end TauCeti.ProjectiveGeneralLinear
