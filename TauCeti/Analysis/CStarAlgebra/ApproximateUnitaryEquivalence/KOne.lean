/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Unitization
import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# Approximate unitary equivalence preserves K₁

Approximately unitarily equivalent homomorphisms induce equal maps on the stable component
groups of unital C⋆-algebras. Applying this to their unital extensions proves invariance of
`UnitizationKOne` for possibly nonunital homomorphisms, with implementing unitaries in the
target or its minimal unitization. No separability hypothesis is needed: for each invertible
matrix only its finitely many entries need to be approximated.

The argument transports an invertible matrix to the invertible C⋆-matrices
(`Matrix.GeneralLinearGroup.toCStarMatrixUnits`), whose topology is induced by the matrices
themselves (`Units.isOpenEmbedding_val`). There the class of an invertible matrix is locally
constant (`TauCeti.StableComponentGroup.isLocallyConstant_mk`), and matrix amplification of the
equivalence (`TauCeti.ApproximatelyUnitarilyEquivalent.matrix_map`) conjugates the image of one
homomorphism into any such neighbourhood of the other. Conjugation acts trivially on the abelian
stable component group, so the implementing unitaries need not lie in the identity component.
The unital extensions are compared through
`TauCeti.ApproximatelyUnitarilyEquivalent.starMap_iff_unitization`.

## References

* M. Rørdam, *Classification of nuclear, simple C*-algebras*, in *Classification of Nuclear
  C*-Algebras. Entropy in Operator Algebras*, Encyclopaedia Math. Sci. 126, Springer, 2002,
  Definition 1.1.15.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press,
  1998, §8.1.
-/

public section

open Filter Topology Matrix
open scoped CStarAlgebra

namespace TauCeti.ApproximatelyUnitarilyEquivalent

section Unital

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  {φ ψ : A →⋆ₐ[ℂ] B}

/-- Approximately unitarily equivalent unital homomorphisms induce the same map on the stable
component group. The source need not be separable. -/
theorem stableComponentGroup_map_eq
    (h : ApproximatelyUnitarilyEquivalent φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom) :
    StableComponentGroup.map (φ : A →+* B)
        (by simpa only [RingHom.coe_coe] using map_continuous φ) =
      StableComponentGroup.map (ψ : A →+* B)
        (by simpa only [RingHom.coe_coe] using map_continuous ψ) := by
  -- Mathlib's C⋆-algebra structure on `CStarMatrix n n A` is stated for an ordered `A`.
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  refine StableComponentGroup.hom_ext fun n ↦ MonoidHom.ext fun g ↦ ?_
  let e := Matrix.GeneralLinearGroup.toCStarMatrixUnits (n := Fin n) (A := B)
  let M := CStarMatrix.ofMatrix (g : Matrix (Fin n) (Fin n) A)
  -- Under `e`, the images of `g` are the entrywise amplifications of `M`.
  have hmap (θ : A →⋆ₐ[ℂ] B) : (e (Units.map (θ : A →+* B).mapMatrix.toMonoidHom g) :
      CStarMatrix (Fin n) (Fin n) B) = CStarMatrix.mapₙₐ θ.toNonUnitalStarAlgHom M := by
    rw [GeneralLinearGroup.coe_toCStarMatrixUnits]
    ext i j
    simp [M, CStarMatrix.mapₙₐ_apply, CStarMatrix.mapₗ_apply,
      CStarMatrix.map_apply, RingHom.mapMatrix_apply]
  -- Invertible C⋆-matrices close to the image of `g` under `ψ` have the same stable class.
  let gψ := Units.map (ψ : A →+* B).mapMatrix.toMonoidHom g
  have hloc : ∀ᶠ x in 𝓝 (e gψ), StableComponentGroup.mk B n (e.symm x) =
      StableComponentGroup.mk B n gψ := by
    have he := (map_continuous e.symm).tendsto (e gψ)
    rw [ContinuousMulEquiv.symm_apply_apply] at he
    exact he.eventually ((IsLocallyConstant.iff_eventually_eq _).mp
      (StableComponentGroup.isLocallyConstant_mk (R := B) n) gψ)
  rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap, eventually_comap,
    Metric.eventually_nhds_iff] at hloc
  obtain ⟨ε, hε, hball⟩ := hloc
  -- The amplified equivalence supplies a unitary conjugating `M` within this tolerance.
  obtain ⟨w, hw⟩ := (approximatelyUnitarilyEquivalent_def _ _).mp (h.matrix_map (Fin n))
    {M} ε hε
  let d := e.symm (Unitary.toUnits w)
  let gφ := Units.map (φ : A →+* B).mapMatrix.toMonoidHom g
  have hconj : (e (d * gφ * d⁻¹) : CStarMatrix (Fin n) (Fin n) B) =
      w * CStarMatrix.mapₙₐ φ.toNonUnitalStarAlgHom M *
        star (w : CStarMatrix (Fin n) (Fin n) B) := by
    simp only [map_mul, map_inv, d, ContinuousMulEquiv.apply_symm_apply, Units.val_mul,
      Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv,
      Unitary.coe_star, gφ, hmap φ]
  have hd := hball (by
    rw [dist_eq_norm, hconj, hmap ψ]
    exact hw M (Finset.mem_singleton_self M)) (e (d * gφ * d⁻¹)) rfl
  rw [ContinuousMulEquiv.symm_apply_apply] at hd
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, StableComponentGroup.map_mk,
    StableComponentGroup.map_mk]
  simpa only [map_mul, map_inv, mul_inv_cancel_comm] using hd

end Unital

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {φ ψ : A →⋆ₙₐ[ℂ] B}

/-- Approximate unitary equivalence with unitaries in the minimal unitization preserves the
induced map on nonunital operator K₁. -/
theorem unitizationKOne_map_eq_of_unitization
    (h : ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ)
      ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp ψ)) :
    UnitizationKOne.map φ = UnitizationKOne.map ψ := by
  have heq := (starMap_iff_unitization.mpr h).stableComponentGroup_map_eq
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  simpa only [UnitizationKOne.coe_map] using DFunLike.congr_fun heq x.val

/-- Approximately unitarily equivalent maps into a unital target induce the same map on
operator K₁, including when the source and the maps are nonunital. -/
theorem unitizationKOne_map_eq {B : Type*} [CStarAlgebra B] {φ ψ : A →⋆ₙₐ[ℂ] B}
    (h : ApproximatelyUnitarilyEquivalent φ ψ) :
    UnitizationKOne.map φ = UnitizationKOne.map ψ :=
  (unitization_iff.mpr h).unitizationKOne_map_eq_of_unitization

end TauCeti.ApproximatelyUnitarilyEquivalent
