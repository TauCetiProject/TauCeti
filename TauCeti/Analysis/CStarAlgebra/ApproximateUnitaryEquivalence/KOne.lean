/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Unitization
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# Approximate unitary equivalence preserves K₁

Approximately unitarily equivalent homomorphisms induce equal maps on the stable component
groups of unital C⋆-algebras. Applying this to their unital extensions proves invariance of
`UnitizationKOne` for possibly nonunital homomorphisms, with implementing unitaries in the
target or its minimal unitization. No separability hypothesis is needed: for each invertible
matrix only its finitely many entries need to be approximated.

The argument uses local constancy of the class of an invertible matrix and the fact that
conjugation acts trivially on the abelian stable component group. In particular, the
implementing unitaries need not lie in the identity component.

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

open scoped Matrix.Norms.Operator in
private theorem exists_tendsto_conj_map
    (h : ApproximatelyUnitarilyEquivalent φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom)
    {n : ℕ} (g : GL (Fin n) A) :
    ∃ d : ℕ → GL (Fin n) B,
      Tendsto (fun k ↦ d k * Units.map (φ : A →+* B).mapMatrix.toMonoidHom g *
        (d k)⁻¹) atTop
        (𝓝 (Units.map (ψ : A →+* B).mapMatrix.toMonoidHom g)) := by
  classical
  let F : Finset A := Finset.univ.image fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2
  have hc (k : ℕ) := (approximatelyUnitarilyEquivalent_def _ _).mp h
    F (1 / ((k : ℝ) + 1)) (by positivity)
  choose u hu using hc
  let d (k : ℕ) : GL (Fin n) B := GeneralLinearGroup.diagonal fun _ ↦ Unitary.toUnits (u k)
  refine ⟨d, ?_⟩
  -- The topology on units of a Banach algebra is induced by the underlying elements.
  have hd (k : ℕ) (i j : Fin n) :
      (d k * Units.map (φ : A →+* B).mapMatrix.toMonoidHom g * (d k)⁻¹).val i j =
        (u k : B) * φ (g.val i j) * star (u k : B) := by
    simp [d, ← map_inv, ← Unitary.star_eq_inv]
  apply (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) B)).isEmbedding.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with k hk
  rw [Function.comp_apply, hd]
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_coe,
    StarAlgHom.coe_toNonUnitalStarAlgHom, dist_eq_norm] using
    (hu k (g.val i j) (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))).trans hk

/-- Approximately unitarily equivalent unital homomorphisms induce the same map on the stable
component group. The source need not be separable. -/
theorem stableComponentGroup_map_eq
    (h : ApproximatelyUnitarilyEquivalent φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom) :
    StableComponentGroup.map (φ : A →+* B)
        (by simpa only [RingHom.coe_coe] using map_continuous φ) =
      StableComponentGroup.map (ψ : A →+* B)
        (by simpa only [RingHom.coe_coe] using map_continuous ψ) := by
  apply StableComponentGroup.hom_ext
  intro n
  apply MonoidHom.ext
  intro g
  obtain ⟨d, hd⟩ := exists_tendsto_conj_map h g
  obtain ⟨k, hk⟩ := (hd.eventually ((IsLocallyConstant.iff_eventually_eq _).mp
    (StableComponentGroup.isLocallyConstant_mk (R := B) n) _)).exists
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, StableComponentGroup.map_mk,
    StableComponentGroup.map_mk]
  simpa only [map_mul, map_inv, mul_inv_cancel_comm] using hk

end Unital

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {φ ψ : A →⋆ₙₐ[ℂ] B}

/-- Approximate unitary equivalence with unitaries in the minimal unitization preserves the
induced map on nonunital operator K₁. -/
theorem unitizationKOne_map_eq_of_unitization
    (h : ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ)
      ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp ψ)) :
    UnitizationKOne.map φ = UnitizationKOne.map ψ := by
  have heq := (unitization_iff_starMap.mp h).stableComponentGroup_map_eq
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
