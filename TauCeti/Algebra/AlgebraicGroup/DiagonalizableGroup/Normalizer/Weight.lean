/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointConjugation

/-!
# Normalizers transport weight spaces

Suppose a rational point `g` normalizes a homomorphism `D(X) → G`, with inverse conjugation
inducing the automorphism `w` of the character group `X`. In every rational representation of
`G`, the action of `g` carries the weight space of `x` onto that of `w x`, giving a linear
equivalence between them (`TauCeti.DiagonalizableGroup.weightSpaceEquivOfNormalizes`).

Normalization is expressed by an equality of coordinate morphisms valid over every value
algebra, including nonreduced ones. No smoothness, reducedness, finite type, or field
hypothesis is needed. For the adjoint representation and a split maximal torus, this is the
transport of root spaces underlying the Weyl action on roots.
The same transport statement holds for commutative monoid algebras.

The image in `G` of a rational point `t` of `D(X)` itself preserves every weight space, and acts on
the weight space of `x` by the unit `x(t)`
(`TauCeti.DiagonalizableGroup.basePointsRepresentation_mapDomain_of_mem_weightSpace`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

noncomputable section

/-- **A rational point `t` of `D(X)` acts on the weight space of a character `x` by the value
`x(t)`**, in every representation of a group `G` with a homomorphism `D(X) → G`. -/
theorem basePointsRepresentation_mapDomain_of_mem_weightSpace
    {R H X V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Group X]
    [AddCommMonoid V] [Module R V] [Comodule R H V] (π : H →ₐc[R] MonoidAlgebra R X)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] R)) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) :
    Comodule.basePointsRepresentation (H := H) V (BialgHom.mapDomain π t) v =
      charOfPoint t.ofConv x • v := by
  rw [Comodule.basePointsRepresentation_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    endOfPoint_tmul_of_mem_weightSpace V π t.ofConv 1 hv, one_mul, TensorProduct.lid_tmul,
    Units.smul_def, charOfPoint_apply_coe]

variable {R H X V : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommMonoid X] [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- A normalizing rational point sends weight vectors to the weights obtained by pullback
along inverse conjugation. -/
theorem basePointsRepresentation_mem_weightSpace
    (π : H →ₐc[R] MonoidAlgebra R X) (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom)
    {x : X} {v : V} (hv : v ∈ weightSpace V π.toCoalgHom x) :
    Comodule.basePointsRepresentation (H := H) V g v ∈ weightSpace V π.toCoalgHom (w x) := by
  rw [mem_weightSpace_iff_endOfPoint]
  apply Comodule.endOfPoint_one_tmul_basePointsRepresentation_of_conj
  have hw := endOfPoint_tmul_of_mem_weightSpace V π
    (MonoidAlgebra.domCongr R R w).toAlgHom 1 hv
  rw [← hg] at hw
  simpa only [AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_single, one_mul] using hw

/-- A normalizing point carries a weight space onto the permuted weight space. -/
theorem map_weightSpace_basePointsRepresentation
    (π : H →ₐc[R] MonoidAlgebra R X) (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X) :
    (weightSpace V π.toCoalgHom x).map (Comodule.basePointsRepresentation (H := H) V g) =
      weightSpace V π.toCoalgHom (w x) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact basePointsRepresentation_mem_weightSpace π g w hg hv
  · intro v hv
    apply Submodule.mem_map.mpr
    refine ⟨Comodule.basePointsRepresentation (H := H) V g⁻¹ v, ?_, ?_⟩
    · have hv' := basePointsRepresentation_mem_weightSpace π g⁻¹ w.symm
          (by simpa only [inv_inv, MonoidAlgebra.domCongr_symm] using
            HopfAlgebra.comp_pointConjugationAlgHom_eq_symm_comp π.toAlgHom g _ hg) hv
      rw [MulEquiv.symm_apply_apply] at hv'
      exact hv'
    · exact Representation.self_inv_apply _ g v

/-- **A normalizing point identifies the weight space of `x` with that of `w x`**, by its action
on the representation. -/
noncomputable def weightSpaceEquivOfNormalizes
    (π : H →ₐc[R] MonoidAlgebra R X) (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X) :
    weightSpace V π.toCoalgHom x ≃ₗ[R] weightSpace V π.toCoalgHom (w x) :=
  (Submodule.equivMapOfInjective _
      (Representation.apply_bijective (Comodule.basePointsRepresentation (H := H) V) g).1 _).trans
    (LinearEquiv.ofEq _ _ (map_weightSpace_basePointsRepresentation π g w hg x))

/-- The identification of weight spaces is the action of the normalizing point. -/
@[simp]
theorem coe_weightSpaceEquivOfNormalizes_apply
    (π : H →ₐc[R] MonoidAlgebra R X) (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X)
    (v : weightSpace V π.toCoalgHom x) :
    (weightSpaceEquivOfNormalizes π g w hg x v : V) =
      Comodule.basePointsRepresentation (H := H) V g v :=
  (rfl)

/-- Normalization preserves whether a weight space is nonzero. -/
theorem weightSpace_apply_ne_bot_iff
    (π : H →ₐc[R] MonoidAlgebra R X) (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X) :
    weightSpace V π.toCoalgHom (w x) ≠ ⊥ ↔ weightSpace V π.toCoalgHom x ≠ ⊥ := by
  rw [← map_weightSpace_basePointsRepresentation π g w hg x]
  have hi := Submodule.map_injective_of_injective
    (Representation.apply_bijective (Comodule.basePointsRepresentation (H := H) V) g).1
  have hb : (weightSpace V π.toCoalgHom x).map
        (Comodule.basePointsRepresentation (H := H) V g) =
      (⊥ : Submodule R V).map (Comodule.basePointsRepresentation (H := H) V g) ↔
      weightSpace V π.toCoalgHom x = ⊥ := hi.eq_iff
  simpa only [Submodule.map_bot] using not_congr hb

end

end TauCeti.DiagonalizableGroup
