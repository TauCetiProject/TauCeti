/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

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

More generally, `g` may carry one homomorphism `D(X) → G` to another one `D(Y) → G` through an
isomorphism `w : X ≃* Y` of the character groups. It then carries the weight spaces of the first
to those of the second. The statements are given in this form, and a normalizing point is the case
where the two homomorphisms agree.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

noncomputable section

variable {R H X Y V : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommMonoid X] [CommMonoid Y] [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- A rational point conjugating `D(X) → G` to `D(Y) → G`, for instance a normalizing one, sends
weight vectors to the weights obtained by pullback along inverse conjugation. -/
theorem basePointsRepresentation_mem_weightSpace
    (π : H →ₐc[R] MonoidAlgebra R X) {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (g : WithConv (H →ₐ[R] R)) (w : X ≃* Y)
    (hg : ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom)
    {x : X} {v : V} (hv : v ∈ weightSpace V π.toCoalgHom x) :
    Comodule.basePointsRepresentation (H := H) V g v ∈ weightSpace V ρ.toCoalgHom (w x) := by
  rw [mem_weightSpace_iff_endOfPoint]
  apply Comodule.endOfPoint_one_tmul_basePointsRepresentation_of_conj
  have hw := endOfPoint_tmul_of_mem_weightSpace V π
    (MonoidAlgebra.domCongr R R w).toAlgHom 1 hv
  rw [← hg] at hw
  simpa only [AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_single, one_mul] using hw

/-- A conjugating point carries a weight space onto the weight space of the corresponding character.
-/
theorem map_weightSpace_basePointsRepresentation
    (π : H →ₐc[R] MonoidAlgebra R X) {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (g : WithConv (H →ₐ[R] R)) (w : X ≃* Y)
    (hg : ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X) :
    (weightSpace V π.toCoalgHom x).map (Comodule.basePointsRepresentation (H := H) V g) =
      weightSpace V ρ.toCoalgHom (w x) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact basePointsRepresentation_mem_weightSpace π g w hg hv
  · intro v hv
    apply Submodule.mem_map.mpr
    refine ⟨Comodule.basePointsRepresentation (H := H) V g⁻¹ v, ?_, ?_⟩
    · have hv' := basePointsRepresentation_mem_weightSpace ρ g⁻¹ w.symm
          (by simpa only [inv_inv, MonoidAlgebra.domCongr_symm] using
            HopfAlgebra.comp_pointConjugationAlgHom_eq_symm_comp π.toAlgHom g _ hg) hv
      rw [MulEquiv.symm_apply_apply] at hv'
      exact hv'
    · exact Representation.self_inv_apply _ g v

/-- **A conjugating point, for instance a normalizing one, identifies the weight space of `x` with
that of `w x`**, by its action on the representation. -/
noncomputable def weightSpaceEquivOfNormalizes
    (π : H →ₐc[R] MonoidAlgebra R X) {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (g : WithConv (H →ₐ[R] R)) (w : X ≃* Y)
    (hg : ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X) :
    weightSpace V π.toCoalgHom x ≃ₗ[R] weightSpace V ρ.toCoalgHom (w x) :=
  (Submodule.equivMapOfInjective _
      (Representation.apply_bijective (Comodule.basePointsRepresentation (H := H) V) g).1 _).trans
    (LinearEquiv.ofEq _ _ (map_weightSpace_basePointsRepresentation π g w hg x))

/-- The identification of weight spaces is the action of the conjugating point. -/
@[simp]
theorem coe_weightSpaceEquivOfNormalizes_apply
    (π : H →ₐc[R] MonoidAlgebra R X) {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (g : WithConv (H →ₐ[R] R)) (w : X ≃* Y)
    (hg : ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X)
    (v : weightSpace V π.toCoalgHom x) :
    (weightSpaceEquivOfNormalizes π g w hg x v : V) =
      Comodule.basePointsRepresentation (H := H) V g v :=
  (rfl)

/-- Conjugation, for instance by a normalizing point, preserves whether a weight space is nonzero.
-/
theorem weightSpace_apply_ne_bot_iff
    (π : H →ₐc[R] MonoidAlgebra R X) {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (g : WithConv (H →ₐ[R] R)) (w : X ≃* Y)
    (hg : ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (x : X) :
    weightSpace V ρ.toCoalgHom (w x) ≠ ⊥ ↔ weightSpace V π.toCoalgHom x ≠ ⊥ := by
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
