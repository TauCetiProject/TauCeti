/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Separated
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Reduction of monoid-scheme points over a valuation ring

Integral points of a monoid scheme over a local ring reduce to points over the residue field by
restriction. Over a valuation ring, a proper monoid scheme has unique integral extensions of its
fraction-field points by the valuative criterion. The inverse of restriction is multiplicative,
so composing it with reduction of integral points gives a reduction homomorphism on fraction-field
points.

## References

* AxiomMath, *Mordell*, `Mordell/AbelianVariety/Reduction/Basic.lean` at commit
  `5678849972bbad0fb58362c61b553f413a33c86a`.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {R : Type u} [CommRing R]
  (G : Over (Spec (.of R))) [MonObj G]

section Restriction

variable (B : Type u) [CommRing B] [Algebra R B]

/-- Restriction of integral points of a monoid scheme along the spectrum map of an `R`-algebra. -/
noncomputable def restrictIntegralPointsHom :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ G) :=
  ((yonedaMonObj G).map (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).op).hom

/-- Restricting an integral point precomposes with the corresponding spectrum map. -/
@[simp]
theorem restrictIntegralPointsHom_apply_left (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    (restrictIntegralPointsHom G B P).left =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ P.left := by
  simp only [restrictIntegralPointsHom, yonedaMonObj_map, Quiver.Hom.unop_op]
  simpa only [Over.toUnit_left, Over.mk_hom] using!
    Over.comp_left (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))) P

/-- Restriction of integral points commutes with postcomposition. -/
theorem restrictIntegralPointsHom_comp {H : Over (Spec (.of R))} [MonObj H] (f : G ⟶ H)
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    restrictIntegralPointsHom H B (P ≫ f) = restrictIntegralPointsHom G B P ≫ f := by
  apply Over.OverMorphism.ext
  simp only [restrictIntegralPointsHom_apply_left, Over.comp_left, Category.assoc]

/-- Integral points of a separated monoid scheme are determined by their restriction along an
injective algebra map. -/
theorem restrictIntegralPointsHom_injective [IsSeparated G.hom]
    (hRK : Function.Injective (algebraMap R B)) :
    Function.Injective (restrictIntegralPointsHom G B) := by
  intro P Q h
  -- a section is a point over the `R`-algebra `R`, whose structure morphism is the identity
  have hw (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
      P.left ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact Over.w P
  have hPQ := G.specOverMap_comp_injective (IsScalarTower.toAlgHom R R B) hRK
    (a₁ := Over.homMk P.left (hw P)) (a₂ := Over.homMk Q.left (hw Q)) <| Over.OverMorphism.ext <| by
      simpa only [Over.comp_left, TauCeti.AlgebraicGeometry.specOverMap_left,
        AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom, Over.homMk_left,
        restrictIntegralPointsHom_apply_left] using congrArg Over.Hom.left h
  exact Over.OverMorphism.ext (by simpa only [Over.homMk_left] using congrArg Over.Hom.left hPQ)

end Restriction

section LocalRing

variable [IsLocalRing R]

/-- Restriction of integral points of a monoid scheme to the residue field of a local ring. -/
noncomputable def reductionHom :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ⟶ G) :=
  restrictIntegralPointsHom G (IsLocalRing.ResidueField R)

/-- Reduction of an integral point precomposes its scheme morphism with the residue map. -/
@[simp]
theorem reductionHom_apply_left (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    (reductionHom G P).left = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ P.left :=
  restrictIntegralPointsHom_apply_left G (IsLocalRing.ResidueField R) P

/-- Restriction to the residue field commutes with morphisms of monoid schemes. -/
theorem reductionHom_comp {H : Over (Spec (.of R))} [MonObj H] (f : G ⟶ H)
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    reductionHom H (P ≫ f) = reductionHom G P ≫ f :=
  restrictIntegralPointsHom_comp G (IsLocalRing.ResidueField R) f P

end LocalRing

section FractionRing

variable (K : Type u) [Field K] [Algebra R K]

variable [IsDomain R] [ValuationRing R] [IsFractionRing R K]

/-- Every fraction-field point of a universally closed monoid scheme over a valuation ring
extends to an integral point. -/
theorem restrictIntegralPointsHom_surjective [UniversallyClosed G.hom] :
    Function.Surjective (restrictIntegralPointsHom G K) := by
  intro P
  obtain ⟨Q, hQ⟩ := UniversallyClosed.exists_specMap_comp_left_eq G P.left (by simp)
  exact ⟨Q, Over.OverMorphism.ext (by rw [restrictIntegralPointsHom_apply_left, hQ])⟩

variable [UniversallyClosed G.hom] [IsSeparated G.hom]

/-- Restriction identifies the integral and fraction-field point monoids of a separated,
universally closed monoid scheme over a valuation ring. -/
noncomputable def fractionRingPointsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) ≃*
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) :=
  MulEquiv.ofBijective (restrictIntegralPointsHom G K)
    ⟨restrictIntegralPointsHom_injective G K (IsFractionRing.injective R K),
      restrictIntegralPointsHom_surjective G K⟩

/-- The point-monoid isomorphism is restriction in the forward direction. -/
@[simp]
theorem fractionRingPointsMulEquiv_apply
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    fractionRingPointsMulEquiv G K P = restrictIntegralPointsHom G K P := by
  unfold fractionRingPointsMulEquiv
  exact MulEquiv.ofBijective_apply _ _ _

/-- The integral extension of a fraction-field point restricts back to that point. -/
@[simp]
theorem restrictIntegralPointsHom_fractionRingPointsMulEquiv_symm
    (P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) :
    restrictIntegralPointsHom G K ((fractionRingPointsMulEquiv G K).symm P) = P :=
  (fractionRingPointsMulEquiv G K).apply_symm_apply P

/-- The underlying morphism of an integral extension agrees with the given point on the
fraction field. -/
@[simp]
theorem specMap_comp_fractionRingPointsMulEquiv_symm_left
    (P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      ((fractionRingPointsMulEquiv G K).symm P).left = P.left := by
  rw [← restrictIntegralPointsHom_apply_left,
    restrictIntegralPointsHom_fractionRingPointsMulEquiv_symm]

variable {H : Over (Spec (.of R))} [MonObj H] [UniversallyClosed H.hom] [IsSeparated H.hom]

/-- Integral extension of fraction-field points commutes with postcomposition. -/
theorem fractionRingPointsMulEquiv_symm_comp (f : G ⟶ H)
    (P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) :
    (fractionRingPointsMulEquiv H K).symm (P ≫ f) =
      (fractionRingPointsMulEquiv G K).symm P ≫ f := by
  apply (fractionRingPointsMulEquiv H K).injective
  simp only [fractionRingPointsMulEquiv_apply, restrictIntegralPointsHom_comp,
    restrictIntegralPointsHom_fractionRingPointsMulEquiv_symm]

/-- Reduction of fraction-field points of a separated, universally closed monoid scheme over a
valuation ring. The target is the full special fibre's point monoid, expressed as relative
points over the residue field. -/
noncomputable def fractionRingReductionHom :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ⟶ G) :=
  (reductionHom G).comp (fractionRingPointsMulEquiv G K).symm.toMonoidHom

/-- A fraction-field point reduces by first extending it and then reducing the integral point. -/
theorem fractionRingReductionHom_apply
    (P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) :
    fractionRingReductionHom G K P =
      reductionHom G ((fractionRingPointsMulEquiv G K).symm P) := by
  rw [fractionRingReductionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- Reduction of fraction-field points commutes with postcomposition. -/
theorem fractionRingReductionHom_comp (f : G ⟶ H)
    (P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G) :
    fractionRingReductionHom H K (P ≫ f) = fractionRingReductionHom G K P ≫ f := by
  simp only [fractionRingReductionHom_apply, fractionRingPointsMulEquiv_symm_comp,
    reductionHom_comp]

/-- Fraction-field reduction of an integral point agrees with its ordinary reduction. -/
@[simp]
theorem fractionRingReductionHom_restrictIntegralPointsHom
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    fractionRingReductionHom G K (restrictIntegralPointsHom G K P) = reductionHom G P := by
  rw [fractionRingReductionHom_apply, ← fractionRingPointsMulEquiv_apply,
    MulEquiv.symm_apply_apply]

end FractionRing

end TauCeti.GroupScheme
