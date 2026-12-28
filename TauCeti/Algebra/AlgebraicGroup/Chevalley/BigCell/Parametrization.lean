/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Open
import TauCeti.Algebra.Algebra.Hom

/-!
# Parametrizing the integral Chevalley big cell

The ordered product of the negative root groups, the torus and the positive root groups
defines a morphism into the open where the leading weight-block minors are units.
We prove that its pullback on coordinate rings is an epimorphism and describe its image
on ring-valued points. In particular, constructing an inverse only requires factoring the
universal point of the open into these three factors.

The coordinate ring of the source and its generic point are those of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 5, Theorem 7.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open CategoryTheory TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

local notation "ρ" => orderedWeightBlockEquiv (t.weightDegree ht) D.weight

/-- Pullback of regular functions on the weight-block open by multiplication in
ordered root and torus coordinates. -/
noncomputable def bigCellParametrization :
    D.BlockBigCellCoordinateAlgebra ρ →ₐ[ℤ] t.BigCellCoordinateRing :=
  (D.blockBigCellPointsEquiv ρ).symm ⟨D.genericBigCellPoint, fun i => by
    obtain ⟨v, u, h⟩ := D.exists_genericBigCellPoint_eq_bigCellMul
    simpa only [orderedWeightBlock_def] using D.isUnit_det_toSquareBlockProp_of_mem_range_bigCellMul
      ⟨_, h.symm⟩ (orderedWeightBlock (t.weightDegree ht) D.weight i)⟩

/-- The generic value of the parametrization in the group. -/
@[simp↓]
theorem blockBigCellPointsEquiv_bigCellParametrization :
    (D.blockBigCellPointsEquiv ρ D.bigCellParametrization).val = D.genericBigCellPoint := by
  rw [bigCellParametrization, Equiv.apply_symm_apply]

/-- The parametrization of the integral big cell restricts to evaluation at the generic big-cell
point on the coordinate algebra of `G_D`. -/
theorem bigCellParametrization_comp_toAlgHom :
    D.bigCellParametrization.comp
        (IsScalarTower.toAlgHom ℤ D.coordinateHopfAlgebra (D.BlockBigCellCoordinateAlgebra ρ)) =
      (((D.pointsPresentation _).mulEquiv
        (A := CommAlgCat.of ℤ t.BigCellCoordinateRing)).symm D.genericBigCellPoint).ofConv := by
  apply WithConv.toConv_injective
  rw [WithConv.toConv_ofConv, MulEquiv.eq_symm_apply, ← blockBigCellPointsEquiv_apply,
    blockBigCellPointsEquiv_bigCellParametrization]

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- Evaluation of the parametrization gives the corresponding ordered product. -/
@[simp↓]
theorem blockBigCellPointsEquiv_comp_bigCellParametrization
    (f : t.BigCellCoordinateRing →ₐ[ℤ] A) :
    (D.blockBigCellPointsEquiv ρ (f.comp D.bigCellParametrization)).val =
      (D.pointsPresentation _).map (D.pointsPresentation A) f.toRingHom D.genericBigCellPoint := by
  rw [blockBigCellPointsEquiv_comp, blockBigCellPointsEquiv_bigCellParametrization]

/-- A ring-valued point of the root and torus coordinates is determined by its composite
with the parametrization. -/
theorem comp_bigCellParametrization_injective :
    Function.Injective fun f : t.BigCellCoordinateRing →ₐ[ℤ] A =>
      f.comp D.bigCellParametrization := by
  intro f g h
  apply AlgHom.toRingHom_injective
  apply D.map_genericBigCellPoint_injective A
  simpa only [blockBigCellPointsEquiv_comp_bigCellParametrization, AlgHom.toRingHom_eq_coe] using
    congrArg (fun q => (D.blockBigCellPointsEquiv ρ q).val) h

/-- Cancellation of the parametrization on ring-valued points. -/
@[simp]
theorem comp_bigCellParametrization_inj {f g : t.BigCellCoordinateRing →ₐ[ℤ] A} :
    f.comp D.bigCellParametrization = g.comp D.bigCellParametrization ↔ f = g :=
  D.comp_bigCellParametrization_injective.eq_iff

/-- A point of the open lifts uniquely to root and torus coordinates exactly when
its underlying group element admits a negative-torus-positive factorization. -/
theorem existsUnique_comp_bigCellParametrization_iff
    (g : D.BlockBigCellCoordinateAlgebra ρ →ₐ[ℤ] A) :
    (∃! f : t.BigCellCoordinateRing →ₐ[ℤ] A, f.comp D.bigCellParametrization = g) ↔
      (D.blockBigCellPointsEquiv ρ g).val ∈ Set.range (D.bigCellMul A) := by
  rw [D.comp_bigCellParametrization_injective.existsUnique_iff_exists]
  constructor
  · rintro ⟨f, rfl⟩
    rw [blockBigCellPointsEquiv_comp_bigCellParametrization]
    exact D.map_genericBigCellPoint_mem_range_bigCellMul _
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := D.exists_map_genericBigCellPoint_eq_bigCellMul x
    refine ⟨(bigCellCoordinateRingLift a x.2.1).toIntAlgHom', ?_⟩
    apply (D.blockBigCellPointsEquiv ρ).injective
    apply Subtype.ext
    rw [blockBigCellPointsEquiv_comp_bigCellParametrization, AlgHom.toRingHom_eq_coe,
      RingHom.toIntAlgHom'_toRingHom]
    exact ha.trans hx

/-- The pullback is an epimorphism of commutative rings. -/
instance epi_bigCellParametrization :
    Epi (CommRingCat.ofHom D.bigCellParametrization.toRingHom) where
  left_cancellation {Z} f g h := by
    apply CommRingCat.hom_ext
    have he : f.hom.toIntAlgHom'.comp D.bigCellParametrization =
        g.hom.toIntAlgHom'.comp D.bigCellParametrization := by
      apply AlgHom.toRingHom_injective
      simp only [AlgHom.comp_toRingHom, RingHom.toIntAlgHom'_toRingHom]
      exact congrArg CommRingCat.Hom.hom h
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.toIntAlgHom'_toRingHom] using
      congrArg AlgHom.toRingHom (D.comp_bigCellParametrization_injective he)

end TauCeti.DynkinType.ChevalleyDatum
