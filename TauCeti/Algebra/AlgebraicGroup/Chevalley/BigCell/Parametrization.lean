/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Open
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct

/-!
# Parametrizing the integral Chevalley big cell

The ordered product of the negative root groups, the torus and the positive root groups
defines a morphism into the open where the leading weight-block minors are units.
We prove that this morphism is a monomorphism and describe its image on ring-valued
points. In particular, constructing an inverse only requires factoring the universal
point of the open into these three factors.

The coordinate ring of the source and its generic point are those of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense`.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Specialization of the generic big-cell point recovers all the root and torus
coordinates, even over rings with nilpotents. -/
theorem map_genericBigCellPoint_injective (A : Type*) [CommRing A] :
    Function.Injective fun f : t.BigCellCoordinateRing →+* A =>
      (D.pointsPresentation _).map (D.pointsPresentation A) f D.genericBigCellPoint := by
  intro f g h
  obtain ⟨l, r, hl, hl', hr, hr', _, he⟩ := D.exists_list_prod_eq_genericBigCellPoint
  dsimp only at h
  rw [he, he] at h
  have hn (a : t.BigCellCoordinateRing →+* A) :
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (a (t.bigCellRootCoordinate γ)))).prod ∈
        D.negativePoints A := by
    apply Subgroup.list_prod_mem
    rw [List.forall_mem_map]
    intro γ hγ
    exact D.rootSubgroupPoints_mem_negativePoints A ((hl' γ).mp hγ) _
  have hp (a : t.BigCellCoordinateRing →+* A) :
      (r.map fun γ => D.rootSubgroupPoints γ A (ofAdd (a (t.bigCellRootCoordinate γ)))).prod ∈
        D.positivePoints A := by
    apply Subgroup.list_prod_mem
    rw [List.forall_mem_map]
    intro γ hγ
    exact D.rootSubgroupPoints_mem_positivePoints A ((hr' γ).mp hγ) _
  obtain ⟨h₁, h₂, h₃⟩ := D.eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq
    (hn f) (hn g) (hp f) (hp g) h
  apply BigCellCoordinateRing.ringHom_ext
  · intro γ
    by_cases hγ : γ ∈ r
    · exact (D.list_prod_map_rootSubgroupPoints_inj A hr
        (fun i hi => (hr' i).mp hi)).mp h₃ γ hγ
    · apply (D.list_prod_map_rootSubgroupPoints_inj_of_degree A hl (-t.weightDegree ht)
        (fun i hi => neg_pos.mpr (t.weightDegree_root_neg ht ((hl' i).mp hi)))).mp h₁ γ
      simpa only [hl', hr', mem_negRoots, mem_posRoots] using hγ
  · exact fun i => congrArg Units.val (congrFun h₂ i)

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

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- Evaluation of the parametrization gives the corresponding ordered product. -/
@[simp↓]
theorem blockBigCellPointsEquiv_comp_bigCellParametrization
    (f : t.BigCellCoordinateRing →ₐ[ℤ] A) :
    (D.blockBigCellPointsEquiv ρ (f.comp D.bigCellParametrization)).val =
      (D.pointsPresentation _).map (D.pointsPresentation A) f.toRingHom D.genericBigCellPoint := by
  rw [blockBigCellPointsEquiv_comp, blockBigCellPointsEquiv_bigCellParametrization]

/-- A point of the open lifts uniquely to root and torus coordinates exactly when
its underlying group element admits a negative-torus-positive factorization. -/
theorem existsUnique_comp_bigCellParametrization_iff
    (g : D.BlockBigCellCoordinateAlgebra ρ →ₐ[ℤ] A) :
    (∃! f : t.BigCellCoordinateRing →ₐ[ℤ] A, f.comp D.bigCellParametrization = g) ↔
      (D.blockBigCellPointsEquiv ρ g).val ∈ Set.range (D.bigCellMul A) := by
  constructor
  · rintro ⟨f, rfl, _⟩
    rw [blockBigCellPointsEquiv_comp_bigCellParametrization]
    exact D.map_genericBigCellPoint_mem_range_bigCellMul _
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := D.exists_map_genericBigCellPoint_eq_bigCellMul x
    refine ⟨(bigCellCoordinateRingLift a x.2.1).toIntAlgHom', ?_, ?_⟩
    · apply (D.blockBigCellPointsEquiv ρ).injective
      apply Subtype.ext
      rw [blockBigCellPointsEquiv_comp_bigCellParametrization, AlgHom.toRingHom_eq_coe,
        RingHom.toIntAlgHom'_toRingHom]
      exact ha.trans hx
    · intro f hf
      apply AlgHom.toRingHom_injective
      apply D.map_genericBigCellPoint_injective A
      refine (D.blockBigCellPointsEquiv_comp_bigCellParametrization f).symm.trans ?_
      simp only [hf, RingHom.toIntAlgHom'_toRingHom]
      exact (ha.trans hx).symm

/-- The pullback is an epimorphism of commutative rings. -/
instance epi_bigCellParametrization :
    Epi (CommRingCat.ofHom D.bigCellParametrization.toRingHom) where
  left_cancellation {Z} f g h := by
    apply CommRingCat.hom_ext
    apply D.map_genericBigCellPoint_injective Z
    have he : f.hom.toIntAlgHom'.comp D.bigCellParametrization =
        g.hom.toIntAlgHom'.comp D.bigCellParametrization := by
      apply AlgHom.toRingHom_injective
      simp only [AlgHom.comp_toRingHom, RingHom.toIntAlgHom'_toRingHom]
      exact congrArg CommRingCat.Hom.hom h
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.toIntAlgHom'_toRingHom] using
      (D.blockBigCellPointsEquiv_comp_bigCellParametrization f.hom.toIntAlgHom').symm.trans
        ((congrArg (fun q => (D.blockBigCellPointsEquiv ρ q).val) he).trans
          (D.blockBigCellPointsEquiv_comp_bigCellParametrization g.hom.toIntAlgHom'))

/-- Multiplication in root and torus coordinates is a monomorphism into the integral open. -/
instance mono_specMap_bigCellParametrization :
    Mono (Spec.map (CommRingCat.ofHom D.bigCellParametrization.toRingHom)) := by
  exact Scheme.Spec.map_mono (CommRingCat.ofHom D.bigCellParametrization.toRingHom).op

end TauCeti.DynkinType.ChevalleyDatum
