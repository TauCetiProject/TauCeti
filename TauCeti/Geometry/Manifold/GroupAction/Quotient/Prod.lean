/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Orbit manifolds of equivariant products

Let a Lie group `G` act freely, properly and smoothly on manifolds `L` and `P`, let `B` be a
manifold, and let `Ψ : L × B ≃ P` be a diffeomorphism which is equivariant for the action of `G` on
the factor `L`, `Ψ (g • z, b) = g • Ψ (z, b)`. Then `Ψ` descends to a diffeomorphism
`(L ⧸ G) × B ≃ P ⧸ G` of orbit manifolds, sending `([z], b)` to `[Ψ (z, b)]`
(`ProperSMul.orbitRelQuotientDiffeomorphOfProd`). So a trivialization of a family of free
`G`-manifolds over `B`, compatible with the action, trivializes the family of its orbit manifolds.

## Main definitions

* `ProperSMul.orbitRelQuotientDiffeomorphOfProd`: the descended diffeomorphism.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 4.30
  (passing smoothly to the quotient) and Theorem 21.10 (the quotient manifold theorem).
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [IL.Boundaryless]
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [IsManifold IL ∞ L] [MulAction G L]
  [ContMDiffSMul I IL ∞ G L] [ProperSMul G L] [IsCancelSMul G L]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [MulAction G P]
  [ContMDiffSMul I IP ∞ G P] [ProperSMul G P] [IsCancelSMul G P]

omit [MulAction G P] [ContMDiffSMul I IP ∞ G P] [ProperSMul G P] [IsCancelSMul G P] in
/-- For a diffeomorphism `Ψ : L × B ≃ P`, the map `x ↦ ([(Ψ⁻¹ x).1], (Ψ⁻¹ x).2)` from `P` to
`(L ⧸ G) × B` is a submersion. -/
private theorem isSubmersion_prodMap_quotientMk_comp_symm (Ψ : (L × B) ≃ₘ⟮IL.prod IB, IP⟯ P) :
    letI := orbitRelQuotientChartedSpace I G IL L
    IsSubmersion IP (𝓘(ℝ, QuotientModelSpace E EL).prod IB) ∞
      (Prod.map (Quotient.mk (MulAction.orbitRel G L)) id ∘ Ψ.symm) := by
  let _ := orbitRelQuotientChartedSpace I G IL L
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty P
  · exact isSubmersionOfComplement_iff (F := PUnit.{1}).2 (fun x ↦ isEmptyElim x) |>.isSubmersion
  -- The model `EB` is finite-dimensional, as `EL × EB` is isomorphic to `EP` by a differential.
  have : FiniteDimensional ℝ (EL × EB) :=
    (Ψ.symm.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ EB :=
    Module.Finite.of_surjective (LinearMap.snd ℝ EL EB) LinearMap.snd_surjective
  exact ((isSubmersion_quotientMk (I := I) (G := G) (I' := IL) (M := L)).prodMap .id).comp
    (Ψ.symm.isLocalDiffeomorph.isSubmersion (by simp)) (by simp)

omit [TopologicalSpace G] [FiniteDimensional ℝ EL] [IL.Boundaryless] [IsManifold IL ∞ L]
  [ProperSMul G L] [IsCancelSMul G L] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EP] [IP.Boundaryless] [IsManifold IP ∞ P] [ProperSMul G P]
  [IsCancelSMul G P] in
/-- The fibres of `x ↦ ([(Ψ⁻¹ x).1], (Ψ⁻¹ x).2)` are the `G`-orbits of `P`, for `Ψ` equivariant. -/
private theorem prodMap_quotientMk_comp_symm_eq_iff (Ψ : (L × B) ≃ₘ⟮IL.prod IB, IP⟯ P)
    (hΨ : ∀ (g : G) z b, Ψ (g • z, b) = g • Ψ (z, b)) (x y : P) :
    (Prod.map (Quotient.mk (MulAction.orbitRel G L)) id ∘ Ψ.symm) x =
        (Prod.map (Quotient.mk (MulAction.orbitRel G L)) id ∘ Ψ.symm) y ↔
      ∃ g : G, g • y = x := by
  have hsymm (g : G) (x : P) : Ψ.symm (g • x) = (g • (Ψ.symm x).1, (Ψ.symm x).2) := by
    have h := hΨ g (Ψ.symm x).1 (Ψ.symm x).2
    rw [Prod.mk.eta, Ψ.apply_symm_apply] at h
    rw [← h, Ψ.symm_apply_apply]
  rw [comp_apply, comp_apply, Prod.map_apply, Prod.map_apply, Prod.mk.injEq, id_eq, id_eq,
    Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, hb⟩
    exact ⟨g, Ψ.symm.injective (by rw [Diffeomorph.coe_toEquiv, hsymm, hg, ← hb])⟩
  · rintro ⟨g, rfl⟩
    rw [hsymm]
    exact ⟨⟨g, rfl⟩, rfl⟩

/-- **An equivariant product decomposition descends to orbit manifolds.** For free proper smooth
actions of `G` on `L` and `P`, a diffeomorphism `Ψ : L × B ≃ P` with
`Ψ (g • z, b) = g • Ψ (z, b)` induces the diffeomorphism `(L ⧸ G) × B ≃ P ⧸ G` sending `([z], b)`
to `[Ψ (z, b)]`. It is the inverse of the diffeomorphism `diffeomorphOfOrbitSubmersion` defined by
the orbit submersion `x ↦ ([(Ψ⁻¹ x).1], (Ψ⁻¹ x).2)` of `P`. -/
def orbitRelQuotientDiffeomorphOfProd (Ψ : (L × B) ≃ₘ⟮IL.prod IB, IP⟯ P)
    (hΨ : ∀ (g : G) z b, Ψ (g • z, b) = g • Ψ (z, b)) :
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G IP P
    (MulAction.orbitRel.Quotient G L × B) ≃ₘ⟮𝓘(ℝ, QuotientModelSpace E EL).prod IB,
      𝓘(ℝ, QuotientModelSpace E EP)⟯ MulAction.orbitRel.Quotient G P :=
  letI := orbitRelQuotientChartedSpace I G IL L
  letI := orbitRelQuotientChartedSpace I G IP P
  (diffeomorphOfOrbitSubmersion I le_rfl (Prod.map (Quotient.mk _) id ∘ Ψ.symm)
    (isSubmersion_prodMap_quotientMk_comp_symm I Ψ)
    ((Quotient.mk_surjective.prodMap surjective_id).comp Ψ.symm.surjective)
    (prodMap_quotientMk_comp_symm_eq_iff Ψ hΨ)).symm

variable (Ψ : (L × B) ≃ₘ⟮IL.prod IB, IP⟯ P) (hΨ : ∀ (g : G) z b, Ψ (g • z, b) = g • Ψ (z, b))

/-- `orbitRelQuotientDiffeomorphOfProd` sends `([z], b)` to `[Ψ (z, b)]`. -/
@[simp]
theorem orbitRelQuotientDiffeomorphOfProd_mk (z : L) (b : B) :
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G IP P
    orbitRelQuotientDiffeomorphOfProd I Ψ hΨ (Quotient.mk (MulAction.orbitRel G L) z, b) =
      Quotient.mk (MulAction.orbitRel G P) (Ψ (z, b)) := by
  let _ := orbitRelQuotientChartedSpace I G IL L
  let _ := orbitRelQuotientChartedSpace I G IP P
  have h := diffeomorphOfOrbitSubmersion_symm_apply I le_rfl _
    (isSubmersion_prodMap_quotientMk_comp_symm I Ψ)
    ((Quotient.mk_surjective.prodMap surjective_id).comp Ψ.symm.surjective)
    (prodMap_quotientMk_comp_symm_eq_iff Ψ hΨ) (Ψ (z, b))
  rwa [comp_apply, Ψ.symm_apply_apply, Prod.map_apply, id_eq] at h

/-- The inverse of `orbitRelQuotientDiffeomorphOfProd` sends `[x]` to `([z], b)`, where
`(z, b) = Ψ⁻¹ x`. -/
@[simp]
theorem orbitRelQuotientDiffeomorphOfProd_symm_mk (x : P) :
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G IP P
    (orbitRelQuotientDiffeomorphOfProd I Ψ hΨ).symm (Quotient.mk (MulAction.orbitRel G P) x) =
      (Quotient.mk (MulAction.orbitRel G L) (Ψ.symm x).1, (Ψ.symm x).2) := by
  let _ := orbitRelQuotientChartedSpace I G IL L
  let _ := orbitRelQuotientChartedSpace I G IP P
  exact diffeomorphOfOrbitSubmersion_mk I le_rfl _ (isSubmersion_prodMap_quotientMk_comp_symm I Ψ)
    ((Quotient.mk_surjective.prodMap surjective_id).comp Ψ.symm.surjective)
    (prodMap_quotientMk_comp_symm_eq_iff Ψ hΨ) x

end ProperSMul
