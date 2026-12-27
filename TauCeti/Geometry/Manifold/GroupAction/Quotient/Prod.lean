/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent
import TauCeti.Geometry.Manifold.Submersion.Basic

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
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [MulAction G P]
  [ContMDiffSMul I IP ∞ G P] [ProperSMul G P] [IsCancelSMul G P]

/-- **An equivariant product decomposition descends to orbit manifolds.** For free proper smooth
actions of `G` on `L` and `P`, a diffeomorphism `Ψ : L × B ≃ P` with
`Ψ (g • z, b) = g • Ψ (z, b)` induces the diffeomorphism `(L ⧸ G) × B ≃ P ⧸ G` sending `([z], b)`
to `[Ψ (z, b)]`. -/
def orbitRelQuotientDiffeomorphOfProd (Ψ : (L × B) ≃ₘ⟮IL.prod IB, IP⟯ P)
    (hΨ : ∀ (g : G) z b, Ψ (g • z, b) = g • Ψ (z, b)) :
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G IP P
    (MulAction.orbitRel.Quotient G L × B) ≃ₘ⟮𝓘(ℝ, QuotientModelSpace E EL).prod IB,
      𝓘(ℝ, QuotientModelSpace E EP)⟯ MulAction.orbitRel.Quotient G P :=
  letI := orbitRelQuotientChartedSpace I G IL L
  letI := orbitRelQuotientChartedSpace I G IP P
  have hsymm (g : G) (x : P) : Ψ.symm (g • x) = (g • (Ψ.symm x).1, (Ψ.symm x).2) := by
    have h := hΨ g (Ψ.symm x).1 (Ψ.symm x).2
    rw [Prod.mk.eta, Ψ.apply_symm_apply] at h
    rw [← h, Ψ.symm_apply_apply]
  let π : L → MulAction.orbitRel.Quotient G L := Quotient.mk (MulAction.orbitRel G L)
  let forward : MulAction.orbitRel.Quotient G L × B → MulAction.orbitRel.Quotient G P := fun q ↦
    TauCeti.MulAction.orbitRelQuotientLift
      (fun z ↦ Quotient.mk (MulAction.orbitRel G P) (Ψ (z, q.2)))
      (fun g z ↦ by rw [hΨ]; exact MulAction.orbitRel.Quotient.quotient_smul_eq) q.1
  let backward : MulAction.orbitRel.Quotient G P → MulAction.orbitRel.Quotient G L × B :=
    TauCeti.MulAction.orbitRelQuotientLift (fun x ↦ (π (Ψ.symm x).1, (Ψ.symm x).2))
      (fun g x ↦ by
        rw [hsymm]; exact Prod.ext MulAction.orbitRel.Quotient.quotient_smul_eq rfl)
  { toFun := forward
    invFun := backward
    left_inv := by
      rintro ⟨q, b⟩
      induction q using Quotient.inductionOn with
      | h z => simp [forward, backward, π]
    right_inv := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h x => simp [forward, backward, π]
    contMDiff_toFun := by
      -- Descend along the surjective submersion `(z, b) ↦ ([z], b)`.
      have hπ : IsSubmersion (IL.prod IB) (𝓘(ℝ, QuotientModelSpace E EL).prod IB) ∞
          (Prod.map π (id : B → B)) :=
        (isSubmersion_quotientMk (I := I) (G := G) (I' := IL) (M := L)).prodMap .id
      refine (hπ.contMDiff_comp_iff (Quotient.mk_surjective.prodMap surjective_id) le_rfl).1 ?_
      exact ((contMDiff_quotientMk (I := I) (G := G) (I' := IP) (M := P)).comp Ψ.contMDiff).congr
        fun p ↦ TauCeti.MulAction.orbitRelQuotientLift_mk p.1
    contMDiff_invFun := by
      refine (contMDiff_orbitRelQuotientLift_iff le_rfl).2 ?_
      exact ((contMDiff_quotientMk (I := I) (G := G) (I' := IL) (M := L)).comp
        (contMDiff_fst.comp Ψ.symm.contMDiff)).prodMk (contMDiff_snd.comp Ψ.symm.contMDiff) }

variable (Ψ : (L × B) ≃ₘ⟮IL.prod IB, IP⟯ P) (hΨ : ∀ (g : G) z b, Ψ (g • z, b) = g • Ψ (z, b))

/-- `orbitRelQuotientDiffeomorphOfProd` sends `([z], b)` to `[Ψ (z, b)]`. -/
@[simp]
theorem orbitRelQuotientDiffeomorphOfProd_mk (z : L) (b : B) :
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G IP P
    orbitRelQuotientDiffeomorphOfProd I Ψ hΨ (Quotient.mk (MulAction.orbitRel G L) z, b) =
      Quotient.mk (MulAction.orbitRel G P) (Ψ (z, b)) :=
  TauCeti.MulAction.orbitRelQuotientLift_mk z

/-- The inverse of `orbitRelQuotientDiffeomorphOfProd` sends `[x]` to `([z], b)`, where
`(z, b) = Ψ⁻¹ x`. -/
@[simp]
theorem orbitRelQuotientDiffeomorphOfProd_symm_mk (x : P) :
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G IP P
    (orbitRelQuotientDiffeomorphOfProd I Ψ hΨ).symm (Quotient.mk (MulAction.orbitRel G P) x) =
      (Quotient.mk (MulAction.orbitRel G L) (Ψ.symm x).1, (Ψ.symm x).2) :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

end ProperSMul
