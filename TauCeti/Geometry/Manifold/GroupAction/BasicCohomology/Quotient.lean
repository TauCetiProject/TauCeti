/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
import TauCeti.Geometry.Manifold.DeRham.Subcomplex.OfBijOn
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form

/-!
# Basic cohomology of a free proper action is the de Rham cohomology of the quotient

Let a finite-dimensional Lie group `G` act smoothly, freely and properly on a boundaryless manifold
`M`. The orbit space `M ⧸ G` is a manifold, and a form on `M` is basic exactly when it is the
pullback of a form on `M ⧸ G` along the orbit projection `π`
(`TauCeti.bijOn_mpullback_quotientMk_basicForms`): pullbacks along `π` are basic because
`π (g • x) = π x`, and conversely basic forms descend
(`ProperSMul.existsUnique_mpullback_quotientMk_eq`). Since pullback commutes with the exterior
derivative, `π^*` is an isomorphism `H^k(M ⧸ G) ≃ H^k_bas(M)`
(`TauCeti.basicCohomology.quotientEquiv`). This is the sense in which basic cohomology extends the
de Rham cohomology of the quotient to actions that are not free.

## Main definitions

* `TauCeti.basicCohomology.quotientEquiv`: the isomorphism `H^k(M ⧸ G) ≃ H^k_bas(M)`.

## Main results

* `TauCeti.bijOn_mpullback_quotientMk_basicForms`: the basic forms are the pullbacks of the forms on
  the orbit space, each of a unique one.
* `TauCeti.exists_closedForms_mpullback_quotientMk_eq`: closed basic forms descend to closed forms.
* `TauCeti.basicCohomology.quotientEquiv_mk`,
  `TauCeti.basicCohomology.quotientEquiv_symm_mk_eq`: the isomorphism and its inverse on classes.

## References

* W. Greub, S. Halperin and R. Vanstone, *Connections, Curvature, and Cohomology*, Volume II,
  Academic Press, 1973, Chapter VI.
-/

public section

noncomputable section

open Set Function ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]

/-- For a free proper action, the forms pulled back from the orbit space `M ⧸ G` are basic. -/
theorem mpullback_quotientMk_mem_basicForms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ β : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) V k,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) β ∈
          basicForms I G I' M V k := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  intro β
  -- The orbit projection takes the same values along `(g, x) ↦ x` and `(g, x) ↦ g • x`.
  rw [mem_basicForms_iff_mpullback_snd_eq, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _
    (funext fun _ : G × M ↦ MulAction.orbitRel.Quotient.quotient_smul_eq.symm) β

/-- **Basic forms are the forms on the quotient.** For a free proper action, pullback along the
orbit projection is a bijection from the forms on `M ⧸ G` onto the basic forms on `M`. -/
theorem bijOn_mpullback_quotientMk_basicForms (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    BijOn (SmoothForm.mpullback (F := V) (k := k) (Quotient.mk (MulAction.orbitRel G M))
      (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M))) univ
        (basicForms I G I' M V k) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  refine ⟨fun β _ ↦ mpullback_quotientMk_mem_basicForms β,
    ((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).mpullback_injective
      Quotient.mk_surjective).injOn, fun α hα ↦ ?_⟩
  obtain ⟨β, hβ, -⟩ :=
    existsUnique_mpullback_quotientMk_eq (mem_basicForms.1 hα).1 (mem_basicForms.1 hα).2
  exact ⟨β, mem_univ β, hβ⟩

namespace basicCohomology

variable (I G I' M) in
/-- **Basic cohomology of a free proper action is the de Rham cohomology of the quotient.** For a
free proper smooth action of a Lie group `G` on `M`, pullback along the orbit projection is an
isomorphism `H^k(M ⧸ G) ≃ H^k_bas(M)`. -/
def quotientEquiv (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    deRhamCohomology 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) k ≃ₗ[ℝ]
      basicCohomology I G I' M k :=
  letI := orbitRelQuotientChartedSpace I G I' M
  DeRhamSubcomplex.deRhamEquivOfBijOn (Quotient.mk (MulAction.orbitRel G M))
    (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M))
    (fun k ↦ by simpa only [basicSubcomplex_forms] using
      bijOn_mpullback_quotientMk_basicForms (I := I) (G := G) (I' := I') (M := M) ℝ k) k

/-- The isomorphism `H^k(M ⧸ G) ≃ H^k_bas(M)` sends the class of a closed form `φ` to the class of
its pullback along the orbit projection. -/
@[simp]
theorem quotientEquiv_mk (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ φ : closedForms 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) k,
      quotientEquiv I G I' M k (deRhamCohomology.mk _ k φ) =
        mk I G _ (mpullback_quotientMk_mem_basicForms φ.val)
          (by simpa only [closedForms.coe_mpullback] using
            (mem_closedForms_iff_mextDerivₗ_eq_zero I' _).1 (closedForms.mpullback _
              (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) k φ).property) :=
  letI := orbitRelQuotientChartedSpace I G I' M
  fun φ ↦ (DeRhamSubcomplex.deRhamEquivOfBijOn_mk (S := basicSubcomplex I G I' M)
    (Quotient.mk (MulAction.orbitRel G M))
    (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) _ k φ).trans (mk_def _ _ _).symm

/-- Every closed basic form of a free proper action is the pullback along the orbit projection of a
closed form on the orbit space. -/
theorem _root_.TauCeti.exists_closedForms_mpullback_quotientMk_eq {k : ℕ} {α : SmoothForm I' M ℝ k}
    (hα : α ∈ basicForms I G I' M ℝ k) (hdα : mextDerivₗ I' k α = 0) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃ φ : closedForms 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) k,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
        (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) φ.val = α := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  exact DeRhamSubcomplex.exists_closedForms_mpullback_eq (S := basicSubcomplex I G I' M)
    (by simpa only [basicSubcomplex_forms] using
      (bijOn_mpullback_quotientMk_basicForms (I := I) (G := G) (I' := I') (M := M) ℝ k).surjOn)
    ((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).mpullback_injective
      Quotient.mk_surjective)
    (DeRhamSubcomplex.mem_closedForms.2 ⟨by rwa [basicSubcomplex_forms], hdα⟩)

/-- The class on `M ⧸ G` of a closed basic form `α` is the class of any closed form whose pullback
along the orbit projection is `α`. -/
theorem quotientEquiv_symm_mk_eq {k : ℕ} {α : SmoothForm I' M ℝ k}
    (hα : α ∈ basicForms I G I' M ℝ k) (hdα : mextDerivₗ I' k α = 0) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∀ φ : closedForms 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G M) k,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G M))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := M)) φ.val = α →
        (quotientEquiv I G I' M k).symm (mk I G α hα hdα) = deRhamCohomology.mk _ k φ := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  intro φ hφ
  rw [mk_def]
  exact DeRhamSubcomplex.deRhamEquivOfBijOn_symm_mk_eq (S := basicSubcomplex I G I' M) _ _ _ _ φ hφ

end basicCohomology

end TauCeti
