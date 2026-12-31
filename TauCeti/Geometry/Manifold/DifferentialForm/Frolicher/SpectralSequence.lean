/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.FirstPage
public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Convergence
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Vanishing

/-!
# The Frölicher spectral sequence

Apply the spectral sequence of a decreasing filtration to the complex de Rham complex
filtered by holomorphic degree. The construction extends the complex by zero to negative
degrees. Its first page is numbered one, with entry `(p,q)` in total degree `p + q`.
The corresponding entry of the underlying increasing filtration is on page two at
`(2p + q + 1, -p - 1)`.

* `dolbeaultEquiv` identifies the first page with Dolbeault cohomology.
* `dolbeaultEquiv_d` and `firstDifferential_mk` compute the first differential by `∂`.
* `abutmentEquiv` identifies every sufficiently late entry with the corresponding
  graded piece of the Hodge filtration on complex de Rham cohomology.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, IV, §11.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

open SmoothAlmostComplexStructure

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "J" => ofComplexManifold E M
local notation "A" => SmoothForm 𝓘(ℝ, E) M ℂ
local notation "𝓕" => filtration E M
local notation "e" => formEquiv E M

open CategoryTheory

section Differential

variable (p q : ℕ)

/-- First-page identification with specified filtration and total degrees. -/
def firstPageEquivOfEq {s : ℤ} {k : ℕ} (hs : s = p) (hk : k = p + q) :
    (𝓕).page 1 s k ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q := by
  subst s k
  exact firstPageEquiv E M p q

/-- The Dolbeault class of a closed pure form whose total degree is given separately. -/
def classOfType {k : ℕ} (hk : k = p + q) (x : A k) (ht : x.IsOfType J p q)
    (hc : (J).delBar x = 0) : dolbeaultCohomology E M ℂ p q := by
  subst k
  exact dolbeaultCohomology.mk p q ⟨⟨x, ((J).mem_typeForms _ _ _).mpr ht⟩,
    (Dolbeault.mem_closedForms p q _).mpr hc⟩

/-- On a pure representative the first-page identification is the Dolbeault class map. -/
theorem firstPageEquivOfEq_mk {s : ℤ} {k : ℕ} (hs : s = p) (hk : k = p + q)
    (x : (𝓕).almostCycles 1 s k) {y : A k} (hxy : e k x.val = y)
    (ht : y.IsOfType J p q) (hc : (J).delBar y = 0) :
    firstPageEquivOfEq E M p q hs hk (Submodule.Quotient.mk x) =
      classOfType E M p q hk y ht hc := by
  subst s k
  unfold firstPageEquivOfEq classOfType
  rw [firstPageEquiv_mk]
  apply congrArg (dolbeaultCohomology.mk p q)
  apply Subtype.ext
  apply Subtype.ext
  rw [leadingCycle_val, component_val, hxy]
  exact ht.typeProjection_self

/-- The differential of the first page in Dolbeault coordinates. -/
def firstDifferential :
    dolbeaultCohomology E M ℂ p q →ₗ[ℂ] dolbeaultCohomology E M ℂ (p + 1) q :=
  (firstPageEquivOfEq E M (p + 1) q (s := ↑(p + 1 : ℕ)) (k := p + q + 1)
    (by omega) (by omega)).toLinearMap.comp
    (((𝓕).pageD 1 p (↑(p + 1 : ℕ)) (by omega) (p + q)).comp
      (firstPageEquiv E M p q).symm.toLinearMap)

private theorem pure_representative (z : Dolbeault.closedForms E M ℂ p q) :
    ∃ x : (𝓕).almostCycles 1 p (p + q),
      e (p + q) x.val = z.val.val ∧ leadingCycle E M p q x = z := by
  have ht := ((J).mem_typeForms _ _ _).mp z.val.property
  let y := (e (p + q)).symm z.val.val
  have he : e (p + q) y = z.val.val := (e _).apply_symm_apply _
  have hz : component E M p q y = z.val := by
    apply Subtype.ext
    rw [component_val, he, ht.typeProjection_self]
  have hy : y ∈ (𝓕).almostCycles 1 p (p + q) := by
    rw [mem_almostCycles_one_iff, mem_filtration_iff, he, hz]
    exact ⟨mem_column_of_isOfType ht, z.property⟩
  refine ⟨⟨y, hy⟩, he, Subtype.ext ?_⟩
  rw [leadingCycle_val]
  exact hz

/-- **The first Frölicher differential is induced by `∂`** on every Dolbeault class. -/
theorem firstDifferential_mk (z : Dolbeault.closedForms E M ℂ p q) :
    firstDifferential E M p q (dolbeaultCohomology.mk p q z) =
      classOfType E M (p + 1) q (k := p + q + 1) (by omega) ((J).del z.val.val)
        (((J).mem_typeForms _ _ _).mp z.val.property).del (by
          rw [delBar_del_ofComplexManifold, (Dolbeault.mem_closedForms _ _ _).mp z.property,
            map_zero, neg_zero]) := by
  obtain ⟨x, hx, hz⟩ := pure_representative E M p q z
  have h : (firstPageEquiv E M p q).symm (dolbeaultCohomology.mk p q z) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, firstPageEquiv_mk, hz]
  rw [firstDifferential, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, h,
    CochainComplex.SubmoduleFiltration.pageD_mk]
  apply firstPageEquivOfEq_mk
  rw [CochainComplex.SubmoduleFiltration.coe_almostCyclesD_apply, formEquiv_d, hx,
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    (Dolbeault.mem_closedForms _ _ _).mp z.property, add_zero]

end Differential

/-- The Frölicher spectral sequence of a complex manifold. The differential on page
`r` has bidegree `(r, 1 - r)`. -/
abbrev spectralSequence : CohomologicalSpectralSequence (ModuleCat ℂ) 1 :=
  (𝓕).spectralSequence

local notation "S" => spectralSequence E M

/-- The Dolbeault group in bidegree `(p,q)` is the first page of the column filtration. -/
def dolbeaultEquiv (p q : ℕ) :
    ((S).page 1).X (p, q) ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
  ((𝓕).spectralSequencePageXIso le_rfl p (p + q) q (by omega)).toLinearEquiv.trans
    (firstPageEquiv E M p q)

private theorem dolbeaultEquiv_apply (p q k : ℕ) (hk : k = p + q) (x : ((S).page 1).X (p, q)) :
    dolbeaultEquiv E M p q x =
      firstPageEquivOfEq E M p q rfl hk
        (((𝓕).spectralSequencePageXIso le_rfl p k q (by omega)).hom.hom x) := by
  subst k
  rfl

/-- In Dolbeault coordinates `d₁` is the map computed on representatives by
`firstDifferential_mk`. -/
theorem dolbeaultEquiv_d (p q : ℕ) (x : ((S).page 1).X (p, q)) :
    dolbeaultEquiv E M (p + 1) q ((((S).page 1).d (p, q) (↑(p + 1 : ℕ), q)).hom x) =
      firstDifferential E M p q (dolbeaultEquiv E M p q x) := by
  rw [dolbeaultEquiv_apply E M (p + 1) q (p + q + 1) (by omega),
    (𝓕).spectralSequencePageXIso_hom_d_apply le_rfl
      (by omega : (p : ℤ) + 1 = ↑(p + 1 : ℕ)) (by omega : (p : ℤ) + q = ↑(p + q : ℕ))
      (by omega : (↑(p + 1 : ℕ) : ℤ) + q = ↑(p + q + 1 : ℕ))]
  have h : (firstPageEquiv E M p q).symm (dolbeaultEquiv E M p q x) =
      ((𝓕).spectralSequencePageXIso le_rfl p (p + q) q (by omega)).hom.hom x :=
    (firstPageEquiv E M p q).symm_apply_apply _
  simp only [firstDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]

/-- The Frölicher spectral sequence converges to the associated graded of the Hodge
filtration. It is enough that `r` exceed both `p` and the complex dimension minus `p`. -/
def abutmentEquiv [FiniteDimensional ℂ E] (p q : ℕ) {r : ℤ}
    (hp : (p : ℤ) < r) (hn : (finrank ℂ E : ℤ) < p + r) :
    ((S).page r (by omega)).X (p, q) ≃ₗ[ℂ] HodgeGraded E M p (p + q) :=
  ((𝓕).spectralSequencePageXIso (by omega : 1 ≤ r) p (p + q) q (by omega)).toLinearEquiv.trans
    (stableEquiv E M hp (filtration_eq_bot E M (column_eq_bot_of_finrank_lt E M hn _)))

/-- On a complex manifold of dimension n there are no differentials from page n + 1
onwards. This bound does not require compactness. -/
theorem degeneratesAt_finrank_add_one [FiniteDimensional ℂ E] :
    (S).DegeneratesAt ((finrank ℂ E : ℤ) + 1) (by omega) := by
  rw [(𝓕).degeneratesAt_iff_pageD_eq_zero]
  intro r hr k s
  by_cases hs : s < 0
  · have := (𝓕).subsingleton_page_of_F_succ_eq_top
      (filtration_eq_top E M (by omega : s + 1 ≤ 0) k) r
    exact Subsingleton.elim _ _
  · have := (𝓕).subsingleton_page_of_F_eq_bot (filtration_eq_bot E M
      (column_eq_bot_of_finrank_lt E M (by omega : (finrank ℂ E : ℤ) < s + r) (k + 1))) r
    exact Subsingleton.elim _ _

end TauCeti.Frolicher
