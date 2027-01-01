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
* Earlier Lean calculations by raphaelreinauer for Theorem C(ii), project `TheoremCii`,
  modules `Dolbeault` and `Pages`. The representative computations underlying
  `dolbeaultEquiv_d` adapt `TheoremCii.firstPage_apply` and `TheoremCii.Filtered.dr_cls`.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Submodule Module

namespace TauCeti.Frolicher

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "𝓕" => filtration E M

open CategoryTheory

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

/-- The Dolbeault comparison first identifies the categorical entry with the
almost-cycle quotient, then takes the leading type. -/
theorem dolbeaultEquiv_apply (p q : ℕ) (x : ((S).page 1).X (p, q)) :
    dolbeaultEquiv E M p q x =
      firstPageEquiv E M p q
        (((𝓕).spectralSequencePageXIso le_rfl p (p + q) q (by omega)).hom.hom x) := by
  rw [dolbeaultEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]

private theorem dolbeaultEquiv_apply_of_eq (p q k : ℕ) (hk : k = p + q)
    (x : ((S).page 1).X (p, q)) :
    dolbeaultEquiv E M p q x =
      firstPageEquivOfEq E M p q rfl hk
        (((𝓕).spectralSequencePageXIso le_rfl p k q (by omega)).hom.hom x) := by
  subst k
  rw [firstPageEquivOfEq_rfl, dolbeaultEquiv_apply]

/-- In Dolbeault coordinates `d₁` is the map computed on representatives by
`firstDifferential_mk`. -/
theorem dolbeaultEquiv_d (p q : ℕ) (x : ((S).page 1).X (p, q)) :
    dolbeaultEquiv E M (p + 1) q ((((S).page 1).d (p, q) (↑(p + 1 : ℕ), q)).hom x) =
      firstDifferential E M p q (dolbeaultEquiv E M p q x) := by
  rw [dolbeaultEquiv_apply_of_eq E M (p + 1) q (p + q + 1) (by omega),
    (𝓕).spectralSequencePageXIso_hom_d_apply le_rfl
      (by omega : (p : ℤ) + 1 = ↑(p + 1 : ℕ)) (by omega : (p : ℤ) + q = ↑(p + q : ℕ))
      (by omega : (↑(p + 1 : ℕ) : ℤ) + q = ↑(p + q + 1 : ℕ))]
  have h : (firstPageEquiv E M p q).symm (dolbeaultEquiv E M p q x) =
      ((𝓕).spectralSequencePageXIso le_rfl p (p + q) q (by omega)).hom.hom x :=
    (firstPageEquiv E M p q).symm_apply_apply _
  rw [firstDifferential_apply, h]

/-- The Frölicher spectral sequence converges to the associated graded of the Hodge
filtration. It is enough that `r` exceed both `p` and the complex dimension minus `p`. -/
def abutmentEquiv [FiniteDimensional ℂ E] (p q : ℕ) {r : ℤ}
    (hp : (p : ℤ) < r) (hn : (finrank ℂ E : ℤ) < p + r) :
    ((S).page r (by omega)).X (p, q) ≃ₗ[ℂ] HodgeGraded E M p (p + q) :=
  ((𝓕).spectralSequencePageXIso (by omega : 1 ≤ r) p (p + q) q (by omega)).toLinearEquiv.trans
    (stableEquiv E M hp (filtration_eq_bot E M (column_eq_bot_of_finrank_lt E M hn _)))

/-- The abutment comparison identifies the entry with the almost-cycle quotient and
then takes the graded class of its stable representative. -/
theorem abutmentEquiv_apply [FiniteDimensional ℂ E] (p q : ℕ) {r : ℤ}
    (hp : (p : ℤ) < r) (hn : (finrank ℂ E : ℤ) < p + r)
    (x : ((S).page r (by omega)).X (p, q)) :
    abutmentEquiv E M p q hp hn x =
      stableEquiv E M hp (filtration_eq_bot E M (column_eq_bot_of_finrank_lt E M hn _))
        (((𝓕).spectralSequencePageXIso (by omega : 1 ≤ r) p (p + q) q (by omega)).hom.hom x) := by
  rw [abutmentEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]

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
