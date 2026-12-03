/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Data.Int.Interval
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Geometry.Manifold.Morse.Bott.HomologyFiltration

/-!
# The critical-value spectral sequence of the sheared torus

The Bott model `TauCeti.BottChainData.shearedTorus` of `cos θ` on the torus has two critical
circles, `C₀ = {θ = π}` of value `-1` and negative-normal rank `0`, and `C₁ = {θ = 0}` of value `1`
and rank `1`, both carrying chains `N` with boundary `∂`, and a single trajectory correspondence
`F : N → N` from `C₁` to `C₀`. Its Bott differential is `D (x, y) = (∂ x + F y, -∂ y)`. This file
computes the spectral sequence of the filtration of its Bott complex by critical values
(`TauCeti.BottChainData.spectralSequence`), for the levels `0` of `C₀` and `1` of `C₁` and the cut
values `q - 1`. As in `CochainComplex.spectralSequence`, the first page is the page numbered `2`,
and the object at `(p, q)` lies in the band `q` and in total degree `-(p + q)`.

* **Two bands.** The band `q` contains only the circle of level and rank `q`, so the first page
  lives in the bands `0` and `1` and vanishes where the circles have no chains
  (`TauCeti.BottChainData.isZero_shearedTorusSpectralSequence_page_two_X`). Every differential
  after the first one changes the band by at least two, so it vanishes
  (`CategoryTheory.SpectralSequence.degeneratesAt_two_of_isZero_of_d_eq_zero`).
* **The first differential.** It is the connecting map of the two bands: it sends the class of a
  cycle `y` of `C₁` to the class of `F y` in the homology of `C₀`. If `F = ∂ P + P ∂` for a map `P`
  raising the degree by one, as for the prism of the rotation of the sheared metric, then
  `F y = ∂ (P y)` is a boundary, so the first differential vanishes on the component homology
  although `F ≠ 0` on chains
  (`TauCeti.BottChainData.shearedTorusSpectralSequence_page_two_d_eq_zero`). Hence the spectral
  sequence degenerates at the first page, `E¹ = E^∞`
  (`TauCeti.BottChainData.shearedTorusSpectralSequence_degeneratesAt`,
  `TauCeti.BottChainData.shearedTorusPageXIso`).
* **The abutment.** The spectral sequence converges to the homology of the Bott complex
  (`TauCeti.BottChainData.shearedTorusPageXIsoGraded`): on late pages the object at `(p, q)` is the
  graded piece `F_(q+1) / F_q` of the critical-value filtration of the homology in total degree
  `-(p + q)`, with the extension data kept rather than split.
* **The cellular sheared torus.** For the cellular chains of the circle with `n` vertices and the
  rotation by `k` of its `n` steps, `F = (R_A)_* - id` is the boundary of the rotation prism
  (`TauCeti.circlePolygonBoundary_comp_circlePolygonPrism_add`), so the critical-value spectral
  sequence of `TauCeti.BottChainData.shearedTorusPolygonComplex` degenerates at the first page
  (`TauCeti.BottChainData.shearedTorusPolygonSpectralSequence_degeneratesAt`). Its pages and the
  graded pieces of its abutment vanish off the positions `(0, 0)`, `(-1, 0)`, `(-2, 1)` and
  `(-3, 1)` of the vertex and the edge of `C₀` and of `C₁`
  (`TauCeti.BottChainData.isZero_shearedTorusPolygonSpectralSequence_page_X`,
  `TauCeti.BottChainData.isZero_shearedTorusPolygonGraded`). In the classical homological indexing
  these are the positions `E_(0,0)`, `E_(0,1)`, `E_(1,0)` and `E_(1,1)`, as for the symmetric
  torus (`TauCeti.BottChainData.isZero_circleMappingTorusSpectralSequence_page_X`). For `n > 0` the
  abutment is the homology `H₀ = R`, `H₁ = R²`, `H₂ = R` of the sheared model, computed in
  `TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.Homology`.
* **The cells.** For `n > 0` each of the four positions carries `R`. The band of a circle contains
  no other circle, so its first page is the cellular homology `Hᵢ` of that circle
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoComponent`). Although the cellular
  boundaries of the circle with `n` vertices do not vanish, `H₀` and `H₁` of the circle are `R`, by
  the sum of the vertex coefficients and by the common edge coefficient of a cycle
  (`TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv`). Hence
  `E¹ = E^∞ = R` at the four cells
  (`TauCeti.BottChainData.shearedTorusPolygonFirstPageEquiv`,
  `TauCeti.BottChainData.shearedTorusPolygonPageEquiv`), and the graded pieces of the homology there
  are `R` (`TauCeti.BottChainData.shearedTorusPolygonGradedEquiv`): `H₀ = H₀(C₀)`, the homology
  `H₁` is an extension of `H₀(C₁)` by `F₁ H₁ = H₁(C₀)`, and `H₂ = H₁(C₁)`, the same grid as for the
  symmetric torus (`TauCeti.BottChainData.circleMappingTorusGradedEquiv`).

## Main definitions

* `TauCeti.BottChainData.shearedTorusSpectralSequence`: the critical-value spectral sequence of
  the model.
* `TauCeti.BottChainData.shearedTorusGraded`: the graded pieces of the critical-value filtration
  of the homology of the model.
* `TauCeti.BottChainData.shearedTorusPolygonSpectralSequence`: the critical-value spectral sequence
  of the cellular sheared torus.
* `TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv`: `H₀ = H₁ = R` for the cellular
  chains of a critical circle.
* `TauCeti.BottChainData.shearedTorusPolygonFirstPageEquiv`,
  `TauCeti.BottChainData.shearedTorusPolygonPageEquiv`,
  `TauCeti.BottChainData.shearedTorusPolygonGradedEquiv`: the first page, every later page and the
  graded pieces of the homology of the cellular sheared torus are `R` at the four cells.

## Main results

* `TauCeti.BottChainData.isZero_shearedTorusSpectralSequence_page_two_X`: the first page vanishes
  off the bands of the circles and the degrees of their chains.
* `TauCeti.BottChainData.shearedTorusSpectralSequence_page_two_d_eq_zero`: the first differential
  vanishes when `F = ∂ P + P ∂`.
* `TauCeti.BottChainData.shearedTorusSpectralSequence_degeneratesAt`: the spectral sequence then
  degenerates at the first page.
* `TauCeti.BottChainData.shearedTorusPageXIsoGraded`: convergence to the homology of the Bott
  complex.
* `TauCeti.BottChainData.shearedTorusPolygonSpectralSequence_degeneratesAt`: the spectral sequence
  of the cellular sheared torus degenerates at the first page.
* `TauCeti.BottChainData.isZero_shearedTorusPolygonSpectralSequence_page_X`,
  `TauCeti.BottChainData.isZero_shearedTorusPolygonGraded`: its pages and the graded pieces of its
  abutment vanish off the positions of the four cells.
* `TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv_moduleCatKerHomologyClass`: the
  class of a cycle of a critical circle is its cell coefficient.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {N : Type*} [AddCommGroup N] [Module R N]

/-! ### The spectral sequence of the model -/

section Model

variable (boundary : N →ₗ[R] N) (hboundary : boundary ∘ₗ boundary = 0) (F : N →ₗ[R] N)
  (hF : boundary ∘ₗ F = F ∘ₗ boundary) (S : ℤ → Submodule R N)
  (hboundaryS : ∀ j, ∀ x ∈ S j, boundary x ∈ S (j - 1)) (hFS : ∀ j, ∀ x ∈ S j, F x ∈ S j)

/-- **The pushforwards of the model strictly lower the real level**: the pushforward from `C` to
`D` vanishes when the level of `C` is at most that of `D`, as the critical-value filtration takes
the levels `0` of `C₀` and `1` of `C₁`. -/
theorem shearedTorus_pushforward_eq_zero_of_intCast_le (C D : Fin 2)
    (h : (((C : ℕ) : ℤ) : ℝ) ≤ (((D : ℕ) : ℤ) : ℝ)) :
    (shearedTorus boundary hboundary F hF).pushforward C D = 0 := by
  fin_cases C <;> fin_cases D <;> simp
  norm_num at h

/-- **The critical-value spectral sequence of the torus model** with correspondence `F`, for the
levels `0` of `C₀` and `1` of `C₁` and the cut values `q - 1`. -/
noncomputable abbrev shearedTorusSpectralSequence :=
  (shearedTorus boundary hboundary F hF).spectralSequence (fun C ↦ (((C : ℕ) : ℤ) : ℝ))
    (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF) (S := fun _ ↦ S)
    (shearedTorus_boundary_mem hboundary F hF hboundaryS)
    (shearedTorus_pushforward_mem hboundary hF hFS) (monotone_intCast_sub 1)

/-- **The first page of the model vanishes off the degrees of the chains.** The band `q` contains
only the circle of level `q`, of rank `q`, so the object at `(p, q)`, in total degree `-(p + q)`,
vanishes when `q` is not a level or when there are no chains of degree `-(p + q) - q`. -/
theorem isZero_shearedTorusSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : pq.2 = 0 ∨ pq.2 = 1 → S (-(pq.1 + pq.2) - pq.2) = ⊥) :
    IsZero (((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page 2).X
      pq) := by
  refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_)
    ((shearedTorus boundary hboundary F hF).spectralSequenceFirstPageXIso _ _ _ _ _ pq _
      (neg_neg _).symm)
  refine (shearedTorus boundary hboundary F hF).isZero_chainComplexOn_X _ _
    (shearedTorus_boundary_mem hboundary F hF hboundaryS)
    (shearedTorus_pushforward_mem hboundary hF hFS) fun C hC ↦ ?_
  rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff] at hC
  rw [shearedTorus_rank, hC]
  exact h (by fin_cases C <;> simp at hC <;> omega)

/-- **The first page of the model vanishes outside the bands `0` and `1`** of the two circles. -/
theorem isZero_shearedTorusSpectralSequence_page_two_X_of_snd_ne (pq : ℤ × ℤ)
    (h : pq.2 ≠ 0 ∧ pq.2 ≠ 1) :
    IsZero (((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page 2).X
      pq) :=
  isZero_shearedTorusSpectralSequence_page_two_X boundary hboundary F hF S hboundaryS hFS pq
    fun h' ↦ (h'.elim h.1 h.2).elim

/-- **The Bott differential of a set of circles of the model, on `C₀`**: it is `∂ x + F y` if the
set contains both circles, and `∂ x` otherwise. -/
@[simp high]
theorem restrict_differential_shearedTorus_apply_zero (p : Fin 2 → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (shearedTorus boundary hboundary F hF).pushforward E D ∘ₗ
        (shearedTorus boundary hboundary F hF).pushforward C E = 0) (x : Fin 2 → N) :
    ((shearedTorus boundary hboundary F hF).restrict p hp).differential x 0 =
      boundary (x 0) + if p 1 ∧ p 0 then F (x 1) else 0 := by
  rw [restrict_differential_apply]
  simp [correspondence_shearedTorus_of_ne]

/-- **The Bott differential of a set of circles of the model, on `C₁`**, is the shifted boundary
`-∂ y`. -/
@[simp high]
theorem restrict_differential_shearedTorus_apply_one (p : Fin 2 → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (shearedTorus boundary hboundary F hF).pushforward E D ∘ₗ
        (shearedTorus boundary hboundary F hF).pushforward C E = 0) (x : Fin 2 → N) :
    ((shearedTorus boundary hboundary F hF).restrict p hp).differential x 1 = -boundary (x 1) := by
  rw [restrict_differential_apply]
  simp [correspondence_shearedTorus_of_ne]

/-- On a set of circles containing `C₀` but not `C₁`, the Bott differential of the chain `P y` on
`C₀` is the part on `C₀` of the Bott differential of a chain `(0, y)` with `∂ y = 0`, when
`F = ∂ P + P ∂`: both are `∂ (P y) = F y`. -/
private theorem restrict_differential_shearedTorus_single_zero (p : Fin 2 → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (shearedTorus boundary hboundary F hF).pushforward E D ∘ₗ
        (shearedTorus boundary hboundary F hF).pushforward C E = 0) (h₀ : p 0) (h₁ : ¬p 1)
    {P : N →ₗ[R] N} (hP : boundary ∘ₗ P + P ∘ₗ boundary = F) (x : Fin 2 → N) (hx₀ : x 0 = 0)
    (hx₁ : boundary (x 1) = 0) :
    ((shearedTorus boundary hboundary F hF).restrict p hp).differential (Pi.single 0 (P (x 1))) =
      restrictProj R p ((shearedTorus boundary hboundary F hF).differential x) := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [restrict_differential_shearedTorus_apply_zero, restrictProj_apply,
      differential_shearedTorus_apply_zero, hx₀, ← hP]
    simp [h₀, h₁, hx₁]
  · rw [restrict_differential_shearedTorus_apply_one, restrictProj_apply]
    simp [h₁]

/-- A cycle of total degree `k + 1` of a set of circles of the model containing `C₁` but not `C₀`
is a chain `(0, y)` with `y` of degree `k` and `∂ y = 0`. -/
private theorem shearedTorus_cycle_of_not_zero_of_one (p : Fin 2 → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (shearedTorus boundary hboundary F hF).pushforward E D ∘ₗ
        (shearedTorus boundary hboundary F hF).pushforward C E = 0) (h₀ : ¬p 0) (h₁ : p 1) {k : ℤ}
    (x : ((shearedTorus boundary hboundary F hF).restrict p hp).totalDegree
      (restrictGrading p fun _ ↦ S) (k + 1))
    (hx : ((shearedTorus boundary hboundary F hF).restrict p hp).differential x.val = 0) :
    x.val 0 = 0 ∧ x.val 1 ∈ S k ∧ boundary (x.val 1) = 0 := by
  have hmem := (mem_totalDegree_iff _ _).1 x.property
  refine ⟨eq_zero_of_mem_restrictGrading _ (hmem 0) h₀, ?_, ?_⟩
  · have h := hmem 1
    rw [restrictGrading_of_pos _ h₁, restrict_rank, shearedTorus_rank] at h
    simpa using h
  · have h := congrFun hx 1
    rw [restrict_differential_shearedTorus_apply_one] at h
    exact neg_eq_zero.1 h

variable {P : N →ₗ[R] N} (hPS : ∀ j, ∀ x ∈ S j, P x ∈ S (j + 1))
  (hP : boundary ∘ₗ P + P ∘ₗ boundary = F)

include hPS in
/-- On a set of circles containing `C₀`, the chain `P y` on `C₀` has total degree `k + 1` when `y`
has degree `k`. -/
private theorem single_zero_mem_totalDegree_shearedTorus (p : Fin 2 → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (shearedTorus boundary hboundary F hF).pushforward E D ∘ₗ
        (shearedTorus boundary hboundary F hF).pushforward C E = 0) (h₀ : p 0) {k : ℤ} {y : N}
    (hy : y ∈ S k) :
    Pi.single 0 (P y) ∈ ((shearedTorus boundary hboundary F hF).restrict p hp).totalDegree
      (restrictGrading p fun _ ↦ S) (k + 1) := by
  refine (mem_totalDegree_iff _ _).2 (Fin.forall_fin_two.2 ⟨?_, by simp⟩)
  rw [restrictGrading_of_pos _ h₀]
  simpa using hPS _ _ hy

include hPS hP in
/-- **The first differential of the model vanishes when `F` is null-homotopic.** It is the
connecting map from the band of `C₁` to that of `C₀`, which sends the class of a cycle `y` of `C₁`
to the class of `F y` on `C₀`. If `F = ∂ P + P ∂` with `P` raising the degree by one, then
`F y = ∂ (P y)` since `∂ y = 0`, so this class vanishes, although `F` need not vanish on chains. -/
theorem shearedTorusSpectralSequence_page_two_d_eq_zero (p : ℤ) :
    ((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page 2).d
      (p, 0 + 1) (p + 2, 0) = 0 := by
  set B := shearedTorus boundary hboundary F hF
  have hv := shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF
  have hbS := shearedTorus_boundary_mem hboundary F hF hboundaryS
  have hpS := shearedTorus_pushforward_mem hboundary hF hFS
  -- the complexes of the bands of `C₁` and of `C₀`
  set K₁ := B.complexOn _ hv hbS hpS (Ioc (((0 + 1 : ℤ) : ℝ) - 1) (((0 + 1 + 1 : ℤ) : ℝ) - 1))
  set K₀ := B.complexOn _ hv hbS hpS (Ioc (((0 : ℤ) : ℝ) - 1) (((0 + 1 : ℤ) : ℝ) - 1))
  refine B.spectralSequence_page_two_d_eq_zero _ hv hbS hpS (monotone_intCast_sub 1) p 0 (-p - 2)
    (by ring) fun z ↦ ?_
  -- the cycle `z` is a chain `(0, y)` on `C₁` with `y` of degree `-p - 2` and `∂ y = 0`
  have hcyc := congrArg Subtype.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (K₁.iCycles_d (-p - 2 + 1) (-p - 2))) z)
  generalize hzc : (K₁.iCycles (-p - 2 + 1)).hom z = zc at hcyc
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hzc, ModuleCat.hom_zero, LinearMap.zero_apply]
    at hcyc
  replace hcyc := (B.chainComplexOn_d_apply _ _ hbS hpS (-p - 2) zc).symm.trans hcyc
  -- The right side of `hcyc` is the zero of the submodule `K₁.X (-p - 2)` of the chains, which is
  -- the zero chain by definition. `ZeroMemClass.coe_zero` does not apply syntactically, since that
  -- zero comes from the `ModuleCat` structure, so `hcyc` is used up to this unfolding.
  obtain ⟨hz0, hy, hdy⟩ := shearedTorus_cycle_of_not_zero_of_one boundary hboundary F hF S _ _
    (by norm_num) (by norm_num) zc hcyc
  -- the chain `w = P y` on `C₀`, of total degree `-p - 1`, has boundary `F y`, the part on `C₀` of
  -- the Bott differential of `z`, so this part is the boundary of `w` and its class vanishes
  let w : K₀.X (-p - 2 + 1) :=
    ⟨Pi.single 0 (P (zc.val 1)), single_zero_mem_totalDegree_shearedTorus boundary hboundary F hF
      S hPS _ _ (by norm_num) hy⟩
  refine ⟨(K₀.toCycles (-p - 2 + 1) (-p - 2)).hom w, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, toCycles_i, chainComplexOn_d_apply]
    exact restrict_differential_shearedTorus_single_zero boundary hboundary F hF _ _
      (by norm_num) (by norm_num) hP _ hz0 hdy
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, toCycles_comp_homologyπ, ModuleCat.hom_zero,
      LinearMap.zero_apply]

include hPS hP in
/-- **The spectral sequence of the model degenerates at the first page** when `F = ∂ P + P ∂` for a
map `P` raising the degree by one: every differential of every page vanishes. The first
differential vanishes since `F` is null-homotopic, and every later differential changes the band by
at least two, while the first page lives in the bands `0` and `1`. -/
theorem shearedTorusSpectralSequence_degeneratesAt :
    (shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).DegeneratesAt 2 :=
  SpectralSequence.degeneratesAt_two_of_isZero_of_d_eq_zero _ 0
    (fun pq h₀ h₁ ↦ isZero_shearedTorusSpectralSequence_page_two_X_of_snd_ne boundary hboundary F
      hF S hboundaryS hFS pq ⟨h₀, by simpa using h₁⟩)
    (shearedTorusSpectralSequence_page_two_d_eq_zero boundary hboundary F hF S hboundaryS hFS
      hPS hP)

/-- **`E¹ = E^∞` for the model** when `F = ∂ P + P ∂`. On every page `r ≥ 2` the object at
`(p, q)` is that of the first page (numbered `2`), since every differential vanishes. -/
noncomputable def shearedTorusPageXIso (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page r).X pq ≅
      ((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page 2).X pq :=
  ((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).pageXIsoOfStabilises
    pq 2 le_rfl ((shearedTorusSpectralSequence_degeneratesAt boundary hboundary F hF S hboundaryS
      hFS hPS hP).stabilisesAt pq) r hr).symm

/-! ### The abutment -/

/-- **The graded pieces of the critical-value filtration of the homology of the model.** The
object at `(p, q)` is the graded piece `F_(q+1) / F_q` of the filtration of the abutment in degree
`p + q`, which is the homology of the Bott complex in total degree `-(p + q)`
(`TauCeti.BottChainData.filtrationAbutmentIso`). -/
noncomputable abbrev shearedTorusGraded (pq : ℤ × ℤ) : ModuleCat R :=
  cokernel ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
    ((shearedTorus boundary hboundary F hF).monotone_filtration (fun C ↦ (((C : ℕ) : ℤ) : ℝ))
      (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF) (S := fun _ ↦ S)
      (shearedTorus_boundary_mem hboundary F hF hboundaryS)
      (shearedTorus_pushforward_mem hboundary hF hFS)
      (monotone_intCast_sub 1)))).abutmentFiltrationMap pq.2 (pq.1 + pq.2))

/-- **Convergence for the model.** On every page `r ≥ 2` with `q ≤ r - 2` and `3 - r ≤ q`, the
object at `(p, q)` is the graded piece of the critical-value filtration of the homology at
`(p, q)`: the cut values `q - 1` lie below both levels for `q = 0` and above both for `q = 2`. -/
noncomputable def shearedTorusPageXIsoGraded (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hr₀ : pq.2 ≤ r - 2) (hr₁ : 3 - r ≤ pq.2) :
    ((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page r).X pq ≅
      shearedTorusGraded boundary hboundary F hF S hboundaryS hFS pq :=
  (shearedTorus boundary hboundary F hF).spectralSequencePageXIsoGraded _
    (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF)
    (shearedTorus_boundary_mem hboundary F hF hboundaryS)
    (shearedTorus_pushforward_mem hboundary hF hFS) (monotone_intCast_sub 1) (q₀ := 0) (q₁ := 2)
    (fun C ↦ by fin_cases C <;> norm_num) (fun C ↦ by fin_cases C <;> norm_num) r hr pq
    (by lia) (by lia)

/-- **A graded piece of the homology of the model vanishes where the first page does**
(`TauCeti.BottChainData.isZero_graded_of_isZero_page_two`). -/
theorem isZero_shearedTorusGraded_of_isZero_page_two (pq : ℤ × ℤ)
    (h : IsZero (((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).page 2).X
      pq)) :
    IsZero (shearedTorusGraded boundary hboundary F hF S hboundaryS hFS pq) :=
  (shearedTorus boundary hboundary F hF).isZero_graded_of_isZero_page_two _
    (shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF)
    (shearedTorus_boundary_mem hboundary F hF hboundaryS)
    (shearedTorus_pushforward_mem hboundary hF hFS) (monotone_intCast_sub 1) (q₀ := 0) (q₁ := 2)
    (fun C ↦ by fin_cases C <;> norm_num) (fun C ↦ by fin_cases C <;> norm_num) pq h

/-- **The graded pieces of the homology of the model vanish outside the bands `0` and `1`.** -/
theorem isZero_shearedTorusGraded_of_snd_ne (pq : ℤ × ℤ) (h : pq.2 ≠ 0 ∧ pq.2 ≠ 1) :
    IsZero (shearedTorusGraded boundary hboundary F hF S hboundaryS hFS pq) :=
  isZero_shearedTorusGraded_of_isZero_page_two boundary hboundary F hF S hboundaryS hFS pq
    (isZero_shearedTorusSpectralSequence_page_two_X_of_snd_ne boundary hboundary F hF S
      hboundaryS hFS pq h)

end Model

/-! ### The cellular sheared torus -/

section Polygon

variable (R) (n k : ℕ)

/-- **The critical-value spectral sequence of the cellular sheared torus**: that of the Bott model
with the cellular chains of the circle with `n` vertices on both critical circles and the
correspondence `(R_A)_* - id` for the rotation by `k` of the `n` steps, whose Bott complex is
`TauCeti.BottChainData.shearedTorusPolygonComplex`. -/
noncomputable abbrev shearedTorusPolygonSpectralSequence :=
  shearedTorusSpectralSequence (circlePolygonBoundary R n)
    (circlePolygonBoundary_comp_circlePolygonBoundary R n)
    (circlePolygonRotation R n k - LinearMap.id)
    (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)
    (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
    (fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
    (fun _ _ hx ↦ (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
      (circlePolygonRotation_mem_sphereCellGrading k hx) hx)

variable {R}

/-- **The first page of the cellular sheared torus vanishes off the positions of the four cells**:
`(0, 0)` and `(-1, 0)`, the vertices and the edges of `C₀`, and `(-2, 1)` and `(-3, 1)`, the
vertices and the edges of `C₁`. -/
theorem isZero_shearedTorusPolygonSpectralSequence_page_two_X (pq : ℤ × ℤ) (h₀ : pq ≠ (0, 0))
    (h₁ : pq ≠ (-1, 0)) (h₂ : pq ≠ (-2, 1)) (h₃ : pq ≠ (-3, 1)) :
    IsZero (((shearedTorusPolygonSpectralSequence R n k).page 2).X pq) := by
  refine isZero_shearedTorusSpectralSequence_page_two_X _ _ _ _ _ _ _ pq fun hq ↦
    sphereCellGrading_eq_bot ?_ ?_ <;>
  · obtain ⟨p, q⟩ := pq
    simp only [ne_eq, Prod.mk.injEq] at h₀ h₁ h₂ h₃ hq ⊢
    omega

/-- **The critical-value spectral sequence of the cellular sheared torus degenerates at the first
page.** The correspondence `(R_A)_* - id` is nonzero on chains unless `k ≡ 0 (mod n)`
(`TauCeti.circlePolygonRotation_eq_id_iff`), but it is the boundary `∂ P + P ∂` of the rotation
prism (`TauCeti.circlePolygonBoundary_comp_circlePolygonPrism_add`), so the first differential
vanishes on the homology of the critical circles, and so does every later one. -/
theorem shearedTorusPolygonSpectralSequence_degeneratesAt :
    (shearedTorusPolygonSpectralSequence R n k).DegeneratesAt 2 :=
  shearedTorusSpectralSequence_degeneratesAt _ _ _ _ _ _ _
    (fun _ _ ↦ circlePolygonPrism_mem_sphereCellGrading k)
    (circlePolygonBoundary_comp_circlePolygonPrism_add R n k)

/-- **Every page of the cellular sheared torus vanishes off the positions of the four cells.** -/
theorem isZero_shearedTorusPolygonSpectralSequence_page_X (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h₀ : pq ≠ (0, 0)) (h₁ : pq ≠ (-1, 0)) (h₂ : pq ≠ (-2, 1)) (h₃ : pq ≠ (-3, 1)) :
    IsZero (((shearedTorusPolygonSpectralSequence R n k).page r).X pq) :=
  (shearedTorusPolygonSpectralSequence R n k).isZero_page_X_of_le le_rfl
    (isZero_shearedTorusPolygonSpectralSequence_page_two_X n k pq h₀ h₁ h₂ h₃) r hr

/-- **The graded pieces of the critical-value filtration of the homology of the cellular sheared
torus vanish off the positions of the four cells.** -/
theorem isZero_shearedTorusPolygonGraded (pq : ℤ × ℤ) (h₀ : pq ≠ (0, 0)) (h₁ : pq ≠ (-1, 0))
    (h₂ : pq ≠ (-2, 1)) (h₃ : pq ≠ (-3, 1)) :
    IsZero (shearedTorusGraded (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n)
      (circlePolygonRotation R n k - LinearMap.id)
      (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)
      (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
      (fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
      (fun _ _ hx ↦ (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
        (circlePolygonRotation_mem_sphereCellGrading k hx) hx) pq) :=
  isZero_shearedTorusGraded_of_isZero_page_two _ _ _ _ _ _ _ pq
    (isZero_shearedTorusPolygonSpectralSequence_page_two_X n k pq h₀ h₁ h₂ h₃)

end Polygon

/-! ### The cellular homology of a critical circle -/

section CircleHomology

variable (R) (n : ℕ) (F : (ZMod n → R) × (ZMod n → R) →ₗ[R] (ZMod n → R) × (ZMod n → R))
  (hF : circlePolygonBoundary R n ∘ₗ F = F ∘ₗ circlePolygonBoundary R n)

/-- The cellular chains of a critical circle of the cellular torus model with correspondence `F`. -/
private noncomputable abbrev polygonChains (C : Fin 2) : ChainComplex (ModuleCat R) ℤ :=
  (shearedTorus (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n) F hF).componentChains
      (S := fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
      (shearedTorus_boundary_mem _ F hF fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading) C

/-- A chain of a critical circle, read as a cellular chain of the circle. -/
private noncomputable def polygonChainsVal (C : Fin 2) (d : ℤ) :
    (polygonChains R n F hF C).X d →ₗ[R] (ZMod n → R) × (ZMod n → R) :=
  (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d).subtype

-- the chains of a circle are the graded submodule `sphereCellGrading`, so this holds by definition
private theorem polygonChainsVal_apply (C : Fin 2) (d : ℤ) (x : (polygonChains R n F hF C).X d) :
    polygonChainsVal R n F hF C d x =
      (x : sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d).val :=
  (rfl)

private theorem polygonChainsVal_injective (C : Fin 2) (d : ℤ) :
    Function.Injective (polygonChainsVal R n F hF C d) :=
  Subtype.val_injective

private theorem polygonChainsVal_mem (C : Fin 2) (d : ℤ) (x : (polygonChains R n F hF C).X d) :
    polygonChainsVal R n F hF C d x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d :=
  x.property

/-- The chain of a critical circle given by a cellular chain of degree `d`. -/
private def polygonChainsMk (C : Fin 2) (d : ℤ) (y : (ZMod n → R) × (ZMod n → R))
    (hy : y ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d) :
    (polygonChains R n F hF C).X d :=
  (⟨y, hy⟩ : sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d)

private theorem polygonChainsVal_mk (C : Fin 2) (d : ℤ) (y : (ZMod n → R) × (ZMod n → R))
    (hy : y ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d) :
    polygonChainsVal R n F hF C d (polygonChainsMk R n F hF C d y hy) = y :=
  (rfl)

/-- The differential of the chains of a critical circle is the cellular boundary. -/
private theorem polygonChainsVal_d (C : Fin 2) {d e : ℤ} (hde : d = e + 1)
    (x : (polygonChains R n F hF C).X d) :
    polygonChainsVal R n F hF C e (((polygonChains R n F hF C).d d e).hom x) =
      circlePolygonBoundary R n (polygonChainsVal R n F hF C d x) := by
  have h := (shearedTorus (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n) F hF).componentChains_d_apply
    (S := fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
    (shearedTorus_boundary_mem _ F hF fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading) C hde x
  rw [shearedTorus_boundary] at h
  -- `h` reads the chains as elements of `sphereCellGrading`, which `polygonChainsVal` unfolds to
  exact h

/-- A critical circle has no nonzero chains outside the degrees `0` and `1`. -/
private theorem polygonChains_X_eq_zero (C : Fin 2) {d : ℤ} (h₀ : d ≠ 0) (h₁ : d ≠ 1)
    (x : (polygonChains R n F hF C).X d) : x = 0 :=
  polygonChainsVal_injective R n F hF C d (by
    rw [map_zero]
    exact (Submodule.mem_bot R).1 (sphereCellGrading_eq_bot (R := R) (V := ZMod n → R)
      (E := ZMod n → R) h₀ h₁ ▸ polygonChainsVal_mem R n F hF C d x))

variable [NeZero n]

/-- The cell coefficient of the cycles of degree `d` of a critical circle. -/
private noncomputable def polygonCellCoeff (C i : Fin 2) (d : ℤ) :
    LinearMap.ker ((polygonChains R n F hF C).d d (d - 1)).hom →ₗ[R] R :=
  circlePolygonCellCoeff R n i ∘ₗ polygonChainsVal R n F hF C d ∘ₗ
    (LinearMap.ker ((polygonChains R n F hF C).d d (d - 1)).hom).subtype

private theorem polygonCellCoeff_apply (C i : Fin 2) (d : ℤ)
    (z : LinearMap.ker ((polygonChains R n F hF C).d d (d - 1)).hom) :
    polygonCellCoeff R n F hF C i d z =
      circlePolygonCellCoeff R n i (polygonChainsVal R n F hF C d z) :=
  (rfl)

/-- Every element of `R` is the sum of the coefficients of a vertex chain, a cycle of degree `0`. -/
private theorem surjective_polygonCellCoeff_zero (C : Fin 2) :
    Function.Surjective (polygonCellCoeff R n F hF C 0 0) := fun r ↦
  ⟨⟨polygonChainsMk R n F hF C 0 (Pi.single 0 r, 0)
      (mem_sphereCellGrading_iff.2 ⟨by simp, fun _ ↦ rfl⟩),
    polygonChains_X_eq_zero R n F hF C (by simp) (by simp) _⟩, by
      rw [polygonCellCoeff_apply]
      simp [polygonChainsVal_mk]⟩

/-- Every element of `R` is the coefficient of a constant edge chain, a cycle of degree `1`. -/
private theorem surjective_polygonCellCoeff_one (C : Fin 2) :
    Function.Surjective (polygonCellCoeff R n F hF C 1 1) := fun r ↦
  ⟨⟨polygonChainsMk R n F hF C 1 (0, fun _ ↦ r)
      (mem_sphereCellGrading_iff.2 ⟨fun _ ↦ rfl, by simp⟩),
    LinearMap.mem_ker.2 (polygonChainsVal_injective R n F hF C _ (by
      rw [polygonChainsVal_d R n F hF C (by simp), polygonChainsVal_mk, map_zero]
      simp [funext_iff]))⟩, by
      rw [polygonCellCoeff_apply]
      simp [polygonChainsVal_mk]⟩

/-- A vertex chain is a boundary exactly when its coefficients sum to zero. -/
private theorem polygonCellCoeff_zero_eq_zero_iff (C : Fin 2)
    (z : LinearMap.ker ((polygonChains R n F hF C).d 0 (0 - 1)).hom) :
    polygonCellCoeff R n F hF C 0 0 z = 0 ↔
      (z : (polygonChains R n F hF C).X 0) ∈
        LinearMap.range ((polygonChains R n F hF C).d (0 + 1) 0).hom := by
  have hx : (polygonChainsVal R n F hF C 0 z).2 = 0 :=
    (mem_sphereCellGrading_iff.1 (polygonChainsVal_mem R n F hF C 0 z)).2 (by simp)
  rw [polygonCellCoeff_apply, circlePolygonCellCoeff_zero]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_range_circlePolygonBoundary_iff.2 ⟨h, hx⟩
    -- the boundary only sees the edge part `y.2` of `y`, an edge chain of degree `1`
    refine ⟨polygonChainsMk R n F hF C (0 + 1) (0, y.2)
      (mem_sphereCellGrading_iff.2 ⟨by simp, fun h ↦ absurd rfl h⟩),
      polygonChainsVal_injective R n F hF C 0 ?_⟩
    rw [polygonChainsVal_d R n F hF C rfl, polygonChainsVal_mk, ← hy]
    simp
  · rintro ⟨w, hw⟩
    have := congrArg (polygonChainsVal R n F hF C 0) hw
    rw [polygonChainsVal_d R n F hF C rfl] at this
    exact (mem_range_circlePolygonBoundary_iff.1 ⟨_, this⟩).1

/-- An edge cycle is zero exactly when its coefficient at `e₀` is: it is a constant edge chain, and
nothing of degree `2` bounds it. -/
private theorem polygonCellCoeff_one_eq_zero_iff (C : Fin 2)
    (z : LinearMap.ker ((polygonChains R n F hF C).d 1 (1 - 1)).hom) :
    polygonCellCoeff R n F hF C 1 1 z = 0 ↔
      (z : (polygonChains R n F hF C).X 1) ∈
        LinearMap.range ((polygonChains R n F hF C).d (1 + 1) 1).hom := by
  have hx₁ : (polygonChainsVal R n F hF C 1 z).1 = 0 :=
    (mem_sphereCellGrading_iff.1 (polygonChainsVal_mem R n F hF C 1 z)).1 (by simp)
  have hx₂ : ∀ v, (polygonChainsVal R n F hF C 1 z).2 v = (polygonChainsVal R n F hF C 1 z).2 0 :=
    circlePolygonBoundary_eq_zero_iff.1 (by
      rw [← polygonChainsVal_d R n F hF C (e := 1 - 1) (by simp), LinearMap.mem_ker.1 z.property,
        map_zero])
  rw [polygonCellCoeff_apply, circlePolygonCellCoeff_one]
  constructor
  · intro h
    refine ⟨0, polygonChainsVal_injective R n F hF C 1 ?_⟩
    rw [map_zero, map_zero]
    exact (Prod.ext hx₁ (funext fun v ↦ (hx₂ v).trans h)).symm
  · rintro ⟨w, hw⟩
    rw [polygonChains_X_eq_zero R n F hF C (by simp) (by simp) w, map_zero] at hw
    simp [← hw]

/-- **The cellular homology of a critical circle of the cellular torus model.** For `n > 0`, the
homology `Hᵢ` (`i = 0, 1`) of the cellular chains of the circle with `n` vertices, the chain complex
of either critical circle of the model (`TauCeti.BottChainData.componentChains`), is `R`: the class
of a cycle corresponds to its cell coefficient (`TauCeti.circlePolygonCellCoeff`), the sum of the
vertex coefficients in degree `0` and the common edge coefficient in degree `1`
(`TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv_moduleCatKerHomologyClass`). The
correspondence `F` and the circle `C` play no role, as both circles carry the same cellular
chains. -/
noncomputable def shearedTorusPolygonComponentHomologyEquiv (C i : Fin 2) {d : ℤ}
    (hd : (i : ℤ) = d) :
    ((shearedTorus (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n) F hF).componentChains
      (S := fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
      (shearedTorus_boundary_mem _ F hF fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
      C).homology d ≃ₗ[R] R :=
  HomologicalComplex.homologyLinearEquivOfSurjective _ (m := d - 1) (by simp) (p := d + 1)
    (by simp) (polygonCellCoeff R n F hF C i d)
    (by
      obtain rfl := hd
      fin_cases i
      exacts [surjective_polygonCellCoeff_zero R n F hF C,
        surjective_polygonCellCoeff_one R n F hF C])
    (by
      obtain rfl := hd
      fin_cases i
      exacts [polygonCellCoeff_zero_eq_zero_iff R n F hF C,
        polygonCellCoeff_one_eq_zero_iff R n F hF C])

/-- The class of a cycle of a critical circle in `Hᵢ = R` is its cell coefficient. -/
@[simp]
theorem shearedTorusPolygonComponentHomologyEquiv_moduleCatKerHomologyClass (C i : Fin 2)
    {d : ℤ} (hd : (i : ℤ) = d)
    (z : LinearMap.ker (((shearedTorus (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n) F hF).componentChains
      (S := fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
      (shearedTorus_boundary_mem _ F hF fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
      C).d d (d - 1)).hom) :
    shearedTorusPolygonComponentHomologyEquiv R n F hF C i hd
        (((shearedTorus (circlePolygonBoundary R n)
          (circlePolygonBoundary_comp_circlePolygonBoundary R n) F hF).componentChains
          (S := fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
          (shearedTorus_boundary_mem _ F hF fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
          C).moduleCatKerHomologyClass (by simp) z) =
      circlePolygonCellCoeff R n i
        (z.val : sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 d).val := by
  rw [shearedTorusPolygonComponentHomologyEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    polygonCellCoeff_apply, polygonChainsVal_apply]

end CircleHomology

/-! ### The cells of the cellular sheared torus -/

section PolygonCells

variable (R) (n k : ℕ) [NeZero n]

/-- **The first page of the cellular sheared torus at a cell.** For `n > 0`, at the position
`pq = (-j - C, C)` of the cell `i` (the vertices for `i = 0`, the edges for `i = 1`) of the circle
`C`, in total degree `j = i + λ_C`, the first page is `R`. The band of `C` contains no other circle,
so the first page there is the homology `Hᵢ` of the cellular chains of `C`
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoComponent`), which is `R` by the cell
coefficient (`TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv`). In the homological
indexing these are `E¹_(0,0) = E¹_(0,1) = E¹_(1,0) = E¹_(1,1) = R`. Unlike for the one-cell model
`TauCeti.BottChainData.circleMappingTorusFirstPageEquiv`, the cellular boundaries of the circle
with `n` vertices do not vanish, and these are classes of cycles rather than chains. -/
noncomputable def shearedTorusPolygonFirstPageEquiv (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) :
    ((shearedTorusPolygonSpectralSequence R n k).page 2).X pq ≃ₗ[R] R :=
  (spectralSequenceFirstPageXIsoComponent (shearedTorus (circlePolygonBoundary R n)
    (circlePolygonBoundary_comp_circlePolygonBoundary R n)
    (circlePolygonRotation R n k - LinearMap.id)
    (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k))
    _ (shearedTorus_pushforward_eq_zero_of_intCast_le _ _ _ _)
    (shearedTorus_boundary_mem _ _ _ fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
    (shearedTorus_pushforward_mem _ _ fun _ _ hx ↦
      (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
        (circlePolygonRotation_mem_sphereCellGrading k hx) hx)
    (monotone_intCast_sub 1) pq j (by subst hpq; ring) C
    (fun D ↦ by
      subst hpq
      rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff, Nat.cast_inj,
        Fin.val_inj])).toLinearEquiv ≪≫ₗ
    (ULift.moduleEquiv ≪≫ₗ shearedTorusPolygonComponentHomologyEquiv R n _ _ C i
      (by rw [hj, shearedTorus_rank]; exact (add_sub_cancel_right _ _).symm))

/-- The identification of the first page of the cellular sheared torus at a cell with `R` is the
identification with the homology of the cellular chains of the circle
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoComponent`), followed by the cell coefficient
(`TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv`). -/
theorem shearedTorusPolygonFirstPageEquiv_def (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) :
    shearedTorusPolygonFirstPageEquiv R n k C i pq j hj hpq =
      (spectralSequenceFirstPageXIsoComponent (shearedTorus (circlePolygonBoundary R n)
        (circlePolygonBoundary_comp_circlePolygonBoundary R n)
        (circlePolygonRotation R n k - LinearMap.id)
        (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k))
        _ (shearedTorus_pushforward_eq_zero_of_intCast_le _ _ _ _)
        (shearedTorus_boundary_mem _ _ _ fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
        (shearedTorus_pushforward_mem _ _ fun _ _ hx ↦
          (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
            (circlePolygonRotation_mem_sphereCellGrading k hx) hx)
        (monotone_intCast_sub 1) pq j (by subst hpq; ring) C
        (fun D ↦ by
          subst hpq
          rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff, Nat.cast_inj,
            Fin.val_inj])).toLinearEquiv ≪≫ₗ
        (ULift.moduleEquiv ≪≫ₗ shearedTorusPolygonComponentHomologyEquiv R n _ _ C i
          (by rw [hj, shearedTorus_rank]; exact (add_sub_cancel_right _ _).symm)) :=
  (rfl)

/-- **`E^∞` of the cellular sheared torus at a cell.** For `n > 0`, on every page `r ≥ 2` the
object at the position `pq = (-j - C, C)` of the cell `i` of the circle `C` is `R`, by the cell
coefficient on the first page (`TauCeti.BottChainData.shearedTorusPolygonFirstPageEquiv`), since
the spectral sequence degenerates there: `E^∞_(0,0) = E^∞_(0,1) = E^∞_(1,0) = E^∞_(1,1) = R`. -/
noncomputable def shearedTorusPolygonPageEquiv (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) (r : ℤ) (hr : 2 ≤ r) :
    ((shearedTorusPolygonSpectralSequence R n k).page r).X pq ≃ₗ[R] R :=
  (shearedTorusPageXIso _ _ _ _ _ _ _ (fun _ _ ↦ circlePolygonPrism_mem_sphereCellGrading k)
    (circlePolygonBoundary_comp_circlePolygonPrism_add R n k) r hr pq).toLinearEquiv ≪≫ₗ
    shearedTorusPolygonFirstPageEquiv R n k C i pq j hj hpq

/-- The identification of the page `r ≥ 2` of the cellular sheared torus at a cell with `R` is that
of the first page. -/
@[simp]
theorem shearedTorusPolygonPageEquiv_apply (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) (r : ℤ) (hr : 2 ≤ r)
    (x : ((shearedTorusPolygonSpectralSequence R n k).page r).X pq) :
    shearedTorusPolygonPageEquiv R n k C i pq j hj hpq r hr x =
      shearedTorusPolygonFirstPageEquiv R n k C i pq j hj hpq
        ((shearedTorusPageXIso _ _ _ _ _ _ _ (fun _ _ ↦ circlePolygonPrism_mem_sphereCellGrading k)
          (circlePolygonBoundary_comp_circlePolygonPrism_add R n k) r hr pq).hom.hom x) :=
  (rfl)

@[simp]
theorem shearedTorusPolygonPageEquiv_symm_apply (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) (r : ℤ) (hr : 2 ≤ r)
    (a : R) :
    (shearedTorusPolygonPageEquiv R n k C i pq j hj hpq r hr).symm a =
      (shearedTorusPageXIso _ _ _ _ _ _ _ (fun _ _ ↦ circlePolygonPrism_mem_sphereCellGrading k)
          (circlePolygonBoundary_comp_circlePolygonPrism_add R n k) r hr pq).inv.hom
        ((shearedTorusPolygonFirstPageEquiv R n k C i pq j hj hpq).symm a) :=
  (rfl)

/-- **The graded pieces of the homology of the cellular sheared torus at the cells.** For `n > 0`,
at the position `pq = (-j - C, C)` of the cell `i` of the circle `C`, the graded piece
`F_(C+1) H_j / F_C H_j` of the critical-value filtration of the homology in total degree
`j = i + λ_C` is `R`, through the page `3` of the spectral sequence. So `H₀ = H₀(C₀) = R`, the
homology `H₁` is an extension of `H₀(C₁) = R` by `F₁ H₁ = H₁(C₀) = R`, and `H₂ = H₁(C₁) = R`; the
extension is kept rather than split. -/
noncomputable def shearedTorusPolygonGradedEquiv (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) :
    shearedTorusGraded (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n)
      (circlePolygonRotation R n k - LinearMap.id)
      (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)
      (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
      (fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
      (fun _ _ hx ↦ (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
        (circlePolygonRotation_mem_sphereCellGrading k hx) hx) pq ≃ₗ[R] R :=
  (shearedTorusPageXIsoGraded _ _ _ _ _ _ _ 3 (by norm_num) pq
      (by subst hpq; fin_cases C <;> simp)
      (by subst hpq; fin_cases C <;> simp)).symm.toLinearEquiv ≪≫ₗ
    shearedTorusPolygonPageEquiv R n k C i pq j hj hpq 3 (by norm_num)

/-- The identification of a graded piece of the homology of the cellular sheared torus at a cell
with `R` is that of the page `3` of the spectral sequence. -/
@[simp]
theorem shearedTorusPolygonGradedEquiv_apply (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ)))
    (x : shearedTorusGraded (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n)
      (circlePolygonRotation R n k - LinearMap.id)
      (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)
      (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
      (fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
      (fun _ _ hx ↦ (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
        (circlePolygonRotation_mem_sphereCellGrading k hx) hx) pq) :
    shearedTorusPolygonGradedEquiv R n k C i pq j hj hpq x =
      shearedTorusPolygonPageEquiv R n k C i pq j hj hpq 3 (by norm_num)
        ((shearedTorusPageXIsoGraded _ _ _ _ _ _ _ 3 (by norm_num) pq
          (by subst hpq; fin_cases C <;> simp) (by subst hpq; fin_cases C <;> simp)).inv.hom x) :=
  (rfl)

@[simp]
theorem shearedTorusPolygonGradedEquiv_symm_apply (C i : Fin 2) (pq : ℤ × ℤ) (j : ℤ)
    (hj : j = (i : ℤ) + (C : ℤ)) (hpq : pq = (-j - (C : ℤ), (C : ℤ))) (a : R) :
    (shearedTorusPolygonGradedEquiv R n k C i pq j hj hpq).symm a =
      (shearedTorusPageXIsoGraded _ _ _ _ _ _ _ 3 (by norm_num) pq
          (by subst hpq; fin_cases C <;> simp) (by subst hpq; fin_cases C <;> simp)).hom.hom
        ((shearedTorusPolygonPageEquiv R n k C i pq j hj hpq 3 (by norm_num)).symm a) :=
  (rfl)

end PolygonCells

end BottChainData

end TauCeti
