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

## Main definitions

* `TauCeti.BottChainData.shearedTorusSpectralSequence`: the critical-value spectral sequence of
  the model.
* `TauCeti.BottChainData.shearedTorusGraded`: the graded pieces of the critical-value filtration
  of the homology of the model.
* `TauCeti.BottChainData.shearedTorusPolygonSpectralSequence`: the critical-value spectral sequence
  of the cellular sheared torus.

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
    (shearedTorus boundary hboundary F hF).pushforward C D = 0 :=
  shearedTorus_pushforward_eq_zero_of_le boundary hboundary F hF (by exact_mod_cast h)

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
  have hv := shearedTorus_pushforward_eq_zero_of_intCast_le boundary hboundary F hF
  have hbS := shearedTorus_boundary_mem hboundary F hF hboundaryS
  have hpS := shearedTorus_pushforward_mem hboundary hF hFS
  have hn : p + (0 + 1) = -(-p - 2 + 1) := by ring
  ext x
  -- write `x` as the class of a cycle `z` of the band of `C₁`
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (((shearedTorus boundary hboundary F hF).complexOn
    _ hv hbS hpS (Ioc (((0 + 1 : ℤ) : ℝ) - 1) (((0 + 1 + 1 : ℤ) : ℝ) - 1))).homologyπ
      (-p - 2 + 1))).1 inferInstance
    (((shearedTorus boundary hboundary F hF).spectralSequenceFirstPageXIso _ hv hbS hpS
      (monotone_intCast_sub 1) (p, 0 + 1) (-p - 2 + 1) hn).hom.hom x)
  have hx : x = ((shearedTorus boundary hboundary F hF).spectralSequenceFirstPageXIso _ hv hbS hpS
      (monotone_intCast_sub 1) (p, 0 + 1) (-p - 2 + 1) hn).inv.hom
        ((((shearedTorus boundary hboundary F hF).complexOn _ hv hbS hpS
          (Ioc (((0 + 1 : ℤ) : ℝ) - 1) (((0 + 1 + 1 : ℤ) : ℝ) - 1))).homologyπ
            (-p - 2 + 1)).hom z) := by
    rw [hz, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  -- the cycle `z` is a chain `(0, y)` on `C₁` with `y` of degree `-p - 2` and `∂ y = 0`
  have hcyc := congrArg Subtype.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((shearedTorus boundary hboundary F hF).complexOn _ hv hbS hpS
      (Ioc (((0 + 1 : ℤ) : ℝ) - 1) (((0 + 1 + 1 : ℤ) : ℝ) - 1))).iCycles_d (-p - 2 + 1) (-p - 2)))
        z)
  generalize hzc : (((shearedTorus boundary hboundary F hF).complexOn _ hv hbS hpS
    (Ioc (((0 + 1 : ℤ) : ℝ) - 1) (((0 + 1 + 1 : ℤ) : ℝ) - 1))).iCycles (-p - 2 + 1)).hom z = zc
    at hcyc
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hzc, ModuleCat.hom_zero, LinearMap.zero_apply]
    at hcyc
  replace hcyc := ((shearedTorus boundary hboundary F hF).chainComplexOn_d_apply _ _ hbS hpS
    (-p - 2) zc).symm.trans hcyc
  obtain ⟨hz0, hy, hdy⟩ := shearedTorus_cycle_of_not_zero_of_one boundary hboundary F hF S _ _
    (by norm_num) (by norm_num) zc (hcyc.trans rfl)
  -- the chain `P y` on `C₀`, of total degree `-p - 1`, has boundary `F y`
  let w : ((shearedTorus boundary hboundary F hF).complexOn _ hv hbS hpS
      (Ioc (((0 : ℤ) : ℝ) - 1) (((0 + 1 : ℤ) : ℝ) - 1))).X (-p - 2 + 1) :=
    ⟨Pi.single 0 (P (zc.val 1)), single_zero_mem_totalDegree_shearedTorus boundary hboundary F hF
      S hPS _ _ (by norm_num) hy⟩
  have hd := (shearedTorus boundary hboundary F hF).spectralSequence_first_page_d_homologyπ _ hv
    hbS hpS (monotone_intCast_sub 1) p 0 (-p - 2) hn z
    ((((shearedTorus boundary hboundary F hF).complexOn _ hv hbS hpS
      (Ioc (((0 : ℤ) : ℝ) - 1) (((0 + 1 : ℤ) : ℝ) - 1))).toCycles (-p - 2 + 1) (-p - 2)).hom w) (by
      rw [← ModuleCat.comp_apply, toCycles_i, chainComplexOn_d_apply, hzc]
      exact restrict_differential_shearedTorus_single_zero boundary hboundary F hF _ _
        (by norm_num) (by norm_num) hP _ hz0 hdy)
  -- the class of the boundary of `w` vanishes
  rw [← ModuleCat.comp_apply (((shearedTorus boundary hboundary F hF).complexOn _ hv hbS hpS
      (Ioc (((0 : ℤ) : ℝ) - 1) (((0 + 1 : ℤ) : ℝ) - 1))).toCycles (-p - 2 + 1) (-p - 2)),
    toCycles_comp_homologyπ] at hd
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  refine (ModuleCat.mono_iff_injective
    ((shearedTorus boundary hboundary F hF).spectralSequenceFirstPageXIso _ hv hbS hpS
      (monotone_intCast_sub 1) (p + 2, 0) (-p - 2) (by dsimp; lia)).hom).1 inferInstance ?_
  rw [map_zero, hx]
  exact hd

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

/-- **The graded pieces of the homology of the model vanish outside the bands `0` and `1`.** -/
theorem isZero_shearedTorusGraded_of_snd_ne (pq : ℤ × ℤ) (h : pq.2 ≠ 0 ∧ pq.2 ≠ 1) :
    IsZero (shearedTorusGraded boundary hboundary F hF S hboundaryS hFS pq) :=
  ((shearedTorusSpectralSequence boundary hboundary F hF S hboundaryS hFS).isZero_page_X_of_le
    le_rfl (isZero_shearedTorusSpectralSequence_page_two_X_of_snd_ne boundary hboundary F hF S
      hboundaryS hFS pq h) (|pq.2| + 3) (by have := abs_nonneg pq.2; lia)).of_iso
    (shearedTorusPageXIsoGraded boundary hboundary F hF S hboundaryS hFS (|pq.2| + 3)
      (by have := abs_nonneg pq.2; lia) pq (by have := le_abs_self pq.2; lia)
      (by have := neg_abs_le pq.2; lia)).symm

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
  (isZero_shearedTorusPolygonSpectralSequence_page_X n k (|pq.2| + 3)
    (by have := abs_nonneg pq.2; lia) pq h₀ h₁ h₂ h₃).of_iso
    (shearedTorusPageXIsoGraded _ _ _ _ _ _ _ (|pq.2| + 3) (by have := abs_nonneg pq.2; lia) pq
      (by have := le_abs_self pq.2; lia) (by have := neg_abs_le pq.2; lia)).symm

end Polygon

end BottChainData

end TauCeti
