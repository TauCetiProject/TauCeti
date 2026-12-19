/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.Geometry.Manifold.DeRham.PathIntegral
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
public import TauCeti.Geometry.Symplectic.Flux.Reparam
public import TauCeti.Geometry.Symplectic.Flux.Sweep

/-!
# The flux is invariant under continuous homotopy

Let `σ` be a closed two-form on a Hausdorff `σ`-compact boundaryless finite-dimensional manifold
`M`, and let `φ_t`, `t ∈ [0, 1]`, be a smooth diffeotopy whose final diffeomorphism preserves `σ`.
Its flux `Flux(φ) ∈ H¹_dR(M)` (`TauCeti.Diffeotopy.flux`) is invariant under smooth homotopies
fixing both time ends (`TauCeti.Diffeotopy.Homotopic.flux_eq`). This file proves that it is
invariant under *continuous* homotopies fixing both time ends, through arbitrary continuous maps:
if `φ` and `ψ` end at the same diffeomorphism and their motions `(x, t) ↦ φ_t x` and
`(x, t) ↦ ψ_t x` are homotopic relative to the time ends `t = 0` and `t = 1`, then
`Flux(φ) = Flux(ψ)` (`TauCeti.Diffeotopy.flux_eq_of_homotopicRel`). In particular two smooth
symplectic isotopies which are homotopic, with fixed ends, as continuous paths in a group of
diffeomorphisms whose topology makes the evaluation map continuous, such as the `C^∞` topology,
have the same flux: the flux on smooth path classes only depends on their continuous homotopy
classes.

The pointwise quotient `φ_t ∘ ψ_t⁻¹` is a loop of flux `Flux(φ) - Flux(ψ)`
(`TauCeti.Diffeotopy.flux_symm_trans`) whose motion is homotopic to the projection
`(x, t) ↦ x`, so it suffices to show that such a loop has zero flux
(`TauCeti.Diffeotopy.flux_eq_zero_of_homotopicRel`). The flux is topological: its integral along
a loop `γ` is the integral of `σ` over the torus swept out by `γ`
(`TauCeti.Diffeotopy.pathIntegral_fluxForm_eq_rectangleIntegral`), and that integral is the period
of `σ` on the integral homology class of the swept torus
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`). To close
the swept square up into a smooth torus, the loop of diffeomorphisms and the loop `γ` are both
reparametrized by the collared smooth transition `c`, which is constant near both ends of the
interval: the reparametrization does not change the flux (`TauCeti.Diffeotopy.flux_reparam`) or
the line integral, and `([t], [s]) ↦ φ_{c t} (γ (c s))` for `t, s ∈ [0, 1)` is then a smooth map
of the torus `ℝ / ℤ × ℝ / ℤ`. It factors through the motion `([t], x) ↦ φ_{c t} x` of the loop
on the circle, which the homotopy of motions joins to the projection `([t], x) ↦ x`. So the
swept torus is homotopic to `([t], [s]) ↦ γ (c s)`, which factors through the projection to the
second circle, and the image of the class of the torus under that projection is zero
(`TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero`). Hence the period
vanishes, and the flux of the loop is zero, since a closed one-form whose integrals along all
smooth loops vanish is exact
(`TauCeti.deRhamCohomology.mk_eq_zero_iff_forall_loop_pathIntegral_eq_zero`).

No nondegeneracy of `σ` and no compactness of `M` is used, and the homotopy need not consist of
diffeomorphisms preserving `σ`, or of diffeomorphisms at all.

## Main results

* `TauCeti.Diffeotopy.flux_eq_zero_of_homotopicRel`: a loop of diffeomorphisms whose motion is
  homotopic to the projection relative to both time ends has zero flux.
* `TauCeti.Diffeotopy.flux_eq_of_homotopicRel`: diffeotopies with the same final diffeomorphism
  whose motions are homotopic relative to both time ends have the same flux.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux homomorphism on the universal cover of the
  identity component of the symplectomorphism group).
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 3.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology unitInterval

namespace TauCeti

/-! ### Periodizing collared functions of time -/

section Periodize

/-- Read through the collared smooth transition, a function of time with equal values at both
ends agrees, near `t₀`, with its periodization by the fractional part. -/
private theorem eventually_forall_apply_fract_eq {Y Z : Type*} (F : Y → I → Z)
    (hF : ∀ y, F y 0 = F y 1) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, ∀ y, F y (collaredSmoothTransitionUnit (Int.fract t)) =
      F y (collaredSmoothTransitionUnit (t - ⌊t₀⌋)) := by
  have h₀ : (⌊t₀⌋ : ℝ) - 1 / 4 < t₀ := by linarith [Int.floor_le t₀]
  filter_upwards [Ioo_mem_nhds h₀ (Int.lt_floor_add_one t₀)] with t ht y
  by_cases h : (⌊t₀⌋ : ℝ) ≤ t
  · rw [Int.fract, Int.floor_eq_iff.2 ⟨h, ht.2⟩]
  · -- Just below the integer `⌊t₀⌋`, both sides read the collar at an end of the interval.
    have hfl : ⌊t⌋ = ⌊t₀⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1],
      by push_cast; linarith⟩
    rw [Int.fract, hfl, collaredSmoothTransitionUnit_eq_one_of_ge (by push_cast; linarith [ht.1]),
      collaredSmoothTransitionUnit_eq_zero_of_le (by linarith), hF]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A map `g` of time and space with `g (0, y) = g (1, y)`, smooth when read through the collared
smooth transition, stays smooth when its time is first replaced by its fractional part. -/
private theorem contMDiff_apply_fract (g : I × N → M) (hg0 : ∀ y, g (0, y) = g (1, y))
    (hg : ContMDiff (𝓘(ℝ).prod IN) J ∞ fun p : ℝ × N ↦ g (collaredSmoothTransitionUnit p.1, p.2)) :
    ContMDiff (𝓘(ℝ).prod IN) J ∞
      fun p : ℝ × N ↦ g (collaredSmoothTransitionUnit (Int.fract p.1), p.2) := by
  intro p₀
  have hshift : ContMDiff (𝓘(ℝ).prod IN) (𝓘(ℝ).prod IN) ∞
      fun p : ℝ × N ↦ (p.1 - ⌊p₀.1⌋, p.2) :=
    ((contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)).comp contMDiff_fst).prodMk
      contMDiff_snd
  refine ((hg.comp hshift) p₀).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto p₀).eventually
    (eventually_forall_apply_fract_eq (fun y τ ↦ g (τ, y)) hg0 p₀.1)] with p hp
  exact hp p.2

/-- The continuous counterpart of `contMDiff_apply_fract`, for a map of time and a topological
parameter. -/
private theorem continuous_apply_fract {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : I × Y → Z) (hg0 : ∀ y, g (0, y) = g (1, y))
    (hg : Continuous fun p : ℝ × Y ↦ g (collaredSmoothTransitionUnit p.1, p.2)) :
    Continuous fun p : ℝ × Y ↦ g (collaredSmoothTransitionUnit (Int.fract p.1), p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have hshift : Continuous fun p : ℝ × Y ↦ (p.1 - ⌊p₀.1⌋, p.2) := by fun_prop
  refine ((hg.comp hshift).continuousAt).congr ?_
  filter_upwards [(continuous_fst.tendsto p₀).eventually
    (eventually_forall_apply_fract_eq (fun y τ ↦ g (τ, y)) hg0 p₀.1)] with p hp
  exact (hp p.2).symm

end Periodize
/-! ### The swept torus of a loop of diffeomorphisms -/

section Torus

/-- The fractional part of a point of the unit circle, its representative in `[0, 1)`. -/
private def circleFract (θ : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco 1 0 θ : ℝ)

private theorem circleFract_coe (t : ℝ) : circleFract (t : UnitAddCircle) = Int.fract t := by
  rw [circleFract, AddCircle.coe_equivIco_mk_apply]
  simp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

namespace Diffeotopy

variable (Φ : Diffeotopy J ∞ M)

/-- The motion of a loop of diffeomorphisms, read on the unit circle of times through the collared
smooth transition, `([t], x) ↦ φ_{c t} x` for `t ∈ [0, 1)`. -/
private def circleMotion (q : UnitAddCircle × M) : M :=
  Φ (collaredSmoothTransitionUnit (circleFract q.1), q.2)

private theorem circleMotion_coe (t : ℝ) (x : M) :
    Φ.circleMotion ((t : UnitAddCircle), x) =
      Φ (collaredSmoothTransitionUnit (Int.fract t), x) := by
  rw [circleMotion, circleFract_coe]

variable {Φ}

/-- The circle motion of a loop is smooth. -/
private theorem contMDiff_circleMotion (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ Φ.circleMotion := by
  have hp : IsLocalDiffeomorph (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) ∞
      (Prod.map ((↑) : ℝ → UnitAddCircle) (id : M → M)) :=
    IsLocalDiffeomorph.prodMap (AddCircle.isLocalDiffeomorph_coe 1 ∞)
      (_root_.Diffeomorph.refl J M ∞).isLocalDiffeomorph
  refine (hp.contMDiff_comp_iff (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id)
    le_rfl).1 ?_
  have h := contMDiff_apply_fract (fun p : I × M ↦ Φ p) (fun y ↦ by
      rw [apply_zero, ← final_apply, hΦ, _root_.Diffeomorph.coe_refl, id])
    (Φ.contMDiff.comp (((contMDiff_collaredSmoothTransitionUnit le_rfl).comp contMDiff_fst).prodMk
      contMDiff_snd))
  refine h.congr fun p ↦ ?_
  exact Φ.circleMotion_coe p.1 p.2

/-- A loop `γ` of `M`, with `γ 0 = γ 1`, read on the unit circle through the collared smooth
transition, `[s] ↦ γ (c s)` for `s ∈ [0, 1)`. -/
private def circleLoop (γ : ℝ → M) (θ : UnitAddCircle) : M :=
  γ (collaredSmoothTransitionUnit (circleFract θ))

/-- The circle reading of a smooth loop is smooth. -/
private theorem contMDiff_circleLoop {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (h01 : γ 0 = γ 1) :
    ContMDiff 𝓘(ℝ) J ∞ (circleLoop γ) := by
  refine ((AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff_comp_iff QuotientAddGroup.mk_surjective
    le_rfl).1 ?_
  have h := contMDiff_apply_fract (IN := 𝓘(ℝ)) (fun p : I × ℝ ↦ γ p.1)
    (fun _ ↦ by simpa using h01)
    (hγ.comp ((contMDiff_iff_contDiff.2 contDiff_coe_collaredSmoothTransitionUnit).comp
      contMDiff_fst))
  refine (h.comp (contMDiff_id.prodMk
    (contMDiff_const : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun _ : ℝ ↦ (0 : ℝ)))).congr fun t ↦ ?_
  simp only [Function.comp_apply, circleLoop, circleFract_coe, id]

/-- The torus `([t], [s]) ↦ φ_{c t} (γ (c s))` swept out by the loop `γ` under the loop of
diffeomorphisms `φ`. -/
private def sweptTorus (Φ : Diffeotopy J ∞ M) (γ : ℝ → M) (q : UnitAddCircle × UnitAddCircle) :
    M :=
  Φ.circleMotion (q.1, circleLoop γ q.2)

private theorem contMDiff_sweptTorus {Φ : Diffeotopy J ∞ M}
    (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ)
    (h01 : γ 0 = γ 1) : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) J ∞ (sweptTorus Φ γ) :=
  (contMDiff_circleMotion hΦ).comp (contMDiff_fst.prodMk ((contMDiff_circleLoop hγ h01).comp
    contMDiff_snd))

/-- If the motion of a loop of diffeomorphisms is homotopic to the projection relative to both
time ends, then its circle motion is homotopic to the projection. -/
private theorem homotopic_circleMotion {Φ : Diffeotopy J ∞ M}
    (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞)
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel
      ContinuousMap.fst {p | p.2 = 0 ∨ p.2 = 1}) :
    (⟨Φ.circleMotion, (contMDiff_circleMotion hΦ).continuous⟩ :
      C(UnitAddCircle × M, M)).Homotopic ContinuousMap.snd := by
  obtain ⟨G⟩ := h
  have hG (r : I) (x : M) : G (r, (x, 0)) = G (r, (x, 1)) := by
    rw [G.eq_fst r (Or.inl rfl), G.eq_fst r (Or.inr rfl)]
    change Φ.cylinderMap (x, 0) = Φ.cylinderMap (x, 1)
    rw [cylinderMap_apply, cylinderMap_apply, apply_zero, ← final_apply, hΦ,
      _root_.Diffeomorph.coe_refl, id]
  have hq : IsOpenQuotientMap (Prod.map (id : I → I)
      (Prod.map ((↑) : ℝ → UnitAddCircle) (id : M → M))) :=
    IsOpenQuotientMap.id.prodMap
      ((QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id)
  have hc := continuous_apply_fract (fun p : I × (I × M) ↦ G (p.2.1, (p.2.2, p.1)))
    (fun y ↦ hG y.1 y.2) (G.continuous.comp (by fun_prop))
  refine ⟨{ toFun := fun p ↦ G (p.1, (p.2.2, collaredSmoothTransitionUnit (circleFract p.2.1)))
            continuous_toFun := ?_
            map_zero_left := fun q ↦ ?_
            map_one_left := fun q ↦ ?_ }⟩
  · refine hq.isQuotientMap.continuous_iff.2 ?_
    refine (hc.comp (by fun_prop : Continuous fun p : I × (ℝ × M) ↦ (p.2.1, (p.1, p.2.2)))).congr
      fun p ↦ ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, circleFract_coe]
  · simp [circleMotion]
  · simp

/-- **The swept torus of a null-homotopic loop is null-homologous.** If the motion of a loop of
diffeomorphisms is homotopic to the projection relative to both time ends, then the image of the
class of the torus under the swept torus of any smooth loop `γ` vanishes. -/
private theorem singularHomologyMap_sweptTorus_eq_zero {Φ : Diffeotopy J ∞ M}
    (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞)
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel
      ContinuousMap.fst {p | p.2 = 0 ∨ p.2 = 1})
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (h01 : γ 0 = γ 1) :
    ContinuousMap.singularHomologyMap ℤ 2
      ⟨sweptTorus Φ γ, (contMDiff_sweptTorus hΦ hγ h01).continuous⟩
        (addCircleProdFundamentalClass 1 1) = 0 := by
  let g : C(UnitAddCircle, M) := ⟨circleLoop γ, (contMDiff_circleLoop hγ h01).continuous⟩
  have e : (⟨sweptTorus Φ γ, (contMDiff_sweptTorus hΦ hγ h01).continuous⟩ :
      C(UnitAddCircle × UnitAddCircle, M)) =
      (⟨Φ.circleMotion, (contMDiff_circleMotion hΦ).continuous⟩ : C(UnitAddCircle × M, M)).comp
        ((ContinuousMap.id _).prodMap g) := rfl
  have e' : (ContinuousMap.snd : C(UnitAddCircle × M, M)).comp ((ContinuousMap.id _).prodMap g) =
      g.comp ContinuousMap.snd := rfl
  rw [e, ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 2
    ((homotopic_circleMotion hΦ h).comp (ContinuousMap.Homotopic.refl _)), e',
    ContinuousMap.singularHomologyMap_comp, addCircleProdFundamentalClass_def,
    TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero (k := ℤ)
      (hp := one_ne_zero),
    map_zero]

/-- The collared smooth transition, as a reparametrization of the unit interval. -/
private def collarTime : C^∞⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯ :=
  ⟨fun t ↦ collaredSmoothTransitionUnit t,
    (contMDiff_collaredSmoothTransitionUnit le_rfl).comp
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1))⟩

private theorem collarTime_zero : collarTime 0 = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)

private theorem collarTime_one : collarTime 1 = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)

/-- The collared smooth transition, read in `ℝ`. -/
private def collarReal (t : ℝ) : ℝ :=
  collaredSmoothTransitionUnit t

/-- On the open unit square, the square swept out by `γ ∘ c` under the collared loop `φ_{c t}` is
the swept torus read on `ℝ × ℝ`. -/
private theorem sweep_eventuallyEq_sweptTorus_comp {Φ : Diffeotopy J ∞ M} {γ : ℝ → M} {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (Φ.reparam collarTime).sweep (γ ∘ collarReal) =ᶠ[𝓝 (t, s)]
      sweptTorus Φ γ ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) := by
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hs.1 hs.2)] with z hz
  have h1 : Int.fract z.1 = z.1 := Int.fract_eq_self.2 ⟨hz.1.1.le, hz.1.2⟩
  have h2 : Int.fract z.2 = z.2 := Int.fract_eq_self.2 ⟨hz.2.1.le, hz.2.2⟩
  rw [sweep_apply, reparam_apply_of_map_zero _ collarTime_zero]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sweptTorus, circleMotion_coe,
    circleLoop, circleFract_coe, h1, h2, collarReal, collarTime,
    projIcc_of_mem _ ⟨hz.1.1.le, hz.1.2.le⟩]
  rfl

variable [IsManifold J ∞ M]

/-- The pullback of a form along the swept torus, read on `ℝ × ℝ`, is its pullback along the swept
torus composed with the quotient map, whose derivative is the identity. -/
private theorem mpullback_sweptTorus_apply_coe {Φ : Diffeotopy J ∞ M}
    (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ)
    (h01 : γ 0 = γ 1) (β : SmoothForm J M ℝ 2) (z : ℝ × ℝ) :
    (SmoothForm.mpullback (sweptTorus Φ γ) (contMDiff_sweptTorus hΦ hγ h01) β).val
        ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) ![(1, 0), (0, 1)] =
      mpullback 𝓘(ℝ, ℝ × ℝ) J
        (sweptTorus Φ γ ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) β.val z
        ![(1, 0), (0, 1)] := by
  have hT := contMDiff_sweptTorus hΦ hγ h01
  have hpm := (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff
  rw [SmoothForm.coe_mpullback, mpullback_comp_at ((hpm z).mdifferentiableAt (by simp))
    ((hT _).mdifferentiableAt (by simp))]
  -- The vectors live in tangent-space type synonyms of `ℝ × ℝ`, so `rw` cannot see the pattern.
  erw [mpullback_apply, mpullback_apply, mpullback_apply]
  simp only [AddCircle.mfderiv_prodMap_coe]
  rfl

/-- **The swept square is the swept torus.** For a loop `φ` of diffeomorphisms and a smooth loop
`γ`, the integral of a two-form over the square swept out by `γ ∘ c` under the collared loop
`φ_{c t}` is its integral over the swept torus. -/
private theorem rectangleIntegral_sweep_eq_integralTopForm {Φ : Diffeotopy J ∞ M}
    (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ)
    (h01 : γ 0 = γ 1) (β : SmoothForm J M ℝ 2) :
    rectangleIntegral β.val ((Φ.reparam collarTime).sweep (γ ∘ collarReal)) (0, 0) (1, 1) =
      integralTopForm ((AddCircle.orientation 1).prod (AddCircle.orientation 1))
        (SmoothForm.mpullback (sweptTorus Φ γ) (contMDiff_sweptTorus hΦ hγ h01) β).val := by
  set T := sweptTorus Φ γ
  have hT := contMDiff_sweptTorus hΦ hγ h01
  set pm : ℝ × ℝ → UnitAddCircle × UnitAddCircle := Prod.map (↑) (↑)
  have hpm := (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff
  let e : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  let f : ℝ × ℝ → ℝ := fun z ↦ mpullback 𝓘(ℝ, ℝ × ℝ) J (T ∘ pm) β.val z e
  have hfc : Continuous f :=
    (β.isSmoothForm.of_le (by simp)).continuous_mpullback_apply ((hT.comp hpm).of_le (by simp)) e
  have htorus (z : ℝ × ℝ) : (SmoothForm.mpullback T hT β).val (pm z) e = f z :=
    mpullback_sweptTorus_apply_coe hΦ hγ h01 β z
  have hsq (t s : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
      mpullback 𝓘(ℝ, ℝ × ℝ) J ((Φ.reparam collarTime).sweep (γ ∘ collarReal)) β.val (t, s) e =
        f (t, s) := by
    rw [(sweep_eventuallyEq_sweptTorus_comp ht hs).mpullback_eq]
  -- Both integrals are the iterated integral of `f` over the unit square.
  have hint : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hfc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [AddCircle.integralTopForm_prod_eq_setIntegral 1 1
    ((SmoothForm.mpullback T hT β).isSmoothForm.integrableTopForm
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
      (Module.Basis.finTwoProd ℝ)) 0 0, zero_add]
  calc _ = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f (t, s) := by
        rw [rectangleIntegral_def]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume 1] with t ht1 ht
        rw [uIoc_of_le zero_le_one] at ht
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume 1] with s hs1 hs
        rw [uIoc_of_le zero_le_one] at hs
        exact hsq t s ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    _ = ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f z := by
        rw [Measure.volume_eq_prod, setIntegral_prod f (by rwa [← Measure.volume_eq_prod]),
          intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    _ = ∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f z := by
        refine setIntegral_congr_set ?_
        rw [Measure.volume_eq_prod]
        exact (Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc).symm
    _ = _ := setIntegral_congr_fun ((measurableSet_Ico).prod measurableSet_Ico)
        fun z _ ↦ (htorus z).symm

end Diffeotopy

end Torus

/-! ### Homotopy invariance of the flux -/

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold J ∞ M]

/-- **A null-homotopic loop has zero flux.** Let `φ_t` be a smooth loop of diffeomorphisms,
`φ₁ = id`, whose motion `(x, t) ↦ φ_t x` is homotopic to the projection `(x, t) ↦ x` through
continuous maps fixing both time ends `t = 0` and `t = 1`. Then the flux of `φ` vanishes for every
closed two-form `β`. The homotopy need not consist of diffeomorphisms preserving `β`, or of
diffeomorphisms at all. -/
theorem flux_eq_zero_of_homotopicRel {Φ : Diffeotopy J ∞ M}
    (hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞) (β : closedForms J M 2)
    (hβ : Φ.final ∈ SmoothForm.diffeomorphStabilizer β.val)
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel
      ContinuousMap.fst {p | p.2 = 0 ∨ p.2 = 1}) :
    Φ.flux β hβ = 0 := by
  have hβ' : (Φ.reparam collarTime).final ∈ SmoothForm.diffeomorphStabilizer β.val := by
    rwa [(Φ.reparam_homotopic collarTime_zero collarTime_one).final_eq]
  rw [← flux_reparam Φ β collarTime_zero collarTime_one hβ hβ', flux_def,
    deRhamCohomology.mk_eq_zero_iff_forall_loop_pathIntegral_eq_zero]
  intro γ hγ h01
  set θ := ((Φ.reparam collarTime).fluxForm β.val).val
  have hθ : IsSmoothForm J 0 θ := ((Φ.reparam collarTime).fluxForm β.val).isSmoothForm.of_le
    (by simp)
  have hc : ContDiff ℝ ∞ collarReal := contDiff_coe_collaredSmoothTransitionUnit
  -- Reparametrize the loop by the collared smooth transition, so that it closes up smoothly.
  have hγc : ContMDiff 𝓘(ℝ) J ∞ (γ ∘ collarReal) := hγ.comp (contMDiff_iff_contDiff.2 hc)
  have hcomp : pathIntegral θ γ 0 1 = pathIntegral θ (γ ∘ collarReal) 0 1 := by
    rw [pathIntegral_comp hθ (hγ.of_le (by simp))
      (fun t _ ↦ ((hc.differentiable (by simp)) t).hasDerivAt)
      contDiff_deriv_coe_collaredSmoothTransitionUnit.continuous.continuousOn]
    have hc0 : collarReal 0 = 0 := by
      rw [collarReal, collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)]
      rfl
    have hc1 : collarReal 1 = 1 := by
      rw [collarReal, collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)]
      rfl
    rw [hc0, hc1]
  change pathIntegral θ γ 0 1 = 0
  rw [hcomp, pathIntegral_fluxForm_eq_rectangleIntegral _ _ (hγc.of_le (by simp)),
    rectangleIntegral_sweep_eq_integralTopForm hΦ hγ h01,
    ← closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass
      (contMDiff_sweptTorus hΦ hγ h01) β, singularHomologyMap_sweptTorus_eq_zero hΦ h hγ h01,
    map_zero]

/-- **The flux is invariant under continuous homotopy.** Let `φ_t` and `ψ_t` be smooth paths of
diffeomorphisms from the identity to the same diffeomorphism, which preserves the closed two-form
`σ`. If their motions `(x, t) ↦ φ_t x` and `(x, t) ↦ ψ_t x` are homotopic through continuous maps
fixing both time ends, then `φ` and `ψ` have the same flux. The homotopy need not consist of
diffeomorphisms preserving `σ`; in particular it may be any continuous path homotopy, fixing
both ends, in a group of diffeomorphisms whose topology makes the evaluation map continuous. -/
theorem flux_eq_of_homotopicRel {Φ Ψ : Diffeotopy J ∞ M} (β : closedForms J M 2)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer β.val)
    (hΨ : Ψ.final ∈ SmoothForm.diffeomorphStabilizer β.val) (hfin : Φ.final = Ψ.final)
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel
      ⟨Ψ.cylinderMap, Ψ.contMDiff_cylinderMap.continuous⟩ {p | p.2 = 0 ∨ p.2 = 1}) :
    Φ.flux β hΦ = Ψ.flux β hΨ := by
  -- The loop `φ_t ∘ ψ_t⁻¹` has flux `Flux(φ) - Flux(ψ)`, and its motion is null-homotopic.
  have hL : (Ψ.symm.trans Φ).final = _root_.Diffeomorph.refl J M ∞ := by
    rw [final_symm_trans, hfin, mul_inv_cancel]
    rfl
  have hLβ : (Ψ.symm.trans Φ).final ∈ SmoothForm.diffeomorphStabilizer β.val := by
    rw [hL]
    exact (SmoothForm.diffeomorphStabilizer β.val).one_mem
  rw [← sub_eq_zero, ← flux_symm_trans Φ Ψ β hΦ hΨ hLβ]
  refine flux_eq_zero_of_homotopicRel hL β hLβ ?_
  obtain ⟨G⟩ := h
  have hcont : Continuous fun p : M × I ↦ (Ψ.symm (p.2, p.1), p.2) :=
    (Ψ.symm.contMDiff.continuous.comp (by fun_prop)).prodMk continuous_snd
  refine ⟨{ toFun := fun p ↦ G (p.1, (Ψ.symm (p.2.2, p.2.1), p.2.2))
            continuous_toFun :=
              G.continuous.comp (continuous_fst.prodMk (hcont.comp continuous_snd))
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_
            prop' := fun r p hp ↦ ?_ }⟩
  · refine (G.apply_zero _).trans ?_
    rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, cylinderMap_apply, cylinderMap_apply,
      trans_apply]
  · refine (G.apply_one _).trans ?_
    rw [ContinuousMap.coe_mk, cylinderMap_apply, apply_symm_apply_mk]
    rfl
  · refine (G.eq_fst r (x := (Ψ.symm (p.2, p.1), p.2)) hp).trans ?_
    rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, cylinderMap_apply, cylinderMap_apply,
      trans_apply]

end Diffeotopy

end TauCeti
