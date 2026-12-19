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
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Algebra.AddCircle.Fract
import TauCeti.Geometry.Manifold.ContMDiff.Fract

/-!
# The flux is invariant under continuous homotopy

Let `σ` be a closed two-form on a Hausdorff `σ`-compact finite-dimensional manifold `M`, and let
`φ_t`, `t ∈ [0, 1]`, be a smooth diffeotopy whose final diffeomorphism preserves `σ`.
Its flux `Flux(φ) ∈ H¹_dR(M)` (`TauCeti.Diffeotopy.flux`) is invariant under smooth homotopies
fixing both time ends (`TauCeti.Diffeotopy.Homotopic.flux_eq`). This file proves that it is
invariant under *continuous* homotopies fixing both time ends, through arbitrary continuous maps:
if the motions `(x, t) ↦ φ_t x` and `(x, t) ↦ ψ_t x` of `φ` and `ψ` are homotopic relative to the
time ends `t = 0` and `t = 1`, so that in particular `φ` and `ψ` end at the same diffeomorphism,
then `Flux(φ) = Flux(ψ)` (`TauCeti.Diffeotopy.flux_eq_of_homotopicRel`). In particular two smooth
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

No nondegeneracy of `σ`, no compactness of `M` and no boundarylessness of `M` is used, and the
homotopy need not consist of diffeomorphisms preserving `σ`, or of diffeomorphisms at all.

## Main results

* `TauCeti.Diffeotopy.flux_eq_zero_of_homotopicRel`: a diffeotopy whose motion is homotopic to
  the projection relative to both time ends, hence a loop of diffeomorphisms, has zero flux.
* `TauCeti.Diffeotopy.flux_eq_of_homotopicRel`: diffeotopies whose motions are homotopic relative
  to both time ends, hence which have the same final diffeomorphism, have the same flux.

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

/-! ### The swept torus of a loop of diffeomorphisms -/

section Torus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

namespace Diffeotopy

variable (Φ : Diffeotopy J ∞ M)

/-- The motion of a loop of diffeomorphisms, read on the unit circle of times through the collared
smooth transition, `([t], x) ↦ φ_{c t} x` for `t ∈ [0, 1)`. -/
private def circleMotion (q : UnitAddCircle × M) : M :=
  Φ (collaredSmoothTransitionUnit (AddCircle.equivIco 1 0 q.1 : ℝ), q.2)

private theorem circleMotion_coe (t : ℝ) (x : M) :
    Φ.circleMotion ((t : UnitAddCircle), x) =
      Φ (collaredSmoothTransitionUnit (Int.fract t), x) := by
  rw [circleMotion, AddCircle.coe_equivIco_one_apply_coe]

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
  -- Periodize `(x, t) ↦ φ_{c t} x` in time, which is periodic for `t` in `(-1 / 4, 0)` since the
  -- collared transition `c` is `0` there and `1` on `(3 / 4, 1)`.
  have hper (y : M) {t : ℝ} (ht₁ : -(1 / 4) < t) (ht₂ : t < 0) :
      Φ (collaredSmoothTransitionUnit (t + 1), y) = Φ (collaredSmoothTransitionUnit t, y) := by
    rw [collaredSmoothTransitionUnit_eq_one_of_ge (by linarith),
      collaredSmoothTransitionUnit_eq_zero_of_le (by linarith), ← final_apply, hΦ,
      _root_.Diffeomorph.coe_refl, id, apply_zero]
  have h := ContMDiff.comp_fract_snd (Φ.contMDiff.comp
      (((contMDiff_collaredSmoothTransitionUnit le_rfl).comp contMDiff_snd).prodMk contMDiff_fst))
    (by norm_num : (0 : ℝ) < 1 / 4) hper
  refine (h.comp (contMDiff_snd.prodMk contMDiff_fst)).congr fun p ↦ ?_
  exact Φ.circleMotion_coe p.1 p.2

/-- A loop `γ` of `M`, with `γ 0 = γ 1`, read on the unit circle through the collared smooth
transition, `[s] ↦ γ (c s)` for `s ∈ [0, 1)`. -/
private def circleLoop (γ : ℝ → M) (θ : UnitAddCircle) : M :=
  γ (collaredSmoothTransitionUnit (AddCircle.equivIco 1 0 θ : ℝ))

/-- The circle reading of a smooth loop is smooth. -/
private theorem contMDiff_circleLoop {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (h01 : γ 0 = γ 1) :
    ContMDiff 𝓘(ℝ) J ∞ (circleLoop γ) := by
  refine ((AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff_comp_iff QuotientAddGroup.mk_surjective
    le_rfl).1 ?_
  -- Periodize `s ↦ γ (c s)`, with a dummy first coordinate, as in `contMDiff_circleMotion`.
  have h := ContMDiff.comp_fract_snd (J := 𝓘(ℝ)) (X := ℝ) (hγ.comp
      ((contMDiff_iff_contDiff.2 contDiff_coe_collaredSmoothTransitionUnit).comp contMDiff_snd))
    (by norm_num : (0 : ℝ) < 1 / 4) fun y t ht₁ ht₂ ↦ by
      simp only [Function.comp_apply]
      rw [collaredSmoothTransitionUnit_eq_one_of_ge (by linarith),
        collaredSmoothTransitionUnit_eq_zero_of_le (by linarith), Set.Icc.coe_one,
        Set.Icc.coe_zero, h01]
  refine (h.comp ((contMDiff_const : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun _ : ℝ ↦ (0 : ℝ)).prodMk
    contMDiff_id)).congr fun t ↦ ?_
  simp only [Function.comp_apply, circleLoop, AddCircle.coe_equivIco_one_apply_coe, id]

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

/-- If the motion `(x, t) ↦ φ_t x` of a diffeotopy is homotopic to a map `g` relative to both time
ends, then its final diffeomorphism is `g` at time `1`. -/
private theorem final_apply_eq_of_homotopicRel {Φ : Diffeotopy J ∞ M} {g : C(M × I, M)}
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel g
      {p | p.2 = 0 ∨ p.2 = 1}) (x : M) :
    Φ.final x = g (x, 1) := by
  have hx := h.fst_eq_snd (x := (x, 1)) (Or.inr rfl)
  rwa [ContinuousMap.coe_mk, cylinderMap_apply, ← final_apply] at hx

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
    rw [G.eq_fst r (Or.inl rfl), G.eq_fst r (Or.inr rfl), ContinuousMap.coe_mk, cylinderMap_apply,
      cylinderMap_apply, apply_zero, ← final_apply, final_apply_eq_of_homotopicRel ⟨G⟩,
      ContinuousMap.fst_apply]
  have hq : IsOpenQuotientMap (Prod.map (id : I → I)
      (Prod.map ((↑) : ℝ → UnitAddCircle) (id : M → M))) :=
    IsOpenQuotientMap.id.prodMap
      ((QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id)
  -- The periodization in time of `(r, t, x) ↦ G (r, (x, c t))`, which agrees at `t = 0` and `1`.
  have hc : Continuous fun p : I × (ℝ × M) ↦
      G (p.1, (p.2.2, collaredSmoothTransitionUnit (Int.fract p.2.1))) := by
    refine ContinuousOn.comp_fract (f := fun p τ ↦ G (p.1, (p.2.2, collaredSmoothTransitionUnit τ)))
      (G.continuous.comp (by fun_prop)).continuousOn continuous_snd.fst fun p ↦ ?_
    rw [collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num),
      collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num), hG]
  refine ⟨{ toFun := fun p ↦
              G (p.1, (p.2.2, collaredSmoothTransitionUnit (AddCircle.equivIco 1 0 p.2.1 : ℝ)))
            continuous_toFun := ?_
            map_zero_left := fun q ↦ ?_
            map_one_left := fun q ↦ ?_ }⟩
  · refine hq.isQuotientMap.continuous_iff.2 ?_
    refine hc.congr fun p ↦ ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id,
      AddCircle.coe_equivIco_one_apply_coe]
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

private theorem collarTime_apply (t : I) : collarTime t = collaredSmoothTransitionUnit t :=
  rfl

private theorem collarTime_zero : collarTime 0 = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)

private theorem collarTime_one : collarTime 1 = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)

/-- The collared smooth transition, read in `ℝ`. -/
private def collarReal (t : ℝ) : ℝ :=
  collaredSmoothTransitionUnit t

private theorem collarReal_zero : collarReal 0 = 0 := by
  rw [collarReal, collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num), Set.Icc.coe_zero]

private theorem collarReal_one : collarReal 1 = 1 := by
  rw [collarReal, collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num), Set.Icc.coe_one]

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
    circleLoop, AddCircle.coe_equivIco_one_apply_coe, h1, h2, collarReal, collarTime_apply,
    projIcc_of_mem _ ⟨hz.1.1.le, hz.1.2.le⟩]

/-- Pulling a two-form on the torus back along the quotient map `ℝ × ℝ → ℝ / ℤ × ℝ / ℤ` leaves its
value on the standard frame unchanged, since the quotient map has derivative the identity. -/
private theorem mpullback_prodMap_coe_apply
    (β : RoughForm (𝓘(ℝ).prod 𝓘(ℝ)) (UnitAddCircle × UnitAddCircle) ℝ 2) (z : ℝ × ℝ) :
    mpullback 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) β z ![(1, 0), (0, 1)] =
      β ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) ![((1 : ℝ), (0 : ℝ)), (0, 1)] := by
  obtain ⟨a, b⟩ := z
  rw [mpullback_apply, AddCircle.mfderiv_prodMap_coe, Prod.map_apply]
  -- The identity derivative fixes each vector of the frame; the tangent spaces of `ℝ × ℝ` and of
  -- the torus are type synonyms of `ℝ × ℝ`, so the module structure is named explicitly.
  exact congrArg (β _) (funext fun i ↦ ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := ℝ × ℝ) _)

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
    ((hT _).mdifferentiableAt (by simp)), mpullback_prodMap_coe_apply]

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
  -- On the open unit square, the swept square is the swept torus read on `ℝ × ℝ`.
  have hsq : rectangleIntegral β.val ((Φ.reparam collarTime).sweep (γ ∘ collarReal)) (0, 0) (1, 1) =
      rectangleIntegral β.val (T ∘ pm) (0, 0) (1, 1) := by
    rw [rectangleIntegral_def, rectangleIntegral_def]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦
      intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht hs
    rw [(sweep_eventuallyEq_sweptTorus_comp ht hs).mpullback_eq]
  -- Both integrals are the integral of the pullback along `T ∘ pm` over the unit square.
  rw [hsq, ← (β.isSmoothForm.of_le (by simp)).setIntegral_eq_rectangleIntegral
      ((hT.comp hpm).of_le (by simp)) (by simp),
    AddCircle.integralTopForm_prod_eq_setIntegral 1 1
      ((SmoothForm.mpullback T hT β).isSmoothForm.integrableTopForm
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
        (Module.Basis.finTwoProd ℝ)) 0 0, zero_add, ← Icc_prod_Icc]
  calc _ = ∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, β.val ((T ∘ pm) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) J (T ∘ pm) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) J (T ∘ pm) z (0, 1)] := by
        refine setIntegral_congr_set ?_
        rw [Measure.volume_eq_prod]
        exact (Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc).symm
    _ = _ := setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun z _ ↦ by
        rw [mpullback_sweptTorus_apply_coe hΦ hγ h01]
        exact (mpullback_apply_pair _ _ _ _ _).symm

end Diffeotopy

end Torus

/-! ### Homotopy invariance of the flux -/

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold J ∞ M]

/-- **A null-homotopic loop has zero flux.** Let `φ_t` be a smooth path of diffeomorphisms whose
motion `(x, t) ↦ φ_t x` is homotopic to the projection `(x, t) ↦ x` through continuous maps fixing
both time ends `t = 0` and `t = 1`; at `t = 1` this forces `φ₁ = id`, so `φ` is a loop. Then the
flux of `φ` vanishes for every closed two-form `β`. The homotopy need not consist of
diffeomorphisms preserving `β`, or of diffeomorphisms at all. -/
theorem flux_eq_zero_of_homotopicRel {Φ : Diffeotopy J ∞ M} (β : closedForms J M 2)
    (hβ : Φ.final ∈ SmoothForm.diffeomorphStabilizer β.val)
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel
      ContinuousMap.fst {p | p.2 = 0 ∨ p.2 = 1}) :
    Φ.flux β hβ = 0 := by
  -- The homotopy fixes the time end `t = 1`, where the motion therefore is the projection.
  have hΦ : Φ.final = _root_.Diffeomorph.refl J M ∞ := by
    ext x
    rw [final_apply_eq_of_homotopicRel h, ContinuousMap.fst_apply, _root_.Diffeomorph.coe_refl, id]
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
    rw [collarReal_zero, collarReal_one]
  rw [hcomp, pathIntegral_fluxForm_eq_rectangleIntegral _ _ (hγc.of_le (by simp)),
    rectangleIntegral_sweep_eq_integralTopForm hΦ hγ h01,
    ← closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass
      (contMDiff_sweptTorus hΦ hγ h01) β, singularHomologyMap_sweptTorus_eq_zero hΦ h hγ h01,
    map_zero]

/-- **The flux is invariant under continuous homotopy.** Let `φ_t` and `ψ_t` be smooth paths of
diffeomorphisms from the identity whose final diffeomorphisms preserve the closed two-form `β`. If
their motions `(x, t) ↦ φ_t x` and `(x, t) ↦ ψ_t x` are homotopic through continuous maps fixing
both time ends, which forces `φ₁ = ψ₁`, then `φ` and `ψ` have the same flux. The homotopy need not
consist of diffeomorphisms preserving `β`; in particular it may be any continuous path homotopy,
fixing both ends, in a group of diffeomorphisms whose topology makes the evaluation map
continuous. -/
theorem flux_eq_of_homotopicRel {Φ Ψ : Diffeotopy J ∞ M} (β : closedForms J M 2)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer β.val)
    (hΨ : Ψ.final ∈ SmoothForm.diffeomorphStabilizer β.val)
    (h : (⟨Φ.cylinderMap, Φ.contMDiff_cylinderMap.continuous⟩ : C(M × I, M)).HomotopicRel
      ⟨Ψ.cylinderMap, Ψ.contMDiff_cylinderMap.continuous⟩ {p | p.2 = 0 ∨ p.2 = 1}) :
    Φ.flux β hΦ = Ψ.flux β hΨ := by
  -- The homotopy fixes the time end `t = 1`, so `φ₁ = ψ₁`.
  have hfin : Φ.final = Ψ.final := by
    ext x
    rw [final_apply_eq_of_homotopicRel h, ContinuousMap.coe_mk, cylinderMap_apply, final_apply]
  -- The loop `φ_t ∘ ψ_t⁻¹` has flux `Flux(φ) - Flux(ψ)`, and its motion is null-homotopic.
  have hLβ : (Ψ.symm.trans Φ).final ∈ SmoothForm.diffeomorphStabilizer β.val := by
    rw [final_symm_trans, hfin, mul_inv_cancel]
    exact (SmoothForm.diffeomorphStabilizer β.val).one_mem
  rw [← sub_eq_zero, ← flux_symm_trans Φ Ψ β hΦ hΨ hLβ]
  refine flux_eq_zero_of_homotopicRel β hLβ ?_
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
    rw [ContinuousMap.coe_mk, cylinderMap_apply, apply_symm_apply_mk, ContinuousMap.fst_apply]
  · refine (G.eq_fst r (x := (Ψ.symm (p.2, p.1), p.2)) hp).trans ?_
    rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, cylinderMap_apply, cylinderMap_apply,
      trans_apply]

end Diffeotopy

end TauCeti
