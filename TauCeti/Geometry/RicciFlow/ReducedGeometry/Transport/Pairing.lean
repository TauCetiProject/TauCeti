/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Curve.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Ricci-adapted fields along curves

Along a prescribed curve at square time `s`, the sampled metric is `g(T - s²)`.
The time contribution to differentiating its pairing is `4s Ric`. In an adapted
field the frozen-time covariant derivative is `-2s Ric♯` applied to the field.
Two adapted fields have constant pairing on any preconnected parameter set
whose clock stays in the flow domain there. Multiplying an adapted field by a differentiable
weight gives the usual scalar product rule.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ}

variable {T : ℝ}

/-- The coefficient `-2t Ric♯` for adapted transport sampled at `T - t²`. -/
def squareTimeRicciEndomorphism
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (T - t ^ 2)).toRiemannianMetric⟩
  (-2 * t) • (CovariantDerivative.leviCivitaConnection I M).ricciEndomorphism
    (g (T - t ^ 2)).toNondegenerateMetric x

/-- The adapted coefficient is the raised Ricci endomorphism scaled by `-2t`. -/
theorem squareTimeRicciEndomorphism_def (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - t ^ 2)).toRiemannianMetric⟩
    squareTimeRicciEndomorphism g T t x =
      (-2 * t) • (CovariantDerivative.leviCivitaConnection I M).ricciEndomorphism
        (g (T - t ^ 2)).toNondegenerateMetric x := by
  unfold squareTimeRicciEndomorphism
  rfl

/-- The square-time Ricci coefficient vanishes at the terminal parameter. -/
@[simp]
theorem squareTimeRicciEndomorphism_zero (x : M) :
    squareTimeRicciEndomorphism g T 0 x = 0 := by
  rw [squareTimeRicciEndomorphism_def]
  simp

/-- The adapted coefficient acts as the raised Ricci tensor scaled by `-2t`. -/
theorem squareTimeRicciEndomorphism_apply (x : M) (v : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - t ^ 2)).toRiemannianMetric⟩
    squareTimeRicciEndomorphism g T t x v =
      (-2 * t) • (CovariantDerivative.leviCivitaConnection I M).ricciEndomorphism
        (g (T - t ^ 2)).toNondegenerateMetric x v := by
  rw [squareTimeRicciEndomorphism_def, smul_apply]

/-- Pairing the adapted coefficient with the sampled metric lowers the raised Ricci index. -/
@[simp]
theorem inner_squareTimeRicciEndomorphism (x : M) (v w : TangentSpace I x) :
    (g (T - t ^ 2)).inner x (squareTimeRicciEndomorphism g T t x v) w =
      (-2 * t) * (g (T - t ^ 2)).ricciTensor x v w := by
  rw [← (g (T - t ^ 2)).toNondegenerateMetric_apply, squareTimeRicciEndomorphism_def]
  simp only [smul_apply, map_smul, smul_eq_mul]
  rw [inner_ricciEndomorphism, ContMDiffRiemannianMetric.ricciTensor_def]

/-- A `C¹` tangent field along a curve is Ricci-adapted on `K` if its covariant derivative for
the metric frozen at `T - t²` equals `-2t` times the raised Ricci tensor applied to the field. -/
structure IsRicciAdaptedOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T : ℝ) (γ : ℝ → M) (U : ∀ t, TangentSpace I (γ t)) (K : Set ℝ) : Prop where
  /-- The field is `C¹` at every parameter in the set. -/
  contMDiffAt (t : ℝ) (ht : t ∈ K) :
    ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (U r)) t
  /-- The covariant equation for the field holds at every parameter in the set. -/
  alongCurve_eq (t : ℝ) (ht : t ∈ K) :
    alongCurve ((g (T - t ^ 2)).leviCivitaConnection (by simp)) γ U t =
      squareTimeRicciEndomorphism g T t (γ t) (U t)

namespace IsRicciAdaptedOn

variable {K L : Set ℝ}

/-- Restricting the set preserves the adapted-field equation. -/
theorem mono (hU : IsRicciAdaptedOn g T γ U K) (hLK : L ⊆ K) :
    IsRicciAdaptedOn g T γ U L :=
  ⟨fun t ht ↦ hU.contMDiffAt t (hLK ht), fun t ht ↦ hU.alongCurve_eq t (hLK ht)⟩

/-- A field is Ricci-adapted on a set exactly when it is adapted on every singleton in it. -/
theorem _root_.TauCeti.isRicciAdaptedOn_iff_forall_singleton :
    IsRicciAdaptedOn g T γ U K ↔ ∀ t ∈ K, IsRicciAdaptedOn g T γ U {t} := by
  refine ⟨fun h t ht ↦ h.mono (singleton_subset_iff.2 ht), fun h ↦ ⟨?_, ?_⟩⟩
  · exact fun t ht ↦ (h t ht).contMDiffAt t (mem_singleton t)
  · exact fun t ht ↦ (h t ht).alongCurve_eq t (mem_singleton t)

/-- Adaptedness is unchanged when two fields agree near every parameter of the set. -/
theorem congr_of_eventuallyEq (hU : IsRicciAdaptedOn g T γ U K)
    (hUV : ∀ t ∈ K, ∀ᶠ r in 𝓝 t, U r = V r) : IsRicciAdaptedOn g T γ V K := by
  refine ⟨fun t ht ↦ (hU.contMDiffAt t ht).congr_of_eventuallyEq ?_, fun t ht ↦ ?_⟩
  · exact (hUV t ht).mono fun r hr ↦ congrArg (TotalSpace.mk' E (γ r)) hr.symm
  · rw [alongCurve_congr _ γ V ((hUV t ht).mono fun _ hr ↦ hr.symm),
      hU.alongCurve_eq t ht, (hUV t ht).self_of_nhds]

/-- The zero field is adapted wherever the curve is `C¹`. -/
theorem _root_.TauCeti.isRicciAdaptedOn_zero
    (hγ : ∀ t ∈ K, ContMDiffAt 𝓘(ℝ) I 1 γ t) :
    IsRicciAdaptedOn g T γ (fun _ ↦ 0) K := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · exact (Bundle.contMDiffAt_zeroSection (IB := I) (F := E) (n := 1) ℝ
      (TangentSpace I : M → Type _)).comp t (hγ t ht)
  · rw [alongCurve_zero, map_zero]

/-- Pointwise addition preserves the adapted-field equation. -/
theorem add (hU : IsRicciAdaptedOn g T γ U K) (hV : IsRicciAdaptedOn g T γ V K) :
    IsRicciAdaptedOn g T γ (fun t ↦ U t + V t) K := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hU.contMDiffAt t ht).add_sectionAlong (hV.contMDiffAt t ht)
  · have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
    have hU' := Manifold.differentiableAt_sectionCoord γ U
      ((hU.contMDiffAt t ht).mdifferentiableAt one_ne_zero) hx
    have hV' := Manifold.differentiableAt_sectionCoord γ V
      ((hV.contMDiffAt t ht).mdifferentiableAt one_ne_zero) hx
    rw [alongCurve_add _ _ _ _ hU' hV', hU.alongCurve_eq t ht, hV.alongCurve_eq t ht, map_add]

/-- Multiplication by a constant scalar preserves the adapted-field equation. -/
theorem const_smul (hU : IsRicciAdaptedOn g T γ U K) (c : ℝ) :
    IsRicciAdaptedOn g T γ (fun t ↦ c • U t) K := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact contMDiffAt_const.smul_totalSpace (hU.contMDiffAt t ht)
  · rw [alongCurve_const_smul, hU.alongCurve_eq t ht, map_smul]

/-- Negating an adapted field preserves the adapted-field equation. -/
theorem neg (hU : IsRicciAdaptedOn g T γ U K) : IsRicciAdaptedOn g T γ (fun t ↦ -U t) K := by
  simpa only [neg_one_smul] using hU.const_smul (-1)

/-- The pointwise difference of two adapted fields is adapted. -/
theorem sub (hU : IsRicciAdaptedOn g T γ U K) (hV : IsRicciAdaptedOn g T γ V K) :
    IsRicciAdaptedOn g T γ (fun t ↦ U t - V t) K := by
  simpa only [sub_eq_add_neg] using hU.add hV.neg

/-- The pairing of two adapted fields has zero derivative when the clock locally stays in the
flow domain. -/
theorem hasDerivAt_inner (hU : IsRicciAdaptedOn g T γ U K)
    (hV : IsRicciAdaptedOn g T γ V K) (hg : IsRicciFlowOn g s)
    (ht : t ∈ K) (hs : ∀ᶠ r in 𝓝 t, T - r ^ 2 ∈ s) :
    HasDerivAt (fun r ↦ (g (T - r ^ 2)).inner (γ r) (U r) (V r)) 0 t := by
  have h_clock : HasDerivAt (fun r : ℝ ↦ T - r ^ 2) (-2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_sub T using 1
    ring
  have h := hg.hasDerivAt_inner_alongCurve h_clock hs
    ((hU.contMDiffAt t ht).mdifferentiableAt one_ne_zero)
    ((hV.contMDiffAt t ht).mdifferentiableAt one_ne_zero)
  dsimp only at h
  rw [hU.alongCurve_eq t ht, hV.alongCurve_eq t ht, (g (T - t ^ 2)).symm (γ t) (U t)] at h
  simp only [inner_squareTimeRicciEndomorphism] at h
  have h_symm : (g (T - t ^ 2)).ricciTensor (γ t) (V t) (U t) =
      (g (T - t ^ 2)).ricciTensor (γ t) (U t) (V t) := by
    simpa only [ContMDiffRiemannianMetric.ricciBilinearSection_apply] using
      (g (T - t ^ 2)).ricciBilinearSection_comm (γ t) (V t) (U t)
  exact h.congr_deriv (by rw [h_symm]; ring)

/-- Pairings are constant on a preconnected parameter set whose clock stays in the flow
domain, including at endpoints. -/
theorem inner_eq (hU : IsRicciAdaptedOn g T γ U K) (hV : IsRicciAdaptedOn g T γ V K)
    (hg : IsRicciFlowOn g s) (hK : IsPreconnected K)
    (h_time : MapsTo (fun r : ℝ ↦ T - r ^ 2) K s) {a b : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) :
    (g (T - a ^ 2)).inner (γ a) (U a) (V a) = (g (T - b ^ 2)).inner (γ b) (U b) (V b) := by
  let F (r : ℝ) := (g (T - r ^ 2)).inner (γ r) (U r) (V r)
  have hc := hg.isSmoothMetricFamilyOn.isContinuousMetricFamilyOn
  have hF : ContinuousOn F K := hc.continuousOn_inner_comp
    (continuous_const.sub (continuous_id.pow 2)).continuousOn h_time
    (fun r hr ↦ (hU.contMDiffAt r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hV.contMDiffAt r hr).continuousAt.continuousWithinAt)
  have heq {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≤ y) : F x = F y := by
    have hsub := hK.ordConnected.out hx hy
    have hderiv (r : ℝ) (hr : r ∈ Ioo x y) : HasDerivAt F 0 r := by
      apply hU.hasDerivAt_inner hV hg (hsub (Ioo_subset_Icc_self hr))
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
      exact h_time (hsub (Ioo_subset_Icc_self hz))
    exact (eqOn_const_Icc_of_hasDerivAt_zero (hF.mono hsub) hderiv ⟨hxy, le_rfl⟩).symm
  rcases le_total a b with hab | hba
  · exact heq ha hb hab
  · exact (heq hb ha hba).symm

/-- Adapted fields agreeing at one parameter agree on the whole preconnected set. -/
theorem eq_of_eq (hU : IsRicciAdaptedOn g T γ U K) (hV : IsRicciAdaptedOn g T γ V K)
    (hg : IsRicciFlowOn g s) (hK : IsPreconnected K)
    (h_time : MapsTo (fun r : ℝ ↦ T - r ^ 2) K s) {a b : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (h_init : U a = V a) : U b = V b := by
  have hD := hU.sub hV
  have heq := hD.inner_eq hD hg hK h_time hb ha
  apply sub_eq_zero.mp
  by_contra hn
  have h_pos := (g (T - b ^ 2)).pos (γ b) (U b - V b) hn
  rw [heq, h_init, sub_self, map_zero] at h_pos
  exact (lt_irrefl _ h_pos).elim

/-- The frozen-time derivative of a weighted adapted field is the sum of the scalar derivative
term and the adapted coefficient acting on the weighted field. -/
theorem alongCurve_smul (hU : IsRicciAdaptedOn g T γ U K) (ht : t ∈ K)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d t) :
    alongCurve ((g (T - t ^ 2)).leviCivitaConnection (by simp)) γ (fun r ↦ f r • U r) t =
      d • U t + squareTimeRicciEndomorphism g T t (γ t) (f t • U t) := by
  have h_chart := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have h_diff := Manifold.differentiableAt_sectionCoord γ U
    ((hU.contMDiffAt t ht).mdifferentiableAt one_ne_zero) h_chart
  rw [CovariantDerivative.alongCurve_smul _ _ _ _ hf.differentiableAt h_diff,
    hU.alongCurve_eq t ht, hf.deriv, map_smul]

end IsRicciAdaptedOn

end TauCeti
