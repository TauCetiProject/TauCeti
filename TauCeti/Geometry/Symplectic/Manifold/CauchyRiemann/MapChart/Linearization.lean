/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Connection
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AlmostEverywhere

/-!
# The derivative of the Cauchy–Riemann section in the exponential chart

Let `u : M → N` be a smooth pseudoholomorphic map from a closed almost complex manifold `(M, j)` to
a Riemannian manifold with an almost complex structure `J`, and let `F` be the Cauchy–Riemann
section in the exponential chart at `u` (`TauCeti.SobolevSection.cauchyRiemannExpChart`), a smooth
map from an open subset of `W^{1,p}(u^* TN)` to `L^p(Hom(TM, u^* TN))` which vanishes at `0`. This
file computes its derivative at `0`: for every torsion-free connection on `TN`, it sends a section
`s` of class `C²` to the one-form

`D_u s = ½ (∇s + J(u) ∘ ∇s ∘ j) + ½ (∇_s J)(u) ∘ du ∘ j`

(`TauCeti.covariantCauchyRiemannLinearization`).

The proof is pointwise. For `f_t x = exp_{u x} (t s x)`, the value of `F` at `t s` is represented by
`P_{(x, t s x)} ∘ ∂bar_J f_t`, where `P_w` is the inverse of the fibre derivative of the exponential
map at `w`. Since `∂bar_J u = 0`, only the derivative of `∂bar_J f_t` contributes at `t = 0`, and
`P` is the identity on the zero section. As `t⁻¹ F(t s)` also converges in `L^p`, its limit is
represented by the pointwise limit.

## Main results

* `TauCeti.fiberwiseChartVertical_riemannianExpGraphTube_zero`: the vertical part of the inverse
  differential of the exponential map along `u` is the identity on the zero section.
* `TauCeti.tendsto_inv_smul_cauchyRiemannSection_riemannianExp`: the pointwise derivative along
  `t ↦ exp_u (t s)`.
* `TauCeti.SobolevSection.represents_fderiv_cauchyRiemannExpChart_zero`: the derivative at the zero
  section, on sections of class `C²`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, Proposition 3.1.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

section Pointwise

open TauCeti.Manifold

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff I I' ∞ u)
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative I E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)}
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

omit [FiniteDimensional ℝ E] [T2Space M] [cov.ContMDiffCovariantDerivative ∞] in
/-- The vertical part `P_w` of the inverse differential of the exponential map along `u` is the
identity at the points `w = (x, 0)` of the zero section. -/
theorem fiberwiseChartVertical_riemannianExpGraphTube_zero (hr0 : 0 < r) {x : M} (hxU : u x ∈ U)
    (b : TangentSpace I' (u x)) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
      Bundle.Pullback.contMDiffVectorBundle hu
    cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ b = b := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have h := cov.fiberwiseChartVertical_fiberwiseDeriv (I' := I')
    (Φ := Manifold.riemannianExpGraphTube hu hU hr) (by simp)
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply]) (w := ⟨x, 0⟩)
    ((Manifold.mem_riemannianExpGraphTube_source hr hu hU).2 ⟨hxU, by simpa using hr0⟩) b
  exact (congrArg (fun c : E' ↦ (cov.fiberwiseChartVertical I'
    (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ c : E'))
    (Manifold.fiberwiseDeriv_riemannianExpGraphTube_zero hr hu hU hr0 hxU b).symm).trans h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- For a section `s` of `u^* TN` the map `(t, y) ↦ exp_{u y} (t s y)` is as smooth as `s` at the
points `(t, x)` for which `t s x` lies in the tube on which the exponential map is a chart. -/
private theorem contMDiffAt_uncurry_riemannianExp_smul {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    {s : ∀ x, ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x} {t : ℝ} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, E')) n (fun y ↦ TotalSpace.mk' E' y (s y)) x)
    (hw : TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x (t • s x) ∈
      (Manifold.riemannianExpGraphTube hu hU hr).source) :
    ContMDiffAt (𝓘(ℝ).prod I) I' n
      (Function.uncurry fun (t : ℝ) y ↦ Manifold.riemannianExp I' N (u y) (t • s y)) (t, x) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : ContMDiffVectorBundle n E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I := .of_le hn
  have h₁ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E')) n
      (fun q : ℝ × M ↦ TotalSpace.mk' E' q.2 (q.1 • s q.2)) (t, x) :=
    contMDiffAt_fst.smul_totalSpace (hs.comp (t, x) contMDiffAt_snd)
  have h₂ := (Manifold.riemannianExpGraphTube hu hU hr).contMDiffOn.contMDiffAt
    ((Manifold.riemannianExpGraphTube hu hU hr).open_source.mem_nhds hw)
  refine (contMDiffAt_snd.comp (t, x) ((h₂.of_le hn).comp (t, x) h₁)).congr_of_eventuallyEq
    (.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, Manifold.riemannianExpGraphTube_apply]
  rfl

/-- **The derivative of the Cauchy–Riemann section along the exponential map.** Let `u` be
pseudoholomorphic at `x` and let `s` be a section of `u^* TN` of class `C²` at `x`. Then the curve
`t ↦ P_{(x, t s x)} (∂bar_J (exp_u (t s)) x v)` in the fibre of `u^* TN` at `x`, which vanishes at
`t = 0`, has derivative `D_u s x v` there, for the linearization `D_u` written with any torsion-free
connection on `TN`. -/
theorem tendsto_inv_smul_cauchyRiemannSection_riemannianExp (ht : cov'.IsTorsionFree)
    {s : ∀ x, ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x} {x : M} (hxU : u x ∈ U)
    (hr0 : 0 < r)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, E')) 2 (fun y ↦ TotalSpace.mk' E' y (s y)) x)
    (hx : I.IsInteriorPoint x) (hJ : IsPseudoholomorphicAt j J u x) (v : TangentSpace I x) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
      Bundle.Pullback.contMDiffVectorBundle hu
    Tendsto (fun t : ℝ ↦ t⁻¹ • cov.fiberwiseChartVertical I'
        (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, t • s x⟩
        (cauchyRiemannSection j J (fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y)) x v))
      (𝓝[≠] 0) (𝓝 (covariantCauchyRiemannLinearization cov' j J u s x v)) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have hΦs : TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x
      ((0 : ℝ) • s x) ∈ (Manifold.riemannianExpGraphTube hu hU hr).source := by
    rw [zero_smul]
    exact (Manifold.mem_riemannianExpGraphTube_source hr hu hU).2 ⟨hxU, by simpa using hr0⟩
  let f : ℝ → M → N := fun t y ↦ Manifold.riemannianExp I' N (u y) (t • s y)
  have hf0 : f 0 = u := funext fun y ↦ by
    simp only [f, zero_smul]
    exact Manifold.riemannianExp_zero (I := I') (u y)
  have hf : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (Function.uncurry f) (0, x) :=
    contMDiffAt_uncurry_riemannianExp_smul hu hU hr (by simp) hs hΦs
  have hvar : ∀ y, familyVariationField I' f 0 y = s y := fun y ↦ by
    rw [familyVariationField_apply]
    exact Manifold.curveVelocity_riemannianExp_smul_zero (u y) (s y)
  have hd := hasDerivAt_sectionCoord_cauchyRiemannSection j J ht hf hx (by rwa [hf0]) v
  have hb0 : cauchyRiemannSection j J (f 0) x v = 0 := by
    rw [hf0, hJ.cauchyRiemannSection_eq_zero, _root_.zero_apply]
  -- The curve `t ↦ exp_{u x} (t • s x)`, read off the exponential map along `u`.
  have hγ (γ : ℝ → N) (h : γ = fun t ↦ f t x) :
      HasDerivAt (sectionCoord ℝ (F := E') (V := (TangentSpace I' : N → Type _)) γ
        (fun t ↦ cauchyRiemannSection j J (f t) x v) (γ 0))
        (covariantCauchyRiemannLinearization cov' j J (f 0) (familyVariationField I' f 0) x v)
        0 := by
    subst h
    exact hd
  have h := cov.tendsto_inv_smul_fiberwiseChartVertical_apply
    (Φ := Manifold.riemannianExpGraphTube hu hU hr)
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply]) (x := x) (v := fun t : ℝ ↦ t • s x)
    (by fun_prop) hΦs (b := fun t ↦ cauchyRiemannSection j J (f t) x v) hb0
    (hγ _ (funext fun t ↦ by rw [Manifold.riemannianExpGraphTube_apply]))
  refine h.trans_eq (congrArg 𝓝 ?_)
  have hD : covariantCauchyRiemannLinearization cov' j J (f 0) (familyVariationField I' f 0) x v =
      covariantCauchyRiemannLinearization cov' j J u s x v := by
    rw [show familyVariationField I' f 0 = s from funext hvar, hf0]
  have hz : TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x
      ((0 : ℝ) • s x) = ⟨x, 0⟩ := by rw [zero_smul]
  exact (congrArg₂ (fun (w : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
    (c : E') ↦ (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr) w c : E'))
      hz hD).trans
    (fiberwiseChartVertical_riemannianExpGraphTube_zero hu cov hU hr hr0 hxU _)

end Pointwise

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) I' ∞ u)
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, E) E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)}
  {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (finrank ℝ E : ℝ≥0∞) < p)
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- Pointwise convergence of continuous linear maps on a finite-dimensional space is convergence,
for a family indexed by a punctured neighbourhood of `0`. -/
private theorem tendsto_clm_of_forall_tendsto {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X →L[ℝ] Y}
    {g : X →L[ℝ] Y} (h : ∀ v, Tendsto (fun t ↦ f t v) (𝓝[≠] 0) (𝓝 (g v))) :
    Tendsto f (𝓝[≠] 0) (𝓝 g) := by
  rw [← continuousAt_update_same, continuousAt_clm_apply]
  intro v
  refine (continuousAt_update_same.2 (h v)).congr (.of_forall fun t ↦ ?_)
  obtain rfl | ht := eq_or_ne t 0 <;> simp [*]

/-- **The derivative of the Cauchy–Riemann section at a pseudoholomorphic map.** Let `u` be a smooth
pseudoholomorphic map from a closed manifold, with `u(M) ⊆ U`. If `w` in `W^{1,p}(u^* TN)`,
`p > dim M`, is represented by a section `s` of class `C²`, then the derivative at the zero section
of the Cauchy–Riemann section in the exponential chart sends `w` to the element of
`L^p(Hom(TM, u^* TN))` represented by `D_u s`, for the linearization `D_u` written with any
torsion-free connection on `TN`. -/
theorem represents_fderiv_cauchyRiemannExpChart_zero (ht' : cov'.IsTorsionFree)
    (huU : ∀ x, u x ∈ U) (hJ : IsPseudoholomorphic j J u) {w : SobolevSection A volume p 1}
    {s : ∀ x, ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E')) 2 (fun y ↦ TotalSpace.mk' E' y (s y)))
    (hw : w.Represents s) :
    (fderiv ℝ (cauchyRiemannExpChart (A := A) hu j J cov hp hU hr) 0 w).Represents fun x ↦
      covariantCauchyRiemannLinearization cov' j J u s x := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have : CompactSpace M := A.compactSpace
  have : T2Space M := A.t2Space
  have hc : HasContinuousRepresentatives A volume p 1 := .of_finrank_lt hp
  set F := cauchyRiemannExpChart (A := A) hu j J cov hp hU hr
  have hopen := isOpen_expChart_source (A := A) hu hc hU hr
  have h0 := zero_mem_expChart_source (A := A) hu hc hU hr huU
  have hF0 : F 0 = 0 :=
    (cauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic hu j J cov hp hU hr huU).2 hJ
  have hd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    (((contDiffOn_cauchyRiemannExpChart hu j J cov hp hU hr).contDiffAt
      (hopen.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hline := (hd.hasLineDerivAt w).tendsto_slope_zero
  simp only [zero_add, hF0, sub_zero] at hline
  have hts (t : ℝ) : toSection (t • w) = t • s := by
    rw [toSection_smul hc]
    congr 1
    exact (eq_toSection hs.continuous hw).symm
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • w ∈ (expChart (A := A) hu hc hU hr).source :=
    nhdsWithin_le_nhds <| (by fun_prop : Continuous fun t : ℝ ↦ t • w).continuousAt
      |>.preimage_mem_nhds (hopen.mem_nhds (by simpa using h0))
  -- For small `t` the map `exp_u (t • s)` is as smooth as `s`.
  have hsm (t : ℝ) (ht : t • w ∈ (expChart (A := A) hu hc hU hr).source) :
      ContMDiff 𝓘(ℝ, E) I' 1 fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y) := fun y ↦ by
    rw [expChart_source, mem_ofPred_eq, hts] at ht
    exact (contMDiffAt_uncurry_riemannianExp_smul hu hU hr (by simp)
      ((hs y).of_le (by norm_num))
        ((Manifold.mem_riemannianExpGraphTube_source hr hu hU).2 (ht y))).comp y
          (contMDiffAt_const.prodMk contMDiffAt_id)
  refine Represents.of_tendsto (s := fun t x ↦ t⁻¹ • (cov.fiberwiseChartVertical I'
    (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, t • s x⟩).comp (cauchyRiemannSection j J
      (fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y)) x)) ?_ hline ?_
  · filter_upwards [hsmall] with t ht
    have he : (expChart (A := A) hu hc hU hr (t • w) : M → N) =
        fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y) := funext fun y ↦ by
      rw [expChart_apply, hts]
      rfl
    have h := represents_cauchyRiemannExpChart_cauchyRiemannSection hu j J cov hp hU hr ht
      (he ▸ hsm t ht)
    rw [he, hts] at h
    exact h.smul t⁻¹
  · intro x
    have hx := fun v ↦ tendsto_inv_smul_cauchyRiemannSection_riemannianExp hu j J cov hU hr ht'
      (s := s) (huU x) (Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem) (hs x)
      (BoundarylessManifold.isInteriorPoint) (hJ.isPseudoholomorphicAt x) v
    -- The fibres of `TM` and `u^* TN` are the model spaces `E` and `E'` by definition.
    exact tendsto_clm_of_forall_tendsto (X := E) (Y := E') hx

end SobolevSection

end TauCeti
