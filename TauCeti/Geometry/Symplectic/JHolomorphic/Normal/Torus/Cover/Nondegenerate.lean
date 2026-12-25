/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LineFrame
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Torus.Cover
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization

/-!
# Cauchy–Riemann operators nondegenerate on all finite covers of a torus

Let `C = ℂ ⧸ Λ` be a complex torus, `V` a complex line bundle over `C` and `D` a real
Cauchy–Riemann operator on `V`, for example the normal operator of a pseudoholomorphic embedding of
`C`. Taubes counts a square-zero torus together with its multiple covers, and for this he asks that
`D`, pulled back to every finite unbranched cover of `C`, has no kernel. This file states that
condition without reference to a frame of `V`, as `TauCeti.IsNondegenerateOnFiniteCovers D`, and
expresses it by the coefficients of `D` in a frame.

**On the plane.** Let `φ : X → C` be a locally injective holomorphic map and `ℓ : ℂ → X` a lift of
the projection `ℂ → C`, and let `e` be a smooth nowhere vanishing section of `V`. In the frame `e`
the operator is `∂bar + ν + μ conj` with functions `ν` and `μ` on `C`. A section `σ` of `φ*V` has a
coordinate `v : ℂ → ℂ`, `σ (ℓ z) = v z • e z`, and `φ*D σ` at `ℓ z` is the value at `z` of
`∂bar v + ν v + μ conj v`. So if `ℓ` is surjective, `φ*D σ = 0` exactly when `v` solves
`∂bar v + ν v + μ conj v = 0` on the plane.

**Finite covers.** For `X = ℂ ⧸ Λ'`, with `Λ' ≤ Λ` of finite index, the coordinates `v` are the
`Λ'`-periodic functions. Functions twisted by a sign character `χ : Λ' →+ ZMod 2` are periodic for
the kernel of `χ`, which has finite index in `Λ` too. So the condition on all finite covers contains
the condition for all sign twists on all finite covers, which is the form used in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Generic`. By the classification of
coverings of a torus it also covers every holomorphic covering `X → C` with a finite fibre, whether
or not `X` is given as a quotient of `ℂ`.

## Main definitions

* `TauCeti.IsNondegenerateOnFiniteCovers`: the pullback of an operator to every finite cover
  `ℂ ⧸ Λ' → ℂ ⧸ Λ` has no nonzero `C¹` section in its kernel.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_apply_lift`: the formula for
  `φ*D σ` in the coordinate of `σ` on the plane.
* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_eq_zero_iff`: `φ*D σ = 0`
  exactly when the coordinate of `σ` solves the equation on the plane.
* `TauCeti.IsRealCauchyRiemannOperator.isNondegenerateOnFiniteCovers_iff`: nondegeneracy on all
  finite covers in terms of twisted solutions on the plane.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_isCoveringMap`: an operator nondegenerate on
  finite covers has no kernel after pullback by any holomorphic covering with a finite fibre. This
  is the hypothesis on covers in `TauCeti.SmoothEmbedding.snd_eq_zero_of_genus_le_one`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  {V : ℂ ⧸ Λ → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle ℂ V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]
  {D : (Π x, V x) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {e : Π x, V x}

/-- Let `ℓ` lift a map `p` through a locally injective map `φ`, and let `s` be a local right inverse
of `p` near `p z` with `s (p z) = z`. Then `ℓ ∘ s` is a local left inverse of `φ` near `ℓ z`. -/
private theorem eventually_lift_apply_eq {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {φ : X → B} {ℓ : A → X} {p : A → B} {s : B → A} {z : A}
    (hinj : IsLocallyInjective φ) (hℓ : ∀ z, φ (ℓ z) = p z) (hφ : ContinuousAt φ (ℓ z))
    (hℓz : ContinuousAt ℓ z) (hs : ContinuousAt s (p z)) (hsz : s (p z) = z)
    (hsr : ∀ᶠ y in 𝓝 (p z), p (s y) = y) : ∀ᶠ x in 𝓝 (ℓ z), ℓ (s (φ x)) = x := by
  obtain ⟨U, hUo, hzU, hUi⟩ := hinj (ℓ z)
  have hU := hUo.mem_nhds hzU
  have hφc : Tendsto φ (𝓝 (ℓ z)) (𝓝 (p z)) := hℓ z ▸ hφ
  have hsc : Tendsto s (𝓝 (p z)) (𝓝 z) := by simpa only [hsz] using hs.tendsto
  filter_upwards [hU, (hℓz.tendsto.comp (hsc.comp hφc)) hU, hφc.eventually hsr] with x hx hx' hr
  exact hUi hx' hx ((hℓ _).trans hr)

section Lift

variable {E' H X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {j : SmoothAlmostComplexStructure I X} {φ : C^∞⟮I, X; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯}
  {σ : Π x, ((φ : X → ℂ ⧸ Λ) *ᵖ V) x} {ℓ : ℂ → X}

omit [IsManifold I ∞ X] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- The coordinate of a section along `φ` in a smooth frame is differentiable where the section
is. -/
private theorem mdifferentiableAt_lineCoord_comp {φ : X → ℂ ⧸ Λ} {σ : Π x, V (φ x)}
    (he : ∀ x, e x ≠ 0)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y)) {x : X}
    (hσ : MDifferentiableAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ (φ x) (σ x)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun x ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ x)) (σ x)) x := by
  have h := ((VectorBundle.lineSectionDiffeomorph (𝕜 := ℝ) (finrank_self ℂ) hes
    he).symm.contMDiff.mdifferentiable (by simp) _).comp x hσ
  simp only [Function.comp_def, VectorBundle.lineSectionDiffeomorph_symm_apply] at h
  exact (Trivial.mdifferentiableAt_mk_iff.1 h).2

/-- **The pullback operator on the plane.** Let `D` be a real Cauchy–Riemann operator on a line
bundle over `ℂ ⧸ Λ`, equal to `∂bar + ν + μ conj` in the smooth frame `e`. Let `φ : X → ℂ ⧸ Λ` be
pseudoholomorphic and locally injective, `ℓ : ℂ → X` a lift of the projection, and `σ` a section of
`φ*V` with coordinate `v`, `σ (ℓ z) = v z • e z`. If `w` is a tangent vector at `ℓ z` and
`u = dφ w`, then `(φ*D σ) w = (∂bar v + ν v + μ conj v)(z) conj u • e z`. -/
theorem IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_apply_lift
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D) (he : ∀ x, e x ≠ 0)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y))
    (hφ : IsPseudoholomorphic j (ofComplexManifold ℂ (ℂ ⧸ Λ)) φ) (hℓ : ∀ z, φ (ℓ z) = z) {z : ℂ}
    (hℓz : MDifferentiableAt 𝓘(ℝ, ℂ) I ℓ z) (hinj : IsLocallyInjective φ)
    (hσ : MDifferentiableAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun x ↦ TotalSpace.mk' ℂ (φ x) (σ x)) (ℓ z)) {w : TangentSpace I (ℓ z)} {u : ℂ}
    (hw : mfderiv I 𝓘(ℝ, ℂ) φ (ℓ z) w = u) :
    cauchyRiemannOperatorPullback ℂ j φ D σ (ℓ z) w =
      ((conjWirtingerDeriv
            (fun z ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ (ℓ z))) (σ (ℓ z))) z 1 +
          torusLinearCoeff (TauCeti.lineFrameOperator e he D) z *
            VectorBundle.lineCoord (finrank_self ℂ) (he (φ (ℓ z))) (σ (ℓ z)) +
          torusConjCoeff (TauCeti.lineFrameOperator e he D) z *
            conj (VectorBundle.lineCoord (finrank_self ℂ) (he (φ (ℓ z))) (σ (ℓ z)))) *
        conj u) • e (φ (ℓ z)) := by
  -- The coordinate `g` of `σ` descends near `φ (ℓ z)` to `c = g ∘ ℓ ∘ s`, with `s` a local inverse
  -- of the projection of the plane.
  let g : X → ℂ := fun x ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ x)) (σ x)
  have hge (x : X) : g x • e (φ x) = σ x := VectorBundle.lineCoord_smul_self _ _ _
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g (ℓ z) := mdifferentiableAt_lineCoord_comp he hes hσ
  have hq := Λ.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := ∞) z
  let s := hq.localInverse
  have hsz : s (z : ℂ ⧸ Λ) = z := hq.localInverse_left_inv hq.localInverse_mem_target
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s (z : ℂ ⧸ Λ) :=
    hq.mdifferentiableAt_localInverse (by simp)
  have hsl : ∀ᶠ w : ℂ in 𝓝 z, s (w : ℂ ⧸ Λ) = w := hq.localInverse_eventuallyEq_left
  let c : ℂ ⧸ Λ → ℂ := g ∘ ℓ ∘ s
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (φ (ℓ z)) := by
    rw [hℓ z]
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) I ℓ (s z) := by rwa [hsz]
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℂ) g ((ℓ ∘ s) z) := by
      rwa [Function.comp_apply, hsz]
    exact h2.comp _ (h1.comp _ hs)
  have hloc : ∀ᶠ x in 𝓝 (ℓ z), ℓ (s (φ x)) = x :=
    eventually_lift_apply_eq hinj hℓ φ.contMDiff.continuous.continuousAt hℓz.continuousAt
      hs.continuousAt hsz hq.localInverse_eventuallyEq_right
  have hce : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ y (c y • e y)) (φ (ℓ z)) :=
    hc.smul_totalSpace (hes.mdifferentiable (by simp) _)
  have key : cauchyRiemannOperatorPullback ℂ j φ D σ (ℓ z) =
      formPullback I 𝓘(ℝ, ℂ) φ (D fun y ↦ c y • e y) (ℓ z) := by
    rw [← hD.cauchyRiemannOperatorPullback_sectionPullback (hφ.isPseudoholomorphicAt _) hce]
    refine (hD.pullback hφ).apply_eq_of_eventuallyEq (Manifold.mdifferentiableAt_sectionPullback φ
      (φ.contMDiff.mdifferentiableAt (by simp)) hce) ?_
    filter_upwards [hloc] with x hx
    rw [sectionPullback_apply]
    simp only [c, Function.comp_apply, hx]
    exact (hge x).symm
  have hcg : (fun w : ℂ ↦ c w) =ᶠ[𝓝 z] g ∘ ℓ := by
    filter_upwards [hsl] with w hw
    simp only [c, Function.comp_apply, hw]
  have hcz : c z = (g ∘ ℓ) z := hcg.self_of_nhds
  have hT (y : ℂ ⧸ Λ) (hy : y = z) : torusCauchyRiemannOperator Λ
      (torusLinearCoeff (TauCeti.lineFrameOperator e he D))
      (torusConjCoeff (TauCeti.lineFrameOperator e he D)) c y u =
        (conjWirtingerDeriv (g ∘ ℓ) z 1 +
          torusLinearCoeff (TauCeti.lineFrameOperator e he D) z * (g ∘ ℓ) z +
          torusConjCoeff (TauCeti.lineFrameOperator e he D) z * conj ((g ∘ ℓ) z)) * conj u := by
    subst hy
    rw [torusCauchyRiemannOperator_quotientMk_apply, hcg.conjWirtingerDeriv_eq, hcz]
  refine (congrFun (congrArg DFunLike.coe key) w).trans ((formPullback_apply _ _ _).trans ?_)
  rw [hw]
  exact (hD.apply_smul_eq_torusCauchyRiemannOperator_smul (he := he)
    (hes.mdifferentiable (by simp)) hc u).trans (congrArg (· • e (φ (ℓ z))) (hT _ (hℓ z)))

/-- **The kernel of the pullback operator.** Let `D` be a real Cauchy–Riemann operator on a line
bundle over `ℂ ⧸ Λ`, equal to `∂bar + ν + μ conj` in the smooth frame `e`. Let `φ : X → ℂ ⧸ Λ` be
pseudoholomorphic and locally injective and `ℓ : ℂ → X` a surjective `C¹` lift of the projection. A
`C¹` section `σ` of `φ*V` satisfies `φ*D σ = 0` exactly when its coordinate `v`,
`σ (ℓ z) = v z • e z`, is a solution of `∂bar v + ν v + μ conj v = 0` on the plane. -/
theorem IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_eq_zero_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D) (he : ∀ x, e x ≠ 0)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y))
    (hφ : IsPseudoholomorphic j (ofComplexManifold ℂ (ℂ ⧸ Λ)) φ) (hinj : IsLocallyInjective φ)
    (hℓ : ∀ z, φ (ℓ z) = z) (hℓs : Function.Surjective ℓ) (hℓc : ContMDiff 𝓘(ℝ, ℂ) I 1 ℓ)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) 1
      fun x ↦ TotalSpace.mk' ℂ (E := (φ : X → ℂ ⧸ Λ) *ᵖ V) x (σ x)) :
    cauchyRiemannOperatorPullback ℂ j φ D σ = 0 ↔
      (fun z ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ (ℓ z))) (σ (ℓ z))) ∈
        contDiffCauchyRiemannKernel
          (fun z ↦ torusLinearCoeff (TauCeti.lineFrameOperator e he D) z)
          (fun z ↦ torusConjCoeff (TauCeti.lineFrameOperator e he D) z) := by
  have hσ' : ContMDiff I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ (φ x) (σ x) :=
    (Pullback.contMDiff_mk_iff φ (φ.contMDiff.of_le (by simp))).1 hσ
  have hv : ContDiff ℝ 1
      fun z ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ (ℓ z))) (σ (ℓ z)) := by
    have h := ((VectorBundle.lineSectionDiffeomorph (𝕜 := ℝ) (finrank_self ℂ) hes
      he).symm.contMDiff.of_le (by simp)).comp (hσ'.comp hℓc)
    simp only [Function.comp_def, VectorBundle.lineSectionDiffeomorph_symm_apply] at h
    exact (Trivial.contMDiff_mk_iff.1 h).2.contDiff
  have hℓd := hℓc.mdifferentiable one_ne_zero
  have key (z : ℂ) {w : TangentSpace I (ℓ z)} {u : ℂ} (hw : mfderiv I 𝓘(ℝ, ℂ) φ (ℓ z) w = u) :=
    hD.cauchyRiemannOperatorPullback_apply_lift he hes hφ hℓ (hℓd z) hinj
      (hσ'.mdifferentiable one_ne_zero _) hw
  rw [mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel]
  refine ⟨fun h ↦ ⟨⟨hv.differentiable one_ne_zero, fun z ↦ ?_⟩, hv⟩, fun h ↦ ?_⟩
  · -- `dℓ 1` is a tangent vector with `dφ (dℓ 1) = 1`.
    have hd : mfderiv I 𝓘(ℝ, ℂ) φ (ℓ z) (mfderiv 𝓘(ℝ, ℂ) I ℓ z (1 : ℂ)) = (1 : ℂ) := by
      have h1 := mfderiv_comp z (φ.contMDiff.mdifferentiableAt (by simp)) (hℓd z)
      have h2 : φ ∘ ℓ = (QuotientAddGroup.mk : ℂ → ℂ ⧸ Λ) := funext hℓ
      rw [h2, Λ.mfderiv_quotientMk] at h1
      exact (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) h1).symm
    have hk := key z hd
    rw [h, show conj (1 : ℂ) = 1 from map_one _, mul_one] at hk
    exact (smul_eq_zero.1 hk.symm).resolve_right (he _)
  · funext x
    obtain ⟨z, rfl⟩ := hℓs x
    ext w
    refine (key z rfl).trans ?_
    rw [h.1.2 z, zero_mul, zero_smul]
    rfl

end Lift

omit [DiscreteTopology Λ] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- A vector with coordinate zero in a line is zero. -/
private theorem eq_zero_of_lineCoord_eq_zero {x : ℂ ⧸ Λ} {he : e x ≠ 0} {w : V x}
    (h : VectorBundle.lineCoord (finrank_self ℂ) he w = 0) : w = 0 := by
  rw [← VectorBundle.lineCoord_smul_self (finrank_self ℂ) he w, h, zero_smul]

/-- An operator `D` on sections of a line bundle `V` over the torus `ℂ ⧸ Λ`, with values in
one-forms, is **nondegenerate on finite covers** if, for every subgroup `Λ' ≤ Λ` of finite index
with projection `φ : ℂ ⧸ Λ' → ℂ ⧸ Λ`, the operator `φ*D` on the pullback bundle `φ*V` has no nonzero
`C¹` section in its kernel. The case `Λ' = Λ` is the nondegeneracy of `D` itself.

The projection `φ` is bundled as a smooth map, with its underlying function prescribed, because
`TauCeti.cauchyRiemannOperatorPullback` takes a smooth map. For a real Cauchy–Riemann operator the
condition also controls sections with values in the sign twists of `V` and arbitrary holomorphic
coverings with a finite fibre; see
`TauCeti.IsRealCauchyRiemannOperator.isNondegenerateOnFiniteCovers_iff` and
`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_isCoveringMap`. -/
def IsNondegenerateOnFiniteCovers
    (D : (Π x, V x) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) : Prop :=
  ∀ (Λ' : AddSubgroup ℂ) [DiscreteTopology Λ'] (h : Λ' ≤ Λ), Λ'.relIndex Λ ≠ 0 →
    ∀ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ Λ'; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯, ⇑φ = AddSubgroup.quotientMapOfLE h →
      ∀ σ : Π x, ((φ : ℂ ⧸ Λ' → ℂ ⧸ Λ) *ᵖ V) x,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
          (fun x ↦ TotalSpace.mk' ℂ (E := (φ : ℂ ⧸ Λ' → ℂ ⧸ Λ) *ᵖ V) x (σ x)) →
        cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ')) φ D σ = 0 → σ = 0

omit [DiscreteTopology Λ] in
/-- Functions twisted by a sign character of a finite index subgroup `Λ'` of `Λ` are periodic for a
smaller finite index subgroup, the kernel of the character. -/
private theorem exists_le_relIndex_ne_zero_signTwisted_le {Λ' : AddSubgroup ℂ}
    (h : Λ' ≤ Λ) (h0 : Λ'.relIndex Λ ≠ 0) (χ : Λ' →+ ZMod 2) :
    ∃ Γ ≤ Λ, Γ.relIndex Λ ≠ 0 ∧
      (signTwisted ℝ Λ'.subtype χ : Submodule ℝ (ℂ → ℂ)) ≤ signTwisted ℝ Γ.subtype 0 := by
  have hle : χ.ker.map Λ'.subtype ≤ Λ' := AddSubgroup.map_subtype_le _
  refine ⟨χ.ker.map Λ'.subtype, hle.trans h, ?_, fun v hv ↦ mem_signTwisted_zero.2 ?_⟩
  · rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hle h]
    refine mul_ne_zero ?_ h0
    rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf,
      AddSubgroup.comap_map_eq_self_of_injective Λ'.subtype_injective, AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  · rintro ⟨_, g, hg, rfl⟩ z
    simpa [AddMonoidHom.mem_ker.1 hg] using mem_signTwisted.1 hv ⟨g, by simp⟩ z

namespace IsRealCauchyRiemannOperator

variable (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D)
  (he : ∀ x, e x ≠ 0)
  (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y))

include hD hes

/-- **Nondegeneracy on finite covers in a frame.** Let `D` be a real Cauchy–Riemann operator on a
line bundle over `ℂ ⧸ Λ`, equal to `∂bar + ν + μ conj` in the smooth frame `e`. Then `D` is
nondegenerate on finite covers exactly when, for every subgroup `Λ' ≤ Λ` of finite index and every
sign character `χ` of `Λ'`, the equation `∂bar v + ν v + μ conj v = 0` on the plane has no nonzero
`C¹` solution `v` twisted by `χ`. -/
theorem isNondegenerateOnFiniteCovers_iff :
    IsNondegenerateOnFiniteCovers D ↔ ∀ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 → ∀ χ : Λ' →+ ZMod 2,
      signTwisted ℝ Λ'.subtype χ ⊓ contDiffCauchyRiemannKernel
        (fun z ↦ torusLinearCoeff (TauCeti.lineFrameOperator e he D) z)
        (fun z ↦ torusConjCoeff (TauCeti.lineFrameOperator e he D) z) = ⊥ := by
  have key {Λ' : AddSubgroup ℂ} [DiscreteTopology Λ'] (h : Λ' ≤ Λ)
      {φ : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ Λ'; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯} (hφ : ⇑φ = AddSubgroup.quotientMapOfLE h)
      {σ : Π x, ((φ : ℂ ⧸ Λ' → ℂ ⧸ Λ) *ᵖ V) x}
      (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
        (fun x ↦ TotalSpace.mk' ℂ (E := (φ : ℂ ⧸ Λ' → ℂ ⧸ Λ) *ᵖ V) x (σ x))) :=
    hD.cauchyRiemannOperatorPullback_eq_zero_iff (j := ofComplexManifold ℂ (ℂ ⧸ Λ')) he hes
      (by
        rw [hφ, isPseudoholomorphic_ofComplexManifold_iff]
        exact (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE (I := 𝓘(ℂ)) (n := ∞) Λ'
          h).contMDiff.mdifferentiable (by simp))
      (by
        rw [hφ]
        exact (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE (I := 𝓘(ℝ, ℂ)) (n := ∞) Λ'
          h).isLocalHomeomorph.isLocallyInjective)
      (ℓ := QuotientAddGroup.mk) (fun z ↦ by rw [hφ, AddSubgroup.quotientMapOfLE_apply_mk])
      QuotientAddGroup.mk_surjective
      (Λ'.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := 1)).contMDiff hσ
  refine ⟨fun hN Λ' h h0 χ ↦ ?_, fun hN Λ' _ h h0 φ hφ σ hσ hσ0 ↦ ?_⟩
  · -- A twisted solution is periodic for a smaller lattice `Γ`, and descends to `ℂ ⧸ Γ`.
    obtain ⟨Γ, hΓ, hΓ0, hle⟩ := exists_le_relIndex_ne_zero_signTwisted_le h h0 χ
    refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
    have : DiscreteTopology Γ := .of_subset ‹DiscreteTopology Λ› hΓ
    let φ : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ Γ; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯ :=
      ⟨AddSubgroup.quotientMapOfLE hΓ, (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Γ
        hΓ).contMDiff⟩
    let u : ℂ ⧸ Γ → ℂ := signTwistedZeroEquivQuotientFun ℝ Γ ⟨v, hle hv.1⟩
    have hu (z : ℂ) : u z = v z := signTwistedZeroEquivQuotientFun_apply_mk ⟨v, hle hv.1⟩ z
    let σ : Π x, ((φ : ℂ ⧸ Γ → ℂ ⧸ Λ) *ᵖ V) x := fun x ↦ u x • e (φ x)
    have hcoord : (fun z : ℂ ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ z)) (σ z)) = v :=
      funext fun z ↦ (VectorBundle.lineCoord_apply_smul _ _ _).trans (hu z)
    have hus : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u :=
      ((Γ.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := 1)).contMDiff_comp_iff
        QuotientAddGroup.mk_surjective le_rfl).1
        ((funext hu : u ∘ QuotientAddGroup.mk = v) ▸
          (mem_contDiffCauchyRiemannKernel.1 hv.2).2.contMDiff)
    have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
        (fun x ↦ TotalSpace.mk' ℂ (E := (φ : ℂ ⧸ Γ → ℂ ⧸ Λ) *ᵖ V) x (σ x)) :=
      (Pullback.contMDiff_mk_iff φ (φ.contMDiff.of_le (by simp))).2
        (hus.smul_totalSpace ((hes.comp φ.contMDiff).of_le (by simp)))
    have h1 := hN Γ hΓ hΓ0 φ rfl σ hσ ((key hΓ rfl hσ).2 (by rw [hcoord]; exact hv.2))
    rw [← hcoord, h1]
    exact funext fun z ↦ map_zero _
  · have hv := (key h hφ hσ).1 hσ0
    have h1 := (Submodule.eq_bot_iff _).1 (hN Λ' h h0 0) _ ⟨mem_signTwisted_zero.2 fun g z ↦
      congrArg (fun x ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ x)) (σ x))
        (QuotientAddGroup.mk_add_of_mem z g.property), hv⟩
    funext x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact eq_zero_of_lineCoord_eq_zero (he := he (φ z)) (congrFun h1 z)

/-- **No kernel on any holomorphic covering with a finite fibre.** Let `D` be a real Cauchy–Riemann
operator on a line bundle over `ℂ ⧸ Λ` with a smooth nowhere vanishing section, and suppose that `D`
is nondegenerate on finite covers. If `φ : X → ℂ ⧸ Λ` is a holomorphic covering by a connected
Riemann surface, one of whose fibres is finite, then the only `C¹` section `σ` of `φ*V` with
`φ*D σ = 0` is zero. -/
theorem eq_zero_of_isCoveringMap (hN : IsNondegenerateOnFiniteCovers D) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] [PreconnectedSpace X]
    {φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯}
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ (ℂ ⧸ Λ)) φ)
    (hcov : IsCoveringMap φ) {y : ℂ ⧸ Λ} (hfin : (φ ⁻¹' {y}).Finite)
    {σ : Π x, ((φ : X → ℂ ⧸ Λ) *ᵖ V) x}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
      (fun x ↦ TotalSpace.mk' ℂ (E := (φ : X → ℂ ⧸ Λ) *ᵖ V) x (σ x)))
    (hσ0 : cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ = 0)
    (he : ∀ x, e x ≠ 0) : σ = 0 := by
  funext x
  have hq := Λ.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.2 ‹_›)
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (φ x)
  obtain ⟨Λ', ℓ, hΛ', hℓ, -, -, hℓs, hper⟩ :=
    hcov.exists_continuousMap_comp_eq_and_apply_eq_apply_iff hq hv.symm
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hidx : Λ'.relIndex Λ ≠ 0 := hq.relIndex_ne_zero_of_finite hℓ hper hfin
  have hinj := hcov.isLocalHomeomorph.isLocallyInjective
  -- The lift is holomorphic: `φ ∘ ℓ` is holomorphic and `φ` is locally injective.
  have hℓd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ℓ := fun z ↦ by
    obtain ⟨U, hUo, hzU, hUi⟩ := hinj (ℓ z)
    refine mdifferentiableAt_of_comp_of_injOn ℓ.continuous.continuousAt
      (.of_forall (isPseudoholomorphic_ofComplexManifold_iff.1 hφ))
      ⟨U, hUo.mem_nhds hzU, hUi⟩ (.of_forall fun z' ↦ ?_)
    rw [hℓ]
    exact (Λ.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ⊤)).contMDiff.mdifferentiable
      (by simp) z'
  have hℓs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ℓ := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hℓd.contMDiff (n := 1)).restrictScalars ℝ
  have hker := (hD.cauchyRiemannOperatorPullback_eq_zero_iff he hes hφ hinj (congrFun hℓ) hℓs
    hℓs' hσ).1 hσ0
  have hz := (Submodule.eq_bot_iff _).1
    ((hD.isNondegenerateOnFiniteCovers_iff he hes).1 hN Λ' hΛ' hidx 0) _
    ⟨mem_signTwisted_zero.2 fun g z ↦
      congrArg (fun x ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ x)) (σ x))
        ((hper z (z + g)).2 (by simp)).symm, hker⟩
  obtain ⟨z, rfl⟩ := hℓs x
  exact eq_zero_of_lineCoord_eq_zero (he := he (φ (ℓ z))) (congrFun hz z)

end IsRealCauchyRiemannOperator

end TauCeti
