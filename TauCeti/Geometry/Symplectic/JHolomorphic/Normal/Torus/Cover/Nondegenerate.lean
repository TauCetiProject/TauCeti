/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.Complex.CoveringLift
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.PhaseFrame
import TauCeti.Topology.SeparatedMap

/-!
# Tori that are nondegenerate on all finite covers

Taubes's count of pseudoholomorphic curves in a symplectic four-manifold counts an embedded
square-zero torus `C` together with its multiple covers. For this the normal operator of `C` must be
nondegenerate on every finite unbranched cover of `C`. This file states the condition for a real
Cauchy–Riemann operator on any complex line bundle over `ℂ ⧸ Λ`, without reference to a frame
(`TauCeti.IsNondegenerateOnFiniteCovers`), and for the normal operator of a framed torus in its
frame (`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`). The two are related by
`TauCeti.IsRealCauchyRiemannOperator.isNondegenerateOnFiniteCovers_iff`, which expresses the first
by the coefficients of the operator in a frame, in the form that defines the second.

## Operators on line bundles

Let `V` be a complex line bundle over the complex torus `C = ℂ ⧸ Λ` and `D` a real Cauchy–Riemann
operator on `V`.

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

## Framed tori

For a framed torus `T` (`TauCeti.NormallyFramedTorus`), uniformized as `ℂ ⧸ Λ`, with normal operator
`∂bar + ν + μ conj`, a finite cover is `ℂ ⧸ Λ'` for a sublattice `Λ' ≤ Λ` of finite index, a sign
line is a character `χ : Λ' → ℤ/2`, and the condition is that `∂bar v + ν v + μ conj v = 0` has no
nonzero solution `v` on `ℂ` twisted by `χ` along `Λ'`.

* The condition is **a property of the image** of the torus in `X`
  (`TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq`). For framed tori `ℂ ⧸ Λ`
  and `ℂ ⧸ M` with the same image, the normal operators differ by an affine change of variable
  `z ↦ b + a z` with `a M = Λ` and a change of frame `g`
  (`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_range_eq`), and `v ↦ g⁻¹ v (b + a z)`
  carries the twisted solutions on a cover of the first to those on a cover of the second.
* It **does not depend on the metric** of `X` through which the normal operator is defined
  (`TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_congr_riemannianBundle`).
* It makes all the **twisted determinant signs** of the torus and of its covers nonzero, so the
  signs of the covers are determined by those of the torus
  (`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.torusTwistSign_eq_coverTwistSign`).

## Main definitions

* `TauCeti.IsNondegenerateOnFiniteCovers`: the pullback of an operator to every finite cover
  `ℂ ⧸ Λ' → ℂ ⧸ Λ` has no nonzero `C¹` section in its kernel.
* `TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`: the normal operator is nondegenerate on all
  finite covers with all twists.

## Main results

* `TauCeti.IsNondegenerateOnFiniteCovers.eq_zero`: a real Cauchy–Riemann operator nondegenerate on
  finite covers has no nonzero `C¹` section in its kernel.
* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_apply_lift`: the formula for
  `φ*D σ` in the coordinate of `σ` on the plane.
* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_eq_zero_iff`: `φ*D σ = 0`
  exactly when the coordinate of `σ` solves the equation on the plane.
* `TauCeti.IsRealCauchyRiemannOperator.isNondegenerateOnFiniteCovers_iff`: nondegeneracy on all
  finite covers in terms of twisted solutions on the plane.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_isCoveringMap`: an operator nondegenerate on
  finite covers has no kernel after pullback by any holomorphic covering with a finite fibre. This
  is the hypothesis on covers in `TauCeti.SmoothEmbedding.snd_eq_zero_of_genus_le_one`.
* `TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_isNondegenerateOnFiniteCovers`: a framed
  torus is nondegenerate on all finite covers exactly when its normal operator, on sections of the
  normal line, is.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Operators on line bundles -/

section LineBundle

open Filter Topology
open scoped TauCeti.ComplexManifold

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  {V : ℂ ⧸ Λ → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle ℂ V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]
  {D : (Π x, V x) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {e : Π x, V x}

section Lift

variable {E' H X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {j : SmoothAlmostComplexStructure I X} {φ : C^∞⟮I, X; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯}
  {σ : Π x, ((φ : X → ℂ ⧸ Λ) *ᵖ V) x} {ℓ : ℂ → X}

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
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g (ℓ z) :=
    VectorBundle.mdifferentiableAt_lineCoord_apply_comp (finrank_self ℂ) hes he (by simp) hσ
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
    hinj.eventually_lift_apply_eq hℓ φ.contMDiff.continuous.continuousAt hℓz.continuousAt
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
      fun z ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (φ (ℓ z))) (σ (ℓ z)) :=
    (VectorBundle.contMDiff_lineCoord_apply_comp (finrank_self ℂ) (hes.of_le (by simp)) he
      (ψ := fun z ↦ φ (ℓ z)) (t := fun z ↦ σ (ℓ z)) (hσ'.comp hℓc)).contDiff
  have hℓd := hℓc.mdifferentiable one_ne_zero
  have key (z : ℂ) {w : TangentSpace I (ℓ z)} {u : ℂ} (hw : mfderiv I 𝓘(ℝ, ℂ) φ (ℓ z) w = u) :=
    hD.cauchyRiemannOperatorPullback_apply_lift he hes hφ hℓ (hℓd z) hinj
      (hσ'.mdifferentiable one_ne_zero _) hw
  rw [mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel]
  refine ⟨fun h ↦ ⟨⟨hv.differentiable one_ne_zero, fun z ↦ ?_⟩, hv⟩, fun h ↦ ?_⟩
  · -- `dℓ 1` is a tangent vector with `dφ (dℓ 1) = 1`.
    have hd : mfderiv I 𝓘(ℝ, ℂ) φ (ℓ z) (mfderiv 𝓘(ℝ, ℂ) I ℓ z (1 : ℂ)) = (1 : ℂ) := by
      have h1 := mfderiv_comp_apply z (φ.contMDiff.mdifferentiableAt (by simp)) (hℓd z) (1 : ℂ)
      have h2 : (φ : X → ℂ ⧸ Λ) ∘ ℓ = QuotientAddGroup.mk := funext hℓ
      rw [h2, Λ.mfderiv_quotientMk_apply] at h1
      exact h1.symm
    have hk := key z hd
    rw [h, show conj (1 : ℂ) = 1 from map_one _, mul_one] at hk
    exact (smul_eq_zero.1 hk.symm).resolve_right (he _)
  · funext x
    obtain ⟨z, rfl⟩ := hℓs x
    ext w
    refine (key z rfl).trans ?_
    rw [h.1.2 z, zero_mul, zero_smul, Pi.zero_apply, zero_apply]
    -- The two zeros lie in `V (φ (ℓ z))` and in the fibre of `φ*V` at `ℓ z`, which is the same
    -- space by definition, but `rw` only closes goals up to reducible unfolding.
    rfl

end Lift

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

omit [VectorBundle ℂ ℂ V] in
/-- The defining condition of nondegeneracy on finite covers. -/
theorem isNondegenerateOnFiniteCovers_def :
    IsNondegenerateOnFiniteCovers D ↔
      ∀ (Λ' : AddSubgroup ℂ) [DiscreteTopology Λ'] (h : Λ' ≤ Λ), Λ'.relIndex Λ ≠ 0 →
        ∀ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ Λ'; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯, ⇑φ = AddSubgroup.quotientMapOfLE h →
          ∀ σ : Π x, ((φ : ℂ ⧸ Λ' → ℂ ⧸ Λ) *ᵖ V) x,
            ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
              (fun x ↦ TotalSpace.mk' ℂ (E := (φ : ℂ ⧸ Λ' → ℂ ⧸ Λ) *ᵖ V) x (σ x)) →
            cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ')) φ D σ = 0 → σ = 0 :=
  Iff.rfl

omit [VectorBundle ℂ ℂ V] in
/-- **No kernel on the trivial cover.** A real Cauchy–Riemann operator `D` nondegenerate on finite
covers has no nonzero `C¹` section in its kernel: this is the cover `Λ' = Λ`. -/
theorem IsNondegenerateOnFiniteCovers.eq_zero (hN : IsNondegenerateOnFiniteCovers D)
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D) {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x))
    (h : D s = 0) : s = 0 := by
  -- Pull `s` back along the identity of `ℂ ⧸ Λ`, written as the projection of the cover `Λ ≤ Λ`.
  let φ : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ Λ; 𝓘(ℝ, ℂ), ℂ ⧸ Λ⟯ :=
    ⟨AddSubgroup.quotientMapOfLE le_rfl,
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ le_rfl).contMDiff⟩
  have hφ : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) (ofComplexManifold ℂ (ℂ ⧸ Λ)) φ := by
    rw [isPseudoholomorphic_ofComplexManifold_iff]
    exact (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE (I := 𝓘(ℂ)) (n := ∞) Λ
      le_rfl).contMDiff.mdifferentiable (by simp)
  have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
      (fun x ↦ TotalSpace.mk' ℂ (E := (φ : ℂ ⧸ Λ → ℂ ⧸ Λ) *ᵖ V) x (sectionPullback φ s x)) := by
    refine (Pullback.contMDiff_mk_iff φ (φ.contMDiff.of_le (by simp))).2 ?_
    simp only [sectionPullback_apply]
    exact hs.comp (φ.contMDiff.of_le (by simp))
  have h0 := hN Λ le_rfl (by rw [AddSubgroup.relIndex_self]; exact one_ne_zero) φ rfl _ hσ
    (funext fun x ↦ by
      rw [hD.cauchyRiemannOperatorPullback_sectionPullback (hφ.isPseudoholomorphicAt x)
        (hs.mdifferentiable one_ne_zero _)]
      ext v
      rw [formPullback_apply, h, Pi.zero_apply, zero_apply, Pi.zero_apply, zero_apply]
      -- The two zeros lie in `V (φ x)` and in the fibre of `φ*V` at `x`, which is the same space
      -- by definition, but `rw` only closes goals up to reducible unfolding.
      rfl)
  have h1 (y : ℂ ⧸ Λ) : s (φ y) = 0 := by
    rw [← sectionPullback_apply φ s y]
    exact congrFun h0 y
  funext x
  -- `φ` is the identity, so every point is a value of `φ`.
  obtain ⟨y, rfl⟩ : ∃ y, φ y = x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨z, AddSubgroup.quotientMapOfLE_apply_mk le_rfl z⟩
  exact h1 y

omit [DiscreteTopology Λ] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- A section `σ` along a map, read on the plane through a surjective lift `ℓ` invariant under
`Λ'`, is zero if its coordinate solves an equation that has no nonzero `Λ'`-periodic solution. -/
private theorem eq_zero_of_lift_of_inf_eq_bot (he : ∀ x, e x ≠ 0) {Y : Type*} {ψ : Y → ℂ ⧸ Λ}
    {σ : Π y, V (ψ y)} {ℓ : ℂ → Y} (hℓs : Function.Surjective ℓ) {Λ' : AddSubgroup ℂ}
    (hper : ∀ (g : Λ') z, ℓ (z + g) = ℓ z) {ν μ : ℂ → ℂ}
    (hker : (fun z ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (ψ (ℓ z))) (σ (ℓ z))) ∈
      contDiffCauchyRiemannKernel ν μ)
    (hbot : signTwisted ℝ Λ'.subtype 0 ⊓ contDiffCauchyRiemannKernel ν μ = ⊥) : σ = 0 := by
  have h := (Submodule.eq_bot_iff _).1 hbot _ ⟨mem_signTwisted_zero.2 fun g z ↦
    congrArg (fun y ↦ VectorBundle.lineCoord (finrank_self ℂ) (he (ψ y)) (σ y)) (hper g z), hker⟩
  funext y
  obtain ⟨z, rfl⟩ := hℓs y
  exact EmbeddingLike.map_eq_zero_iff.1 (congrFun h z)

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
    obtain ⟨Γ, hΓ, hΓ0, hle⟩ := exists_le_relIndex_ne_zero_signTwisted_le (R := ℝ) (E := ℂ) h h0 χ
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
  · exact eq_zero_of_lift_of_inf_eq_bot he QuotientAddGroup.mk_surjective
      (fun g z ↦ QuotientAddGroup.mk_add_of_mem z g.property) ((key h hφ hσ).1 hσ0) (hN Λ' h h0 0)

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
  have hinj := hcov.isLocalHomeomorph.isLocallyInjective
  -- The holomorphic lift `ℓ : ℂ → X` of the projection, with periods `Λ'` of finite index.
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (φ x)
  obtain ⟨Λ', ℓ, hΛ', hidx, hℓ, -, hℓs, hper, -, hℓc⟩ :=
    hcov.exists_mdifferentiable_lift_of_finite (isPseudoholomorphic_ofComplexManifold_iff.1 hφ) hq
      ((Λ.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ⊤)).contMDiff.mdifferentiable (by simp))
      hv.symm hfin
  refine congrFun (eq_zero_of_lift_of_inf_eq_bot he hℓs
    (fun g z ↦ ((hper z (z + g)).2 (by simp)).symm)
    ((hD.cauchyRiemannOperatorPullback_eq_zero_iff he hes hφ hinj (congrFun hℓ) hℓs hℓc hσ).1 hσ0)
    ((hD.isNondegenerateOnFiniteCovers_iff he hes).1 hN Λ' hΛ' hidx 0)) x

end IsRealCauchyRiemannOperator

end LineBundle

/-! ### Framed tori -/

namespace NormallyFramedTorus

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

/-- A framed torus is **nondegenerate on all finite covers** if its normal operator
`∂bar + ν + μ conj`, pulled back to any finite unbranched cover `ℂ ⧸ Λ'` of the torus `ℂ ⧸ Λ` and
twisted by any sign character `χ` of `Λ'`, has trivial kernel: `∂bar v + ν v + μ conj v = 0` has no
nonzero `C¹` solution `v` on `ℂ` with `v (z + g) = (-1) ^ χ g • v z` for `g ∈ Λ'`. The normal
operator has index zero, so this is the nondegeneracy of all these operators. -/
def IsNondegenerateOnCovers (T : NormallyFramedTorus J hW) : Prop :=
  ∀ Λ' ≤ T.lattice, Λ'.relIndex T.lattice ≠ 0 → ∀ χ : Λ' →+ ZMod 2,
    signTwisted ℝ Λ'.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ torusLinearCoeff T.normalOperator z)
        (fun z : ℂ ↦ torusConjCoeff T.normalOperator z) = ⊥

theorem isNondegenerateOnCovers_iff {T : NormallyFramedTorus J hW} :
    T.IsNondegenerateOnCovers ↔
      ∀ Λ' ≤ T.lattice, Λ'.relIndex T.lattice ≠ 0 → ∀ χ : Λ' →+ ZMod 2,
        signTwisted ℝ Λ'.subtype χ ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ torusLinearCoeff T.normalOperator z)
            (fun z : ℂ ↦ torusConjCoeff T.normalOperator z) = ⊥ :=
  Iff.rfl

/-- Nondegeneracy on all finite covers depends only on the lattice and on the coefficients of the
normal operator, even for tori that are pseudoholomorphic for different structures. -/
theorem isNondegenerateOnCovers_iff_of_torusCoeff_eq {J' : SmoothAlmostComplexStructure I' X}
    {T : NormallyFramedTorus J hW} {T' : NormallyFramedTorus J' hW} (hΛ : T'.lattice = T.lattice)
    (hν : ∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z)
    (hμ : ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z) :
    T'.IsNondegenerateOnCovers ↔ T.IsNondegenerateOnCovers := by
  rw [isNondegenerateOnCovers_iff, isNondegenerateOnCovers_iff, funext hν, funext hμ, hΛ]

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)] in
/-- **Nondegeneracy on all finite covers does not depend on the metric** of `X` through which the
normal Cauchy–Riemann operator is defined. -/
theorem isNondegenerateOnCovers_congr_riemannianBundle [I'.Boundaryless]
    (T : NormallyFramedTorus J hW) (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)) :
    (letI := g; T.IsNondegenerateOnCovers) ↔ (letI := g'; T.IsNondegenerateOnCovers) := by
  obtain ⟨hν, hμ⟩ := T.torusCoeff_congr_riemannianBundle g g' hg hg'
  simp only [isNondegenerateOnCovers_iff, hν, hμ]

variable [I'.Boundaryless] [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexCoverNondegenerate :
    Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **Nondegeneracy on finite covers without a frame.** A framed torus is nondegenerate on all
finite covers exactly when its normal Cauchy–Riemann operator, on sections of the normal line, is
nondegenerate on finite covers. The condition on the right does not mention the frame. -/
theorem isNondegenerateOnCovers_iff_isNondegenerateOnFiniteCovers
    {T : NormallyFramedTorus J hW} :
    letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    let JN := T.toSmoothEmbedding.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW])
      T.mapsTo_tangentRange
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ JN.Fiber
    haveI := T.toSmoothEmbedding.contMDiffVectorBundle_normalComplexStructure (P := ℂ) (by simp) J ℂ
      (m := ∞) (by simp) (by simp [hW]) T.mapsTo_tangentRange
    T.IsNondegenerateOnCovers ↔ IsNondegenerateOnFiniteCovers (V := JN.Fiber)
      (T.toSmoothEmbedding.normalCauchyRiemannOperator ℂ (by simp)
        (ofComplexManifold ℂ (ℂ ⧸ T.lattice)) J (by simp [hW]) T.mapsTo_tangentRange) := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  intro JN
  let := VectorBundle.restrictScalars ℝ ℂ ℂ JN.Fiber
  have := T.toSmoothEmbedding.contMDiffVectorBundle_normalComplexStructure (P := ℂ) (by simp) J ℂ
    (m := ∞) (by simp) (by simp [hW]) T.mapsTo_tangentRange
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  rw [isNondegenerateOnCovers_iff, normalOperator_def]
  have hD := SmoothEmbedding.isRealCauchyRiemannOperator_normalCauchyRiemannOperator
    (f := T.toSmoothEmbedding) (hn := by simp) ℂ ℂ (by simp) (by simp [hW]) T.isPseudoholomorphic
  exact (hD.isNondegenerateOnFiniteCovers_iff T.frame_ne_zero T.contMDiff_frame).symm

/-- One direction of `TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq`. -/
private theorem IsNondegenerateOnCovers.of_range_eq {T T' : NormallyFramedTorus J hW}
    (hT' : T'.IsNondegenerateOnCovers)
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) : T.IsNondegenerateOnCovers := by
  obtain ⟨a, ha, hΛ, b, g, -, hg, hg₀, hν', hμ'⟩ := T.exists_torusCoeff_eq_of_range_eq T' h
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  intro Λ₁ hΛ₁ h₁ χ
  -- The cover `ℂ ⧸ Λ₁` of `T` corresponds to the cover `ℂ ⧸ Λ₂` of `T'` with `a Λ₂ = Λ₁`.
  let m : ℂ ≃+ ℂ := DistribMulAction.toAddEquiv₀ ℂ a ha
  -- `m` is multiplication by `a` by definition; Mathlib has no lemma for its values.
  have hm (z : ℂ) : m z = a * z := rfl
  let Λ₂ : AddSubgroup ℂ := Λ₁.comap (m : ℂ →+ ℂ)
  have hmem (z : ℂ) : a * z ∈ Λ₁ ↔ z ∈ Λ₂ := by
    rw [AddSubgroup.mem_comap, AddMonoidHom.coe_ofClass, hm]
  let ε : Λ₂ ≃+ Λ₁ := torusDilationLatticeEquiv Λ₁ Λ₂ ha hmem
  have hΛ₂ : Λ₂ ≤ T'.lattice := fun z hz ↦ (hΛ z).1 (hΛ₁ ((hmem z).2 hz))
  have hmap : T'.lattice.map (m : ℂ →+ ℂ) = T.lattice :=
    AddSubgroup.map_equiv_eq_of_forall_mem_iff m fun z ↦ by rw [hm, hΛ]
  have h₂ : Λ₂.relIndex T'.lattice ≠ 0 := by rwa [AddSubgroup.relIndex_comap, hmap]
  have hgc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ ↦ g z :=
    hg.comp (T'.lattice.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiff
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  obtain ⟨hvχ, hv⟩ := Submodule.mem_inf.1 hv
  have hu := inv_mul_comp_affine_mem_contDiffCauchyRiemannKernel (a := a) (b := b)
    (g := fun z : ℂ ↦ g z) (ν' := fun z : ℂ ↦ torusLinearCoeff T'.normalOperator z)
    (μ' := fun z : ℂ ↦ torusConjCoeff T'.normalOperator z)
    (hgc.contDiff.of_le (by simp)) (fun z ↦ hg₀ z)
    (fun z ↦ by
      rw [hν', torusDilation_mk, ← QuotientAddGroup.mk_add,
        dbarFunction_ofComplexManifold_quotientMk_apply])
    (fun z ↦ by rw [hμ', torusDilation_mk, ← QuotientAddGroup.mk_add]) hv
  have huχ : ((fun z : ℂ ↦ g z)⁻¹ * fun z ↦ v (b + a * z)) ∈
      signTwisted ℝ Λ₂.subtype (χ.comp ε.toAddMonoidHom) := by
    refine mem_signTwisted.2 fun w z ↦ ?_
    have h₃ := mem_signTwisted.1 hvχ (ε w) (b + a * z)
    have h₄ : b + a * z + Λ₁.subtype (ε w) = b + a * (z + Λ₂.subtype w) := by
      rw [AddSubgroup.coe_subtype, AddSubgroup.coe_subtype,
        coe_torusDilationLatticeEquiv_apply, mul_add, add_assoc]
    rw [h₄] at h₃
    rw [Pi.mul_apply, Pi.mul_apply, h₃, Pi.inv_apply, Pi.inv_apply, AddSubgroup.coe_subtype,
      QuotientAddGroup.mk_add_of_mem z (hΛ₂ w.property), AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, Units.smul_def,
      Units.smul_def, mul_smul_comm]
  have h0 := (Submodule.eq_bot_iff _).1 (hT' Λ₂ hΛ₂ h₂ _) _ (Submodule.mem_inf.2 ⟨huχ, hu⟩)
  funext z
  have := congrFun h0 (a⁻¹ * (z - b))
  simpa [hg₀, mul_inv_cancel_left₀ ha] using this

/-- **Nondegeneracy on all finite covers is a property of the image.** Of two framed
pseudoholomorphic tori with the same image in `X`, one is nondegenerate on all finite covers exactly
when the other is. -/
theorem isNondegenerateOnCovers_iff_of_range_eq {T T' : NormallyFramedTorus J hW}
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) :
    T.IsNondegenerateOnCovers ↔ T'.IsNondegenerateOnCovers :=
  ⟨fun hT ↦ hT.of_range_eq h.symm, fun hT' ↦ hT'.of_range_eq h⟩

namespace IsNondegenerateOnCovers

variable {T : NormallyFramedTorus J hW} (hT : T.IsNondegenerateOnCovers)

include hT

/-- The twisted signs of a torus that is nondegenerate on all finite covers are nonzero. -/
theorem twistSign_ne_zero (χ : T.lattice →+ ZMod 2) : T.twistSign χ ≠ 0 := by
  rw [Ne, twistSign_eq_zero_iff, not_not]
  exact hT _ le_rfl (by simp) χ

variable {Λ' : AddSubgroup ℂ} [DiscreteTopology Λ'] [IsZLattice ℝ Λ'.toIntSubmodule]
  (hΛ' : Λ' ≤ T.lattice) (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  (hν'_eq : ∀ z : ℂ, ν' z = torusLinearCoeff T.normalOperator z)
  (hμ'_eq : ∀ z : ℂ, μ' z = torusConjCoeff T.normalOperator z)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)

include hΛ' hν'_eq hμ'_eq

omit [I'.Boundaryless] [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The twisted signs of the covers are nonzero.** If a torus `ℂ ⧸ Λ` is nondegenerate on all
finite covers, then for every full sublattice `Λ' ≤ Λ` the determinant signs
`TauCeti.torusTwistSign` of its normal operator pulled back to `ℂ ⧸ Λ'` are nonzero. -/
theorem torusTwistSign_ne_zero (χ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top χ ≠ 0 := by
  rw [Ne, torusTwistSign_eq_zero_iff, not_not, funext hν'_eq, funext hμ'_eq]
  exact hT Λ' hΛ' (IsZLattice.relIndex_ne_zero_of_le ℝ (L₁ := Λ'.toIntSubmodule)
    (L₂ := T.lattice.toIntSubmodule) hΛ') χ

/-- **The signs of the covers are determined by those of the torus.** If a torus `ℂ ⧸ Λ` is
nondegenerate on all finite covers, then for every full sublattice `Λ' ≤ Λ` the determinant signs of
its normal operator pulled back to `ℂ ⧸ Λ'` are those that `TauCeti.coverTwistSign` prescribes from
the twisted signs of the torus: the sign at `χ` is the product of the signs at the sign characters
of `Λ` that restrict to `χ`. -/
theorem torusTwistSign_eq_coverTwistSign (χ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top χ =
      coverTwistSign (Λ'.addSubgroupOf T.lattice) T.twistSign
        (χ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ').toAddMonoidHom) := by
  have h := TauCeti.torusTwistSign_eq_coverTwistSign (Classical.choice FiniteBundleAtlas.nonempty)
    A' T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusLinearCoeff
    T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusConjCoeff hν' hμ' hΛ' hν'_eq
    hμ'_eq hp hp_top (hT.torusTwistSign_ne_zero hΛ' A' hν' hμ' hν'_eq hμ'_eq hp hp_top χ)
  rwa [T.torusTwistSign_normalOperator] at h

end IsNondegenerateOnCovers

end NormallyFramedTorus

end TauCeti
