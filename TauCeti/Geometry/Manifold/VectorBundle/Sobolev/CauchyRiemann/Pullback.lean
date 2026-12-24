/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Reparametrizing a real Cauchy–Riemann operator

Let `φ : M → N` be a pseudoholomorphic diffeomorphism of closed Riemann surfaces, and let `D` be a
smooth real Cauchy–Riemann operator on a complex vector bundle `V → N`. The transport of `D` along
`φ` (`Diffeomorph.operatorPullback`) is a smooth real Cauchy–Riemann operator on `φ^* V`, given on
sections by `(φ^* D)(s ∘ φ) = (D s) ∘ dφ`. This file shows that `D` and its transport have the same
analytic invariants, when they are realized as Fredholm operators `W^{1,p} → Lᵖ` between Sobolev
spaces of sections and of `(0,1)`-forms.

The pullbacks of Sobolev sections (`TauCeti.SobolevSection.sectionPullbackEquivL`) and of Sobolev
`(0,1)`-forms (`TauCeti.zeroOnePullbackEquivL`) along `φ` are complex linear isomorphisms of Banach
spaces.

* **The index.** The pullbacks intertwine the realizations of `D` and `φ^* D`
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevL_operatorPullback_comp_sectionPullbackEquivL`), so
  these have the same index (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_operatorPullback`).
* **The incidence sign.** The transport of the complex linear part of `D` is the complex linear part
  of the transport, so the pullbacks also carry the canonical orientation of the determinant line of
  `D` to that of `φ^* D`. They turn the evaluation of sections at `φ (x i)` into the evaluation at
  `x i`. So the incidence sign of `φ^* D` at points `x` of `M` is that of `D` at the points `φ ∘ x`
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_operatorPullback`).
* **Bundle isomorphisms covering a biholomorphism.** More generally, if a bundle isomorphism
  `Φ : W ≃ φ^* V` carries an operator `D'` on `W → M` to `φ^* D`, then `D'` and `D` have the same
  incidence signs (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_bundleEquiv`). This is
  the form in which it applies to the normal operators of two parametrizations of an embedded
  pseudoholomorphic curve.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix A.2 (determinant lines) and Appendix C (real linear
  Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannPullback : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (φ : M ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ N)

local instance instContMDiffVectorBundleCauchyRiemannPullback :
    ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ V) 𝓘(ℝ, ℂ) :=
  Bundle.Pullback.contMDiffVectorBundle φ.contMDiff

variable (A : FiniteBundleAtlas ℂ M F ((φ : M → N) *ᵖ V)) (B : FiniteBundleAtlas ℂ N F V)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

variable {φ} (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)

/-! ### The pullback operator -/

namespace IsRealCauchyRiemannOperator

variable {D : (Π y : N, V y) → Π y : N, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

/-- **The pullbacks intertwine the realizations.** For `1 ≤ p < ∞`, the realization
`W^{1,p}(M, φ^* V) → Lᵖ(M, Λ^{0,1} ⊗ φ^* V)` of the transport of `D` along a pseudoholomorphic
diffeomorphism `φ` (`Diffeomorph.operatorPullback`), composed with the pullback of `W^{1,p}`
sections, is the realization of `D` followed by the pullback of `Lᵖ` `(0,1)`-forms. -/
theorem sobolevL_operatorPullback_comp_sectionPullbackEquivL (hp : p ≠ ⊤) :
    ((φ.isRealCauchyRiemannOperator_operatorPullback hφ hD).sobolevL A
        (φ.contMDiffCovariantDerivativeOn_univ_operatorPullback (by simp) hDs) μ p).comp
      (SobolevSection.sectionPullbackEquivL φ A B μ p 1 :
        SobolevSection B μ p 1 →L[ℝ] SobolevSection A μ p 1) =
    (zeroOnePullbackEquivL A B μ p 0 hφ :
        zeroOneSobolevSections B μ p 0 →L[ℝ] zeroOneSobolevSections A μ p 0).comp
      (hD.sobolevL B hDs μ p) := by
  refine ContinuousLinearMap.ext fun w ↦
    (SobolevSection.denseRange_ofContMDiffSection B μ p 1 hp).induction_on w
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun s ↦ ?_
  -- The pullback of the Sobolev section of `s` is the Sobolev section of `s ∘ φ`.
  let t : Cₛ^1⟮𝓘(ℝ, ℂ); F, ((φ : M → N) *ᵖ V)⟯ := ⟨φ.toEquiv.sectionPullbackEquiv s,
    (φ.contMDiff_sectionPullbackEquiv_iff (by exact_mod_cast le_top) s).2 s.contMDiff⟩
  have ht : SobolevSection.sectionPullbackEquivL φ A B μ p 1
      (SobolevSection.ofContMDiffSection B μ p 1 s) = SobolevSection.ofContMDiffSection A μ p 1 t :=
    SobolevSection.eq_of_ae_eq_coord
      (SobolevSection.Represents.sectionPullbackEquivL φ
        (SobolevSection.chartValueL_ofContMDiffSection_ae B μ p 1 s))
      (SobolevSection.chartValueL_ofContMDiffSection_ae A μ p 1 t)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ht]
  -- Both sides represent the same `(0,1)`-form `D s ∘ dφ`.
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord
    (s := formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (D s)) (fun (i : Fin A.n) ↦ ?_) fun i ↦ ?_)
  · have key := chartValueL_sobolevL_ofContMDiffSection_ae A
      (φ.isRealCauchyRiemannOperator_operatorPullback hφ hD)
      (φ.contMDiffCovariantDerivativeOn_univ_operatorPullback (by simp) hDs) μ p t i
    -- The underlying section of the bundled section `t` is `s ∘ φ`, by definition of `t`.
    have ht_coe : ⇑t = φ.toEquiv.sectionPullbackEquiv s := rfl
    rw [ht_coe, φ.operatorPullback_sectionPullbackEquiv] at key
    rwa [FiniteBundleAtlas.image_tangentHom]
  · rw [ContinuousLinearEquiv.coe_coe, coe_zeroOnePullbackEquivL_apply]
    refine SobolevSection.Represents.formPullbackEquivL φ (fun (i : Fin B.n) ↦ ?_) i
    rw [FiniteBundleAtlas.image_tangentHom]
    exact chartValueL_sobolevL_ofContMDiffSection_ae B hD hDs μ p s i

/-- **The index is invariant under reparametrization.** The realizations of a smooth real
Cauchy–Riemann operator and of its transport along a pseudoholomorphic diffeomorphism have the
same index, for every finite `p ≥ 1`. -/
theorem index_sobolevL_operatorPullback (hp : p ≠ ⊤) :
    ((φ.isRealCauchyRiemannOperator_operatorPullback hφ hD).sobolevL A
        (φ.contMDiffCovariantDerivativeOn_univ_operatorPullback (by simp) hDs) μ p).index =
      (hD.sobolevL B hDs μ p).index := by
  have h := congrArg ContinuousLinearMap.index
    (sobolevL_operatorPullback_comp_sectionPullbackEquivL A B μ p hφ hD hDs hp)
  rwa [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv] at h

variable {p}

variable [∀ y, ContinuousSMul ℂ (V y)] in
/-- **The incidence sign is invariant under reparametrization.** Let `φ : M → N` be a
pseudoholomorphic diffeomorphism of closed Riemann surfaces and `D` a smooth real Cauchy–Riemann
operator on `V → N`. The incidence sign at points `x` of `M` of the transport of `D` along `φ`, an
operator on `φ^* V`, is the incidence sign of `D` at the points `φ (x i)`. -/
theorem incidenceSign_operatorPullback (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hcA : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (hcB : SobolevSection.HasContinuousRepresentatives B volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    (φ.isRealCauchyRiemannOperator_operatorPullback hφ hD).incidenceSign A
        (φ.contMDiffCovariantDerivativeOn_univ_operatorPullback (by simp) hDs) hp hp_top
        hcA x =
      hD.incidenceSign B hDs hp hp_top hcB (φ ∘ x) := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  have hD' := φ.isRealCauchyRiemannOperator_operatorPullback hφ hD
  have hD's : ContMDiffCovariantDerivativeOn (V := (φ : M → N) *ᵖ V) F ∞
      (φ.operatorPullback D) univ :=
    φ.contMDiffCovariantDerivativeOn_univ_operatorPullback (by simp) hDs
  -- The complex-linear part of the transport is the transport of the complex-linear part.
  have hc : hD'.complexLinearPartSobolevL A hD's p ∘L
      (SobolevSection.sectionPullbackEquivL φ A B volume p 1 :
        SobolevSection B volume p 1 →L[ℝ] SobolevSection A volume p 1) =
      (zeroOnePullbackEquivL A B volume p 0 hφ :
        zeroOneSobolevSections B volume p 0 →L[ℝ] zeroOneSobolevSections A volume p 0) ∘L
        hD.complexLinearPartSobolevL B hDs p := by
    have h' : hD'.complexLinearPartSobolevL A hD's p =
        (φ.isRealCauchyRiemannOperator_operatorPullback hφ hDc).sobolevL A
          (φ.contMDiffCovariantDerivativeOn_univ_operatorPullback (by simp) hDcs) volume p :=
      sobolevL_congr volume p A _ _ _ _
        (fun s ↦ by rw [φ.sectionComplexLinearPart_operatorPullback]) hp_top
    rw [h']
    exact sobolevL_operatorPullback_comp_sectionPullbackEquivL A B volume p hφ hDc hDcs hp_top
  -- The fibre of `φ^* V` at `x i` is the fibre of `V` at `φ (x i)`, and the pullback of sections
  -- turns the evaluation at `φ (x i)` into the evaluation at `x i`.
  exact hD.incidenceSign_eq_of_comp_eq B hDs hD' hD's A
    (SobolevSection.sectionPullbackEquivL φ A B volume p 1)
    (zeroOnePullbackEquivL A B volume p 0 hφ)
    (SobolevSection.sectionPullbackEquivL_almostComplexStructure φ)
    (zeroOnePullbackEquivL_almostComplexStructure A B volume p 0 hφ) hc
    (sobolevL_operatorPullback_comp_sectionPullbackEquivL A B volume p hφ hD hDs hp_top) hp hp_top
    hcB hcA (fun i ↦ LinearEquiv.refl ℂ (V (φ (x i)))) fun w i ↦ by
      rw [SobolevSection.toSection_sectionPullbackEquivL φ hcB, Equiv.sectionPullbackEquiv_apply]
      rfl

section BundleEquiv

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℂ G W]

local instance instVectorBundleRealCauchyRiemannPullbackBundleEquiv : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

variable [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
  {D' : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}

variable [∀ y, ContinuousSMul ℂ (V y)] [∀ x, ContinuousSMul ℂ (W x)]

include hφ in
/-- **The incidence sign is invariant under bundle isomorphisms covering a biholomorphism.** Let
`φ : M → N` be a pseudoholomorphic diffeomorphism of closed Riemann surfaces, `V → N` and `W → M`
complex vector bundles, and `Φ x : W x ≃ V (φ x)` a smooth family of complex linear isomorphisms.
Let `D` and `D'` be smooth real Cauchy–Riemann operators on `V` and `W` which correspond under `Φ`
on `C¹` sections `s` of `V`: `Φ x (D' (Φ⁻¹ ∘ s ∘ φ) x v) = D s (φ x) (dφ v)`. Then the incidence
sign of `D'` at points `x` of `M` is that of `D` at the points `φ (x i)` of `N`. -/
theorem incidenceSign_eq_of_bundleEquiv
    (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn G ∞ D' univ) (A' : FiniteBundleAtlas ℂ M G W)
    {Φ : ∀ x, W x ≃L[ℂ] ((φ : M → N) *ᵖ V) x}
    (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] F)) ∞ fun x ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] ((φ : M → N) *ᵖ V) x) x
        ((Φ x).restrictScalars' ℝ : W x →L[ℝ] ((φ : M → N) *ᵖ V) x))
    (hDD' : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
        (fun x ↦ TotalSpace.mk' G x ((Φ x).symm (s (φ x)))) →
      ∀ x v, Φ x (D' (fun y ↦ (Φ y).symm (s (φ y))) x v) =
        D s (φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v))
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hcA : SobolevSection.HasContinuousRepresentatives A' volume p 1)
    (hcB : SobolevSection.HasContinuousRepresentatives B volume p 1) {ι : Type*} [Finite ι]
    (x : ι → M) :
    hD'.incidenceSign A' hD's hp hp_top hcA x = hD.incidenceSign B hDs hp hp_top hcB (φ ∘ x) := by
  have := A'.compactSpace
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := (φ : M → N) *ᵖ V)
  have hcA₀ : SobolevSection.HasContinuousRepresentatives A volume p 1 := hcB.pullback φ
  rw [← incidenceSign_operatorPullback A B hφ hD hDs hp hp_top hcA₀ hcB x,
    ← hD'.incidenceSign_sectionTransport A' hD's hΦ A hp hp_top hcA hcA₀ x]
  refine incidenceSign_congr _ _ _ _ _ (fun t ↦ ?_) hp hp_top hcA₀ x
  -- A `C¹` section `t` of `φ^* V` is `s ∘ φ` for the `C¹` section `s = t ∘ φ⁻¹` of `V`.
  let s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯ := ⟨φ.toEquiv.sectionPullbackEquiv.symm t,
    (φ.contMDiff_sectionPullbackEquiv_iff (by exact_mod_cast le_top) _).1
      (by simpa only [Equiv.apply_symm_apply] using t.contMDiff)⟩
  have hs (y : M) : s (φ y) = t y := φ.toEquiv.sectionPullbackEquiv_symm_apply_image t y
  have ht : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
      fun y ↦ TotalSpace.mk' G y ((Φ y).symm (s (φ y))) := by
    simp only [hs]
    have h := (contMDiff_bundle_symm (fun y ↦ (Φ y).restrictScalars' ℝ)
      ((contMDiff_hom_bundle_iff _).1 (hΦ.of_le (by exact_mod_cast le_top)))).comp t.contMDiff
    exact h.congr fun y ↦ by
      rw [Function.comp_apply, ContinuousLinearEquiv.restrictScalars'_symm,
        ContinuousLinearEquiv.coe_restrictScalars']
  funext y
  ext v
  have h := hDD' s ht y v
  simp only [hs] at h
  rw [φ.operatorPullback_apply, sectionTransport_apply]
  exact h

end BundleEquiv

end IsRealCauchyRiemannOperator

end TauCeti
