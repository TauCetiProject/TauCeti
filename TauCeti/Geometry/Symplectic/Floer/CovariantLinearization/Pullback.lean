/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback

/-!
# The intrinsic Floer operator under holomorphic changes of domain coordinates

A Riemann surface with cylindrical ends, such as the pair of pants, carries no global coordinate,
so the Floer operator of a map into a manifold `M` and its linearization are read chart by chart
on the domain. This file shows how the intrinsic Floer operator
`F(u) = ∂ₛu - X_{K_s} + J (∂ₜu - X_{K_t})` (`TauCeti.SmoothTwoForm.floerOperator`) and, at a
solution, its covariant linearization (`TauCeti.SmoothTwoForm.floerLinearization`) change under a
holomorphic change of domain coordinates `ψ : ℝ × ℝ → ℝ × ℝ`. These are the manifold-target
versions of `TauCeti.SymplecticForm.floerOperator_perturbationPullback` and
`TauCeti.SymplecticForm.floerLinearization_perturbationPullback`.

Let `dψ_w` be complex linear, so that it is multiplication by the complex number `a + i b`, with
`(a, b) = dψ_w (1, 0)`. The perturbation datum pulls back to `ψ^*K`
(`TauCeti.Floer.perturbationPullback`), the almost complex structures to `J(ψ w, ·)` and the map
to `u ∘ ψ`.

* **The nonlinear operator.** The Floer operator of the pulled-back data along `u ∘ ψ` at `w` is
  `a F(u) - b J F(u)`, with `F(u)` the Floer operator of `u` at `ψ w`
  (`TauCeti.SmoothTwoForm.floerOperator_perturbationPullback`): the perturbed derivative of
  `u ∘ ψ` is that of `u` composed with `dψ_w`
  (`TauCeti.SmoothTwoForm.perturbedMFDeriv_perturbationPullback`), and `dψ_w` sends `(0, 1)` to
  `(-b, a)`. Multiplication by `a - b J` is invertible when `dψ_w ≠ 0`, so the two Floer equations
  have the same solutions
  (`TauCeti.SmoothTwoForm.floerOperator_perturbationPullback_eq_zero_iff`).
* **The linearized operator at a solution.** Let `u_r` be a jointly `C²` family of maps whose
  member `u_q` solves the Floer equation at `ψ w`, with variation field `ξ = ∂_r u_r` at `r = q`,
  and let `∇` be any torsion-free connection on `M`. Then the covariant linearization of the
  pulled-back data along `u_q ∘ ψ` in the direction `ξ ∘ ψ`, the variation field of the
  reparametrized family `u_r ∘ ψ`, is `a D ξ - b J D ξ`, with `D ξ` the covariant linearization
  of the original data along `u_q` at `ψ w`
  (`TauCeti.SmoothTwoForm.floerLinearization_perturbationPullback`).

The linearization is the covariant derivative in the family parameter of the Floer operator of the
family (`TauCeti.SmoothTwoForm.alongCurve_floerOperator`), and both families pass through the same
points `u_r (ψ w)`. So the law for the linearization is the covariant derivative of the law for the
operator, `a F(u_r) - b J F(u_r)`. The derivative of the endomorphism `J` along the parameter curve
multiplies `F(u_q)`, which vanishes at a solution
(`CovariantDerivative.alongCurveWithin_clm_apply_of_eq_zero`), so neither the derivative of `J`
nor any compatibility of the connection with `J` enters.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `floerOperator_perturbationPullback`: the Floer operator of the pulled-back data is
  `a F(u) - b J F(u)`.
* `floerOperator_perturbationPullback_eq_zero_iff`: for `dψ_w ≠ 0`, `u ∘ ψ` solves the
  pulled-back Floer equation at `w` exactly when `u` solves the Floer equation at `ψ w`.
* `floerLinearization_perturbationPullback`: at a solution, the covariant linearization of the
  pulled-back data on the reparametrized variation field is `a D ξ - b J D ξ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 3.1 and Section 8.1 (the linearized operator, and
  Hamiltonian perturbations as one-forms on the domain).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the linearized operator on surfaces with
  cylindrical ends.
-/

public section

open Bundle CovariantDerivative Filter Function TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ψ : ℝ × ℝ → ℝ × ℝ}
  {Ks Kt : ℝ × ℝ → M → ℝ} {w : ℝ × ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}

/-- **Holomorphic changes of coordinates multiply the Floer operator by `a - b J`.** Let `dψ_w` be
complex linear, with `(a, b) = dψ_w (1, 0)`. The Floer operator of `u ∘ ψ` for the pulled-back
datum `ψ^*K` and the structures `J(ψ w, ·)` is `a F(u) - b J F(u)`, where `F(u)` is the Floer
operator of `u` for `K` and `J` at `ψ w`. -/
theorem floerOperator_perturbationPullback (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M}
    (hψ : DifferentiableAt ℝ ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) (u (ψ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) (u (ψ w))) :
    ω.floerOperator (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u ∘ ψ) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 •
          ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u (ψ w))
          (ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u
            (ψ w)) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, fderiv ℝ ψ w stdComplexLineReal = (a, b) := ⟨_, _, rfl⟩
  have hLi : fderiv ℝ ψ w stdComplexLineImag = (-b, a) := by
    simpa only [ContinuousLinearMap.coe_coe, hab] using hψJ.apply_stdComplexLineImag_eq
  set P := ω.perturbedMFDeriv Ks Kt u (ψ w)
  have hP (v : ℝ × ℝ) : P v = v.1 • P stdComplexLineReal + v.2 • P stdComplexLineImag :=
    (P : ℝ × ℝ →ₗ[ℝ] TangentSpace I (u (ψ w))).apply_stdComplexLine v
  rw [ω.floerOperator_eq _ _ _ (hu.comp w hψ.mdifferentiableAt), ω.floerOperator_eq _ _ _ hu,
    ω.perturbedMFDeriv_perturbationPullback hψ hu hKs hKt, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hab, hLi, hP (a, b), hP (-b, a)]
  simp only [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, map_neg,
    AlmostComplexStructure.apply_apply, neg_smul, comp_apply]
  module

/-- **Holomorphic changes of coordinates preserve the Floer equation.** Under a change of domain
coordinates `ψ` with complex linear derivative `dψ_w ≠ 0`, `u ∘ ψ` solves the Floer equation for
the pulled-back data at `w` exactly when `u` solves the Floer equation at `ψ w`. -/
theorem floerOperator_perturbationPullback_eq_zero_iff (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M}
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : fderiv ℝ ψ w ≠ 0) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) (u (ψ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) (u (ψ w))) :
    ω.floerOperator (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u ∘ ψ) w = 0 ↔
      ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ w) =
        0 := by
  have hψ : DifferentiableAt ℝ ψ w := by
    by_contra h
    exact hψ₀ (fderiv_zero_of_not_differentiableAt h)
  rw [ω.floerOperator_perturbationPullback hψ hψJ hu hKs hKt]
  set a := (fderiv ℝ ψ w stdComplexLineReal).1
  set b := (fderiv ℝ ψ w stdComplexLineReal).2
  set F := ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ w)
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- A complex-linear map of the plane vanishes when its value at `1` does.
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h₀
    have h0 : ((fderiv ℝ ψ w : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 := by
      rw [hψJ.eq_zero_iff_apply_stdComplexLineReal, ContinuousLinearMap.coe_coe]
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith : a ^ 2 = 0))
        (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith : b ^ 2 = 0))
    exact hψ₀ (ContinuousLinearMap.coe_injective
      (h0.trans ContinuousLinearMap.toLinearMap_zero.symm))
  have hF := (J (ψ w) (u (ψ w))).smul_add_smul_apply_smul_sub_smul a b F
  rw [h, AlmostComplexStructure.apply_zero, smul_zero, smul_zero, add_zero] at hF
  exact (smul_eq_zero.1 hF.symm).resolve_left hab

/-- At a zero of a field `F` along a curve, the covariant derivative of `a F - b A F`, for a
differentiable family of endomorphisms `A` along the curve, is `a D F - b A (D F)`: the derivative
of `A` multiplies the value of `F`. -/
private theorem alongCurve_smul_sub_smul_apply_of_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {γ : ℝ → M}
    {F : ∀ r, TangentSpace I (γ r)} {A : ∀ r, TangentSpace I (γ r) →L[ℝ] TangentSpace I (γ r)}
    {q a b : ℝ}
    (hA : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r) (A r)) q)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (F r)) q)
    (h0 : F q = 0) :
    alongCurve cov γ (fun r ↦ a • F r - b • A r (F r)) q =
      a • alongCurve cov γ F q - b • A q (alongCurve cov γ F q) := by
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ q)
  -- Constant multiples of fields with differentiable coordinate readings have them too.
  have hsmul (c : ℝ) (V : ∀ r, TangentSpace I (γ r))
      (hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) q) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ c • V r) (γ q)) q := by
    convert (differentiableAt_sectionCoord γ V hV hbase).const_smul c using 1
    ext r
    simp only [sectionCoord_apply, map_smul, Pi.smul_apply]
  have hzero := alongCurveWithin_clm_apply_of_eq_zero cov γ F (s := Set.univ) A
    hA.mdifferentiableWithinAt hF.mdifferentiableWithinAt h0
  rw [alongCurveWithin_univ, alongCurveWithin_univ] at hzero
  rw [alongCurve_sub cov γ _ _ (hsmul a F hF) (hsmul b _ (hA.clm_bundle_apply hF)),
    alongCurve_const_smul, alongCurve_const_smul, hzero]

/-- Near a parameter `q`, the Floer operator of the reparametrized family `u_r ∘ ψ` at `w` is
`a F(u_r) - b J F(u_r)` at `ψ w`, under the hypotheses of
`floerLinearization_perturbationPullback`. -/
private theorem eventually_floerOperator_perturbationPullback (ω : SmoothTwoForm I M)
    {u : ℝ → ℝ × ℝ → M} {q : ℝ} (hψ : DifferentiableAt ℝ ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, ψ w))
    (hKs : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y) :
    ∀ᶠ r in 𝓝 q, ω.floerOperator (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u r ∘ ψ) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 •
          ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u r)
            (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u r (ψ w))
          (ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u r)
            (ψ w)) := by
  have hz : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) 2 (fun r : ℝ ↦ (r, ψ w)) q :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk contDiffAt_const)
  have hγc : ContinuousAt (fun r ↦ u r (ψ w)) q :=
    (hu.comp (f := fun r : ℝ ↦ (r, ψ w)) q hz).continuousAt
  have hun : ∀ᶠ r in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (r, ψ w) :=
    hz.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu)
  filter_upwards [hun, hγc.eventually hKs, hγc.eventually hKt] with r hur hKsr hKtr
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) 2 (fun w' : ℝ × ℝ ↦ (r, w')) (ψ w) :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact ω.floerOperator_perturbationPullback hψ hψJ ((hur.comp (ψ w) hs).mdifferentiableAt
    (by simp)) hKsr hKtr

/-- **Holomorphic changes of coordinates multiply the linearized Floer operator by `a - b J`.**
Let `dψ_w` be complex linear, with `(a, b) = dψ_w (1, 0)`, and `ψ` of class `C²` at `w`. Let
`u_r` be a jointly `C²` family of maps whose member `u_q` solves the Floer equation for `K` and
`J` at `ψ w`, with variation field `ξ = ∂_r u_r` at `r = q`. Then for every torsion-free
connection the covariant linearization along `u_q ∘ ψ` of the pulled-back datum `ψ^*K` and the
structures `J(ψ w, ·)`, in the direction `ξ ∘ ψ`, is `a D ξ - b J D ξ`, where `D ξ` is the
covariant linearization along `u_q` of `K` and `J`, in the direction `ξ`, at `ψ w`. -/
theorem floerLinearization_perturbationPullback (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    {u : ℝ → ℝ × ℝ → M} {q : ℝ} (hψ : ContDiffAt ℝ 2 ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, ψ w))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J (ψ w) x).toLinearMap.toContinuousLinearMap) (u q (ψ w)))
    (hKs : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (ψ w)))) (u q (ψ w)))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (ψ w)))) (u q (ψ w)))
    (hF : ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u q)
      (ψ w) = 0) :
    ω.floerLinearization cov (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u q ∘ ψ)
        (fun w' ↦ curveVelocity I (fun r ↦ u r (ψ w')) q) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 • ω.floerLinearization cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u q)
          (fun z ↦ curveVelocity I (fun r ↦ u r z) q) (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u q (ψ w)) (ω.floerLinearization cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u q)
          (fun z ↦ curveVelocity I (fun r ↦ u r z) q) (ψ w)) := by
  set J₀ : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap
  set γ : ℝ → M := fun r ↦ u r (ψ w)
  set F : ∀ r, TangentSpace I (γ r) := fun r ↦ ω.floerOperator J₀ Ks Kt (u r) (ψ w)
  -- The reparametrized family is jointly `C²`.
  have hψu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry fun r ↦ u r ∘ ψ) (q, w) :=
    hu.comp (q, w) (f := fun p : ℝ × (ℝ × ℝ) ↦ (p.1, ψ p.2))
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.prodMk (hψ.comp (q, w) contDiffAt_snd)))
  -- Both linearizations are covariant derivatives along the same curve `r ↦ u_r (ψ w)`.
  have hpull : ω.floerLinearization cov (fun w' x ↦ J₀ (ψ w') x)
      (perturbationPullback ψ Ks Kt stdComplexLineReal)
      (perturbationPullback ψ Ks Kt stdComplexLineImag) (u q ∘ ψ)
      (fun w' ↦ curveVelocity I (fun r ↦ u r (ψ w')) q) w =
      alongCurve cov γ (fun r ↦ ω.floerOperator (fun w' x ↦ J₀ (ψ w') x)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u r ∘ ψ) w) q :=
    (ω.alongCurve_floerOperator cov htor (fun w' x ↦ J₀ (ψ w') x) _ _ hψu hJ
      (ω.mdifferentiableAt_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt _)
      (ω.mdifferentiableAt_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt _)).symm
  have horig : alongCurve cov γ F q = ω.floerLinearization cov J₀ Ks Kt (u q)
      (fun z ↦ curveVelocity I (fun r ↦ u r z) q) (ψ w) :=
    ω.alongCurve_floerOperator cov htor J₀ Ks Kt hu hJ hXs hXt
  -- Near `q` the operator of the reparametrized family is `a F - b J F`, and `F` vanishes at `q`.
  -- Here `J₀ (ψ w) (γ r)` is `J (ψ w) (u r (ψ w))` read as a continuous linear map.
  have hnear : ∀ᶠ r in 𝓝 q, ω.floerOperator (fun w' x ↦ J₀ (ψ w') x)
      (perturbationPullback ψ Ks Kt stdComplexLineReal)
      (perturbationPullback ψ Ks Kt stdComplexLineImag) (u r ∘ ψ) w =
        (fderiv ℝ ψ w stdComplexLineReal).1 • F r -
          (fderiv ℝ ψ w stdComplexLineReal).2 • J₀ (ψ w) (γ r) (F r) :=
    ω.eventually_floerOperator_perturbationPullback (hψ.differentiableAt (by norm_num)) hψJ hu
      hKs hKt
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ q :=
    (hu.comp (f := fun r : ℝ ↦ (r, ψ w)) q
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk contDiffAt_const))).mdifferentiableAt
      (by simp)
  rw [hpull, alongCurve_congr cov γ _ hnear,
    alongCurve_smul_sub_smul_apply_of_eq_zero cov (γ := γ) (F := F)
      (A := fun r ↦ J₀ (ψ w) (γ r)) (hJ.comp q hγ)
      (ω.mdifferentiableAt_floerOperator J₀ Ks Kt hu hJ hXs hXt) hF, horig]
  -- The two sides differ only in reading `J (ψ w) (u q (ψ w))` as a continuous linear map.
  rfl

end TauCeti.SmoothTwoForm
