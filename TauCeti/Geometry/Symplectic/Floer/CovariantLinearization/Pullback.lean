/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap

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
* **The linearized operator at a solution.** Let `u` solve the Floer equation at `ψ w`, let `ξ` be
  a field along `u`, and let `∇` be any connection on `M`. Then the covariant linearization of the
  pulled-back data along `u ∘ ψ` in the direction `ξ ∘ ψ` is `a D ξ - b J D ξ`, with `D ξ` the
  covariant linearization of the original data along `u` at `ψ w`
  (`TauCeti.SmoothTwoForm.floerLinearization_perturbationPullback`).
* **The zeroth-order coefficient at a solution.** In a complex frame `Φ` along `u` the
  linearization is `∂ₛ + i ∂ₜ + C`, with `C` the coefficient
  `TauCeti.SmoothTwoForm.floerFrameCoeff`. The coefficient of the pulled-back data in the frame
  `Φ ∘ ψ` is `(a - b i) C` (`TauCeti.SmoothTwoForm.floerFrameCoeff_perturbationPullback`).

The linearization is an expression in the covariant derivative of `ξ` along `u`
(`TauCeti.SmoothTwoForm.floerLinearization_eq_alongMap`), which obeys the chain rule, and in the
derivatives of the Hamiltonian vector fields and of `J`. The term `(∇_ξ J)(∂ₜu - X_{K_t})` is the
only one which is not visibly multiplied by `a - b J`. At a solution
`∂ₛu - X_{K_s} = -J (∂ₜu - X_{K_t})`, and `∇_ξ J` anticommutes with `J` because `J² = -1`, so it is
too. No compatibility of the connection with `J` enters.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `floerOperator_perturbationPullback`: the Floer operator of the pulled-back data is
  `a F(u) - b J F(u)`.
* `floerOperator_perturbationPullback_eq_zero_iff`: for `dψ_w ≠ 0`, `u ∘ ψ` solves the
  pulled-back Floer equation at `w` exactly when `u` solves the Floer equation at `ψ w`.
* `floerLinearization_perturbationPullback`: at a solution, the covariant linearization of the
  pulled-back data on the reparametrized field is `a D ξ - b J D ξ`.
* `floerFrameCoeff_perturbationPullback`: at a solution, the zeroth-order coefficient of the
  pulled-back data in the reparametrized complex frame is `(a - b i) C`.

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
  rw [ω.floerOperator_perturbationPullback (differentiableAt_of_fderiv_ne_zero hψ₀) hψJ hu hKs
    hKt]
  exact (J (ψ w) (u (ψ w))).smul_sub_smul_apply_eq_zero_iff
    (hψJ.sq_add_sq_ne_zero (ContinuousLinearMap.coe_injective.ne hψ₀))

omit [FiniteDimensional ℝ E] in
/-- The covariant derivative of the Hamiltonian vector field of the pulled-back perturbation in the
direction `v` is the combination of those of the original Hamiltonians with the coordinates of
`dψ_w v` as coefficients. -/
private theorem cov_hamiltonianVectorField_perturbationPullback_apply (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hKs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (ψ w)))) x)
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (ψ w)))) x) (v : ℝ × ℝ)
    (η : TangentSpace I x) :
    cov (ω.hamiltonianVectorField (perturbationPullback ψ Ks Kt v w)) x η =
      (fderiv ℝ ψ w v).1 • cov (ω.hamiltonianVectorField (Ks (ψ w))) x η +
        (fderiv ℝ ψ w v).2 • cov (ω.hamiltonianVectorField (Kt (ψ w))) x η := by
  have hcov := cov.isCovariantDerivativeOnUniv
  rw [hcov.congr_of_eventuallyEq_of_mem (σ' := (fderiv ℝ ψ w v).1 •
      ω.hamiltonianVectorField (Ks (ψ w)) + (fderiv ℝ ψ w v).2 •
        ω.hamiltonianVectorField (Kt (ψ w)))
      (ω.mdifferentiableAt_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt v)
      (by filter_upwards [hKs, hKt] with y hys hyt
          exact ω.hamiltonianVectorField_perturbationPullback hys hyt v),
    hcov.add (hXs.const_smul_section _) (hXt.const_smul_section _), hcov.smul_const _ hXs,
    hcov.smul_const _ hXt]
  simp only [add_apply, smul_apply]

/-- **Holomorphic changes of coordinates multiply the linearized Floer operator by `a - b J`.**
Let `dψ_w` be complex linear, with `(a, b) = dψ_w (1, 0)`, let `u` solve the Floer equation for `K`
and `J` at `ψ w`, and let `ξ` be a field along `u`, differentiable at `ψ w` as a map into the
tangent bundle. Then for every connection the covariant linearization along `u ∘ ψ` of the
pulled-back datum `ψ^*K` and the structures `J(ψ w, ·)`, in the direction `ξ ∘ ψ`, is
`a D ξ - b J D ξ`, where `D ξ` is the covariant linearization along `u` of `K` and `J`, in the
direction `ξ`, at `ψ w`. -/
theorem floerLinearization_perturbationPullback (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)} (hψ : DifferentiableAt ℝ ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hξ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)) (ψ w))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J (ψ w) x).toLinearMap.toContinuousLinearMap) (u (ψ w)))
    (hKs : ∀ᶠ y in 𝓝 (u (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (ψ w)))) (u (ψ w)))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (ψ w)))) (u (ψ w)))
    (hF : ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u
      (ψ w) = 0) :
    ω.floerLinearization cov (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u ∘ ψ) (fun w' ↦ ξ (ψ w')) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 • ω.floerLinearization cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u ξ (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u (ψ w)) (ω.floerLinearization cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u ξ (ψ w)) := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w) :=
    ((mdifferentiableAt_totalSpace_iff _ _).1 hξ).1
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, fderiv ℝ ψ w stdComplexLineReal = (a, b) := ⟨_, _, rfl⟩
  have hLi : fderiv ℝ ψ w stdComplexLineImag = (-b, a) := by
    simpa only [ContinuousLinearMap.coe_coe, hab] using hψJ.apply_stdComplexLineImag_eq
  -- The covariant derivative along `u ∘ ψ` and the perturbed derivative obey the chain rule.
  have hD (v : ℝ × ℝ) : cov.alongMap 𝓘(ℝ, ℝ × ℝ) (u ∘ ψ) (fun w' ↦ ξ (ψ w')) w v =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ (ψ w) (fderiv ℝ ψ w v) := by
    rw [cov.alongMap_comp u ξ hψ.mdifferentiableAt hu (mdifferentiableAt_sectionCoord u ξ hξ
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (u (ψ w)))), mfderiv_eq_fderiv]
    exact ContinuousLinearMap.comp_apply _ _ _
  -- Both derivatives are linear on the domain.
  have hDl (c d : ℝ) : cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ (ψ w) (c, d) =
      c • cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ (ψ w) stdComplexLineReal +
        d • cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ (ψ w) stdComplexLineImag :=
    let D : ℝ × ℝ →L[ℝ] TangentSpace I (u (ψ w)) := cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ (ψ w)
    (D : ℝ × ℝ →ₗ[ℝ] TangentSpace I (u (ψ w))).apply_stdComplexLine (c, d)
  have hPl (c d : ℝ) : ω.perturbedMFDeriv Ks Kt u (ψ w) (c, d) =
      c • ω.perturbedMFDeriv Ks Kt u (ψ w) stdComplexLineReal +
        d • ω.perturbedMFDeriv Ks Kt u (ψ w) stdComplexLineImag :=
    (ω.perturbedMFDeriv Ks Kt u (ψ w) :
      ℝ × ℝ →ₗ[ℝ] TangentSpace I (u (ψ w))).apply_stdComplexLine (c, d)
  -- At a solution `(du - X_K) ∂_s = -J (du - X_K) ∂_t`, and `∇J` anticommutes with `J`.
  have hP := eq_neg_of_add_eq_zero_left ((ω.floerOperator_eq _ Ks Kt hu).symm.trans hF)
  have hanti := hom_apply_apply_anticomm (cov := cov) hJ (fun y ↦ ContinuousLinearMap.ext
    fun v ↦ (J (ψ w) y).apply_apply v) (ξ (ψ w))
  simp only [LinearMap.coe_toContinuousLinearMap'] at hP hanti
  rw [ω.floerLinearization_eq_alongMap cov (u := u ∘ ψ) (ξ := fun w' ↦ ξ (ψ w'))
      (hξ.comp w hψ.mdifferentiableAt), ω.floerLinearization_eq_alongMap cov hξ, hD, hD,
    ω.perturbedMFDeriv_perturbationPullback hψ hu hKs.self_of_nhds hKt.self_of_nhds]
  dsimp only [comp_apply]
  rw [ω.cov_hamiltonianVectorField_perturbationPullback_apply cov hKs hKt hXs hXt,
    ω.cov_hamiltonianVectorField_perturbationPullback_apply cov hKs hKt hXs hXt,
    ContinuousLinearMap.comp_apply, hab, hLi, hDl a b, hDl (-b) a, hPl (-b) a]
  simp only [LinearMap.coe_toContinuousLinearMap', hP, map_add, map_smul, map_neg, map_sub, hanti,
    AlmostComplexStructure.apply_apply, neg_smul]
  module

/-- **Holomorphic changes of coordinates multiply the zeroth-order coefficient by `a - b i`.** In
the setting of `TauCeti.SmoothTwoForm.floerLinearization_perturbationPullback`, let `Φ` be a frame
along `u`, modelled on a complex vector space, which at `ψ w` is invertible, carries `i` to `J` and
is differentiable as a map into the tangent bundle. Then the zeroth-order coefficient at `w` of the
linearized operator of the pulled-back data in the frame `Φ ∘ ψ` along `u ∘ ψ` is `(a - b i) C`,
where `C` is the zeroth-order coefficient at `ψ w` of the original operator in the frame `Φ`. -/
theorem floerFrameCoeff_perturbationPullback {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)} (hψ : DifferentiableAt ℝ ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hΦi : (Φ (ψ w)).IsInvertible)
    (hΦ : ∀ v, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) (ψ w))
    (hJΦ : ∀ v, J (ψ w) (u (ψ w)) (Φ (ψ w) v) = Φ (ψ w) (Complex.I • v))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J (ψ w) x).toLinearMap.toContinuousLinearMap) (u (ψ w)))
    (hKs : ∀ᶠ y in 𝓝 (u (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (ψ w)))) (u (ψ w)))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (ψ w)))) (u (ψ w)))
    (hF : ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u
      (ψ w) = 0) :
    ω.floerFrameCoeff cov (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u ∘ ψ) (fun w' ↦ Φ (ψ w')) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 • ω.floerFrameCoeff cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u Φ (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 •
          (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap.comp
            (ω.floerFrameCoeff cov (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u Φ
              (ψ w)) := by
  refine ContinuousLinearMap.ext fun v ↦ hΦi.injective ?_
  have h := ω.apply_floerFrameCoeff_of_mdifferentiableAt cov
    (J := fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
    (Ks := perturbationPullback ψ Ks Kt stdComplexLineReal)
    (Kt := perturbationPullback ψ Ks Kt stdComplexLineImag) (u := u ∘ ψ)
    (Φ := fun w' ↦ Φ (ψ w')) (z := w) hΦi
    (fun v ↦ (hΦ v).comp w hψ.mdifferentiableAt) v
  refine h.trans ((ω.floerLinearization_perturbationPullback cov hψ hψJ (hΦ v) hJ hKs hKt hXs hXt
    hF).trans ?_)
  rw [← ω.apply_floerFrameCoeff_of_mdifferentiableAt cov hΦi hΦ, hJΦ]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply]

end TauCeti.SmoothTwoForm
