/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Pulling back Hamiltonian perturbation data for manifold targets

A punctured domain carries no global coordinate, so the perturbed derivative, energy density,
symplectic area density, and Hamiltonian curvature of a map `u : ℝ × ℝ → M` into a manifold must
be compared across changes of domain coordinates `φ : ℝ × ℝ → ℝ × ℝ`.

For the pulled-back datum `φ^*K` (`TauCeti.Floer.perturbationPullback`) and the reparametrized map
`u ∘ φ`:

* the perturbed derivative is `(du - X_K) ∘ dφ`
  (`SmoothTwoForm.perturbedMFDeriv_perturbationPullback`);
* holomorphic changes of coordinates preserve the Floer equation
  (`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`);
* the energy density, the symplectic area density, and the Hamiltonian curvature are each
  multiplied by the Jacobian determinant `det dφ`
  (`SmoothTwoForm.floerEnergyDensity_perturbationPullback`,
  `SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine`,
  `SmoothTwoForm.hamiltonianCurvature_perturbationPullback`).

By the change of variables formula, the energy, the symplectic area, the integrated curvature, and
the curvature allowance over a region may therefore be computed in any orientation-preserving
(or, for the curvature allowance, arbitrary injective) chart. These are the manifold-target
versions of the identities in `TauCeti.Geometry.Symplectic.Floer.Pullback`.

## Main results

* `TauCeti.Floer.differentiableAt_domain_of_contMDiffAt`,
  `TauCeti.Floer.mdifferentiableAt_target_of_contMDiffAt`: a datum on `ℂ` with manifold target
  that is `Cⁿ`, `n ≠ 0`, jointly in the domain and target points is differentiable in each of them.
* `TauCeti.Floer.contMDiff_perturbationOfComponents`: the datum on `ℂ` with `Cⁿ` components is
  `Cⁿ`.
* `TauCeti.Floer.contMDiffAt_add_perturbationOfComponents_comp`: `Cⁿ` data stay `Cⁿ` when they
  are perturbed by `h(z, e x) ds`, for `h` and `e` which are `Cⁿ` at the point.
* `TauCeti.Floer.contMDiff_uncurry_of_perturbationPullback_eq`: a Hamiltonian on a manifold read
  off a component of a pulled-back perturbation along a line is as regular as the perturbation.
* `SmoothTwoForm.mdifferentiableAt_hamiltonianVectorField_perturbationPullback`: the Hamiltonian
  vector fields of the components of `φ^*K` are differentiable sections where those of `K` are.
* `SmoothTwoForm.perturbedMFDeriv_perturbationPullback`,
  `SmoothTwoForm.floerEnergyDensity_perturbationPullback`,
  `SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine`,
  `SmoothTwoForm.hamiltonianCurvature_perturbationPullback`: naturality of the perturbed
  derivative, and the energy density, the area density and the curvature as two-forms on the
  domain. Consequently holomorphic changes of coordinates preserve the Floer equation
  (`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`); for the exchange
  `w ↦ 1 - w`, see `TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection`.
* `SmoothTwoForm.integral_floerEnergyDensity_image`,
  `SmoothTwoForm.integral_eval₂_mfderiv_stdComplexLine_image`,
  `SmoothTwoForm.integral_hamiltonianCurvature_image`,
  `SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_image`: invariance of the energy, the
  symplectic area, the integrated curvature and the curvature allowance under changes of domain
  coordinates.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  on Hamiltonian perturbations, curvature, and the energy identity.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8.
-/

public noncomputable section

open Filter Function
open scoped Manifold Topology

namespace TauCeti.Floer

section Differentiable

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {w : ℝ × ℝ} {x : M} {n : WithTop ℕ∞}

/-- If a datum `K` on `ℂ` with manifold target is `Cⁿ`, `n ≠ 0`, jointly in the domain and target
points, then, in the real coordinates, its value on a fixed tangent vector is differentiable in
the domain point. This is the manifold-target version of
`TauCeti.Floer.differentiableAt_domain_of_differentiableAt`. -/
theorem differentiableAt_domain_of_contMDiffAt
    (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun p : ℂ × M ↦ K p.1 p.2)
      (Complex.equivRealProdCLM.symm w, x)) (hn : n ≠ 0) (v : ℂ) :
    DifferentiableAt ℝ (fun z ↦ K (Complex.equivRealProdCLM.symm z) x v) w := by
  have hK' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun z ↦ K z x)
      (Complex.equivRealProdCLM.symm w) :=
    hK.comp (f := fun z : ℂ ↦ (z, x)) _ (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((hK'.contDiffAt.differentiableAt hn).comp w
    Complex.equivRealProdCLM.symm.differentiableAt).clm_apply (differentiableAt_const v)

/-- If a datum `K` on `ℂ` with manifold target is `Cⁿ`, `n ≠ 0`, jointly in the domain and target
points, then its value on a fixed tangent vector is differentiable in the target point. This is
the manifold-target version of `TauCeti.Floer.differentiableAt_target_of_differentiableAt`. -/
theorem mdifferentiableAt_target_of_contMDiffAt
    (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun p : ℂ × M ↦ K p.1 p.2)
      (Complex.equivRealProdCLM.symm w, x)) (hn : n ≠ 0) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ K (Complex.equivRealProdCLM.symm w) y v) x :=
  ((hK.comp (f := fun y : M ↦ (Complex.equivRealProdCLM.symm w, y)) x
    (contMDiffAt_const.prodMk contMDiffAt_id)).clm_apply contMDiffAt_const).mdifferentiableAt hn

end Differentiable

/-- The datum on `ℂ` with manifold target whose components `(K_s, K_t)` are `Cⁿ`, jointly in the
domain and target points, is `Cⁿ` jointly in the domain and target points. -/
theorem contMDiff_perturbationOfComponents {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt)) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ perturbationOfComponents Ks Kt p.1 p.2) := by
  have he : ContMDiff (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      (fun p : ℂ × M ↦ (Complex.equivRealProdCLM p.1, p.2)) :=
    (Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h : (fun p : ℂ × M ↦ perturbationOfComponents Ks Kt p.1 p.2) = fun p ↦
      Ks (Complex.equivRealProdCLM p.1) p.2 • Complex.reCLM +
        Kt (Complex.equivRealProdCLM p.1) p.2 • Complex.imCLM := by
    ext p v
    simp [mul_comm]
  rw [h]
  exact ((hKs.comp he).smul contMDiff_const).add ((hKt.comp he).smul contMDiff_const)

/-- Let `e : M → V` be `C^n` at `x`, and `h` a function on `(ℝ × ℝ) × V` which is `C^n` at
`(z, e x)`. If data are `C^n` at `(z, x)`, then so are the data perturbed by `h(z, e x) ds`. -/
theorem contMDiffAt_add_perturbationOfComponents_comp {E H M V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V} {n : WithTop ℕ∞}
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {h : (ℝ × ℝ) × V → ℝ} {z : ℝ × ℝ} {x : M} {v : ℂ}
    (he : ContMDiffAt I 𝓘(ℝ, V) n e x) (hh : ContDiffAt ℝ n h (z, e x))
    (hK : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x)) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x + perturbationOfComponents
        (fun z x ↦ h (z, e x)) 0 (Complex.equivRealProdCLM.symm z) x) v) (z, x) := by
  have hv : (fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x + perturbationOfComponents
      (fun z x ↦ h (z, e x)) 0 (Complex.equivRealProdCLM.symm z) x) v) =
        fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v + v.re * h (z, e x) := by
    ext z x
    simp
  rw [hv]
  exact hK.add (contMDiffAt_const.mul (hh.contMDiffAt.comp (z, x)
    (contMDiffAt_fst.prodMk_space (he.comp (z, x) contMDiffAt_snd))))

/-- **Hamiltonians on a manifold read off a perturbation are as regular.** Let `K_s` and `K_t` be
`Cⁿ` jointly on `U × M`, and let `φ` be a `C^{n + 1}` change of coordinates which maps the line
`s = s₀` into `U`. If on that line a component of the pullback `φ^*K` is `G(t)`, then `G` is `Cⁿ`
jointly in `(t, x)`. This is the form for functions on a manifold of
`TauCeti.Floer.contDiff_uncurry_of_perturbationPullback_eq`. -/
theorem contMDiff_uncurry_of_perturbationPullback_eq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ} {Ks Kt : ℝ × ℝ → M → ℝ}
    {G : ℝ → M → ℝ} {s₀ : ℝ} {v : ℝ × ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ (n + 1) φ)
    (hφU : ∀ t, φ (s₀, t) ∈ U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt) (U ×ˢ Set.univ))
    (h : ∀ t, perturbationPullback φ Ks Kt v (s₀, t) = G t) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry G) := by
  have hχ : ContDiff ℝ n fun t : ℝ ↦ ((s₀, t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      fun q : ℝ × M ↦ (φ (s₀, q.1), q.2) :=
    (((hφ.of_le le_self_add).comp hχ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hdφ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) n fun q : ℝ × M ↦ fderiv ℝ φ (s₀, q.1) v :=
    (((hφ.fderiv_right le_rfl).clm_apply contDiff_const).comp hχ).contMDiff.comp contMDiff_fst
  have hmem (q : ℝ × M) : (φ (s₀, q.1), q.2) ∈ U ×ˢ (Set.univ : Set M) :=
    ⟨hφU q.1, Set.mem_univ _⟩
  refine (((contDiff_fst.contMDiff.comp hdφ).mul (hKs.comp_contMDiff hφ' hmem)).add
    ((contDiff_snd.contMDiff.comp hdφ).mul (hKt.comp_contMDiff hφ' hmem))).congr fun q ↦ ?_
  rw [uncurry_apply_pair, ← h, perturbationPullback_apply]
  rfl

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

section Pullback

open Floer

variable {φ : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ} {x : M}

/-- The Hamiltonian vector field of a component of the pullback `φ^*K` is the corresponding
combination of the Hamiltonian vector fields of `K_s` and `K_t` at `φ w`. -/
theorem hamiltonianVectorField_perturbationPullback (ω : SmoothTwoForm I M)
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) x) (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) x)
    (v : ℝ × ℝ) : ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w) x =
      (fderiv ℝ φ w v).1 • ω.hamiltonianVectorField (Ks (φ w)) x +
        (fderiv ℝ φ w v).2 • ω.hamiltonianVectorField (Kt (φ w)) x := by
  have h : perturbationPullback φ Ks Kt v w =
      (fderiv ℝ φ w v).1 • Ks (φ w) + (fderiv ℝ φ w v).2 • Kt (φ w) := by
    funext y
    simp [perturbationPullback_apply]
  rw [h, hamiltonianVectorField_add (hKs.const_smul _) (hKt.const_smul _),
    hamiltonianVectorField_const_smul, hamiltonianVectorField_const_smul]

/-- **The Hamiltonian vector fields of a pulled-back datum are differentiable sections.** If the
Hamiltonians `K_s` and `K_t` at `φ w` are differentiable near `x` and their Hamiltonian vector
fields are differentiable sections at `x`, then so is the Hamiltonian vector field of the component
of `φ^*K` on any tangent vector `v` at `w`, which is `(dφ_w v)₁ X_{K_s} + (dφ_w v)₂ X_{K_t}` near
`x`. -/
theorem mdifferentiableAt_hamiltonianVectorField_perturbationPullback (ω : SmoothTwoForm I M)
    (hKs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (φ w)))) x)
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (φ w)))) x) (v : ℝ × ℝ) :
    MDiffAt (T% (ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w))) x := by
  refine (mdifferentiableAt_add_section (hXs.const_smul_section (fderiv ℝ φ w v).1)
    (hXt.const_smul_section (fderiv ℝ φ w v).2)).congr_of_eventuallyEq ?_
  filter_upwards [hKs, hKt] with y hys hyt
  rw [ω.hamiltonianVectorField_perturbationPullback hys hyt v]
  simp only [Pi.add_apply, Pi.smul_apply]

/-- **Naturality of the perturbed derivative.** The perturbed derivative of the reparametrized
map `u ∘ φ` for the pulled-back datum `φ^*K` is `(du - X_K) ∘ dφ`, in the tangent space
`T_(u (φ w)) M`. -/
theorem perturbedMFDeriv_perturbationPullback (ω : SmoothTwoForm I M)
    (hφ : DifferentiableAt ℝ φ w) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ω.perturbedMFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (ω.perturbedMFDeriv Ks Kt u (φ w)).comp (fderiv ℝ φ w) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).apply_stdComplexLine v
  simp only [ContinuousLinearMap.coe_coe] at hv
  -- The chain rule, with the derivative of `φ` read as an `fderiv`.
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ w) (fderiv ℝ φ w v) := by
    rw [mfderiv_comp w hu hφ.mdifferentiableAt, mfderiv_eq_fderiv]
    exact ContinuousLinearMap.comp_apply _ _ _
  -- Unfold both perturbed derivatives and expand `X_{φ^*K}`.
  simp only [ContinuousLinearMap.comp_apply, perturbedMFDeriv_apply, hd, comp_apply,
    ω.hamiltonianVectorField_perturbationPullback hKs hKt]
  -- Expand `dφ_w v` in the coordinate directions and normalize.
  simp only [hv,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_smul, smul_add,
    mul_smul]
  abel

/-- **Holomorphic changes of coordinates preserve the Floer equation.** If `dφ` is complex linear
at `w` and `u` solves `(du - X_K)^{0,1} = 0` at `φ w` for an almost complex structure `J` on
`T_(u (φ w)) M`, then `u ∘ φ` solves the Floer equation for the pulled-back datum `φ^*K` at `w`. -/
theorem isComplexLinearMap_perturbedMFDeriv_perturbationPullback (ω : SmoothTwoForm I M)
    {J : AlmostComplexStructure (TangentSpace I (u (φ w)))} (hφ : DifferentiableAt ℝ φ w)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w)))
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u (φ w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w).toLinearMap := by
  rw [ω.perturbedMFDeriv_perturbationPullback hφ hu hKs hKt, ContinuousLinearMap.toLinearMap_comp]
  exact h.comp hφJ

/-- **The energy density is a two-form.** The Floer energy density of `u ∘ φ` for the
pulled-back datum `φ^*K` is the Jacobian determinant of `φ` times the energy density of `u` for
`K` at `φ w`. No nondegeneracy of the two-form is needed. -/
theorem floerEnergyDensity_perturbationPullback (ω : SmoothTwoForm I M)
    (hφ : DifferentiableAt ℝ φ w) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ω.floerEnergyDensity (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (fderiv ℝ φ w).det * ω.floerEnergyDensity Ks Kt u (φ w) := by
  -- Expand the perturbed derivative of `u` on the columns of `dφ_w`.
  have hP (e : ℝ × ℝ) : ω.perturbedMFDeriv Ks Kt u (φ w) (fderiv ℝ φ w e) =
      (fderiv ℝ φ w e).1 • ω.perturbedMFDeriv Ks Kt u (φ w) stdComplexLineReal +
        (fderiv ℝ φ w e).2 • ω.perturbedMFDeriv Ks Kt u (φ w) stdComplexLineImag := by
    simpa using (ω.perturbedMFDeriv Ks Kt u (φ w) :
      ℝ × ℝ →ₗ[ℝ] TangentSpace I (u (φ w))).apply_stdComplexLine (fderiv ℝ φ w e)
  rw [floerEnergyDensity_def, floerEnergyDensity_def,
    ω.perturbedMFDeriv_perturbationPullback hφ hu hKs hKt]
  simp only [ContinuousLinearMap.comp_apply, hP, stdComplexLineReal_eq, stdComplexLineImag_eq]
  exact ω.eval₂_smul_add_smul_det _ (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) _ _

/-- **The area density is a two-form.** The symplectic area density `ω(∂_s (u ∘ φ), ∂_t (u ∘ φ))`
at `w` is the Jacobian determinant of `φ` times the area density `ω(∂_s u, ∂_t u)` at `φ w`. -/
theorem eval₂_mfderiv_comp_stdComplexLine (ω : SmoothTwoForm I M)
    (hφ : DifferentiableAt ℝ φ w) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w)) :
    SmoothBundleForm.eval₂ ω ((u ∘ φ) w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineImag) =
      (fderiv ℝ φ w).det * SmoothBundleForm.eval₂ ω (u (φ w))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ w) stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ w) stdComplexLineImag) := by
  -- The area density is the energy density of the zero perturbation.
  simpa only [perturbationPullback_zero, floerEnergyDensity_zero] using
    ω.floerEnergyDensity_perturbationPullback (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) hφ hu
      mdifferentiableAt_const mdifferentiableAt_const

/-- **The curvature is a two-form.** For a `C²` change of coordinates `φ`, the curvature of the
pulled-back datum `φ^*K` is the Jacobian determinant of `φ` times the curvature of `K` at `φ w`. -/
theorem hamiltonianCurvature_perturbationPullback (ω : SmoothTwoForm I M)
    (hφ : ContDiffAt ℝ 2 φ w) (hKs : DifferentiableAt ℝ (fun z ↦ Ks z x) (φ w))
    (hKt : DifferentiableAt ℝ (fun z ↦ Kt z x) (φ w))
    (hKs' : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) x)
    (hKt' : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) x) :
    ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w x =
      (fderiv ℝ φ w).det * ω.hamiltonianCurvature Ks Kt (φ w) x := by
  have hbracket : ω.poissonBracket (perturbationPullback φ Ks Kt stdComplexLineReal w)
      (perturbationPullback φ Ks Kt stdComplexLineImag w) x =
        (fderiv ℝ φ w).det * ω.poissonBracket (Ks (φ w)) (Kt (φ w)) x := by
    simp only [poissonBracket_def, ω.hamiltonianVectorField_perturbationPullback hKs' hKt',
      stdComplexLineReal_eq, stdComplexLineImag_eq]
    exact ω.eval₂_smul_add_smul_det _ (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) _ _
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def]
  linear_combination fderiv_perturbationPullback_sub_fderiv_perturbationPullback hφ hKs hKt -
    hbracket

end Pullback

section Integral

open Floer MeasureTheory Set

variable {φ : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}

/-- **Invariance of the energy under changes of coordinates.** For a change of coordinates `φ`
that is injective and orientation preserving on a measurable set `s`, the energy of `u` for `K`
over `φ '' s` is the energy of `u ∘ φ` for `φ^*K` over `s`. -/
theorem integral_floerEnergyDensity_image (ω : SmoothTwoForm I M) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hu : ∀ w ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ∫ z in φ '' s, ω.floerEnergyDensity Ks Kt u z =
      ∫ w in s, ω.floerEnergyDensity (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj hφ fun w hw ↦ by
    rw [abs_of_nonneg (hdet w hw), smul_eq_mul,
      ω.floerEnergyDensity_perturbationPullback (hφ w hw) (hu w hw) (hKs w hw) (hKt w hw)]

/-- **Invariance of the symplectic area under changes of coordinates.** For a change of
coordinates `φ` that is injective and orientation preserving on a measurable set `s`, the
symplectic area `∫ ω(∂_s u, ∂_t u)` of `u` over `φ '' s` is the symplectic area of `u ∘ φ`
over `s`. -/
theorem integral_eval₂_mfderiv_stdComplexLine_image (ω : SmoothTwoForm I M)
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hu : ∀ w ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w)) :
    ∫ z in φ '' s, SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) =
      ∫ w in s, SmoothBundleForm.eval₂ ω ((u ∘ φ) w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineImag) := by
  simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using
    integral_apply_mfderiv_image ω.val hs hinj hφ hdet hu

/-- **Invariance of the integrated curvature under changes of coordinates.** For a `C²` change of
coordinates `φ` that is injective and orientation preserving on a measurable set `s`, the integral
of the curvature `R_K(u)` over `φ '' s` is the integral of `R_{φ^*K}(u ∘ φ)` over `s`. -/
theorem integral_hamiltonianCurvature_image (ω : SmoothTwoForm I M) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w))
    (hKs' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ∫ z in φ '' s, ω.hamiltonianCurvature Ks Kt z (u z) =
      ∫ w in s, ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w)) :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦ by
      rw [abs_of_nonneg (hdet w hw), smul_eq_mul, ω.hamiltonianCurvature_perturbationPullback
        (hφ w hw) (hKs w hw) (hKt w hw) (hKs' w hw) (hKt' w hw)]

/-- **Invariance of the curvature allowance under changes of coordinates.** For a `C²` change of
coordinates `φ` that is injective on a measurable set `s`, the lower Lebesgue integral of
`|R_K(u)|` over `φ '' s` is that of `|R_{φ^*K}(u ∘ φ)|` over `s`. No orientation, integrability
or measurability hypothesis is needed, so curvature allowances along arbitrary maps `u` may be
computed in any chart. -/
theorem lintegral_enorm_hamiltonianCurvature_image (ω : SmoothTwoForm I M)
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w))
    (hKs' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ∫⁻ z in φ '' s, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ =
      ∫⁻ w in s, ‖ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w))‖ₑ :=
  lintegral_enorm_image_eq_lintegral_enorm_of_eq_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦
      ω.hamiltonianCurvature_perturbationPullback (hφ w hw) (hKs w hw) (hKt w hw) (hKs' w hw)
        (hKt' w hw)

end Integral

end TauCeti.SmoothTwoForm
