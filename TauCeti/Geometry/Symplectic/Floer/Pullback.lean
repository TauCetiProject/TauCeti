/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Energy
public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.MeasureTheory.Function.Jacobian.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Green.Basic
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Pulling back Hamiltonian perturbation data along changes of domain coordinates

A Riemann surface with cylindrical ends, such as the pair of pants, carries no single global
coordinate: its perturbation datum `K = K_s ds + K_t dt` and the inhomogeneous Floer equation are
written in an affine chart on the compact part and in the cylinder coordinates `(s, t)` on each
end. This file records how the coordinate objects of `TauCeti.Geometry.Symplectic.Floer.Energy`
change under a change of domain coordinates `φ : ℝ × ℝ → ℝ × ℝ`.

The pullback `φ^*K` of the Hamiltonian-valued one-form `K` evaluates `K` at `φ w` on the pushed
tangent vector `dφ_w v`, so its components are
`(φ^*K)_s = (∂_s φ)₁ K_s ∘ φ + (∂_s φ)₂ K_t ∘ φ` and
`(φ^*K)_t = (∂_t φ)₁ K_s ∘ φ + (∂_t φ)₂ K_t ∘ φ` (`TauCeti.Floer.perturbationPullback`).
Then, for the reparametrized map `u ∘ φ`:

* the perturbed derivative `d(u ∘ φ) - X_{φ^*K}` is `(du - X_K) ∘ dφ`;
* the Floer energy density is multiplied by the Jacobian determinant `det dφ`;
* the curvature `R_{φ^*K}` is `det dφ` times `R_K ∘ φ`, so that `R_K ds ∧ dt` is a well-defined
  Hamiltonian-valued two-form; the second derivatives of `φ` cancel by the symmetry of `d²φ`;
* when `dφ` is complex linear (a holomorphic change of coordinates, such as the exponential
  cylinder coordinates on the ends of a punctured sphere), solutions of the Floer equation
  `(du - X_K)^{0,1} = 0` pull back to solutions.

With the change of variables formula, the energy and the integrated curvature over a region
are the same computed in either coordinate system, for an injective orientation-preserving `φ`.
These are the identities that let the rectangle energy identity
`TauCeti.SymplecticForm.integral_floerEnergyDensity` be applied chart by chart on a punctured
domain.

## Main definitions

* `TauCeti.Floer.perturbationPullback`: the pullback `φ^*K` of a perturbation datum, evaluated on
  a tangent vector.
* `TauCeti.Floer.perturbationOfComponents`: the datum on `ℂ` with given components `(K_s, K_t)` in
  real coordinates.

## Main results

* `TauCeti.Floer.perturbationPullback_comp`: pullback is compatible with composition of
  coordinate changes.
* `TauCeti.Floer.contDiff_uncurry_of_perturbationPullback_eq`: a Hamiltonian `G(t)` which is a
  component of `φ^*K` along a line `s = s₀` is as smooth as `K`.
* `TauCeti.Floer.fderiv_perturbationPullback_sub_fderiv_perturbationPullback`: the domain-derivative
  part `∂_s K_t - ∂_t K_s` of the curvature scales by `det dφ`, for any target.
* `TauCeti.Floer.perturbationPullback_realChart`: the pullback of a datum on `ℂ` along a
  holomorphic map `f` evaluates the datum at `f w` on `f'(w) v`; along an affine map
  `w ↦ c + a w` it is the datum `w ↦ P(c + a w) ∘ (a ·)`
  (`TauCeti.Floer.perturbationPullback_realChart_add_mul`).
* `TauCeti.Floer.perturbationPullback_one_sub`: the pullback of a datum `P` on `ℂ` along the
  exchange `w ↦ 1 - w` is `-P` at `1 - w`.
* `TauCeti.Floer.exists_eq_mul_of_perturbationPullback`: if the pullback along a map with
  nonzero complex-linear derivative is `h dt` at a point, then the components of the datum at the
  image point are constant multiples of `h`.
* `TauCeti.Floer.perturbationOfComponents_eq`: a covector on `ℂ` is the datum of its components.
* `TauCeti.Floer.differentiableAt_domain_of_differentiableAt`,
  `TauCeti.Floer.differentiableAt_target_of_differentiableAt`: a datum on `ℂ` that is
  differentiable jointly in the domain and target points is differentiable in each of them, in
  real coordinates.
* `TauCeti.SymplecticForm.fderiv_hamiltonianVectorField_perturbationPullback`: the derivative of the
  Hamiltonian vector field of a component of `φ^*K` in the target point.
* `TauCeti.SymplecticForm.perturbedFDeriv_perturbationPullback`: the perturbed derivative of the
  reparametrized map is the original one precomposed with `dφ`.
* `TauCeti.SymplecticForm.floerEnergyDensity_perturbationPullback`: the energy density scales by
  `det dφ`.
* `TauCeti.SymplecticForm.hamiltonianCurvature_perturbationPullback`: the curvature scales by
  `det dφ`.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_perturbationPullback`: holomorphic
  changes of coordinates preserve the Floer equation.
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback`: conversely,
  the Floer equation descends along a holomorphic change of coordinates with nonzero Jacobian; in
  particular a map that reads in such a chart as the stationary cylinder over an orbit solves the
  Floer equation
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit`).
* `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_one_sub`: in particular the
  exchange `w ↦ 1 - w` preserves the Floer equation.
* `TauCeti.SymplecticForm.integral_floerEnergyDensity_image`,
  `TauCeti.SymplecticForm.integral_hamiltonianCurvature_image` and
  `TauCeti.SymplecticForm.integral_abs_hamiltonianCurvature_image`: the integrated energy and
  curvature are invariant under injective orientation-preserving changes of coordinates, and the
  integrated absolute curvature under all injective ones.
* `TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_image`: the same invariance of the
  integrated absolute curvature as a lower Lebesgue integral, along arbitrary maps.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations as one-forms on the domain, their curvature two-form and the
  energy identity.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8, on perturbation data on
  surfaces with strip-like ends.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology
open TauCeti.Complex (realChart realChart_apply fderiv_realChart_apply)

namespace TauCeti

namespace Floer

variable {X : Type*}

/-- The covector field `v ↦ Re v · K_s(w, x) + Im v · K_t(w, x)` on `ℂ` whose components in real
coordinates are `(K_s, K_t)`: the perturbation datum on `ℂ` with these components. For each target
point `x` it is the planar one-form `TauCeti.Green.oneForm` of `K_s(·, x)` and `K_t(·, x)`. -/
noncomputable def perturbationOfComponents (Ks Kt : ℝ × ℝ → X → ℝ) (w : ℂ) (x : X) : ℂ →L[ℝ] ℝ :=
  Green.oneForm (fun z ↦ Ks (Complex.equivRealProdCLM z) x)
    (fun z ↦ Kt (Complex.equivRealProdCLM z) x) w

@[simp]
theorem perturbationOfComponents_apply (Ks Kt : ℝ × ℝ → X → ℝ) (w : ℂ) (x : X) (v : ℂ) :
    perturbationOfComponents Ks Kt w x v =
      v.re * Ks (Complex.equivRealProdCLM w) x + v.im * Kt (Complex.equivRealProdCLM w) x := by
  simp [perturbationOfComponents, mul_comm]

/-- The `ds` component of the datum with components `(K_s, K_t)` is `K_s`. -/
theorem perturbationOfComponents_one (Ks Kt : ℝ × ℝ → X → ℝ) :
    (fun z x ↦ perturbationOfComponents Ks Kt (Complex.equivRealProdCLM.symm z) x 1) = Ks := by
  funext z x
  simp

/-- The `dt` component of the datum with components `(K_s, K_t)` is `K_t`. -/
theorem perturbationOfComponents_I (Ks Kt : ℝ × ℝ → X → ℝ) :
    (fun z x ↦ perturbationOfComponents Ks Kt (Complex.equivRealProdCLM.symm z) x Complex.I) =
      Kt := by
  funext z x
  simp

/-- A covector on `ℂ` is determined by its components: if `K_s(w, x) = L 1` and `K_t(w, x) = L i`,
the datum with components `(K_s, K_t)` is `L` at `(w, x)`. -/
theorem perturbationOfComponents_eq {Ks Kt : ℝ × ℝ → X → ℝ} {w : ℂ} {x : X} {L : ℂ →L[ℝ] ℝ}
    (hs : Ks (Complex.equivRealProdCLM w) x = L 1)
    (ht : Kt (Complex.equivRealProdCLM w) x = L Complex.I) :
    perturbationOfComponents Ks Kt w x = L := by
  ext v
  rw [perturbationOfComponents_apply, hs, ht, L.apply_eq_re_smul_one_add_im_smul_I v, smul_eq_mul,
    smul_eq_mul]

/-- The pullback `φ^*K` of the perturbation one-form `K = K_s ds + K_t dt` along a change of
domain coordinates `φ`, evaluated on the tangent vector `v` at `w` and the target point `x`: it is
`K` at `φ w` evaluated on `dφ_w v`. Its `ds` and `dt` components are
`perturbationPullback φ Ks Kt stdComplexLineReal` and
`perturbationPullback φ Ks Kt stdComplexLineImag`. -/
noncomputable def perturbationPullback (φ : ℝ × ℝ → ℝ × ℝ) (Ks Kt : ℝ × ℝ → X → ℝ)
    (v w : ℝ × ℝ) (x : X) : ℝ :=
  (fderiv ℝ φ w v).1 * Ks (φ w) x + (fderiv ℝ φ w v).2 * Kt (φ w) x

theorem perturbationPullback_apply (φ : ℝ × ℝ → ℝ × ℝ) (Ks Kt : ℝ × ℝ → X → ℝ)
    (v w : ℝ × ℝ) (x : X) :
    perturbationPullback φ Ks Kt v w x =
      (fderiv ℝ φ w v).1 * Ks (φ w) x + (fderiv ℝ φ w v).2 * Kt (φ w) x :=
  (rfl)

/-- The pullback of the zero perturbation along any change of coordinates is zero. -/
@[simp]
theorem perturbationPullback_zero (φ : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) :
    perturbationPullback φ (fun (_ : ℝ × ℝ) (_ : X) ↦ (0 : ℝ)) (fun _ _ ↦ 0) v =
      fun _ _ ↦ 0 := by
  funext w x
  simp [perturbationPullback_apply]

/-- The `ds` component of the pullback along the identity is `K_s`. -/
@[simp]
theorem perturbationPullback_id_stdComplexLineReal (Ks Kt : ℝ × ℝ → X → ℝ) :
    perturbationPullback id Ks Kt stdComplexLineReal = Ks := by
  funext w x
  simp [perturbationPullback_apply]

/-- The `dt` component of the pullback along the identity is `K_t`. -/
@[simp]
theorem perturbationPullback_id_stdComplexLineImag (Ks Kt : ℝ × ℝ → X → ℝ) :
    perturbationPullback id Ks Kt stdComplexLineImag = Kt := by
  funext w x
  simp [perturbationPullback_apply]

/-- Pulling back along a composite `φ ∘ ψ` is pulling back along `φ` and then along `ψ`, at points
where both changes of coordinates are differentiable. -/
theorem perturbationPullback_comp {φ ψ : ℝ × ℝ → ℝ × ℝ} (Ks Kt : ℝ × ℝ → X → ℝ) {w : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (ψ w)) (hψ : DifferentiableAt ℝ ψ w) (v : ℝ × ℝ) :
    perturbationPullback (φ ∘ ψ) Ks Kt v w =
      perturbationPullback ψ (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) v w := by
  funext x
  have h := (fderiv ℝ φ (ψ w) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).apply_stdComplexLine (fderiv ℝ ψ w v)
  simp only [ContinuousLinearMap.coe_coe] at h
  simp only [perturbationPullback_apply, fderiv_comp w hφ hψ, ContinuousLinearMap.comp_apply,
    comp_apply, h, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Pulling back along `w ↦ φ (w + c)` is pulling back along `φ` at the translated point, since a
translation of the domain has the identity as derivative. -/
theorem perturbationPullback_comp_add_right (φ : ℝ × ℝ → ℝ × ℝ) (Ks Kt : ℝ × ℝ → X → ℝ)
    (c v w : ℝ × ℝ) :
    perturbationPullback (fun w ↦ φ (w + c)) Ks Kt v w =
      perturbationPullback φ Ks Kt v (w + c) := by
  funext x
  simp only [perturbationPullback_apply, fderiv_comp_add_right]

/-- **Hamiltonians read off a perturbation are as regular.** Let `K_s` and `K_t` be `Cⁿ` jointly on
`U × X`, and let `φ` be a `C^{n + 1}` change of coordinates which maps the line `s = s₀` into `U`.
If on that line a component of the pullback `φ^*K` is `G(t)`, then `G` is `Cⁿ` jointly in `(t, x)`.
For the chart of a cylindrical end on which `φ^*K = H(t) dt`, the `dt` component is `H`. -/
theorem contDiff_uncurry_of_perturbationPullback_eq [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : ℝ × ℝ → ℝ × ℝ} {Ks Kt : ℝ × ℝ → X → ℝ} {G : ℝ → X → ℝ} {U : Set (ℝ × ℝ)} {s₀ : ℝ}
    {v : ℝ × ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ (n + 1) φ) (hφU : ∀ t, φ (s₀, t) ∈ U)
    (hKs : ContDiffOn ℝ n (uncurry Ks) (U ×ˢ univ)) (hKt : ContDiffOn ℝ n (uncurry Kt) (U ×ˢ univ))
    (h : ∀ t, perturbationPullback φ Ks Kt v (s₀, t) = G t) : ContDiff ℝ n (uncurry G) := by
  have hχ : ContDiff ℝ n fun q : ℝ × X ↦ ((s₀, q.1) : ℝ × ℝ) := contDiff_const.prodMk contDiff_fst
  have hφ' := ((hφ.of_le le_self_add).comp hχ).prodMk contDiff_snd
  have hdφ : ContDiff ℝ n fun q : ℝ × X ↦ fderiv ℝ φ (s₀, q.1) v :=
    ((hφ.fderiv_right le_rfl).clm_apply contDiff_const).comp hχ
  have hmem (q : ℝ × X) : (φ (s₀, q.1), q.2) ∈ U ×ˢ (univ : Set X) := ⟨hφU q.1, mem_univ _⟩
  convert (hdφ.fst.mul (hKs.comp_contDiff hφ' hmem)).add
    (hdφ.snd.mul (hKt.comp_contDiff hφ' hmem)) using 1
  funext ⟨t, x⟩
  rw [uncurry_apply_pair, ← h, perturbationPullback_apply]
  rfl

/-- The domain derivative of a component of the pullback `φ^*K`, by the product and chain rules:
the second derivative of `φ` falls on the coefficient and the first derivative of `φ` on `K`. -/
theorem fderiv_perturbationPullback_apply {φ : ℝ × ℝ → ℝ × ℝ} {Ks Kt : ℝ × ℝ → X → ℝ}
    {w : ℝ × ℝ} {x : X} (hφ : DifferentiableAt ℝ (fderiv ℝ φ) w)
    (hφ' : DifferentiableAt ℝ φ w) (hKs : DifferentiableAt ℝ (fun z ↦ Ks z x) (φ w))
    (hKt : DifferentiableAt ℝ (fun z ↦ Kt z x) (φ w)) (v e : ℝ × ℝ) :
    fderiv ℝ (fun w' ↦ perturbationPullback φ Ks Kt v w' x) w e =
      (fderiv ℝ (fderiv ℝ φ) w e v).1 * Ks (φ w) x +
        (fderiv ℝ φ w v).1 * fderiv ℝ (fun z ↦ Ks z x) (φ w) (fderiv ℝ φ w e) +
      ((fderiv ℝ (fderiv ℝ φ) w e v).2 * Kt (φ w) x +
        (fderiv ℝ φ w v).2 * fderiv ℝ (fun z ↦ Kt z x) (φ w) (fderiv ℝ φ w e)) := by
  have hA : HasFDerivAt (fun w' ↦ fderiv ℝ φ w' v)
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).comp (fderiv ℝ (fderiv ℝ φ) w)) w :=
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).hasFDerivAt.comp w hφ.hasFDerivAt
  have hS : HasFDerivAt (fun w' ↦ Ks (φ w') x)
      ((fderiv ℝ (fun z ↦ Ks z x) (φ w)).comp (fderiv ℝ φ w)) w :=
    hKs.hasFDerivAt.comp w hφ'.hasFDerivAt
  have hT : HasFDerivAt (fun w' ↦ Kt (φ w') x)
      ((fderiv ℝ (fun z ↦ Kt z x) (φ w)).comp (fderiv ℝ φ w)) w :=
    hKt.hasFDerivAt.comp w hφ'.hasFDerivAt
  have h := (hA.fst.fun_mul hS).fun_add (hA.snd.fun_mul hT)
  simp only [perturbationPullback_apply]
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

/-- **The domain part of the curvature is a two-form.** For a `C²` change of coordinates `φ`, the
exterior derivative `∂_s (φ^*K)_t - ∂_t (φ^*K)_s` of the pulled-back datum at a fixed target point
is the Jacobian determinant of `φ` times `∂_s K_t - ∂_t K_s` at `φ w`. The terms involving second
derivatives of `φ` cancel by the symmetry of `d²φ`. No structure on the target is involved. -/
theorem fderiv_perturbationPullback_sub_fderiv_perturbationPullback {φ : ℝ × ℝ → ℝ × ℝ}
    {Ks Kt : ℝ × ℝ → X → ℝ} {w : ℝ × ℝ} {x : X} (hφ : ContDiffAt ℝ 2 φ w)
    (hKs : DifferentiableAt ℝ (fun z ↦ Ks z x) (φ w))
    (hKt : DifferentiableAt ℝ (fun z ↦ Kt z x) (φ w)) :
    fderiv ℝ (fun w' ↦ perturbationPullback φ Ks Kt stdComplexLineImag w' x) w
        stdComplexLineReal -
      fderiv ℝ (fun w' ↦ perturbationPullback φ Ks Kt stdComplexLineReal w' x) w
        stdComplexLineImag =
      (fderiv ℝ φ w).det * (fderiv ℝ (fun z ↦ Kt z x) (φ w) stdComplexLineReal -
        fderiv ℝ (fun z ↦ Ks z x) (φ w) stdComplexLineImag) := by
  have hφ₁ : DifferentiableAt ℝ φ w := hφ.differentiableAt (by norm_num)
  have hφ₂ : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ φ) w stdComplexLineReal stdComplexLineImag =
      fderiv ℝ (fderiv ℝ φ) w stdComplexLineImag stdComplexLineReal :=
    hφ.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField]) _ _
  -- Expand the derivatives of `K_s` and `K_t` on the columns of `dφ_w`.
  have hκ (κ : ℝ × ℝ →L[ℝ] ℝ) (e : ℝ × ℝ) : κ (fderiv ℝ φ w e) =
      (fderiv ℝ φ w e).1 * κ stdComplexLineReal + (fderiv ℝ φ w e).2 * κ stdComplexLineImag := by
    simpa using (κ : ℝ × ℝ →ₗ[ℝ] ℝ).apply_stdComplexLine (fderiv ℝ φ w e)
  simp only [fderiv_perturbationPullback_apply hφ₂ hφ₁ hKs hKt, hsymm, hκ]
  simp only [ContinuousLinearMap.det, LinearMap.det_finTwoProd, ContinuousLinearMap.coe_coe,
    stdComplexLineReal_eq, stdComplexLineImag_eq]
  ring

/-! ### Holomorphic changes of coordinates -/

/-- The pullback along a holomorphic map `f` of a datum `P` on `ℂ`, written in the real
coordinates through its values on `1` and `i`, evaluates `P` at the image point `f w` on the image
`f'(w) v` of the tangent vector. -/
theorem perturbationPullback_realChart (P : ℂ → X → ℂ →L[ℝ] ℝ) {f : ℂ → ℂ} {f' : ℂ}
    {w : ℝ × ℝ} (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) (v : ℝ × ℝ) (x : X) :
    perturbationPullback (realChart f) (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) v w x =
      P (f (Complex.equivRealProdCLM.symm w)) x (f' * Complex.equivRealProdCLM.symm v) := by
  rw [perturbationPullback_apply, fderiv_realChart_apply hf, realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, Complex.equivRealProdCLM_apply]
  exact ((P _ x : ℂ →ₗ[ℝ] ℝ).apply_eq_re_smul_one_add_im_smul_I _).symm

/-- The pullback of a datum `P` on `ℂ` along the affine map `w ↦ c + a w`, read in real
coordinates, is the datum `w ↦ P(c + a w) ∘ (a ·)`. -/
theorem perturbationPullback_realChart_add_mul (P : ℂ → X → ℂ →L[ℝ] ℝ) (c a : ℂ) (v : ℝ × ℝ) :
    perturbationPullback (realChart fun w ↦ c + a * w)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) v =
      fun z x ↦ (P (c + a * Complex.equivRealProdCLM.symm z) x).comp
        (ContinuousLinearMap.mul ℝ ℂ a) (Complex.equivRealProdCLM.symm v) := by
  funext z x
  rw [perturbationPullback_realChart P ((hasDerivAt_const_mul a).const_add c)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']

/-- The `ds` component of the pullback of a datum `P` on `ℂ` along `w ↦ c + a w` is the value on
`1` of the datum `w ↦ P(c + a w) ∘ (a ·)`. -/
theorem perturbationPullback_realChart_add_mul_stdComplexLineReal (P : ℂ → X → ℂ →L[ℝ] ℝ)
    (c a : ℂ) :
    perturbationPullback (realChart fun w ↦ c + a * w)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal =
      fun z x ↦ (P (c + a * Complex.equivRealProdCLM.symm z) x).comp
        (ContinuousLinearMap.mul ℝ ℂ a) 1 := by
  rw [perturbationPullback_realChart_add_mul]
  simp [stdComplexLineReal_eq, Complex.equivRealProdCLM_symm_apply]

/-- The `dt` component of the pullback of a datum `P` on `ℂ` along `w ↦ c + a w` is the value on
`i` of the datum `w ↦ P(c + a w) ∘ (a ·)`. -/
theorem perturbationPullback_realChart_add_mul_stdComplexLineImag (P : ℂ → X → ℂ →L[ℝ] ℝ)
    (c a : ℂ) :
    perturbationPullback (realChart fun w ↦ c + a * w)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag =
      fun z x ↦ (P (c + a * Complex.equivRealProdCLM.symm z) x).comp
        (ContinuousLinearMap.mul ℝ ℂ a) Complex.I := by
  rw [perturbationPullback_realChart_add_mul]
  simp [stdComplexLineImag_eq, Complex.equivRealProdCLM_symm_apply]

/-- The pullback of a datum `P` on `ℂ` along the exchange `σ(z) = (1, 0) - z`, which is `w ↦ 1 - w`
in the real coordinates `ℝ × ℝ ≃ ℂ`, is `-P` at `1 - w`, since `σ` reverses tangent vectors. -/
theorem perturbationPullback_one_sub (P : ℂ → X → ℂ →L[ℝ] ℝ) (v w : ℝ × ℝ) (x : X) :
    perturbationPullback (fun z ↦ (1, 0) - z) (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) v w x =
      -P (1 - Complex.equivRealProdCLM.symm w) x (Complex.equivRealProdCLM.symm v) := by
  have hv : Complex.equivRealProdCLM.symm v = v.1 • (1 : ℂ) + v.2 • Complex.I := by
    apply Complex.ext <;> simp
  rw [perturbationPullback_apply, fderiv_const_sub, fderiv_fun_id,
    Complex.equivRealProdCLM_symm_prodMk_zero_sub, Complex.ofReal_one, hv]
  simp only [neg_apply, ContinuousLinearMap.id_apply, Prod.fst_neg,
    Prod.snd_neg, map_add, map_smul, smul_eq_mul]
  ring

/-- **A perturbation whose pullback is cylindrical.** If the derivative of `ψ` at `ζ` is complex
linear and nonzero, and the pullback of `(K_s, K_t)` along `ψ` at `ζ` is `(0, h)`, then the
components of `K` at `ψ ζ` are constant multiples of `h`. -/
theorem exists_eq_mul_of_perturbationPullback {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ}
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : fderiv ℝ ψ ζ ≠ 0) {Ks Kt : ℝ × ℝ → X → ℝ} {h : X → ℝ}
    (hKs : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = h) :
    ∃ c₁ c₂ : ℝ, Ks (ψ ζ) = (fun y ↦ c₁ * h y) ∧ Kt (ψ ζ) = fun y ↦ c₂ * h y := by
  set a := (fderiv ℝ ψ ζ stdComplexLineReal).1
  set b := (fderiv ℝ ψ ζ stdComplexLineReal).2
  -- The derivative of `ψ` is multiplication by `a + i b`, so it sends `(0, 1)` to `(-b, a)`.
  have hI : fderiv ℝ ψ ζ stdComplexLineImag = (-b, a) := hψJ.apply_stdComplexLineImag_eq
  have hd : a ^ 2 + b ^ 2 ≠ 0 :=
    hψJ.sq_add_sq_ne_zero (ContinuousLinearMap.coe_injective.ne hψ₀)
  refine ⟨-b / (a ^ 2 + b ^ 2), a / (a ^ 2 + b ^ 2), funext fun y ↦ ?_, funext fun y ↦ ?_⟩
  all_goals
    have h₁ := congrFun hKs y
    have h₂ := congrFun hKt y
    simp only [perturbationPullback_apply, hI, Pi.zero_apply] at h₁ h₂
    rw [← h₂]
    field_simp
  · linear_combination a * h₁
  · linear_combination b * h₁

section Differentiable

variable [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ℂ → X → ℂ →L[ℝ] ℝ} {w : ℝ × ℝ} {x : X}

/-- If a datum `P` on `ℂ` is differentiable jointly in the domain and target points, then, in the
real coordinates, its value on a fixed tangent vector is differentiable in the domain point. -/
theorem differentiableAt_domain_of_differentiableAt
    (hP : DifferentiableAt ℝ (fun p : ℂ × X ↦ P p.1 p.2) (Complex.equivRealProdCLM.symm w, x))
    (v : ℂ) : DifferentiableAt ℝ (fun z ↦ P (Complex.equivRealProdCLM.symm z) x v) w :=
  (hP.comp (f := fun z ↦ (Complex.equivRealProdCLM.symm z, x)) w
    (Complex.equivRealProdCLM.symm.differentiableAt.prodMk (differentiableAt_const x))).clm_apply
    (differentiableAt_const v)

/-- If a datum `P` on `ℂ` is differentiable jointly in the domain and target points, then, in the
real coordinates, its value on a fixed tangent vector is differentiable in the target point. -/
theorem differentiableAt_target_of_differentiableAt
    (hP : DifferentiableAt ℝ (fun p : ℂ × X ↦ P p.1 p.2) (Complex.equivRealProdCLM.symm w, x))
    (v : ℂ) : DifferentiableAt ℝ (fun y ↦ P (Complex.equivRealProdCLM.symm w) y v) x :=
  (hP.comp (f := fun y ↦ (Complex.equivRealProdCLM.symm w, y)) x
    ((differentiableAt_const _).prodMk differentiableAt_id)).clm_apply (differentiableAt_const v)

end Differentiable

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {φ : ℝ × ℝ → ℝ × ℝ} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {w : ℝ × ℝ} {x : V}

section Pointwise

/-- The Hamiltonian vector field of a component of the pullback `φ^*K` is the corresponding
combination of the Hamiltonian vector fields of `K_s` and `K_t` at `φ w`. -/
theorem hamiltonianVectorField_perturbationPullback (ω : SymplecticForm V)
    (hKs : DifferentiableAt ℝ (Ks (φ w)) x) (hKt : DifferentiableAt ℝ (Kt (φ w)) x)
    (v : ℝ × ℝ) :
    ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w) x =
      (fderiv ℝ φ w v).1 • ω.hamiltonianVectorField (Ks (φ w)) x +
        (fderiv ℝ φ w v).2 • ω.hamiltonianVectorField (Kt (φ w)) x := by
  have h : perturbationPullback φ Ks Kt v w = fun y ↦
      (fderiv ℝ φ w v).1 * Ks (φ w) y + (fderiv ℝ φ w v).2 * Kt (φ w) y :=
    funext (perturbationPullback_apply φ Ks Kt v w)
  rw [h]
  exact ω.hamiltonianVectorField_const_mul_add_const_mul hKs hKt _ _

/-- **The derivative of the Hamiltonian vector field of a pulled-back component.** If the
Hamiltonians `K_s` and `K_t` at `φ w` are differentiable near `x` and their Hamiltonian vector
fields are differentiable at `x`, then the derivative at `x` of the Hamiltonian vector field of
the component `(φ^*K)(v)` at `w` is the corresponding combination of the derivatives of `X_{K_s}`
and `X_{K_t}`. -/
theorem fderiv_hamiltonianVectorField_perturbationPullback (ω : SymplecticForm V)
    (hKs : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) x)
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) x) (v : ℝ × ℝ) :
    fderiv ℝ (ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w)) x =
      (fderiv ℝ φ w v).1 • fderiv ℝ (ω.hamiltonianVectorField (Ks (φ w))) x +
        (fderiv ℝ φ w v).2 • fderiv ℝ (ω.hamiltonianVectorField (Kt (φ w))) x := by
  have hX : ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ φ w v).1 • ω.hamiltonianVectorField (Ks (φ w)) y +
        (fderiv ℝ φ w v).2 • ω.hamiltonianVectorField (Kt (φ w)) y :=
    (hKs.and hKt).mono fun y hy ↦ ω.hamiltonianVectorField_perturbationPullback hy.1 hy.2 v
  rw [hX.fderiv_eq]
  exact ((hXs.hasFDerivAt.const_smul _).add (hXt.hasFDerivAt.const_smul _)).fderiv

/-- **Naturality of the perturbed derivative.** The perturbed derivative of the reparametrized
map `u ∘ φ` for the pulled-back datum `φ^*K` is `(du - X_K) ∘ dφ`. -/
theorem perturbedFDeriv_perturbationPullback (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w) (hu : DifferentiableAt ℝ u (φ w))
    (hKs : DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : DifferentiableAt ℝ (Kt (φ w)) (u (φ w))) :
    ω.perturbedFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (ω.perturbedFDeriv Ks Kt u (φ w)).comp (fderiv ℝ φ w) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).apply_stdComplexLine v
  simp only [ContinuousLinearMap.coe_coe] at hv
  -- Unfold both perturbed derivatives, apply the chain rule and expand `X_{φ^*K}`.
  simp only [ContinuousLinearMap.comp_apply, perturbedFDeriv_apply, fderiv_comp w hu hφ,
    comp_apply, ω.hamiltonianVectorField_perturbationPullback hKs hKt]
  -- Expand `dφ_w v` in the coordinate directions and normalize.
  simp only [hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_smul,
    smul_add, mul_smul]
  abel

/-- **The energy density is a two-form.** The Floer energy density of `u ∘ φ` for the
pulled-back datum `φ^*K` is the Jacobian determinant of `φ` times the energy density of `u` for
`K` at `φ w`. -/
theorem floerEnergyDensity_perturbationPullback (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w) (hu : DifferentiableAt ℝ u (φ w))
    (hKs : DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : DifferentiableAt ℝ (Kt (φ w)) (u (φ w))) :
    ω.floerEnergyDensity (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (fderiv ℝ φ w).det * ω.floerEnergyDensity Ks Kt u (φ w) := by
  -- Expand the perturbed derivative of `u` on the columns of `dφ_w`.
  have hP (e : ℝ × ℝ) : ω.perturbedFDeriv Ks Kt u (φ w) (fderiv ℝ φ w e) =
      (fderiv ℝ φ w e).1 • ω.perturbedFDeriv Ks Kt u (φ w) stdComplexLineReal +
        (fderiv ℝ φ w e).2 • ω.perturbedFDeriv Ks Kt u (φ w) stdComplexLineImag := by
    simpa using
      (ω.perturbedFDeriv Ks Kt u (φ w) : ℝ × ℝ →ₗ[ℝ] V).apply_stdComplexLine (fderiv ℝ φ w e)
  rw [floerEnergyDensity_def, floerEnergyDensity_def,
    ω.perturbedFDeriv_perturbationPullback hφ hu hKs hKt]
  simp only [ContinuousLinearMap.comp_apply, hP]
  exact ω.apply_smul_add_smul_det (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) _ _

/-- **The curvature is a two-form.** For a `C²` change of coordinates `φ`, the curvature of the
pulled-back datum `φ^*K` is the Jacobian determinant of `φ` times the curvature of `K` at `φ w`.
The terms involving second derivatives of `φ` cancel by the symmetry of `d²φ`. -/
theorem hamiltonianCurvature_perturbationPullback (ω : SymplecticForm V)
    (hφ : ContDiffAt ℝ 2 φ w) (hKs : DifferentiableAt ℝ (fun z ↦ Ks z x) (φ w))
    (hKt : DifferentiableAt ℝ (fun z ↦ Kt z x) (φ w)) :
    ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w x =
      (fderiv ℝ φ w).det * ω.hamiltonianCurvature Ks Kt (φ w) x := by
  -- The Poisson bracket term scales by `det dφ`.
  have hbracket : ω.poissonBracket (perturbationPullback φ Ks Kt stdComplexLineReal w)
      (perturbationPullback φ Ks Kt stdComplexLineImag w) x =
        (fderiv ℝ φ w).det * ω.poissonBracket (Ks (φ w)) (Kt (φ w)) x := by
    have h (v : ℝ × ℝ) : perturbationPullback φ Ks Kt v w = fun y ↦
        (fderiv ℝ φ w v).1 * Ks (φ w) y + (fderiv ℝ φ w v).2 * Kt (φ w) y :=
      funext (perturbationPullback_apply φ Ks Kt v w)
    rw [h, h, ω.poissonBracket_comb]
    simp [ContinuousLinearMap.det, LinearMap.det_finTwoProd, stdComplexLineReal_eq,
      stdComplexLineImag_eq]
  have hderiv := fderiv_perturbationPullback_sub_fderiv_perturbationPullback hφ hKs hKt
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def]
  linear_combination hderiv - hbracket

/-- **Holomorphic changes of coordinates preserve the Floer equation.** If `dφ` is complex linear
at `w` and `u` solves `(du - X_K)^{0,1} = 0` at `φ w`, then `u ∘ φ` solves the Floer equation
for the pulled-back datum `φ^*K` at `w`. -/
theorem isComplexLinearMap_perturbedFDeriv_perturbationPullback (ω : SymplecticForm V)
    {J : AlmostComplexStructure V} (hφ : DifferentiableAt ℝ φ w)
    (hu : DifferentiableAt ℝ u (φ w)) (hKs : DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : DifferentiableAt ℝ (Kt (φ w)) (u (φ w)))
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u (φ w) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [ω.perturbedFDeriv_perturbationPullback hφ hu hKs hKt, ContinuousLinearMap.toLinearMap_comp]
  exact h.comp hφJ

/-- **The Floer equation descends along a holomorphic change of coordinates.** This is the
converse of `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_perturbationPullback`. If
`dφ` is complex linear at `w` with nonzero determinant and `u ∘ φ` solves the Floer equation for the
pulled-back datum `φ^*K` at `w`, then `u` solves `(du - X_K)^{0,1} = 0` at `φ w`: the derivative
`dφ_w` is onto, so it cancels. -/
theorem isComplexLinearMap_perturbedFDeriv_of_perturbationPullback (ω : SymplecticForm V)
    {J : AlmostComplexStructure V} (hφ : DifferentiableAt ℝ φ w)
    (hu : DifferentiableAt ℝ u (φ w)) (hKs : DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : DifferentiableAt ℝ (Kt (φ w)) (u (φ w)))
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ φ w).det ≠ 0)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u (φ w) : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [ω.perturbedFDeriv_perturbationPullback hφ hu hKs hKt,
    ContinuousLinearMap.toLinearMap_comp] at h
  -- The derivative of `φ` is onto, since its determinant does not vanish.
  exact h.of_comp_of_surjective hφJ ((Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).2

/-- **An orbit read in a holomorphic chart solves the Floer equation.** Let `ψ` be differentiable
at `ζ`, with complex-linear derivative of nonzero determinant, let the perturbation pull back at
`ζ` to the cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` differentiable in the target point
at `u (ψ ζ)`, and let `u ∘ ψ` be the stationary cylinder `(s, t) ↦ x(t)` near `ζ` over a solution
`x` of `x' = X_{H_e(t)}(x)` at `ζ.2`. Then `u` solves the Floer equation `(du - X_K)^{0,1} = 0` at
`ψ ζ` for every almost complex structure `J`: read in `ψ`, it solves the Floer equation of the
cylindrical datum, and the equation descends along `ψ`
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback`). -/
theorem isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {x : ℝ → V}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det ≠ 0)
    (hKs : DifferentiableAt ℝ (Ks (ψ ζ)) (u (ψ ζ))) (hKt : DifferentiableAt ℝ (Kt (ψ ζ)) (u (ψ ζ)))
    (hKs₀ : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hx : HasDerivAt x (ω.hamiltonianVectorField (He ζ.2) (x ζ.2)) ζ.2)
    (hux : u ∘ ψ =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2) (hu : DifferentiableAt ℝ u (ψ ζ))
    (J : AlmostComplexStructure V) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  refine ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback hψ hu hKs hKt hψJ hdet ?_
  -- Read in `ψ`, the map is the stationary cylinder, which solves the cylindrical equation.
  rw [ω.perturbedFDeriv_congr (u ∘ ψ) (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ He w.2) hKs₀ hKtH,
    ω.perturbedFDeriv_congr_of_eventuallyEq _ _ hux]
  exact (ω.isComplexLinearMap_perturbedFDeriv_comp_snd_iff hx.differentiableAt).2 hx.deriv

/-- **The exchange `w ↦ 1 - w` preserves the Floer equation.** Let `σ(z) = (1, 0) - z` be the
exchange in the real coordinates `ℝ × ℝ ≃ ℂ`, and let data `P` and `P'` on `ℂ` satisfy
`P' w = -P (1 - w)`, so that `P'` is the pullback of `P` along `σ`
(`TauCeti.Floer.perturbationPullback_one_sub`). If `P` is differentiable in the target point and
`u` solves the Floer equation for `P` at `σ(w)` for an almost complex structure `J`, then `u ∘ σ`
solves the Floer equation for `P'` at `w`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_one_sub (ω : SymplecticForm V)
    {P P' : ℂ → V → ℂ →L[ℝ] ℝ} (hP : ∀ w x, P' w x = -P (1 - w) x)
    {J : AlmostComplexStructure V} (hu : DifferentiableAt ℝ u ((1, 0) - w))
    (hK : ∀ v, DifferentiableAt ℝ
      (fun x ↦ P (Complex.equivRealProdCLM.symm ((1, 0) - w)) x v) (u ((1, 0) - w)))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P (Complex.equivRealProdCLM.symm z) x Complex.I) u ((1, 0) - w) :
          ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (fun z x ↦ P' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ P' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ fun z ↦ (1, 0) - z) w : ℝ × ℝ →ₗ[ℝ] V) := by
  set e := Complex.equivRealProdCLM.symm
  -- The datum `P'` is the pullback of `P` along `σ`.
  have hpull (v : ℝ × ℝ) : (fun z x ↦ P' (e z) x (e v)) = Floer.perturbationPullback
      (fun z ↦ (1, 0) - z) (fun z x ↦ P (e z) x 1) (fun z x ↦ P (e z) x Complex.I) v := by
    funext z x
    rw [Floer.perturbationPullback_one_sub, hP, neg_apply]
  rw [← equivRealProdCLM_symm_stdComplexLineReal, ← equivRealProdCLM_symm_stdComplexLineImag,
    hpull, hpull]
  -- The exchange is holomorphic: its derivative is `-1`.
  have hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (fun z : ℝ × ℝ ↦ (1, 0) - z) w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [fderiv_const_sub, fderiv_fun_id]
    simp
  exact ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    ((differentiableAt_const _).sub differentiableAt_id) hu (hK 1) (hK Complex.I) hφJ h

end Pointwise

section Integral

variable {s : Set (ℝ × ℝ)}

/-- **Invariance of the energy under changes of coordinates.** For a change of coordinates `φ`
that is injective and orientation preserving on a measurable set `s`, the energy of `u` for `K`
over `φ '' s` is the energy of `u ∘ φ` for `φ^*K` over `s`. -/
theorem integral_floerEnergyDensity_image (ω : SymplecticForm V) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det) (hu : ∀ w ∈ s, DifferentiableAt ℝ u (φ w))
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (Kt (φ w)) (u (φ w))) :
    ∫ z in φ '' s, ω.floerEnergyDensity Ks Kt u z =
      ∫ w in s, ω.floerEnergyDensity (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj hφ fun w hw ↦ by
    rw [abs_of_nonneg (hdet w hw), smul_eq_mul,
      ω.floerEnergyDensity_perturbationPullback (hφ w hw) (hu w hw) (hKs w hw) (hKt w hw)]

/-- **Invariance of the integrated curvature under changes of coordinates.** For a `C²` change of
coordinates `φ` that is injective and orientation preserving on a measurable set `s`, the integral
of the curvature `R_K(u)` over `φ '' s` is the integral of `R_{φ^*K}(u ∘ φ)` over `s`. -/
theorem integral_hamiltonianCurvature_image (ω : SymplecticForm V) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w)) :
    ∫ z in φ '' s, ω.hamiltonianCurvature Ks Kt z (u z) =
      ∫ w in s, ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w)) :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦ by
      rw [abs_of_nonneg (hdet w hw), smul_eq_mul, ω.hamiltonianCurvature_perturbationPullback
        (hφ w hw) (hKs w hw) (hKt w hw)]

/-- **Invariance of the curvature allowance under changes of coordinates.** For a `C²` change of
coordinates `φ` that is injective on a measurable set `s`, the integral of `|R_K(u)|` over
`φ '' s` is the integral of `|R_{φ^*K}(u ∘ φ)|` over `s`. No orientation hypothesis is needed,
since both sides are absolute values. Curvature bounds used in energy estimates may therefore be
computed in any chart. -/
theorem integral_abs_hamiltonianCurvature_image (ω : SymplecticForm V) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w)) :
    ∫ z in φ '' s, |ω.hamiltonianCurvature Ks Kt z (u z)| =
      ∫ w in s, |ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w))| :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦ by
      rw [ω.hamiltonianCurvature_perturbationPullback (hφ w hw) (hKs w hw) (hKt w hw), abs_mul,
        smul_eq_mul]

/-- **Invariance of the curvature allowance as a lower integral.** For a `C²` change of
coordinates `φ` that is injective on a measurable set `s`, the lower Lebesgue integral of
`|R_K(u)|` over `φ '' s` is that of `|R_{φ^*K}(u ∘ φ)|` over `s`. Unlike
`TauCeti.SymplecticForm.integral_abs_hamiltonianCurvature_image`, no integrability or
measurability of the integrands is needed, so curvature allowances along arbitrary maps `u` may
be computed in any chart. -/
theorem lintegral_enorm_hamiltonianCurvature_image (ω : SymplecticForm V) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w)) :
    ∫⁻ z in φ '' s, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ =
      ∫⁻ w in s, ‖ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w))‖ₑ :=
  lintegral_enorm_image_eq_lintegral_enorm_of_eq_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦
      ω.hamiltonianCurvature_perturbationPullback (hφ w hw) (hKs w hw) (hKt w hw)

end Integral

end SymplecticForm

end TauCeti
