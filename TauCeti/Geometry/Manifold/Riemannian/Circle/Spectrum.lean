/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

/-!
# Fourier modes as eigenfunctions of the Laplacian of the circle and its cyclic quotients

On the unit circle `S¹ ⊂ ℂ` with its round metric, write `z = e^(ix)`. For a real-linear form `L`
on `ℂ` and `k : ℕ`, the **Fourier mode** `z ↦ L (z ^ k)` (`TauCeti.circleFourierMode`) is a smooth
function, for instance `cos (kx)` for `L = Re` and `sin (kx)` for `L = Im`. It satisfies
`Δ L (z ^ k) = -k² L (z ^ k)` for the Laplace–Beltrami operator `Δ = div grad`
(`TauCeti.laplaceBeltrami_clm_pow_coe_circle`). This file reads that computation in the spectral
theory of the nonnegative Laplacian `Δ⁺ = -Δ` of a closed manifold:

* the mode is a weak `k²`-eigenfunction in `H¹(S¹)`
  (`TauCeti.ofSmooth_circleFourierMode_mem_weakEigenspace`), so its energy is `k²` times its
  squared `L²` norm (`TauCeti.dirichletForm_ofSmooth_circleFourierMode_self`) and its class in
  `L²(S¹)` lies in the eigenspace `ker (Δ⁺ - k²)` of the self-adjoint Laplacian
  (`TauCeti.toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian`);
* `k²` lies in the spectrum of `Δ⁺` on `S¹` for every `k : ℕ`, the mode `cos (kx)` being nonzero
  (`TauCeti.sq_mem_spectrum_negLaplacian_circle`).

Let `d ≥ 1` and let `Y = S¹ / μ_d` be the quotient of the circle by the rotations by `d`-th roots of
unity (`TauCeti.CircleQuotient d`), a circle of length `2π / d`. The mode `z ↦ L (z ^ k)` is
invariant under these rotations exactly when `d ∣ k`
(`TauCeti.CircleQuotient.forall_coe_smul_zpow_eq_iff`). For `k = d j` it therefore descends to a
smooth function on `Y` (`TauCeti.CircleQuotient.fourierMode`), and since the projection
`S¹ → Y` is a local Riemannian isometry, the Laplacian of `Y` is computed upstairs: the descended
mode is an eigenfunction with the same eigenvalue `(d j)² = d² j²` as the mode on `S¹`
(`TauCeti.CircleQuotient.fourierMode_mem_eigenspace`,
`TauCeti.CircleQuotient.ofSmooth_fourierMode_mem_weakEigenspace`), and `d² j²` lies in the
spectrum of `Δ⁺` on `Y` (`TauCeti.CircleQuotient.sq_mem_spectrum_negLaplacian`).

## Main definitions

* `TauCeti.circleFourierMode L k`: the smooth function `z ↦ L (z ^ k)` on the circle.
* `TauCeti.CircleQuotient.fourierMode d L j`: the smooth function on the quotient of the circle by
  the rotations by `d`-th roots of unity whose pullback to the circle is `z ↦ L (z ^ (d j))`.

## Main results

* `TauCeti.circleFourierMode_mem_eigenspace`: `Δ L (z ^ k) = -k² L (z ^ k)`, as membership in an
  eigenspace of the Laplace–Beltrami operator on smooth functions.
* `TauCeti.dirichletForm_ofSmooth_circleFourierMode_self`,
  `TauCeti.toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian`: the energy-form and
  operator eigenvalues of the mode are both `k²`.
* `TauCeti.sq_mem_spectrum_negLaplacian_circle`: `k²` is in the spectrum of `Δ⁺` on the circle.
* `TauCeti.CircleQuotient.fourierMode_mem_eigenspace`,
  `TauCeti.CircleQuotient.sq_mem_spectrum_negLaplacian`: the descended mode of frequency `d j` is
  an eigenfunction of the Laplacian of the quotient with eigenvalue `-(d j)²`, and `(d j)²` is in
  the spectrum of `Δ⁺` on the quotient.

## References

* P. Bérard, *Transplantation et isospectralité I*, Séminaire de Théorie spectrale et
  géométrie **9** (1990–1991), §II.
-/

public section

noncomputable section

open Bundle Function Module TauCeti.Manifold
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti

/-! ### Fourier modes on the circle -/

/-- The **Fourier mode** `z ↦ L (z ^ k)` on the unit circle, read through a real-linear form `L`
on `ℂ`. At `z = e^(ix)` it is `cos (kx)` for `L = Complex.reCLM` and `sin (kx)` for
`L = Complex.imCLM`. -/
def circleFourierMode (L : ℂ →L[ℝ] ℝ) (k : ℕ) : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z ↦ L ((z : ℂ) ^ k), contMDiff_clm_pow_coe_circle L k⟩

@[simp]
theorem circleFourierMode_apply (L : ℂ →L[ℝ] ℝ) (k : ℕ) (z : Circle) :
    circleFourierMode L k z = L ((z : ℂ) ^ k) :=
  (rfl)

/-- **The Fourier mode `L (z ^ k)` is an eigenfunction of the Laplacian of the circle**, with
eigenvalue `-k²`: `Δ L (z ^ k) = -k² L (z ^ k)`. -/
theorem circleFourierMode_mem_eigenspace (L : ℂ →L[ℝ] ℝ) (k : ℕ) :
    circleFourierMode L k ∈
      End.eigenspace (smoothLaplaceBeltrami (𝓡 1) Circle) (-(k ^ 2 : ℝ)) :=
  mem_eigenspace_smoothLaplaceBeltrami_iff.2 fun z ↦ by
    rw [circleFourierMode_apply, neg_mul]
    exact (laplaceBeltrami_clm_pow_coe_circle L k z).trans (neg_mul _ _)

/-- The Fourier mode `L (z ^ k)` is a weak `k²`-eigenfunction of the nonnegative Laplacian
`Δ⁺ = -Δ` in `H¹` of the circle. -/
theorem ofSmooth_circleFourierMode_mem_weakEigenspace (L : ℂ →L[ℝ] ℝ) (k : ℕ) :
    SobolevH1.ofSmooth (circleFourierMode L k) ∈ SobolevH1.weakEigenspace (𝓡 1) Circle (k ^ 2) :=
  SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
    (End.mem_eigenspace_iff.1 (circleFourierMode_mem_eigenspace L k))

/-- **The energy-form eigenvalue of a Fourier mode is `k²`.** The Dirichlet energy
`∫ |∂ₓ L (z ^ k)|²` of the mode `L (z ^ k)` is `k²` times its squared `L²` norm. -/
theorem dirichletForm_ofSmooth_circleFourierMode_self (L : ℂ →L[ℝ] ℝ) (k : ℕ) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (circleFourierMode L k))
        (SobolevH1.ofSmooth (circleFourierMode L k)) =
      (k ^ 2 : ℝ) * ‖SobolevH1.toLp (SobolevH1.ofSmooth (circleFourierMode L k))‖ ^ 2 := by
  rw [SobolevH1.mem_weakEigenspace_iff.1 (ofSmooth_circleFourierMode_mem_weakEigenspace L k),
    real_inner_self_eq_norm_sq]

/-- **The operator eigenvalue of a Fourier mode is `k²`.** The class of `L (z ^ k)` in `L²` of the
circle lies in the eigenspace `ker (Δ⁺ - k²)` of the self-adjoint Laplacian. -/
theorem toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian (L : ℂ →L[ℝ] ℝ) (k : ℕ) :
    SobolevH1.toLp (SobolevH1.ofSmooth (circleFourierMode L k)) ∈
      ((SobolevH1.negLaplacian (𝓡 1) Circle).subScalar (k ^ 2 : ℝ)).ker := by
  rw [SobolevH1.ker_subScalar_negLaplacian]
  exact Submodule.mem_map_of_mem (ofSmooth_circleFourierMode_mem_weakEigenspace L k)

/-- **`k²` is an eigenvalue of the Laplacian of the circle** for every `k : ℕ`: it lies in the
spectrum of the self-adjoint Laplacian `Δ⁺`, with eigenfunction `cos (kx)`, the real part of
`z ^ k`. -/
theorem sq_mem_spectrum_negLaplacian_circle (k : ℕ) :
    (k ^ 2 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum := by
  refine SobolevH1.mem_spectrum_negLaplacian_iff.2 <| (Submodule.ne_bot_iff _).2
    ⟨_, ofSmooth_circleFourierMode_mem_weakEigenspace Complex.reCLM k, fun h ↦ ?_⟩
  -- The mode `cos (kx)` takes the value `1` at `z = 1`.
  have h1 := congrArg (· 1) (SobolevH1.ofSmooth_eq_zero_iff.1 h)
  simp at h1

/-! ### Invariant Fourier modes on the cyclic quotients of the circle -/

namespace CircleQuotient

variable (d : ℕ) [NeZero d]

/-- The Fourier mode `L (z ^ (d j))` takes the same value at two points of the circle with the same
image in the quotient by the rotations by `d`-th roots of unity. -/
private theorem factorsThrough_clm_pow_mul_coe (L : ℂ →L[ℝ] ℝ) (j : ℕ) :
    FactorsThrough (fun z : Circle ↦ L ((z : ℂ) ^ (d * j))) (mk d) := by
  intro z w hzw
  obtain ⟨a, rfl⟩ := (mk_eq_mk_iff d).1 hzw
  have h := (forall_coe_smul_zpow_eq_iff d (d * j : ℕ)).2 (by push_cast; exact dvd_mul_right _ _)
    a w
  simp only [zpow_natCast] at h
  simp only [h]

/-- The function on the quotient whose pullback to the circle is the Fourier mode `L (z ^ (d j))`
exists, is unique, and is smooth. -/
private theorem existsUnique_contMDiff_comp_mk_eq (L : ℂ →L[ℝ] ℝ) (j : ℕ) :
    ∃! u : CircleQuotient d → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ u ∧
      u ∘ mk d = fun z : Circle ↦ L ((z : ℂ) ^ (d * j)) :=
  (isLocalDiffeomorph_mk d).existsUnique_contMDiff_comp_eq (mk_surjective d) le_rfl
    (contMDiff_clm_pow_coe_circle L (d * j)) (factorsThrough_clm_pow_mul_coe d L j)

/-- The **descended Fourier mode** of frequency `d j`: the smooth function on the quotient of the
circle by the rotations by `d`-th roots of unity whose pullback to the circle is the Fourier mode
`z ↦ L (z ^ (d j))` (`TauCeti.CircleQuotient.fourierMode_mk`). -/
def fourierMode (L : ℂ →L[ℝ] ℝ) (j : ℕ) : C^∞⟮𝓡 1, CircleQuotient d; ℝ⟯ :=
  ⟨(existsUnique_contMDiff_comp_mk_eq d L j).exists.choose,
    (existsUnique_contMDiff_comp_mk_eq d L j).exists.choose_spec.1⟩

/-- The descended Fourier mode pulls back to the Fourier mode `L (z ^ (d j))` on the circle. -/
@[simp]
theorem fourierMode_mk (L : ℂ →L[ℝ] ℝ) (j : ℕ) (z : Circle) :
    fourierMode d L j (mk d z) = L ((z : ℂ) ^ (d * j)) :=
  congrFun (existsUnique_contMDiff_comp_mk_eq d L j).exists.choose_spec.2 z

/-- **The descended Fourier mode is an eigenfunction of the Laplacian of the quotient**, with the
eigenvalue `-(d j)²` of the mode `L (z ^ (d j))` on the circle: the projection is a local Riemannian
isometry, so it carries the Laplacian of the quotient to the Laplacian of the circle. -/
theorem fourierMode_mem_eigenspace (L : ℂ →L[ℝ] ℝ) (j : ℕ) :
    fourierMode d L j ∈
      End.eigenspace (smoothLaplaceBeltrami (𝓡 1) (CircleQuotient d)) (-((d * j : ℕ) ^ 2 : ℝ)) := by
  refine mem_eigenspace_smoothLaplaceBeltrami_iff.2 fun y ↦ ?_
  obtain ⟨z, rfl⟩ := mk_surjective d y
  have hcomp : ⇑(fourierMode d L j) ∘ mk d = circleFourierMode L (d * j) :=
    funext (fourierMode_mk d L j)
  rw [← (isLocalRiemannianIsometry_mk d).laplaceBeltrami_comp
      ((fourierMode d L j).contMDiff.contMDiffAt.of_le (by simp)), hcomp, fourierMode_mk,
    ← circleFourierMode_apply, ← smoothLaplaceBeltrami_apply]
  exact congrFun (congrArg DFunLike.coe
    (End.mem_eigenspace_iff.1 (circleFourierMode_mem_eigenspace L (d * j)))) z

/-- The descended Fourier mode of frequency `d j` is a weak `(d j)²`-eigenfunction of the
nonnegative Laplacian `Δ⁺` in `H¹` of the quotient, with the eigenvalue of the mode upstairs
(`TauCeti.ofSmooth_circleFourierMode_mem_weakEigenspace`). -/
theorem ofSmooth_fourierMode_mem_weakEigenspace (L : ℂ →L[ℝ] ℝ) (j : ℕ) :
    SobolevH1.ofSmooth (fourierMode d L j) ∈
      SobolevH1.weakEigenspace (𝓡 1) (CircleQuotient d) ((d * j : ℕ) ^ 2) :=
  SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
    (End.mem_eigenspace_iff.1 (fourierMode_mem_eigenspace d L j))

/-- **`d² j²` is an eigenvalue of the Laplacian of the quotient** of the circle by the rotations by
`d`-th roots of unity, for every `j : ℕ`: it lies in the spectrum of the self-adjoint Laplacian
`Δ⁺`, with eigenfunction the descended mode `cos (d j x)`. -/
theorem sq_mem_spectrum_negLaplacian (j : ℕ) :
    ((d * j : ℕ) ^ 2 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) (CircleQuotient d)).spectrum := by
  refine SobolevH1.mem_spectrum_negLaplacian_iff.2 <| (Submodule.ne_bot_iff _).2
    ⟨_, ofSmooth_fourierMode_mem_weakEigenspace d Complex.reCLM j, fun h ↦ ?_⟩
  -- The descended mode takes the value `1` at the image of `z = 1`.
  have h1 := congrArg (· (mk d 1)) (SobolevH1.ofSmooth_eq_zero_iff.1 h)
  simp at h1

end CircleQuotient

end TauCeti
