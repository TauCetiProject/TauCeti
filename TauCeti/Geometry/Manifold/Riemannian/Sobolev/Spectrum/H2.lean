/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Spectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Complex.RealForm
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.RCLike

/-!
# The spectrum and eigenspaces of the `H²` realization of the Laplacian

Let `M` be a closed manifold modelled on `ℝⁿ`, `n ≠ 0`, with a smooth Riemannian metric and its
Riemannian volume. The nonnegative Laplacian `-Δ` has two self-adjoint realizations, the operator
`Δ⁺` of the Dirichlet form on real `L²(M)` (`TauCeti.Manifold.SobolevH1.negLaplacian`) and the
realization `Δ_{H²}` of the complexified operator `-Δ` on complex `L²(M)` with domain the Sobolev
space `H²(M)` of a chart partition (`TauCeti.chartSobolevRealization`). The second is the
complexification of the first
(`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`).
This file transfers the description of the spectrum and eigenspaces of `Δ⁺` to `Δ_{H²}`:

* **Eigenspaces.** For real `μ`, a complex function `u` satisfies `Δ_{H²} u = μ u` exactly when
  its real and imaginary parts satisfy `Δ⁺ f = μ f`
  (`TauCeti.Manifold.SobolevH1.mem_ker_subScalar_chartSobolevRealization_iff`). So the
  eigenspace `ker (Δ_{H²} - μ)` is the complexification `ℂ ⊗[ℝ] ker (Δ⁺ - μ)` of the real one, the
  tensor `c ⊗ f` going to `c f`
  (`TauCeti.Manifold.SobolevH1.kerSubScalarBaseChangeEquiv`). Since `Δ_{H²}` is self-adjoint
  (`TauCeti.isSelfAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami`),
  it has no eigenvalues off the real line
  (`TauCeti.Manifold.SobolevH1.ker_subScalar_chartSobolevRealization_eq_bot_of_im_ne_zero`).
* **Spectrum.** The spectrum of `Δ_{H²}` is the spectrum of `Δ⁺`, read in `ℂ`
  (`TauCeti.Manifold.SobolevH1.spectrum_chartSobolevRealization_neg_smoothLaplaceBeltrami`): both
  consist of eigenvalues (`TauCeti.mem_spectrum_chartSobolevRealization_iff`,
  `TauCeti.Manifold.SobolevH1.mem_spectrum_negLaplacian_iff_ker_subScalar_ne_bot`), and the two
  operators have the same real eigenvalues.

So spectral statements proved for `Δ⁺`, such as Sunada's theorem, hold for `Δ_{H²}`.

## Main results

* `TauCeti.Manifold.SobolevH1.mem_ker_subScalar_chartSobolevRealization_iff`: for a real
  eigenvalue `μ`, its `μ`-eigenfunctions are the complex functions whose real and imaginary parts
  are `μ`-eigenfunctions of `Δ⁺`.
* `TauCeti.Manifold.SobolevH1.kerSubScalarBaseChangeEquiv`: its `μ`-eigenspace is the
  complexification of that of `Δ⁺`, with inverse
  `TauCeti.Manifold.SobolevH1.kerSubScalarBaseChangeEquiv_symm_apply`.
* `TauCeti.Manifold.SobolevH1.ker_subScalar_chartSobolevRealization_eq_bot_of_im_ne_zero`: it
  has only real eigenvalues.
* `TauCeti.Manifold.SobolevH1.spectrum_chartSobolevRealization_neg_smoothLaplaceBeltrami`: its
  spectrum is that of `Δ⁺`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
* T. Kato, *Perturbation Theory for Linear Operators*, Theorem III.6.29 (operators with compact
  resolvent have discrete spectrum).
-/

public section

open Bundle MeasureTheory TensorProduct
open scoped ContDiff Manifold Distributions

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

attribute [local instance] instIsContinuousRiemannianBundleOfContMDiffInfty

/-- **The eigenfunctions of the `H²` realization of the Laplacian**, for a real eigenvalue `μ`: a
complex `L²` function `u` satisfies `Δ_{H²} u = μ u` exactly when its real and imaginary parts lie
in the eigenspace `ker (Δ⁺ - μ)` of the operator of the Dirichlet form. -/
theorem mem_ker_subScalar_chartSobolevRealization_iff (μ : ℝ)
    {u : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    u ∈ ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar (μ : ℂ)).ker ↔
      (RCLike.reCLM (K := ℂ)).compLp u ∈
          ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker ∧
        (RCLike.imCLM (K := ℂ)).compLp u ∈
          ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker := by
  rw [LinearPMap.mem_ker_subScalar_iff_mem_graph,
    mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp hc ψ hψ,
    Lp.reCLM_compLp_smul, Lp.imCLM_compLp_smul, LinearPMap.mem_ker_subScalar_iff_mem_graph,
    LinearPMap.mem_ker_subScalar_iff_mem_graph]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, sub_zero, add_zero]

/-- A cast real function is an eigenfunction of the `H²` realization of the Laplacian, for a real
eigenvalue `μ`, exactly when it is an eigenfunction of `Δ⁺`. -/
theorem ofRealCLM_compLp_mem_ker_subScalar_chartSobolevRealization_iff (μ : ℝ)
    {f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    (RCLike.ofRealCLM (K := ℂ)).compLp f ∈
        ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).subScalar (μ : ℂ)).ker ↔
      f ∈ ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker := by
  rw [mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ]
  simp

/-- The cast of the eigenspace `ker (Δ⁺ - μ)` into the eigenspace `ker (Δ_{H²} - μ)`, as a real
linear map. -/
private def ofRealKerSubScalar (μ : ℝ) :
    ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker →ₗ[ℝ]
      ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar (μ : ℂ)).ker where
  toFun f := ⟨(RCLike.ofRealCLM (K := ℂ)).compLp f.val,
    (ofRealCLM_compLp_mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).2 f.property⟩
  map_add' f g := Subtype.ext (map_add ((RCLike.ofRealCLM (K := ℂ)).compLpₗ 2 _) f.val g.val)
  map_smul' r f := Subtype.ext (map_smul ((RCLike.ofRealCLM (K := ℂ)).compLpₗ 2 _) r f.val)

@[simp]
private theorem coe_ofRealKerSubScalar_apply (μ : ℝ)
    (f : ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker) :
    (ofRealKerSubScalar hc ψ hψ μ f : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) =
      (RCLike.ofRealCLM (K := ℂ)).compLp
        (f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) :=
  rfl

/-- An eigenfunction `u` of the `H²` realization of the Laplacian is the cast of its real part plus
`i` times the cast of its imaginary part. -/
private theorem ofRealKerSubScalar_re_add_I_smul_ofRealKerSubScalar_im (μ : ℝ)
    (u : ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar (μ : ℂ)).ker) :
    ofRealKerSubScalar hc ψ hψ μ ⟨(RCLike.reCLM (K := ℂ)).compLp u.val,
        ((mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).1 u.property).1⟩ +
      Complex.I • ofRealKerSubScalar hc ψ hψ μ ⟨(RCLike.imCLM (K := ℂ)).compLp u.val,
        ((mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).1 u.property).2⟩ = u :=
  Subtype.ext <| by
    simpa using Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM u.val

/-- The cast of the eigenspace `ker (Δ⁺ - μ)` into the eigenspace `ker (Δ_{H²} - μ)` is a
complexification: every eigenfunction is uniquely `f + i g` for real eigenfunctions `f` and
`g`, namely its real and imaginary parts. -/
private theorem isBaseChange_ofRealKerSubScalar (μ : ℝ) :
    IsBaseChange ℂ (ofRealKerSubScalar hc ψ hψ μ) :=
  (LinearMap.isBaseChange_complex_iff _).2 fun u ↦
    ⟨(_, _), ofRealKerSubScalar_re_add_I_smul_ofRealKerSubScalar_im hc ψ hψ μ u, fun p hp ↦ by
      subst hp
      have hadd (L : ℂ →L[ℝ] ℝ) (f g : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) :
          L.compLp (f + g) = L.compLp f + L.compLp g :=
        map_add (L.compLpₗ 2 _) f g
      exact Prod.ext (Subtype.ext (by simp [hadd, Lp.reCLM_compLp_smul]))
        (Subtype.ext (by simp [hadd, Lp.imCLM_compLp_smul]))⟩

/-- **The eigenspaces of the `H²` realization of the Laplacian are complexifications.** For real
`μ`, the eigenspace `ker (Δ_{H²} - μ)` of the realization of the complexified operator `-Δ` with
domain `H²(M)` is the complexification `ℂ ⊗[ℝ] ker (Δ⁺ - μ)` of the eigenspace of the operator of
the Dirichlet form, the tensor `c ⊗ f` going to `c f`. -/
def kerSubScalarBaseChangeEquiv (μ : ℝ) :
    ℂ ⊗[ℝ] ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker ≃ₗ[ℂ]
      ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar (μ : ℂ)).ker :=
  (isBaseChange_ofRealKerSubScalar hc ψ hψ μ).equiv

/-- The equivalence `TauCeti.Manifold.SobolevH1.kerSubScalarBaseChangeEquiv` sends `a ⊗ f` to the
cast of `f` multiplied by `a`. -/
@[simp]
theorem coe_kerSubScalarBaseChangeEquiv_tmul (μ : ℝ) (a : ℂ)
    (f : ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker) :
    (kerSubScalarBaseChangeEquiv hc ψ hψ μ (a ⊗ₜ f) :
        Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) =
      a • (RCLike.ofRealCLM (K := ℂ)).compLp
        (f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) := by
  simp [kerSubScalarBaseChangeEquiv, IsBaseChange.equiv_tmul]

/-- The inverse of the equivalence `TauCeti.Manifold.SobolevH1.kerSubScalarBaseChangeEquiv` sends
`u` to `1 ⊗ Re u + i ⊗ Im u`. -/
@[simp]
theorem kerSubScalarBaseChangeEquiv_symm_apply (μ : ℝ)
    (u : ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar (μ : ℂ)).ker) :
    (kerSubScalarBaseChangeEquiv hc ψ hψ μ).symm u =
      (1 : ℂ) ⊗ₜ[ℝ] (⟨(RCLike.reCLM (K := ℂ)).compLp u.val,
          ((mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).1 u.property).1⟩ :
            ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker) +
        Complex.I ⊗ₜ[ℝ] (⟨(RCLike.imCLM (K := ℂ)).compLp u.val,
          ((mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).1 u.property).2⟩ :
            ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker) := by
  rw [LinearEquiv.symm_apply_eq, map_add, kerSubScalarBaseChangeEquiv, IsBaseChange.equiv_tmul,
    IsBaseChange.equiv_tmul, one_smul]
  exact (ofRealKerSubScalar_re_add_I_smul_ofRealKerSubScalar_im hc ψ hψ μ u).symm

/-- For real `μ`, the eigenspace `ker (Δ_{H²} - μ)` of the `H²` realization of the Laplacian is
nonzero exactly when the eigenspace `ker (Δ⁺ - μ)` of the operator of the Dirichlet form is. -/
theorem ker_subScalar_chartSobolevRealization_ne_bot_iff (μ : ℝ) :
    ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar (μ : ℂ)).ker ≠ ⊥ ↔
      ((negLaplacian 𝓘(ℝ, CoordinateSpace n) M).subScalar μ).ker ≠ ⊥ := by
  simp only [Submodule.ne_bot_iff]
  refine ⟨fun ⟨u, hu, hu₀⟩ ↦ ?_, fun ⟨f, hf, hf₀⟩ ↦ ⟨_,
    (ofRealCLM_compLp_mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).2 hf, fun h ↦
      hf₀ (by simpa using congrArg norm h)⟩⟩
  -- If the real and imaginary parts of `u` both vanish, so does `u`.
  obtain ⟨hre, him⟩ := (mem_ker_subScalar_chartSobolevRealization_iff hc ψ hψ μ).1 hu
  by_contra! h
  refine hu₀ ?_
  have h₀ : (RCLike.ofRealCLM (K := ℂ)).compLp
      (0 : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) = 0 :=
    ((RCLike.ofRealCLM (K := ℂ)).compLpₗ 2 _).map_zero
  rw [← Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM u, h _ hre, h _ him, h₀,
    smul_zero, add_zero]

/-- **The `H²` realization of the Laplacian has only real eigenvalues.** -/
theorem ker_subScalar_chartSobolevRealization_eq_bot_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).subScalar z).ker = ⊥ := by
  have hsa := isSelfAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami hc ψ hψ
  by_contra h
  exact hz (hsa.spectrum_subset_im_eq_zero
    ((mem_spectrum_chartSobolevRealization_iff _ hc ψ hψ _ two_pos ⟨_, hsa.I_mem_resolventSet⟩).2
      h))

/-- **The spectrum of the `H²` realization of the Laplacian** is the spectrum of `Δ⁺`, the operator
of the Dirichlet form, read in `ℂ`. -/
theorem spectrum_chartSobolevRealization_neg_smoothLaplaceBeltrami :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).spectrum =
      ((↑) : ℝ → ℂ) '' (negLaplacian 𝓘(ℝ, CoordinateSpace n) M).spectrum := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsa := isSelfAdjoint_chartSobolevRealization_neg_smoothLaplaceBeltrami hc ψ hψ
  ext z
  rw [mem_spectrum_chartSobolevRealization_iff _ hc ψ hψ _ two_pos ⟨_, hsa.I_mem_resolventSet⟩]
  constructor
  · intro hz
    have him : z.im = 0 := by
      by_contra h
      exact hz (ker_subScalar_chartSobolevRealization_eq_bot_of_im_ne_zero hc ψ hψ h)
    obtain ⟨μ, rfl⟩ : ∃ μ : ℝ, (μ : ℂ) = z := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
    exact ⟨μ, mem_spectrum_negLaplacian_iff_ker_subScalar_ne_bot.2
      ((ker_subScalar_chartSobolevRealization_ne_bot_iff hc ψ hψ μ).1 hz), rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact (ker_subScalar_chartSobolevRealization_ne_bot_iff hc ψ hψ μ).2
      (mem_spectrum_negLaplacian_iff_ker_subScalar_ne_bot.1 hμ)

end TauCeti.Manifold.SobolevH1
