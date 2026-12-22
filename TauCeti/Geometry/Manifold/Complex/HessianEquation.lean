/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair
public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral

/-!
# Admissible potentials and the complex Hessian equation

A twice continuously differentiable potential is admissible when the eigenvalues of the
perturbed background form, relative to the Hermitian metric, lie in the prescribed cone
pointwise. A normalized solution has positive constant, solves the equation pointwise, and
attains maximum zero. The normalization of the right-hand side is a separate integral condition.

## Main declarations

* `TauCeti.IsAdmissiblePotential`: regularity and pointwise admissibility of the potential.
* `TauCeti.IsNormalizedSolution`: normalized solutions of the complex Hessian-type equation.
* `TauCeti.IsNormalizedHessianDensity`: the volume normalization of the prescribed density.

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1).
  Equations (1.1) and (1.7)
  give the admissibility condition and both normalizations, with a positive constant when
  the perturbed background varies.
* B. Guo and D. H. Phong, *On L∞ estimates for fully non-linear partial differential equations*,
  Ann. of Math. 200 (2024), [arXiv:2204.12549v3](https://arxiv.org/abs/2204.12549v3).
  Equation (1.3) and Theorem 1
  use the relative Hermitian spectrum and normalize the supremum of the potential to zero.
-/

public section

noncomputable section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

variable {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2}
  {Γ : Set (Fin (finrank ℂ E) → ℝ)} {f : (Fin (finrank ℂ E) → ℝ) → ℝ}
  {φ F : X → ℝ} {c : ℝ}

/-- A `C²` potential is admissible if all the perturbed relative spectra lie in `Γ`. -/
structure IsAdmissiblePotential (κ : SmoothTwoForm 𝓘(ℝ, E) X) (χ : RoughForm 𝓘(ℝ, E) X ℝ 2)
    (Γ : Set (Fin (finrank ℂ E) → ℝ)) (φ : X → ℝ) : Prop where
  /-- The potential is twice continuously differentiable. -/
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ
  /-- The relative spectrum lies in the prescribed cone at every point. -/
  mem_cone (x : X) : relEigenvalueFunction E κ χ φ x ∈ Γ

/-- A normalized solution of the complex Hessian-type equation has positive constant `c`,
continuous right-hand side data `F`, an admissible potential, and maximum potential zero. -/
structure IsNormalizedSolution (κ : SmoothTwoForm 𝓘(ℝ, E) X) (χ : RoughForm 𝓘(ℝ, E) X ℝ 2)
    (Γ : Set (Fin (finrank ℂ E) → ℝ)) (f : (Fin (finrank ℂ E) → ℝ) → ℝ)
    (F : X → ℝ) (c : ℝ) (φ : X → ℝ) : Prop where
  /-- The equation constant is strictly positive. -/
  constant_pos : 0 < c
  /-- The prescribed exponent on the right-hand side is continuous. -/
  continuous_rhs : Continuous F
  /-- The potential is admissible for the background and cone. -/
  admissible : IsAdmissiblePotential κ χ Γ φ
  /-- The equation holds pointwise with eigenvalues relative to the metric `κ`. -/
  equation (x : X) : f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x)
  /-- The potential is nonpositive. -/
  nonpos (x : X) : φ x ≤ 0
  /-- The maximum zero is attained. -/
  exists_eq_zero : ∃ x, φ x = 0

/-- Admissibility is invariant under adding a constant to the potential. -/
theorem IsAdmissiblePotential.add_const (hφ : IsAdmissiblePotential κ χ Γ φ) (a : ℝ) :
    IsAdmissiblePotential κ χ Γ (φ + fun _ ↦ a) := by
  refine ⟨hφ.contMDiff.add contMDiff_const, fun x ↦ ?_⟩
  have hform : ddbarHermitianForm E χ (φ + fun _ ↦ a) x = ddbarHermitianForm E χ φ x := by
    ext u v
    rw [ddbarHermitianForm_add hφ.contMDiff.contMDiffAt contMDiff_const.contMDiffAt]
    simp
  rw [relEigenvalueFunction_def, hform, ← relEigenvalueFunction_def]
  exact hφ.mem_cone x

/-- An admissible potential satisfies `Δ_κ φ > -tr_κ χ` at each point where the background
has type (1,1). -/
theorem IsAdmissiblePotential.neg_trace_lt_complexLaplacian
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hΓ : IsAdmissibleCone Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (x : X) (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v]) :
    -(∑ j, relEigenvalueFunction E κ χ 0 x j) < complexLaplacian E κ φ x := by
  have hspec := hκ.isRelEigenvalueVector_relEigenvalueFunction hχ hφ.contMDiff.contMDiffAt
  rw [isRelEigenvalueVector_def] at hspec
  obtain ⟨b, hb⟩ := hspec
  have horth (i j : Fin (finrank ℂ E)) := (hb i j).1
  have hsum := hΓ.sum_pos (hφ.mem_cone x)
  rw [hκ.sum_relEigenvalueFunction_eq_sum_re hχ hφ.contMDiff.contMDiffAt b horth] at hsum
  rw [hκ.sum_relEigenvalueFunction_eq_sum_re (φ := 0) hχ
    contMDiff_const.contMDiffAt b horth,
    hκ.complexLaplacian_eq_two_mul_sum hφ.contMDiff.contMDiffAt b horth]
  simp only [ddbarHermitianForm_zero]
  have htrace : (∑ j, (ddbarHermitianForm E χ φ x (b j) (b j)).re) =
      (∑ j, (twoFormHermitianForm E χ x (b j) (b j)).re) +
        2 * ∑ j, (manifoldLeviForm E φ x (b j) (b j)).re := by
    simp [ddbarHermitianForm_def, Complex.mul_re, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- For a Hermitian metric and a background of type (1,1), the sorted-spectrum definition agrees
with the equation expressed using any eigenvalue representative at each point. -/
theorem isNormalizedSolution_iff_exists_isRelEigenvalueVector (h : IsAdmissiblePair Γ f)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) :
    IsNormalizedSolution κ χ Γ f F c φ ↔
      0 < c ∧ Continuous F ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        (∀ x, ∃ μ, IsRelEigenvalueVector (twoFormHermitianForm E κ.val x)
          (ddbarHermitianForm E χ φ x) μ ∧ μ ∈ Γ ∧ f μ = c * Real.exp (F x)) ∧
        (∀ x, φ x ≤ 0) ∧ ∃ x, φ x = 0 := by
  constructor
  · intro hs
    refine ⟨hs.constant_pos, hs.continuous_rhs, hs.admissible.contMDiff,
      fun x ↦ ⟨_, ?_, hs.admissible.mem_cone x, hs.equation x⟩, hs.nonpos, hs.exists_eq_zero⟩
    exact hκ.isRelEigenvalueVector_relEigenvalueFunction (hχ x)
      hs.admissible.contMDiff.contMDiffAt
  · rintro ⟨hc, hF, hφ, hpoint, hnonpos, hzero⟩
    have hsorted (x : X) :
        relEigenvalueFunction E κ χ φ x ∈ Γ ∧
          f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x) := by
      obtain ⟨μ, hμ, hμΓ, hμeq⟩ := hpoint x
      let σ := Tuple.sortDesc μ
      rw [hκ.relEigenvalueFunction_eq_of_isRelEigenvalueVector (hχ x) (hμ.comp_perm σ)
        (Tuple.antitone_sortDesc μ)]
      exact ⟨h.isAdmissibleCone.comp_perm_mem σ hμΓ, (h.apply_comp_perm σ hμΓ).trans hμeq⟩
    exact ⟨hc, hF, ⟨hφ, fun x ↦ (hsorted x).1⟩, fun x ↦ (hsorted x).2, hnonpos, hzero⟩

/-- For `χ = κ` and constant `F = a`, zero potential solves the equation with
`c = f(1, …, 1) · exp(-a)`. -/
theorem IsAdmissiblePair.isNormalizedSolution_self_const [Nonempty X] (h : IsAdmissiblePair Γ f)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (a : ℝ) :
    IsNormalizedSolution κ κ.val Γ f (fun _ ↦ a) (f 1 * Real.exp (-a)) 0 := by
  have hone : (1 : Fin (finrank ℂ E) → ℝ) ∈ Γ :=
    h.isAdmissibleCone.mem_of_forall_pos fun _ ↦ one_pos
  refine ⟨mul_pos (h.pos_of_forall_pos fun _ ↦ one_pos) (Real.exp_pos _), continuous_const,
    ⟨contMDiff_const, fun x ↦ ?_⟩, fun x ↦ ?_, fun _ ↦ le_rfl, ⟨Classical.arbitrary X, rfl⟩⟩
  · rwa [hκ.relEigenvalueFunction_self]
  · rw [hκ.relEigenvalueFunction_self]
    simp [mul_assoc, ← Real.exp_add]

section Integral

variable [FiniteDimensional ℂ E]

/-- The right-hand side exponent is normalized if `exp(n F)` integrates to the background
volume against `κ^n`. This is distinct from the maximum normalization of the potential. -/
def IsNormalizedHessianDensity (κ : SmoothTwoForm 𝓘(ℝ, E) X) (F : X → ℝ) : Prop :=
  formPowIntegral κ (fun x ↦ Real.exp ((finrank ℂ E : ℝ) * F x)) = formPowIntegral κ 1

/-- Normalization of the right-hand side is the equality of the weighted integral and
the background volume. -/
theorem isNormalizedHessianDensity_iff (κ : SmoothTwoForm 𝓘(ℝ, E) X) (F : X → ℝ) :
    IsNormalizedHessianDensity κ F ↔
      formPowIntegral κ (fun x ↦ Real.exp ((finrank ℂ E : ℝ) * F x)) = formPowIntegral κ 1 := by
  rfl

/-- The constant zero exponent has normalized density. -/
@[simp]
theorem isNormalizedHessianDensity_zero (κ : SmoothTwoForm 𝓘(ℝ, E) X) :
    IsNormalizedHessianDensity κ 0 := by
  simp [isNormalizedHessianDensity_iff, Pi.one_def]

/-- Integrating the `n`-th power of the equation extracts `c^n` as a constant factor. -/
theorem IsNormalizedSolution.formPowIntegral_eq (hs : IsNormalizedSolution κ χ Γ f F c φ) :
    formPowIntegral κ (fun x ↦ f (relEigenvalueFunction E κ χ φ x) ^ finrank ℂ E) =
      c ^ finrank ℂ E * formPowIntegral κ (fun x ↦ Real.exp ((finrank ℂ E : ℝ) * F x)) := by
  rw [← formPowIntegral_const_mul]
  congr 1
  funext x
  rw [hs.equation, mul_pow, Real.exp_natCast_mul]

/-- With normalized right-hand side and nonzero volume, `c^n` is the volume average of
`f(λ)^n`. -/
theorem IsNormalizedSolution.pow_constant_eq (hs : IsNormalizedSolution κ χ Γ f F c φ)
    (hF : IsNormalizedHessianDensity κ F) (hV : formPowIntegral κ 1 ≠ 0) :
    c ^ finrank ℂ E = (formPowIntegral κ 1)⁻¹ *
      formPowIntegral κ (fun x ↦ f (relEigenvalueFunction E κ χ φ x) ^ finrank ℂ E) := by
  rw [hs.formPowIntegral_eq, (isNormalizedHessianDensity_iff κ F).1 hF]
  field_simp

/-- On a compact complex manifold, a taming form gives positive volume in the constant formula
for an admissible solution. Its maximum is attained and the admissible cone forces positive
complex dimension. -/
theorem IsNormalizedSolution.pow_constant_eq_of_tames [CompactSpace X]
    (hs : IsNormalizedSolution κ χ Γ f F c φ) (hΓ : IsAdmissibleCone Γ)
    (hκ : κ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hF : IsNormalizedHessianDensity κ F) :
    c ^ finrank ℂ E = (formPowIntegral κ 1)⁻¹ *
      formPowIntegral κ (fun x ↦ f (relEigenvalueFunction E κ χ φ x) ^ finrank ℂ E) := by
  obtain ⟨x, _⟩ := hs.exists_eq_zero
  have : Nonempty X := ⟨x⟩
  obtain ⟨j⟩ := hΓ.nonempty
  have : NeZero (finrank ℂ E) := ⟨fun hn ↦ Fin.elim0 (Fin.cast hn j)⟩
  exact hs.pow_constant_eq hF hκ.formPowIntegral_one_pos.ne'

end Integral

end TauCeti
