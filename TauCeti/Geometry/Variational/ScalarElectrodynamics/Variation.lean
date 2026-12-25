/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.ScalarElectrodynamics.Matter
public import TauCeti.Geometry.Variational.ScalarElectrodynamics.Maxwell
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Euler expressions for scalar electrodynamics

Take the first variation of the full density with respect to the real connection and the
complex field. The scalar coefficient is the one paired with `δ(conj φ)`, so its conjugate is
paired with `δφ`. The Green formula retains the boundary current. The real potential may
depend explicitly on position and on the squared modulus of the field.
-/

public section

noncomputable section

open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

namespace TauCeti.ScalarGauge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

variable (e : ℝ) (d : ι → Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯)
  (g : ι → ℝ) (A : ι → C^∞⟮J, M; ℝ⟯) (φ : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯)
  (V : M → ℝ → ℝ) [Fintype ι]

/-- The density `-F²/4 + conj (Dᵢφ) Dⁱφ - V(x, |φ|²)` in a diagonal inverse metric. -/
def lagrangian (x : M) : ℝ :=
  maxwellDensity d g A x + (∑ i, g i * ‖covariant e (d i) (A i) φ x‖ ^ 2) - V x (‖φ x‖ ^ 2)

theorem lagrangian_apply (x : M) :
    lagrangian e d g A φ V x =
      maxwellDensity d g A x + (∑ i, g i * ‖covariant e (d i) (A i) φ x‖ ^ 2) -
        V x (‖φ x‖ ^ 2) :=
  (rfl)

/-- The real connection equation, including the charged scalar source. -/
def gaugeEuler (i : ι) : C^∞⟮J, M; ℝ⟯ :=
  (∑ j, d j (flux d g A j i)) + g i • source e (d i) (A i) φ

theorem gaugeEuler_def (i : ι) :
    gaugeEuler e d g A φ i =
      (∑ j, d j (flux d g A j i)) + g i • source e (d i) (A i) φ :=
  (rfl)

/-- The coefficient of `δ(conj φ)` in the Euler term. -/
def scalarEuler (x : M) : ℂ :=
  (∑ i, g i • -(covariant e (d i) (A i) (covariant e (d i) (A i) φ) x)) -
    deriv (V x) (‖φ x‖ ^ 2) • φ x

theorem scalarEuler_apply (x : M) :
    scalarEuler e d g A φ V x =
      (∑ i, g i • -(covariant e (d i) (A i) (covariant e (d i) (A i) φ) x)) -
        deriv (V x) (‖φ x‖ ^ 2) • φ x :=
  (rfl)

variable (b : ι → C^∞⟮J, M; ℝ⟯) (h : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯)

/-- The first variation sends the perturbation `(b,h)` to this boundary current. -/
def boundary (i : ι) : C^∞⟮J, M; ℝ⟯ :=
  g i • pairing (covariant e (d i) (A i) φ) h - ∑ j, flux d g A i j * b j

theorem boundary_def (i : ι) :
    boundary e d g A φ b h i =
      g i • pairing (covariant e (d i) (A i) φ) h - ∑ j, flux d g A i j * b j :=
  (rfl)

variable (x : M)

omit [Fintype ι] in
private theorem hasDerivAt_potential (hV : DifferentiableAt ℝ (V x) (‖φ x‖ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ V x (‖(φ + t • h) x‖ ^ 2))
      (deriv (V x) (‖φ x‖ ^ 2) * (2 * ⟪φ x, h x⟫)) 0 := by
  have hn : HasDerivAt (fun t : ℝ ↦ ‖(φ + t • h) x‖ ^ 2) (2 * ⟪φ x, h x⟫) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (h x)).const_add (φ x)).norm_sq
  exact HasDerivAt.comp 0 (by simpa using hV.hasDerivAt) hn

private theorem deriv_boundary (i : ι) :
    d i (boundary e d g A φ b h i) x =
      g i * d i (pairing (covariant e (d i) (A i) φ) h) x -
        d i (∑ j, flux d g A i j * b j) x := by
  rw [boundary_def, map_sub, Derivation.map_smul]
  simp

/-- The complete pointwise first variation for independent real and complex perturbations.
Only differentiability of the radial potential at the sampled squared modulus is needed. -/
theorem hasDerivAt_lagrangian (hV : DifferentiableAt ℝ (V x) (‖φ x‖ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ lagrangian e d g (A + t • b) (φ + t • h) V x)
      ((∑ i, gaugeEuler e d g A φ i x * b i x) + 2 * ⟪scalarEuler e d g A φ V x, h x⟫ +
        ∑ i, d i (boundary e d g A φ b h i) x) 0 := by
  have hk := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (hasDerivAt_kinetic e (d i) (A i) φ (b i) h x).const_mul (g i))
  have hm := hasDerivAt_maxwellDensity d g A b x
  convert (hm.add hk).sub (hasDerivAt_potential φ V h x hV) using 1
  · rfl
  have hA (i : ι) : gaugeEuler e d g A φ i x =
      (∑ j, d j (flux d g A j i)) x + g i * source e (d i) (A i) φ x := by
    rw [gaugeEuler_def]
    simp
  simp only [hA, scalarEuler_apply, deriv_boundary, pairing_apply, inner_sub_left, sum_inner,
    real_inner_smul_left, inner_neg_left, mul_sub, mul_add, add_mul, mul_neg,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [mul_assoc, show ∀ (i : ι) (r : ℝ), 2 * (g i * r) = g i * (2 * r)
    from fun i r ↦ mul_left_comm 2 (g i) r]
  ring

end TauCeti.ScalarGauge
