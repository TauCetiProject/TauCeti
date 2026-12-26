/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.ScalarElectrodynamics.Variation
import TauCeti.Analysis.Complex.Inner

/-!
# The Noether identity of scalar electrodynamics

The real gauge parameter pairs with minus the divergence of the vector coefficient and
with the infinitesimal phase rotation in the scalar slot. The local transpose formula
retains the exact divergence. Substituting the Euler terms makes this transpose vanish
off shell. In complex notation the result is
`-∂ᵢ E_Aⁱ - ie φ E_φ + ie (conj φ) E_(conj φ) = 0`.

The last step tracks the gauge variation of the boundary current. Adding the transpose
boundary term gives the divergence of an alternating tensor. This proves infinitesimal
invariance of the density itself.

## References

* G. Barnich, F. Brandt, M. Henneaux, *Local BRST cohomology in gauge theories*,
  Phys. Rep. 338 (2000), §§5.1.3–5.2 and §6.6, for the transpose and the gauge identity.
-/

public section

noncomputable section

open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

namespace TauCeti.ScalarGauge

open Maxwell

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

variable (e : ℝ) (d : ι → Derivation ℝ C^∞⟮J, M; ℝ⟯ C^∞⟮J, M; ℝ⟯)
  (g : ι → ℝ) (A : ι → C^∞⟮J, M; ℝ⟯) (φ : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯)
  (V : M → ℝ → ℝ) [Fintype ι]

section Transpose

variable (B : ι → C^∞⟮J, M; ℝ⟯) (u : M → ℂ)

/-- Formal transpose of `generator` in the real pairing, with `u` the coefficient of `δ(conj φ)`. -/
def generatorTranspose (x : M) : ℝ :=
  -(∑ i, d i (B i) x) + 2 * ⟪u x, -(Complex.I * e) * φ x⟫

theorem generatorTranspose_apply (x : M) :
    generatorTranspose e d φ B u x = -(∑ i, d i (B i) x) + 2 * ⟪u x, -(Complex.I * e) * φ x⟫ :=
  (rfl)

/-- The transpose Green formula for arbitrary coefficients and parameter. -/
theorem generatorTranspose_green (ε : C^∞⟮J, M; ℝ⟯) (x : M) :
    (∑ i, B i x * (generator e φ d ε).1 i x) + 2 * ⟪u x, (generator e φ d ε).2 x⟫ =
      ε x * generatorTranspose e d φ B u x + ∑ i, d i (ε * B i) x := by
  have h (i : ι) : d i (ε * B i) x = ε x * d i (B i) x + B i x * d i ε x := by
    rw [Derivation.leibniz]
    simp
  have hs : (generator e φ d ε).2 x = ε x • (-(Complex.I * e) * φ x) := by
    simp [Complex.real_smul]
    ring
  simp only [generator_fst, hs, real_inner_smul_right, generatorTranspose, h,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Complex form of the transpose with the two conjugate scalar slots explicit. -/
theorem ofReal_generatorTranspose (x : M) :
    (generatorTranspose e d φ B u x : ℂ) =
      -((∑ i, d i (B i) x : ℝ) : ℂ) - Complex.I * e * φ x * conj (u x) +
        Complex.I * e * conj (φ x) * u x := by
  apply Complex.ext <;> simp [generatorTranspose, Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

end Transpose

variable {d} (hc : ∀ i j, Commute (d i : Module.End ℝ C^∞⟮J, M; ℝ⟯) (d j))

include hc in
/-- For commuting directions, the divergence of the connection Euler expression equals the
real pairing of the scalar Euler expression with the phase rotation `-ie φ`, off shell. -/
theorem sum_deriv_gaugeEuler (x : M) :
    ∑ i, d i (gaugeEuler e d g A φ i) x =
      2 * ⟪scalarEuler e d g A φ V x, -(Complex.I * e) * φ x⟫ := by
  have hm : (∑ i, d i (∑ j, d j (raisedFieldStrength d g A j i)) x) = 0 := by
    have h := sum_deriv_sum_deriv_mul_raisedFieldStrength g A hc 1
    simpa [Finset.sum_apply] using congrArg (fun f : C^∞⟮J, M; ℝ⟯ ↦ f x) h
  have ho : ⟪φ x, -(Complex.I * e) * φ x⟫ = 0 := by
    rw [Complex.real_inner_mul_self_right]
    simp
  have h (i : ι) : d i (gaugeEuler e d g A φ i) x =
      d i (∑ j, d j (raisedFieldStrength d g A j i)) x + g i * d i (source e (d i) (A i) φ) x := by
    rw [gaugeEuler_def, map_add, Derivation.map_smul]
    simp
  simp only [h, Finset.sum_add_distrib, hm, zero_add, deriv_source, scalarEuler_apply,
    inner_sub_left, sum_inner, real_inner_smul_left, ho, mul_zero, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

include hc in
/-- The infinitesimal gauge generator transposed against the Euler expressions gives zero.
Only commutation of directions is needed algebraically. The interpretation as a derivative
of the given Lagrangian uses the radial differentiability in `hasDerivAt_lagrangian`. -/
theorem generatorTranspose_euler :
    generatorTranspose e d φ (gaugeEuler e d g A φ) (scalarEuler e d g A φ V) = 0 := by
  funext x
  rw [generatorTranspose, sum_deriv_gaugeEuler e g A φ V hc, neg_add_cancel, Pi.zero_apply]

include hc in
/-- **Noether identity for scalar electrodynamics** in the paired complex-field convention. -/
theorem noether_identity (x : M) :
    -((∑ i, d i (gaugeEuler e d g A φ i) x : ℝ) : ℂ) -
        Complex.I * e * φ x * conj (scalarEuler e d g A φ V x) +
        Complex.I * e * conj (φ x) * scalarEuler e d g A φ V x = 0 := by
  rw [← ofReal_generatorTranspose, generatorTranspose_euler e g A φ V hc]
  simp

variable (d) (ε : C^∞⟮J, M; ℝ⟯)

/-- The scalar contributions to the gauge current cancel, leaving the divergence of
`ε Fʲⁱ`. This step does not commute derivatives. -/
theorem mul_gaugeEuler_add_boundaryCurrent_generator (i : ι) :
    ε * gaugeEuler e d g A φ i +
        boundaryCurrent e d g A φ (generator e φ d ε).1 (generator e φ d ε).2 i =
      ∑ j, d j (ε * raisedFieldStrength d g A j i) := by
  rw [gaugeEuler_def, boundaryCurrent_def, pairing_covariantDeriv_generator, mul_add,
    mul_smul_comm, smul_neg]
  have h (j : ι) : d j (ε * raisedFieldStrength d g A j i) =
      ε * d j (raisedFieldStrength d g A j i) - raisedFieldStrength d g A i j * d j ε := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, raisedFieldStrength_swap d g A i j, neg_mul,
      sub_eq_add_neg]
  simp only [h, generator_fst, Finset.sum_sub_distrib, Finset.mul_sum]
  abel

variable {d}

include hc in
/-- For commuting directions and `V x` differentiable at `‖φ x‖²`, the derivative of the density
along any infinitesimal gauge transformation vanishes at `x`, without a field equation or
boundary condition. -/
theorem hasDerivAt_lagrangian_generator (x : M)
    (hV : DifferentiableAt ℝ (V x) (‖φ x‖ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ lagrangian e d g (A + t • (generator e φ d ε).1)
      (φ + t • (generator e φ d ε).2) V x) 0 0 := by
  have h := hasDerivAt_lagrangian e d g A φ V (generator e φ d ε).1
    (generator e φ d ε).2 x hV
  rw [generatorTranspose_green, generatorTranspose_euler e g A φ V hc, Pi.zero_apply, mul_zero,
    zero_add, ← Finset.sum_add_distrib] at h
  have hz (i : ι) : d i (ε * gaugeEuler e d g A φ i) x +
      d i (boundaryCurrent e d g A φ (generator e φ d ε).1 (generator e φ d ε).2 i) x =
        d i (∑ j, d j (ε * raisedFieldStrength d g A j i)) x := by
    rw [← mul_gaugeEuler_add_boundaryCurrent_generator e d g A φ ε i, map_add,
      ContMDiffMap.coe_add, Pi.add_apply]
  have hs := congrArg (fun f : C^∞⟮J, M; ℝ⟯ ↦ f x)
    (sum_deriv_sum_deriv_mul_raisedFieldStrength g A hc ε)
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply] at hs
  simp_rw [hz, hs] at h
  exact h

end TauCeti.ScalarGauge
