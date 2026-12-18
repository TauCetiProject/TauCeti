/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Neck
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Normed.Operator.Rotation.Loop
import TauCeti.Analysis.Sobolev.Cylinder.Frame
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.MorseIndex
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The index of the Floer operator between quadratic Hamiltonians at every rate

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` and the complex structure `i`. For `c ∈ ℝ` the quadratic
Hamiltonian `-(c / 2) ‖y‖²` has the Hamiltonian vector field `-c i y`, whose flow turns `F` by the
angle `-c t`. For `c ∉ 2π ℤ` its only one-periodic orbit is the constant orbit at the origin,
which is nondegenerate, of Conley–Zehnder index `-n (2 ⌊c / 2π⌋ + 1)`
(`TauCeti.orbitConleyZehnderIndex_mul_norm_sq`). This file computes the index of the linearized
Floer operator between two such orbits, at every pair of non-resonant rates `c₋, c₊ ∉ 2π ℤ`:

`ind D_u = 2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋) = CZ(c₊) - CZ(c₋)`

for any compatible Floer data cylindrical near the ends with the end Hamiltonians
`-(c± / 2) ‖y‖²` and any map `u` asymptotic to the origin at both ends
(`TauCeti.SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq`).
Equivalently, the Cauchy–Riemann operator `∂s + i ∂t - c(s)` on `W^{1,2}(ℝ × S¹, F)`, with `c`
equal to `c₋` near `-∞` and to `c₊` near `+∞`, has index `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`
(`TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator`). The index changes by `2 n` each time
one of the rates crosses a multiple of `2π`, and these are the normalizations of the index of the
Floer operator along cylinders as a difference of Conley–Zehnder indices.

The index is the constant-orbit case of the orbit Conley–Zehnder difference
(`index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_fderiv_eq_zero`, in the
namespace `TauCeti.SymplecticForm`), with the Conley–Zehnder index of the origin read off from
`TauCeti.orbitConleyZehnderIndex_mul_norm_sq`.

Separately, for every real coefficient `c`, the index of `∂s + i ∂t - c(s)` is invariant under
shifting `c` by `2π k`: reading `∂s + i ∂t - c(s)` in the loop of frames `t ↦ e^{2π i k t}`
(`TauCeti.windingRotationLoop`) gives `∂s + i ∂t - (c(s) + 2π k)`
(`TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast`, from
`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_trivializedCoeff`).

## Main results

* `TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast`: the index of
  `∂s + i ∂t - c(s)` does not change when `c` is shifted by a multiple of `2π`.
* `TauCeti.SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq`: the index of the
  linearized Floer operator between the origins of `-(c₋ / 2) ‖y‖²` and `-(c₊ / 2) ‖y‖²` is
  `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`.
* `TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator`: the index of `∂s + i ∂t - c(s)`,
  which is Fredholm (`TauCeti.CylinderSobolev.isFredholm_scalarCauchyRiemannOperator`).
* `isFredholm_and_index_floerSobolevOperator_continuationHomotopy_div_two_mul_norm_sq`, in the
  namespace `TauCeti.SymplecticForm`: along `0`, the continuation cylinder from `-(a / 2) ‖y‖²` to
  `-(b / 2) ‖y‖²` is Fredholm of index `2 n (⌊a / 2π⌋ - ⌊b / 2π⌋)`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the index of the operators `∂s + J ∂t + S` on the cylinder as
  a difference of Conley–Zehnder indices, its normalization and its catenation law.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360.
-/

public section

noncomputable section

open Real Filter Function Set MeasureTheory Module
open TauCeti.StripSobolev
open scoped ENNReal NNReal Manifold

/-! ### Rotating the frame -/

namespace TauCeti.CylinderSobolev

section Rotation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- Multiplication by `i`, as a real-linear map. -/
private abbrev complexI : F →L[ℝ] F :=
  (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap

private theorem complexI_apply (v : F) : complexI F v = Complex.I • v := by
  simp [AlmostComplexStructure.ofComplexModule_apply]

/-- The rotations commute with multiplication by `i`. -/
private theorem complexI_comp_windingRotationLoop (k : ℤ) (t : ℝ) :
    (complexI F).comp (windingRotationLoop F k t) =
      (windingRotationLoop F k t).comp (complexI F) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, complexI_apply, windingRotationLoop_apply_smul]

/-- **The coefficient of `∂s + i ∂t - c` in the rotating frame.** Writing `∂s + i ∂t - c` as
`∂s + i (∂t - S)` with `S = -c i`, the trivialization of `S` along the loop of rotations
`t ↦ e^{2π i k t}` is `-(c + 2π k) i`. -/
private theorem trivializedCoeff_windingRotationLoop (k : ℤ) (c t : ℝ) :
    trivializedCoeff (windingRotationLoop F k) (fun _ ↦ -c • complexI F) t =
      -(c + 2 * π * k) • complexI F := by
  rw [trivializedCoeff_def, ContinuousLinearMap.inverse_eq (windingRotationLoop_comp_neg k t)
    (windingRotationLoop_neg_comp k t), (hasDerivAt_windingRotationLoop k t).deriv]
  ext v
  simp only [windingRotationLoop_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sub,
    Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.lsmul_apply,
    complexI_apply, ← Complex.coe_smul, smul_smul, ← sub_smul]
  congr 1
  have hx : Complex.exp (t * (((-k : ℤ) : ℂ) * (2 * π * Complex.I))) *
      Complex.exp (t * (k * (2 * π * Complex.I))) = 1 := by
    rw [← Complex.exp_add, Int.cast_neg, neg_mul, mul_neg, neg_add_cancel, Complex.exp_zero]
  push_cast at hx ⊢
  linear_combination (-(c : ℂ) * Complex.I - k * (2 * π * Complex.I)) * hx

/-- The coefficient field of `∂s + i ∂t - c(s)`, written as `∂s + i (∂t - S)` with `S = -c i`. -/
private theorem firstOrderJetCoeff_neg_comp_neg_smul (c : ℝ) :
    firstOrderJetCoeff (complexI F) (-(complexI F).comp (-c • complexI F)) =
      firstOrderJetCoeff (complexI F) (-c • ContinuousLinearMap.id ℝ F) := by
  congr 1
  ext v
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, complexI_apply, ContinuousLinearMap.id_apply,
    ← Complex.coe_smul, smul_smul]
  rw [show Complex.I * (((-c : ℝ) : ℂ) * Complex.I) = -((-c : ℝ) : ℂ) by
    linear_combination ((-c : ℝ) : ℂ) * Complex.I_sq, neg_smul, neg_neg]

/-- The index of `∂s + i ∂t - c(s)` is invariant under shifting `c` by `2π k`, when the coefficient
field of `∂s + i ∂t - c(s)` is essentially bounded: the shifted operator is the operator read in
the loop of frames `t ↦ e^{2π i k t}`. -/
private theorem index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast_of_memLp {c : ℝ → ℝ}
    (hM : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (complexI F)
      (-c z.1 • ContinuousLinearMap.id ℝ F)) ∞ stripMeasure) (k : ℤ) :
    (scalarCauchyRiemannOperator F fun s ↦ c s + 2 * π * k).index =
      (scalarCauchyRiemannOperator F c).index := by
  rw [← funext fun z : ℝ × ℝ ↦ firstOrderJetCoeff_neg_comp_neg_smul (F := F) (c z.1)] at hM
  have h := index_jetOperator_firstOrderJetCoeff_trivializedCoeff (p := 2)
    (contDiff_windingRotationLoop F k) (periodic_windingRotationLoop F k)
    (isInvertible_windingRotationLoop k) (J := fun _ ↦ complexI F) (J₀ := fun _ ↦ complexI F)
    (complexI_comp_windingRotationLoop k) (S := fun z ↦ -c z.1 • complexI F) hM
  simp only [trivializedCoeff_windingRotationLoop, firstOrderJetCoeff_neg_comp_neg_smul] at h
  rw [scalarCauchyRiemannOperator_def, scalarCauchyRiemannOperator_def]
  exact h

/-- **The index is invariant under shifting the rate by `2π k`.** For every real coefficient `c`
and every integer `k`, the operators `∂s + i ∂t - c(s)` and `∂s + i ∂t - (c(s) + 2π k)` on
`W^{1,2}(ℝ × S¹, F)` have the same index. When `c` is essentially bounded, the second operator is
the first read in the loop of frames `t ↦ e^{2π i k t}`, which turns `i ∂t` into `i ∂t - 2π k`;
otherwise both operators are `0`. -/
theorem index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast (c : ℝ → ℝ) (k : ℤ) :
    (scalarCauchyRiemannOperator F fun s ↦ c s + 2 * π * k).index =
      (scalarCauchyRiemannOperator F c).index := by
  by_cases hM : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (complexI F)
      (-c z.1 • ContinuousLinearMap.id ℝ F)) ∞ stripMeasure
  · exact index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast_of_memLp hM k
  by_cases hM' : MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (complexI F)
      (-(c z.1 + 2 * π * k) • ContinuousLinearMap.id ℝ F)) ∞ stripMeasure
  · -- Shifting back by `-2π k` recovers `c`.
    have h := index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast_of_memLp
      (c := fun s ↦ c s + 2 * π * k) hM' (-k)
    simp only [Int.cast_neg, mul_neg, add_neg_cancel_right] at h
    exact h.symm
  · rw [scalarCauchyRiemannOperator_def, scalarCauchyRiemannOperator_def,
      jetOperator_of_not_memLp hM, jetOperator_of_not_memLp hM']

end Rotation

end TauCeti.CylinderSobolev

/-! ### The Floer operator between quadratic Hamiltonians -/

namespace TauCeti.SymplecticForm

open CylinderSobolev

section Quadratic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A rate `c ∉ 2π ℤ` has `-c ∉ 2π ℤ`. -/
private theorem neg_ne_two_mul_pi_mul {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) (k : ℤ) :
    -c ≠ 2 * π * k :=
  fun hk ↦ hc (-k) (by push_cast; linarith)

/-- The data `(i, 0, -(c(s) / 2) ‖y‖²)` of a coefficient `c` equal to `c₋` for `s ≤ -R` and to
`c₊` for `s ≥ R` are cylindrical near the ends, with the Hamiltonians `-(c± / 2) ‖y‖²`. -/
private theorem isCylindricalNearEnds_div_two_mul_norm_sq {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c)
    {cm cp R : ℝ} (hcm : ∀ s ≤ -R, c s = cm) (hcp : ∀ s, R ≤ s → c s = cp) (v : ℝ × ℝ → F) :
    Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ 0) (fun z y ↦ -c z.1 / 2 * ‖y‖ ^ 2)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ y ↦ -cm / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ -cp / 2 * ‖y‖ ^ 2) R v where
  almostComplex_eq_of_le_neg _ _ := rfl
  almostComplex_eq_of_le _ _ := rfl
  hamiltonianS_eq_zero _ _ := rfl
  hamiltonianT_eq_of_le_neg z hz := by simp only [hcm z.1 hz]
  hamiltonianT_eq_of_le z hz := by simp only [hcp z.1 hz]
  contDiffAt_almostComplex _ := contDiffAt_const
  contDiffAt_hamiltonianS _ := contDiffAt_const
  contDiffAt_hamiltonianT _ :=
    (contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun z : ℝ × ℝ ↦ -c z.1)
      (hc.comp contDiff_fst).neg).contDiffAt

/-- The constant map at the origin has vanishing slice defects for `-(c / 2) ‖y‖²`. -/
private theorem tendstoUniformlyOn_sliceDefect_const_zero (c : ℝ) (l : Filter ℝ) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -c / 2 * ‖y‖ ^ 2)
      (fun _ ↦ 0) (s, t)) 0 l (Icc 0 1) := by
  have h := sliceDefect_comp_snd_eq_zero
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (G := F) (-c / 2))
  simp only [h]
  exact tendstoUniformlyOn_const _ _ _

/-- **The index of the linearized Floer operator between quadratic Hamiltonians.** Let `F` be a
finite-dimensional complex inner product space of complex dimension `n`, with the symplectic form
`Im ⟪·, ·⟫`, and let `c₋, c₊ ∉ 2π ℤ`, so that the origin is a nondegenerate constant orbit of the
quadratic Hamiltonians `-(c± / 2) ‖y‖²`. Let the Floer data `(J, K_s, K_t)` be `C¹` (with `C²`
Hamiltonians) on the whole cylinder, compatible with `Im ⟪·, ·⟫` and cylindrical near the ends with
the Hamiltonian `-(c₋ / 2) ‖y‖²` at `-∞` and `-(c₊ / 2) ‖y‖²` at `+∞`, and let `u` be a `C¹` map
whose loops converge uniformly to the origin at both ends, with slice defects tending uniformly to
zero there. Then the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized
Floer operator has index `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`. It is Fredholm by
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem index_floerSobolevOperator_div_two_mul_norm_sq {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp (fun _ y ↦ -cm / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ -cp / 2 * ‖y‖ ^ 2) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, (imInnerSymplecticForm F).Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -cm / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atBot (Icc 0 1))
    (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -cp / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hpm (c : ℝ) : fderiv ℝ (fun y : F ↦ c / 2 * ‖y‖ ^ 2) 0 = 0 := by
    simpa using ((hasStrictFDerivAt_norm_sq (0 : F)).hasFDerivAt.const_mul (c / 2)).fderiv
  have hXm := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (-cm / 2)
  have hXp := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (-cp / 2)
  have h := index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_fderiv_eq_zero
    (ω := imInnerSymplecticForm F) imInnerSymplecticForm_apply
    (contDiff_div_two_mul_norm_sq ℂ (-cm)) (contDiff_div_two_mul_norm_sq ℂ (-cp)) hXm hXp
    (hpm (-cm))
    (isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero hXm
      (neg_ne_two_mul_pi_mul hcm))
    (hpm (-cp))
    (isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero hXp
      (neg_ne_two_mul_pi_mul hcp))
    hcyl hJ hKs hKt hJc hu hum hδm hup hδp
  -- The Conley–Zehnder index of the origin of `-(c / 2) ‖y‖²` is `-n (2 ⌊c / 2π⌋ + 1)`.
  have hCZ (c : ℝ) :=
    orbitConleyZehnderIndex_mul_norm_sq (G := F) (-c / 2)
      ((contDiff_div_two_mul_norm_sq ℂ (-c)).comp contDiff_snd)
  have hfl (c : ℝ) (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
      ⌊-c / 2 / π⌋ + ⌈-c / 2 / π⌉ = -(2 * ⌊c / (2 * π)⌋ + 1) := by
    rw [neg_div, neg_div, Int.floor_neg, Int.ceil_neg, div_div,
      ceil_div_eq_floor_div_add_one two_pi_pos.ne' hc]
    ring
  have em := hCZ cm
  have ep := hCZ cp
  rw [hfl cm hcm] at em
  rw [hfl cp hcp] at ep
  have key : (((imInnerSymplecticForm F).floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ((2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) : ℤ) : ℝ) := by
    push_cast at em ep ⊢
    linear_combination h + ep - em
  exact_mod_cast key

end Quadratic

end TauCeti.SymplecticForm

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The index of `∂s + i ∂t - c(s)`.** Let `F` be a finite-dimensional complex inner product
space of complex dimension `n`, and let `c` be a `C²` real coefficient equal to `c₋` near `-∞` and
to `c₊` near `+∞`, with `c₋, c₊ ∉ 2π ℤ`. Then the operator `∂s + i ∂t - c(s)` from
`W^{1,2}(ℝ × S¹, F)` to `L²(ℝ × S¹, F)` has index `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`. On the Fourier
mode `e^{2π i k t}` it is `d/ds - (c(s) + 2π k)`, which has index `2 n`, `-2 n` or `0` according as
`c + 2π k` changes sign from positive to negative, from negative to positive, or not at all. -/
theorem index_scalarCauchyRiemannOperator {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) {cm cp : ℝ}
    (hcm : ∀ᶠ s in atBot, c s = cm) (hcp : ∀ᶠ s in atTop, c s = cp)
    (hcm' : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp' : ∀ k : ℤ, cp ≠ 2 * π * k) :
    (scalarCauchyRiemannOperator F c).index =
      2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 hcm
  obtain ⟨b, hb⟩ := eventually_atTop.1 hcp
  have hcyl := SymplecticForm.isCylindricalNearEnds_div_two_mul_norm_sq (F := F) hc
    (R := max (-a) b) (fun s hs ↦ ha s (by linarith [le_max_left (-a) b]))
    (fun s hs ↦ hb s ((le_max_right _ _).trans hs)) fun _ ↦ 0
  rw [← floerSobolevOperator_div_two_mul_norm_sq c fun _ ↦ 0]
  exact SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq hcm' hcp' hcyl
    contDiff_const contDiff_const
    (contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun z : ℝ × ℝ ↦ -c z.1)
      (hc.comp contDiff_fst).neg)
    (fun _ _ ↦ imInnerSymplecticForm_compatible) contDiff_const
    (tendstoUniformlyOn_const _ _ _)
    (SymplecticForm.tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (tendstoUniformlyOn_const _ _ _)
    (SymplecticForm.tendstoUniformlyOn_sliceDefect_const_zero _ _)

/-- **`∂s + i ∂t - c(s)` is Fredholm.** Let `F` be a finite-dimensional complex inner product space,
and let `c` be a `C²` real coefficient equal to `c₋` near `-∞` and to `c₊` near `+∞`, with
`c₋, c₊ ∉ 2π ℤ`. Then the operator `∂s + i ∂t - c(s)` from `W^{1,2}(ℝ × S¹, F)` to
`L²(ℝ × S¹, F)` is Fredholm, of the index `index_scalarCauchyRiemannOperator`. -/
theorem isFredholm_scalarCauchyRiemannOperator {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) {cm cp : ℝ}
    (hcm : ∀ᶠ s in atBot, c s = cm) (hcp : ∀ᶠ s in atTop, c s = cp)
    (hcm' : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp' : ∀ k : ℤ, cp ≠ 2 * π * k) :
    (scalarCauchyRiemannOperator F c).IsFredholm := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 hcm
  obtain ⟨b, hb⟩ := eventually_atTop.1 hcp
  have hcyl := SymplecticForm.isCylindricalNearEnds_div_two_mul_norm_sq (F := F) hc
    (R := max (-a) b) (fun s hs ↦ ha s (by linarith [le_max_left (-a) b]))
    (fun s hs ↦ hb s ((le_max_right _ _).trans hs)) fun _ ↦ 0
  have hXm := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (-cm / 2)
  have hXp := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (-cp / 2)
  rw [← floerSobolevOperator_div_two_mul_norm_sq c fun _ ↦ 0]
  exact SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible _
    imInnerSymplecticForm_apply hcyl contDiff_const contDiff_const
    (contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun z : ℝ × ℝ ↦ -c z.1)
      (hc.comp contDiff_fst).neg)
    (fun _ _ ↦ imInnerSymplecticForm_compatible) contDiff_const
    hXm ((contDiff_div_two_mul_norm_sq ℂ (-cm)).comp contDiff_snd) (fun _ ↦ rfl)
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (-cm / 2)) (fun _ ↦ rfl)
    (isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero hXm
      (SymplecticForm.neg_ne_two_mul_pi_mul hcm'))
    (tendstoUniformlyOn_const _ _ _)
    (SymplecticForm.tendstoUniformlyOn_sliceDefect_const_zero _ _)
    hXp ((contDiff_div_two_mul_norm_sq ℂ (-cp)).comp contDiff_snd) (fun _ ↦ rfl)
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (-cp / 2)) (fun _ ↦ rfl)
    (isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero hXp
      (SymplecticForm.neg_ne_two_mul_pi_mul hcp'))
    (tendstoUniformlyOn_const _ _ _)
    (SymplecticForm.tendstoUniformlyOn_sliceDefect_const_zero _ _)

end TauCeti.CylinderSobolev

/-! ### The continuation cylinder between quadratic Hamiltonians -/

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The continuation homotopy from `-(a / 2) ‖y‖²` to `-(b / 2) ‖y‖²` is
`-((a + β(s) (b - a)) / 2) ‖y‖²`. -/
private theorem continuationHomotopy_neg_div_two_mul_norm_sq (a b : ℝ) :
    continuationHomotopy (fun (_ : ℝ) (y : F) ↦ -a / 2 * ‖y‖ ^ 2) (fun _ y ↦ -b / 2 * ‖y‖ ^ 2) =
      fun z y ↦ -(a + smoothTransition z.1 * (b - a)) / 2 * ‖y‖ ^ 2 := by
  rw [continuationHomotopy_div_two_mul_norm_sq]
  funext z y
  ring

/-- **The continuation cylinder between quadratic Hamiltonians.** For `a, b ∉ 2πℤ`, the
realization `W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized operator of the continuation
homotopy from `-(a / 2) ‖y‖²` to `-(b / 2) ‖y‖²`, along the constant map `0`, is Fredholm of index
`2 n (⌊a / 2π⌋ - ⌊b / 2π⌋)`. -/
theorem isFredholm_and_index_floerSobolevOperator_continuationHomotopy_div_two_mul_norm_sq
    {a b : ℝ} (ha : ∀ k : ℤ, a ≠ 2 * π * k) (hb : ∀ k : ℤ, b ≠ 2 * π * k) :
    ((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (fun _ y ↦ -a / 2 * ‖y‖ ^ 2) (fun _ y ↦ -b / 2 * ‖y‖ ^ 2))
      (fun _ ↦ 0)).IsFredholm ∧
    ((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (fun _ y ↦ -a / 2 * ‖y‖ ^ 2) (fun _ y ↦ -b / 2 * ‖y‖ ^ 2))
      (fun _ ↦ 0)).index = 2 * finrank ℂ F * (⌊a / (2 * π)⌋ - ⌊b / (2 * π)⌋) := by
  have hc : ContDiff ℝ 2 fun s ↦ a + smoothTransition s * (b - a) :=
    contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)
  have hm : ∀ᶠ s in atBot, a + smoothTransition s * (b - a) = a := by
    filter_upwards [eventually_le_atBot 0] with s hs
    simp [smoothTransition.zero_of_nonpos hs]
  have hp : ∀ᶠ s in atTop, a + smoothTransition s * (b - a) = b := by
    filter_upwards [eventually_ge_atTop 1] with s hs
    simp [smoothTransition.one_of_one_le hs]
  rw [continuationHomotopy_neg_div_two_mul_norm_sq,
    CylinderSobolev.floerSobolevOperator_div_two_mul_norm_sq
      (fun s ↦ a + smoothTransition s * (b - a))]
  exact ⟨CylinderSobolev.isFredholm_scalarCauchyRiemannOperator hc hm hp ha hb,
    CylinderSobolev.index_scalarCauchyRiemannOperator hc hm hp ha hb⟩

/-- Along the constant map `0`, the coefficient field on jets of the continuation homotopy between
quadratic Hamiltonians is bounded. -/
theorem norm_floerJetCoeff_continuationHomotopy_div_two_mul_norm_sq_le (a b : ℝ)
    (ζ : ℝ × ℝ) :
    ‖(imInnerSymplecticForm F).floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (fun _ y ↦ -a / 2 * ‖y‖ ^ 2) (fun _ y ↦ -b / 2 * ‖y‖ ^ 2))
      (fun _ ↦ 0) ζ‖ ≤
      1 + ‖(AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap‖ +
        (|a| + |b|) := by
  rw [continuationHomotopy_neg_div_two_mul_norm_sq,
    CylinderSobolev.floerJetCoeff_div_two_mul_norm_sq (fun s ↦ a + smoothTransition s * (b - a))]
  refine (norm_firstOrderJetCoeff_le _ _).trans (add_le_add le_rfl ?_)
  have h0 := smoothTransition.nonneg ζ.1
  have h1 := smoothTransition.le_one ζ.1
  -- The coefficient `a + β (b - a) = (1 - β) a + β b` is at most `|a| + |b|` in absolute value.
  have hab : |a + smoothTransition ζ.1 * (b - a)| ≤ |a| + |b| := by
    rw [show a + smoothTransition ζ.1 * (b - a) =
        (1 - smoothTransition ζ.1) * a + smoothTransition ζ.1 * b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0]
    nlinarith [abs_nonneg a, abs_nonneg b]
  rw [norm_smul, norm_neg, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans hab

end TauCeti.SymplecticForm
