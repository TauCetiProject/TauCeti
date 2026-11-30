/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Neck
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Analysis.Sobolev.Cylinder.Frame
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Catenation
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.MorseIndex
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The index of the Floer operator between quadratic Hamiltonians at every rate

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` and the complex structure `i`. For `c ∈ ℝ` the quadratic
Hamiltonian `(c / 2) ‖y‖²` has the Hamiltonian vector field `-c i y`, whose flow turns `F` by the
angle `-c t`. Its only one-periodic orbit is the constant orbit at the origin, nondegenerate
exactly when `c ∉ 2π ℤ`, and of Conley–Zehnder index `-n (2 ⌊c / 2π⌋ + 1)` there
(`TauCeti.orbitConleyZehnderIndex_mul_norm_sq`). This file computes the index of the linearized
Floer operator between two such orbits, at every pair of non-resonant rates `c₋, c₊ ∉ 2π ℤ`:

`ind D_u = 2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋) = CZ(c₊) - CZ(c₋)`

for any compatible Floer data cylindrical near the ends with the end Hamiltonians
`(c± / 2) ‖y‖²` and any map `u` asymptotic to the origin at both ends
(`TauCeti.SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq` and, in the namespace
`TauCeti.SymplecticForm`,
`index_floerSobolevOperator_div_two_mul_norm_sq_eq_orbitConleyZehnderIndex_sub`).
Equivalently, the Cauchy–Riemann operator `∂s + i ∂t - c(s)` on `W^{1,2}(ℝ × S¹, F)`, with `c`
equal to `c₋` near `-∞` and to `c₊` near `+∞`, has index `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`
(`TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator`). The index changes by `2 n` each time
one of the rates crosses a multiple of `2π`, and these are the normalizations of the index of the
Floer operator along cylinders as a difference of Conley–Zehnder indices.

The case `|c₋|, |c₊| < 2π`, where the nonzero Fourier modes carry neither kernel nor cokernel, is
`index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_orbitConleyZehnderIndex` in the
namespace `TauCeti.SymplecticForm`.
The other rates are reduced to it in two steps.

* **Rotation.** Reading `∂s + i ∂t - c(s)` in the loop of frames `t ↦ e^{2π i k t}` gives
  `∂s + i ∂t - (c(s) + 2π k)`, and the two operators have the same index
  (`TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast`, from
  `TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_trivializedCoeff`). So the index
  only depends on the pair of rates up to a common shift in `2π ℤ`, and two rates in the same
  window `(2π (k - 1), 2π (k + 1))` reduce to the small case.
* **Catenation.** The index is additive under catenation at an intermediate orbit
  (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_add`), so the index from `π` to `c` is
  computed by induction on `⌊c / 2π⌋`, crossing one multiple of `2π` at a time.

## Main results

* `TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast`: the index of
  `∂s + i ∂t - c(s)` does not change when `c` is shifted by a multiple of `2π`.
* `TauCeti.SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq`: the index of the
  linearized Floer operator between the origins of `(c₋ / 2) ‖y‖²` and `(c₊ / 2) ‖y‖²` is
  `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`.
* `index_floerSobolevOperator_div_two_mul_norm_sq_eq_orbitConleyZehnderIndex_sub`, in the
  namespace `TauCeti.SymplecticForm`: this index is the difference of the Conley–Zehnder indices
  of the two orbits.
* `TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator`: the index of `∂s + i ∂t - c(s)`.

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
/-- The loop of rotations `t ↦ e^{2π i k t}` of `F`, as real-linear maps. -/
private def rotationLoop (k : ℤ) (t : ℝ) : F →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F) (Complex.exp (t * (k * (2 * π * Complex.I))))

omit [FiniteDimensional ℂ F] in
/-- The derivative of the loop of rotations `t ↦ e^{2π i k t}`. -/
private theorem hasDerivAt_rotationLoop (k : ℤ) (t : ℝ) :
    HasDerivAt (rotationLoop F k) ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F)
      (Complex.exp (t * (k * (2 * π * Complex.I))) * (k * (2 * π * Complex.I)))) t := by
  have hg : HasDerivAt (fun r : ℝ ↦ Complex.exp (r * (k * (2 * π * Complex.I))))
      (Complex.exp (t * (k * (2 * π * Complex.I))) * (k * (2 * π * Complex.I))) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (k * (2 * π * Complex.I))).cexp
  exact (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).hasFDerivAt.comp_hasDerivAt t hg

omit [FiniteDimensional ℂ F] in
private theorem contDiff_rotationLoop (k : ℤ) : ContDiff ℝ 2 (rotationLoop F k) := by
  have hof : ContDiff ℝ 2 fun x : ℝ ↦ (x : ℂ) := Complex.ofRealCLM.contDiff
  exact (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).contDiff.comp
    ((hof.mul contDiff_const).cexp)

omit [FiniteDimensional ℂ F] in
private theorem periodic_rotationLoop (k : ℤ) : Periodic (rotationLoop F k) 1 := fun t ↦ by
  simp only [rotationLoop]
  rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [FiniteDimensional ℂ F] in
/-- The rotation by `e^{2π i k t}` is inverted by the rotation by `e^{-2π i k t}`. -/
private theorem rotationLoop_comp (k : ℤ) (t : ℝ) :
    (rotationLoop F k t).comp
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F)
        (Complex.exp (-(t * (k * (2 * π * Complex.I)))))) =
        ContinuousLinearMap.id ℝ F := by
  ext v
  simp [rotationLoop, smul_smul, ← Complex.exp_add]

omit [FiniteDimensional ℂ F] in
private theorem comp_rotationLoop (k : ℤ) (t : ℝ) :
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F)
      (Complex.exp (-(t * (k * (2 * π * Complex.I)))))).comp (rotationLoop F k t) =
        ContinuousLinearMap.id ℝ F := by
  ext v
  simp [rotationLoop, smul_smul, ← Complex.exp_add]

omit [FiniteDimensional ℂ F] in
private theorem isInvertible_rotationLoop (k : ℤ) (t : ℝ) : (rotationLoop F k t).IsInvertible :=
  .of_inverse (rotationLoop_comp k t) (comp_rotationLoop k t)

variable (F) in
/-- Multiplication by `i`, as a real-linear map. -/
private abbrev complexI : F →L[ℝ] F :=
  (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap

private theorem complexI_apply (v : F) : complexI F v = Complex.I • v := by
  simp [AlmostComplexStructure.ofComplexModule_apply]

/-- The rotations commute with multiplication by `i`. -/
private theorem complexI_comp_rotationLoop (k : ℤ) (t : ℝ) :
    (complexI F).comp (rotationLoop F k t) = (rotationLoop F k t).comp (complexI F) := by
  ext v
  simp [rotationLoop, complexI_apply, smul_comm Complex.I]

/-- **The coefficient of `∂s + i ∂t - c` in the rotating frame.** Writing `∂s + i ∂t - c` as
`∂s + i (∂t - S)` with `S = -c i`, the trivialization of `S` along the loop of rotations
`t ↦ e^{2π i k t}` is `-(c + 2π k) i`. -/
private theorem trivializedCoeff_rotationLoop (k : ℤ) (c t : ℝ) :
    trivializedCoeff (rotationLoop F k) (fun _ ↦ -c • complexI F) t =
      -(c + 2 * π * k) • complexI F := by
  rw [trivializedCoeff_def, ContinuousLinearMap.inverse_eq (rotationLoop_comp k t)
    (comp_rotationLoop k t), (hasDerivAt_rotationLoop k t).deriv]
  ext v
  simp only [rotationLoop, ContinuousLinearMap.comp_apply, FunLike.coe_sub,
    Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.lsmul_apply,
    complexI_apply, ← Complex.coe_smul, smul_smul, ← sub_smul]
  congr 1
  have hx : Complex.exp (-(t * (k * (2 * π * Complex.I)))) *
      Complex.exp (t * (k * (2 * π * Complex.I))) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  push_cast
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
  have h := index_jetOperator_firstOrderJetCoeff_trivializedCoeff (contDiff_rotationLoop k)
    (periodic_rotationLoop k) (isInvertible_rotationLoop k) (J := fun _ ↦ complexI F)
    (J₀ := fun _ ↦ complexI F) (complexI_comp_rotationLoop k) (S := fun z ↦ -c z.1 • complexI F) hM
  simp only [trivializedCoeff_rotationLoop, firstOrderJetCoeff_neg_comp_neg_smul] at h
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

omit [FiniteDimensional ℂ F] in
/-- The quadratic Hamiltonians `(c / 2) ‖y‖²` are smooth. -/
private theorem contDiff_div_two_mul_norm_sq (c : ℝ) :
    ContDiff ℝ 3 fun y : F ↦ c / 2 * ‖y‖ ^ 2 := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

omit [FiniteDimensional ℂ F] in
/-- The Hamiltonians `H_s(y) = (c(s) / 2) ‖y‖²` of a `C²` coefficient `c`, on the cylinder. -/
private theorem contDiff_uncurry_div_two_mul_norm_sq {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) :
    ContDiff ℝ 2 (uncurry fun (z : ℝ × ℝ) (y : F) ↦ c z.1 / 2 * ‖y‖ ^ 2) := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  exact ((hc.comp contDiff_fst.fst).div_const 2).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)

/-- The constant loop at the origin is a one-periodic orbit of `(c / 2) ‖y‖²`. -/
private theorem hasDerivAt_const_zero_div_two_mul_norm_sq (c t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (0 : F))
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ c / 2 * ‖y‖ ^ 2) 0) t := by
  rw [hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simpa using hasDerivAt_const t (0 : F)

/-- **The origin is nondegenerate for a non-resonant rate.** If `c ∉ 2π ℤ`, the origin is a
nondegenerate fixed point of the time-one map of `(c / 2) ‖y‖²`. -/
private theorem isNondegenerateFixedPt_div_two_mul_norm_sq {c : ℝ}
    (hc : ∀ k : ℤ, c ≠ 2 * π * k) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun _ y ↦ c / 2 * ‖y‖ ^ 2)) :
    IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun _ y ↦ c / 2 * ‖y‖ ^ 2) hX 0 1)
      0 :=
  isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero (c / 2) hX fun k hk ↦
    hc k (by linarith)

/-- The data `(i, 0, (c(s) / 2) ‖y‖²)` of a coefficient `c` equal to `c₋` for `s ≤ -R` and to
`c₊` for `s ≥ R` are cylindrical near the ends, with the Hamiltonians `(c± / 2) ‖y‖²`. -/
private theorem isCylindricalNearEnds_div_two_mul_norm_sq {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c)
    {cm cp R : ℝ} (hcm : ∀ s ≤ -R, c s = cm) (hcp : ∀ s, R ≤ s → c s = cp) (v : ℝ × ℝ → F) :
    Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ 0) (fun z y ↦ c z.1 / 2 * ‖y‖ ^ 2)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ y ↦ cm / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ cp / 2 * ‖y‖ ^ 2) R v where
  almostComplex_eq_of_le_neg _ _ := rfl
  almostComplex_eq_of_le _ _ := rfl
  hamiltonianS_eq_zero _ _ := rfl
  hamiltonianT_eq_of_le_neg z hz := by simp only [hcm z.1 hz]
  hamiltonianT_eq_of_le z hz := by simp only [hcp z.1 hz]
  contDiffAt_almostComplex _ := contDiffAt_const
  contDiffAt_hamiltonianS _ := contDiffAt_const
  contDiffAt_hamiltonianT _ := (contDiff_uncurry_div_two_mul_norm_sq hc).contDiffAt

/-- The constant map at the origin has vanishing slice defects for `(c / 2) ‖y‖²`. -/
private theorem tendstoUniformlyOn_sliceDefect_const_zero (c : ℝ) (l : Filter ℝ) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ c / 2 * ‖y‖ ^ 2)
      (fun _ ↦ 0) (s, t)) 0 l (Icc 0 1) := by
  have h := sliceDefect_comp_snd_eq_zero (hasDerivAt_const_zero_div_two_mul_norm_sq (F := F) c)
  simp only [h]
  exact tendstoUniformlyOn_const _ _ _

/-- **Reduction to `∂s + i ∂t - c(s)`.** Along a map asymptotic to the origin at both ends, the
linearized Floer operator of any compatible data, cylindrical near the ends with the Hamiltonians
`(c± / 2) ‖y‖²` for non-resonant rates `c±`, has the index of `∂s + i ∂t - c(s)` along the smooth
path `c` from `c₋` to `c₊`. -/
private theorem index_floerSobolevOperator_eq_index_scalarCauchyRiemannOperator {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp (fun _ y ↦ cm / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ cp / 2 * ‖y‖ ^ 2) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, (imInnerSymplecticForm F).Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ cm / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atBot (Icc 0 1))
    (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ cp / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      (scalarCauchyRiemannOperator F (smoothSegmentPath cm cp)).index := by
  have hJc₀ (_ : ℝ × ℝ) (_ : F) :
      (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  set ω := imInnerSymplecticForm F
  have hc : ContDiff ℝ 2 (smoothSegmentPath cm cp) := contDiff_smoothSegmentPath cm cp
  have hcyl₀ := isCylindricalNearEnds_div_two_mul_norm_sq (F := F) hc (R := 1)
    (fun _ hs ↦ smoothSegmentPath_of_nonpos cm cp (by linarith))
    (fun _ hs ↦ smoothSegmentPath_of_one_le cm cp hs)
  have hKt₀ := contDiff_uncurry_div_two_mul_norm_sq (F := F) hc
  have hXm := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (cm / 2)
  have hXp := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (cp / 2)
  have hndm := isNondegenerateFixedPt_div_two_mul_norm_sq hcm hXm
  have hndp := isNondegenerateFixedPt_div_two_mul_norm_sq hcp hXp
  have hxm := hasDerivAt_const_zero_div_two_mul_norm_sq (F := F) cm
  have hxp := hasDerivAt_const_zero_div_two_mul_norm_sq (F := F) cp
  -- The data `(i, 0, (c(s) / 2) ‖y‖²)` along `u` have a Fredholm operator, of the index of `D_u`.
  have h₀ := ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible
    imInnerSymplecticForm_apply (hcyl₀ u) contDiff_const contDiff_const hKt₀
    hJc₀ hu hXm ((contDiff_div_two_mul_norm_sq cm).comp contDiff_snd)
    (fun _ ↦ rfl) hxm (fun _ ↦ rfl) hndm hum hδm hXp
    ((contDiff_div_two_mul_norm_sq cp).comp contDiff_snd) (fun _ ↦ rfl) hxp (fun _ ↦ rfl) hndp
    hup hδp
  have hdata := index_floerSobolevOperator_eq_of_cylindrical_data ω (hcyl₀ u) hcyl contDiff_const
    contDiff_const hKt₀ hJ hKs hKt hJc₀ hJc hu hXm hxm hndm hum hδm hXp hxp
    hndp hup hδp h₀
  -- Along the constant map at the origin, these data have the operator `∂s + i ∂t - c(s)`.
  have hmap := index_floerSobolevOperator_eq_of_cylindrical ω (hcyl₀ u) contDiff_const
    contDiff_const hKt₀ hJc₀ hu contDiff_const hXm hxm hndm hum hδm
    (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero cm _) hXp hxp hndp
    hup hδp (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero cp _) h₀
  rw [hdata, ← hmap, floerSobolevOperator_div_two_mul_norm_sq]

/-- **Catenation of the indices of `∂s + i ∂t - c(s)`.** For non-resonant rates `c₁`, `c₂`, `c₃`,
the index from `c₁` to `c₃` is the index from `c₁` to `c₂` plus the index from `c₂` to `c₃`. -/
private theorem index_scalarCauchyRiemannOperator_smoothSegmentPath_eq_add {c₁ c₂ c₃ : ℝ}
    (h₁ : ∀ k : ℤ, c₁ ≠ 2 * π * k) (h₂ : ∀ k : ℤ, c₂ ≠ 2 * π * k)
    (h₃ : ∀ k : ℤ, c₃ ≠ 2 * π * k) :
    (scalarCauchyRiemannOperator F (smoothSegmentPath c₁ c₃)).index =
      (scalarCauchyRiemannOperator F (smoothSegmentPath c₁ c₂)).index +
        (scalarCauchyRiemannOperator F (smoothSegmentPath c₂ c₃)).index := by
  have hJc₀ (_ : ℝ × ℝ) (_ : F) :
      (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hcyl₀ (a b : ℝ) := isCylindricalNearEnds_div_two_mul_norm_sq
    (contDiff_smoothSegmentPath (n := 2) a b) (R := 1)
    (fun _ hs ↦ smoothSegmentPath_of_nonpos a b (by linarith))
    (fun _ hs ↦ smoothSegmentPath_of_one_le a b hs) (fun _ : ℝ × ℝ ↦ (0 : F))
  have hKt₀ (a b : ℝ) :=
    contDiff_uncurry_div_two_mul_norm_sq (F := F) (contDiff_smoothSegmentPath (n := 2) a b)
  have hX (c : ℝ) := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (c / 2)
  have hH (c : ℝ) := (contDiff_div_two_mul_norm_sq (F := F) c).comp (contDiff_snd (E := ℝ))
  have h := index_floerSobolevOperator_eq_add (imInnerSymplecticForm F)
    imInnerSymplecticForm_apply (hX c₁) (hH c₁) (fun _ ↦ rfl) (hX c₂) (hH c₂) (fun _ ↦ rfl)
    (hX c₃) (hH c₃) (fun _ ↦ rfl) (hasDerivAt_const_zero_div_two_mul_norm_sq c₁) (fun _ ↦ rfl)
    (isNondegenerateFixedPt_div_two_mul_norm_sq h₁ (hX c₁))
    (hasDerivAt_const_zero_div_two_mul_norm_sq c₂) (fun _ ↦ rfl)
    (isNondegenerateFixedPt_div_two_mul_norm_sq h₂ (hX c₂))
    (hasDerivAt_const_zero_div_two_mul_norm_sq c₃) (fun _ ↦ rfl)
    (isNondegenerateFixedPt_div_two_mul_norm_sq h₃ (hX c₃))
    (hcyl₀ c₁ c₃) contDiff_const contDiff_const (hKt₀ c₁ c₃) hJc₀
    contDiff_const (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (hcyl₀ c₁ c₂) contDiff_const contDiff_const (hKt₀ c₁ c₂) hJc₀
    contDiff_const (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (hcyl₀ c₂ c₃) contDiff_const contDiff_const (hKt₀ c₂ c₃) hJc₀
    contDiff_const (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (tendstoUniformlyOn_const _ _ _) (tendstoUniformlyOn_sliceDefect_const_zero _ _)
  simpa only [floerSobolevOperator_div_two_mul_norm_sq] using h

/-- For a non-resonant rate `c`, `c / 2π` is not an integer, so its ceiling is its floor plus
one. -/
private theorem ceil_div_two_div_pi {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
    ⌈c / 2 / π⌉ = ⌊c / (2 * π)⌋ + 1 := by
  rw [div_div, Int.ceil_eq_floor_add_one_iff_notMem]
  rintro ⟨k, hk⟩
  exact hc k (by rw [hk]; field_simp)

/-- **The small rates.** For non-resonant rates `c₋, c₊` with `|c±| < 2π`, the operator
`∂s + i ∂t - c(s)` along the smooth path from `c₋` to `c₊` has index
`2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`, the difference of the Conley–Zehnder indices of the origin. -/
private theorem index_scalarCauchyRiemannOperator_smoothSegmentPath_of_abs_lt {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k) (hcm' : |cm| < 2 * π)
    (hcp' : |cp| < 2 * π) :
    (scalarCauchyRiemannOperator F (smoothSegmentPath cm cp)).index =
      2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) := by
  have hJc₀ (_ : ℝ × ℝ) (_ : F) :
      (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg := imInnerSymplecticForm_apply_ofComplexModule_eq_inner (E := F)
  have hpm (c : ℝ) : fderiv ℝ (fun y : F ↦ c / 2 * ‖y‖ ^ 2) 0 = 0 := by
    simpa using ((hasStrictFDerivAt_norm_sq (0 : F)).hasFDerivAt.const_mul (c / 2)).fderiv
  have hXm := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (cm / 2)
  have hXp := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (cp / 2)
  have hc := contDiff_smoothSegmentPath (n := 2) cm cp
  have h := index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_orbitConleyZehnderIndex
    (ω := imInnerSymplecticForm F) imInnerSymplecticForm_apply (contDiff_div_two_mul_norm_sq cm)
    (contDiff_div_two_mul_norm_sq cp) hXm hXp
    ((norm_fderiv_hamiltonianVectorField_div_two_mul_norm_sq_le hg cm 0).trans_lt hcm')
    ((norm_fderiv_hamiltonianVectorField_div_two_mul_norm_sq_le hg cp 0).trans_lt hcp')
    (hpm cm) (isNondegenerateFixedPt_div_two_mul_norm_sq hcm hXm) (hpm cp)
    (isNondegenerateFixedPt_div_two_mul_norm_sq hcp hXp)
    (isCylindricalNearEnds_div_two_mul_norm_sq hc (R := 1)
      (fun _ hs ↦ smoothSegmentPath_of_nonpos cm cp (by linarith))
      (fun _ hs ↦ smoothSegmentPath_of_one_le cm cp hs) fun _ ↦ 0)
    contDiff_const contDiff_const (contDiff_uncurry_div_two_mul_norm_sq hc)
    hJc₀ contDiff_const (tendstoUniformlyOn_const _ _ _)
    (tendstoUniformlyOn_sliceDefect_const_zero _ _) (tendstoUniformlyOn_const _ _ _)
    (tendstoUniformlyOn_sliceDefect_const_zero _ _)
  rw [floerSobolevOperator_div_two_mul_norm_sq] at h
  -- The Conley–Zehnder index of the origin of `(c / 2) ‖y‖²` is `-n (2 ⌊c / 2π⌋ + 1)`.
  have hCZ (c : ℝ) :=
    orbitConleyZehnderIndex_mul_norm_sq (G := F) (c / 2)
      ((contDiff_div_two_mul_norm_sq c).comp contDiff_snd |>.of_le (by norm_num))
  have em := hCZ cm
  have ep := hCZ cp
  rw [ceil_div_two_div_pi hcm, div_div] at em
  rw [ceil_div_two_div_pi hcp, div_div] at ep
  have key : ((scalarCauchyRiemannOperator F (smoothSegmentPath cm cp)).index : ℝ) =
      ((2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) : ℤ) : ℝ) := by
    push_cast at em ep ⊢
    linear_combination h + ep - em
  exact_mod_cast key

/-- Shifting both rates by `2π k` does not change the index of `∂s + i ∂t - c(s)` along the smooth
path between them. -/
private theorem index_scalarCauchyRiemannOperator_smoothSegmentPath_add (cm cp : ℝ) (k : ℤ) :
    (scalarCauchyRiemannOperator F
      (smoothSegmentPath (cm + 2 * π * k) (cp + 2 * π * k))).index =
      (scalarCauchyRiemannOperator F (smoothSegmentPath cm cp)).index := by
  have e : smoothSegmentPath (cm + 2 * π * k) (cp + 2 * π * k) =
      fun s ↦ smoothSegmentPath cm cp s + 2 * π * k := funext fun s ↦ by
    simp only [smoothSegmentPath_def, smul_eq_mul]
    ring
  rw [e]
  exact index_scalarCauchyRiemannOperator_add_two_pi_mul_intCast _ k

/-- A non-resonant rate `c` lies strictly between `2π ⌊c / 2π⌋` and `2π (⌊c / 2π⌋ + 1)`. -/
private theorem mem_Ioo_floor_div_two_pi {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
    2 * π * ⌊c / (2 * π)⌋ < c ∧ c < 2 * π * (⌊c / (2 * π)⌋ + 1) := by
  have h2π : 0 < 2 * π := by positivity
  refine ⟨lt_of_le_of_ne ?_ (hc _).symm, ?_⟩
  · rw [← le_div_iff₀' h2π]
    exact Int.floor_le _
  · rw [← div_lt_iff₀' h2π]
    exact Int.lt_floor_add_one _

/-- A non-resonant rate `c` with `⌊c / 2π⌋ ∈ {k - 1, k}` satisfies `|c - 2π k| < 2π`. -/
private theorem abs_sub_two_pi_mul_lt {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) {k : ℤ}
    (hk : ⌊c / (2 * π)⌋ = k ∨ ⌊c / (2 * π)⌋ = k - 1) : |c - 2 * π * k| < 2 * π := by
  obtain ⟨h₁, h₂⟩ := mem_Ioo_floor_div_two_pi hc
  rw [abs_sub_lt_iff]
  rcases hk with hk | hk <;> rw [hk] at h₁ h₂ <;> push_cast at h₁ h₂ <;> constructor <;> linarith

/-- **Rates in one window.** For non-resonant rates `c₋, c₊` with `|c± - 2π k| < 2π`, the
operator `∂s + i ∂t - c(s)` along the smooth path from `c₋` to `c₊` has index
`2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`: shifting both rates by `-2π k` reduces to the small rates. -/
private theorem index_scalarCauchyRiemannOperator_smoothSegmentPath_of_abs_sub_lt {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k) (k : ℤ)
    (hcm' : |cm - 2 * π * k| < 2 * π) (hcp' : |cp - 2 * π * k| < 2 * π) :
    (scalarCauchyRiemannOperator F (smoothSegmentPath cm cp)).index =
      2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) := by
  have hshift (c : ℝ) (hc : ∀ j : ℤ, c ≠ 2 * π * j) (j : ℤ) : c - 2 * π * k ≠ 2 * π * j :=
    fun h ↦ hc (j + k) (by push_cast; linarith)
  have hfloor (c : ℝ) : ⌊(c - 2 * π * k) / (2 * π)⌋ = ⌊c / (2 * π)⌋ - k := by
    rw [sub_div, mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0), Int.floor_sub_intCast]
  have h := index_scalarCauchyRiemannOperator_smoothSegmentPath_add (F := F) (cm - 2 * π * k)
    (cp - 2 * π * k) k
  simp only [sub_add_cancel] at h
  rw [h, index_scalarCauchyRiemannOperator_smoothSegmentPath_of_abs_lt (hshift cm hcm)
    (hshift cp hcp) hcm' hcp', hfloor, hfloor]
  ring

/-- The rate `π` is not resonant. -/
private theorem pi_ne_two_pi_mul (k : ℤ) : π ≠ 2 * π * k := fun h ↦ by
  have h₁ : (1 : ℝ) = 2 * k := mul_left_cancel₀ pi_ne_zero (by linarith)
  have h₂ : (1 : ℤ) = 2 * k := by exact_mod_cast h₁
  omega

/-- **The index from the rate `π`.** For a non-resonant rate `c`, the operator `∂s + i ∂t - c(s)`
along the smooth path from `π` to `c` has index `2 n (⌊π / 2π⌋ - ⌊c / 2π⌋)`. The proof is by
induction on `⌊c / 2π⌋`, crossing one multiple of `2π` at a time by catenation. -/
private theorem index_scalarCauchyRiemannOperator_smoothSegmentPath_pi {c : ℝ}
    (hc : ∀ k : ℤ, c ≠ 2 * π * k) :
    (scalarCauchyRiemannOperator F (smoothSegmentPath π c)).index =
      2 * finrank ℂ F * (⌊π / (2 * π)⌋ - ⌊c / (2 * π)⌋) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hres (c : ℝ) (hc : ∀ k : ℤ, c ≠ 2 * π * k) (d : ℤ) : ∀ k : ℤ, c + 2 * π * d ≠ 2 * π * k :=
    fun k h ↦ hc (k - d) (by push_cast; linarith)
  have hfloor (c : ℝ) (d : ℤ) : ⌊(c + 2 * π * d) / (2 * π)⌋ = ⌊c / (2 * π)⌋ + d := by
    rw [add_div, mul_div_cancel_left₀ _ h2π, Int.floor_add_intCast]
  suffices ∀ k : ℤ, ∀ c : ℝ, (∀ j : ℤ, c ≠ 2 * π * j) → ⌊c / (2 * π)⌋ = k →
      (scalarCauchyRiemannOperator F (smoothSegmentPath π c)).index =
        2 * finrank ℂ F * (⌊π / (2 * π)⌋ - ⌊c / (2 * π)⌋) from this _ c hc rfl
  intro k
  refine Int.induction_on k ?_ (fun i ih c hc hk ↦ ?_) (fun i ih c hc hk ↦ ?_)
  · -- Both `π` and `c` lie in the window `(-2π, 2π)`.
    intro c hc hk
    refine index_scalarCauchyRiemannOperator_smoothSegmentPath_of_abs_lt pi_ne_two_pi_mul hc ?_ ?_
    · rw [abs_of_pos pi_pos]
      linarith [pi_pos]
    · simpa using abs_sub_two_pi_mul_lt hc (k := 0) (.inl hk)
  · -- Catenate at `c - 2π`, which lies in the window `(2π i, 2π (i + 1))`.
    have hc' := hres c hc (-1)
    have hk' : ⌊(c + 2 * π * ((-1 : ℤ) : ℝ)) / (2 * π)⌋ = i := by rw [hfloor, hk]; ring
    rw [index_scalarCauchyRiemannOperator_smoothSegmentPath_eq_add pi_ne_two_pi_mul hc' hc,
      ih _ hc' hk', index_scalarCauchyRiemannOperator_smoothSegmentPath_of_abs_sub_lt hc' hc (i + 1)
        (abs_sub_two_pi_mul_lt hc' (.inr (by omega)))
        (abs_sub_two_pi_mul_lt hc (.inl (by omega)))]
    ring
  · -- Catenate at `c + 2π`, which lies in the window `(-2π i, 2π (-i + 1))`.
    have hc' := hres c hc 1
    have hk' : ⌊(c + 2 * π * ((1 : ℤ) : ℝ)) / (2 * π)⌋ = -i := by rw [hfloor, hk]; ring
    rw [index_scalarCauchyRiemannOperator_smoothSegmentPath_eq_add pi_ne_two_pi_mul hc' hc,
      ih _ hc' hk', index_scalarCauchyRiemannOperator_smoothSegmentPath_of_abs_sub_lt hc' hc (-i)
        (abs_sub_two_pi_mul_lt hc' (.inl hk'))
        (abs_sub_two_pi_mul_lt hc (.inr (by omega)))]
    ring

/-- **The index of `∂s + i ∂t - c(s)` along the smooth path between two non-resonant rates.** -/
private theorem index_scalarCauchyRiemannOperator_smoothSegmentPath {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k) :
    (scalarCauchyRiemannOperator F (smoothSegmentPath cm cp)).index =
      2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) := by
  have h := index_scalarCauchyRiemannOperator_smoothSegmentPath_eq_add (F := F)
    pi_ne_two_pi_mul hcm hcp
  rw [index_scalarCauchyRiemannOperator_smoothSegmentPath_pi hcm,
    index_scalarCauchyRiemannOperator_smoothSegmentPath_pi hcp] at h
  linear_combination -h

/-- **The index of the linearized Floer operator between quadratic Hamiltonians.** Let `F` be a
finite-dimensional complex inner product space of complex dimension `n`, with the symplectic form
`Im ⟪·, ·⟫`, and let `c₋, c₊ ∉ 2π ℤ`, so that the origin is a nondegenerate constant orbit of the
quadratic Hamiltonians `(c± / 2) ‖y‖²`. Let the Floer data `(J, K_s, K_t)` be `C¹` (with `C²`
Hamiltonians) on the whole cylinder, compatible with `Im ⟪·, ·⟫` and cylindrical near the ends with
the Hamiltonian `(c₋ / 2) ‖y‖²` at `-∞` and `(c₊ / 2) ‖y‖²` at `+∞`, and let `u` be a `C¹` map
whose loops converge uniformly to the origin at both ends, with slice defects tending uniformly to
zero there. Then the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized
Floer operator has index `2 n (⌊c₋ / 2π⌋ - ⌊c₊ / 2π⌋)`. It is Fredholm by
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem index_floerSobolevOperator_div_two_mul_norm_sq {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp (fun _ y ↦ cm / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ cp / 2 * ‖y‖ ^ 2) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, (imInnerSymplecticForm F).Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ cm / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atBot (Icc 0 1))
    (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ cp / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      2 * finrank ℂ F * (⌊cm / (2 * π)⌋ - ⌊cp / (2 * π)⌋) := by
  rw [index_floerSobolevOperator_eq_index_scalarCauchyRiemannOperator hcm hcp hcyl hJ hKs hKt hJc
    hu hum hδm hup hδp, index_scalarCauchyRiemannOperator_smoothSegmentPath hcm hcp]

/-- **The index of the linearized Floer operator between quadratic Hamiltonians is a difference
of Conley–Zehnder indices.** Under the hypotheses of
`TauCeti.SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq`, the index of
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` is `CZ(c₊) - CZ(c₋)`, the Conley–Zehnder index of the
origin for `(c₊ / 2) ‖y‖²` minus that for `(c₋ / 2) ‖y‖²`, read in symplectic bases in which
`Im ⟪·, ·⟫` has the matrix `J`. -/
theorem index_floerSobolevOperator_div_two_mul_norm_sq_eq_orbitConleyZehnderIndex_sub {cm cp : ℝ}
    (hcm : ∀ k : ℤ, cm ≠ 2 * π * k) (hcp : ∀ k : ℤ, cp ≠ 2 * π * k)
    (hHm : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ cm / 2 * ‖y‖ ^ 2))
    (hHp : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ cp / 2 * ‖y‖ ^ 2))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp (fun _ y ↦ cm / 2 * ‖y‖ ^ 2)
      (fun _ y ↦ cp / 2 * ‖y‖ ^ 2) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, (imInnerSymplecticForm F).Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ cm / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atBot (Icc 0 1))
    (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun _ ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ cp / 2 * ‖y‖ ^ 2) u
        (s, t)) 0 atTop (Icc 0 1)) :
    (((imInnerSymplecticForm F).floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      (imInnerSymplecticForm F).orbitConleyZehnderIndex hHp
          (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) -
        (imInnerSymplecticForm F).orbitConleyZehnderIndex hHm
          (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) := by
  rw [index_floerSobolevOperator_div_two_mul_norm_sq hcm hcp hcyl hJ hKs hKt hJc hu hum hδm hup
    hδp, orbitConleyZehnderIndex_mul_norm_sq, orbitConleyZehnderIndex_mul_norm_sq,
    ceil_div_two_div_pi hcm, ceil_div_two_div_pi hcp, div_div, div_div]
  push_cast
  ring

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
  have hJc₀ (_ : ℝ × ℝ) (_ : F) :
      (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  obtain ⟨a, ha⟩ := eventually_atBot.1 hcm
  obtain ⟨b, hb⟩ := eventually_atTop.1 hcp
  have hcyl := SymplecticForm.isCylindricalNearEnds_div_two_mul_norm_sq (F := F) hc
    (R := max (-a) b) (fun s hs ↦ ha s (by linarith [le_max_left (-a) b]))
    (fun s hs ↦ hb s ((le_max_right _ _).trans hs)) fun _ ↦ 0
  rw [← floerSobolevOperator_div_two_mul_norm_sq c fun _ ↦ 0]
  exact SymplecticForm.index_floerSobolevOperator_div_two_mul_norm_sq hcm' hcp' hcyl
    contDiff_const contDiff_const (SymplecticForm.contDiff_uncurry_div_two_mul_norm_sq hc)
    hJc₀ contDiff_const
    (tendstoUniformlyOn_const _ _ _)
    (SymplecticForm.tendstoUniformlyOn_sliceDefect_const_zero _ _)
    (tendstoUniformlyOn_const _ _ _)
    (SymplecticForm.tendstoUniformlyOn_sliceDefect_const_zero _ _)

end TauCeti.CylinderSobolev
