/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Wirtinger

/-!
# The standard compatible triple on the complex line

The complex line serves both as the local model for holomorphic-curve domains and as the
one-dimensional target model for elementary checks.
`TauCeti.Geometry.Symplectic.Standard.Compatible` builds the standard compatible triple on a
doubled real inner-product space `V × V`; this file transports the case `V = ℝ` across Mathlib's
real-linear equivalence `Complex.equivRealProdCLM.symm`.

The resulting almost complex structure on `ℂ` is multiplication by `Complex.I`, and the
transported symplectic form is the standard area form
`ω(z, w) = z.re * w.im - z.im * w.re`. Compatibility is inherited from the transported standard
model, giving a concrete non-vacuous model for the pointwise `J`-holomorphic and energy API.
The sign of `Im (J 1)` classifies the two orientation components of plane complex structures;
conjugating the coordinates exchanges them.

## Main declarations

* `TauCeti.stdComplexSymplecticForm`: the standard symplectic area form on `ℂ`.
* `TauCeti.isComplexLinearMap_equivRealProdCLM_symm` and
  `TauCeti.isSymplectomorphism_equivRealProdCLM_symm`: the coordinate equivalence preserves
  the standard complex and symplectic structures.
* `TauCeti.stdComplexSymplecticForm_compatible`: compatibility of the standard area form with
  the standard complex structure.
* `TauCeti.isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one`: every real line in `ℂ`
  is Lagrangian for the standard area form.
* `TauCeti.stdComplexSymplecticForm_apply_ofComplexModule`: area paired with multiplication
  by `I` is the norm square.
* `TauCeti.stdComplexSymplecticForm_apply_ofComplexModule_eq_inner`: the metric `ω(·, I ·)` of
  the standard triple is the real inner product.
* `TauCeti.stdComplexSymplecticForm_wedgeNorm`: in real dimension two the metric area
  `|v ∧ w|_g` of the standard triple is `|ω(v, w)|`, so the Wirtinger inequality
  `ω(v, w) ≤ |v ∧ w|_g` is an equality exactly when `ω(v, w) ≥ 0`.
* `TauCeti.stdComplexSymplecticForm_smul_sub_smul`: a real-linear map `v ↦ α v - β ⟪z, v⟫ z`
  scales the area form by its determinant.
* `TauCeti.stdComplexSymplecticForm_mul_mul`: multiplication by `u` scales the area form by
  `‖u‖²`, so rotations preserve it.
* `TauCeti.stdComplexSymplecticForm_eq_im_conj_mul`: the area spanned by `u` and `v` is
  `Im (conj u v)`.
* `TauCeti.stdComplexSymplecticForm_mul_right`: the area spanned by `u w` and `v w` is
  `‖w‖² Im (conj u v)`.
* `TauCeti.stdComplexSymplecticForm_tames_iff_im_pos` and
  `TauCeti.stdComplexSymplecticForm_tames_or_tames_transport_conj`: the orientation criterion
  and coverage of both components by the usual and conjugate real coordinates.
* `TauCeti.AlmostComplexStructure.transport_conjCLE_apply`: transporting a structure along
  complex conjugation conjugates it.
* `TauCeti.exists_frame_of_tame_of_finrank_eq_two`: a complex structure on a real plane, tamed by
  an antisymmetric form, is identified with the complex line by a complex-linear isomorphism
  pulling the form back to `⟪i x, y⟫_ℝ`.
* `LinearMap.BilinForm.IsAlt.injective_of_apply_one_I_ne_zero`: a real-linear map from `ℂ` on
  whose frame `(1, I)` an alternating form does not vanish is injective, so a map on whose tangent
  frames a symplectic form is positive is an immersion.

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.1: the standard complex line is `ℝ²` with `J(x, y) = (-y, x)` and
`ω((x₁, y₁), (x₂, y₂)) = x₁ y₂ - y₁ x₂`.
-/

public section

namespace TauCeti

open Complex Module
open scoped InnerProductSpace

/-- The standard symplectic area form on `ℂ`, transported from the standard form on `ℝ × ℝ`. -/
noncomputable def stdComplexSymplecticForm : SymplecticForm ℂ :=
  (stdSymplecticForm (V := ℝ)).transport Complex.equivRealProdCLM.symm.toLinearEquiv

private lemma product_transport_equivRealProdCLM_symm_eq_ofComplexModule :
    (AlmostComplexStructure.product ℝ).transport
        Complex.equivRealProdCLM.symm.toLinearEquiv =
      AlmostComplexStructure.ofComplexModule ℂ := by
  refine AlmostComplexStructure.ext fun z => ?_
  apply Complex.ext <;>
    simp [AlmostComplexStructure.ofComplexModule_apply, Complex.equivRealProdCLM_symm_apply,
      Complex.mul_re, Complex.mul_im]

/-- The real-coordinate equivalence from `ℝ × ℝ` to `ℂ` is complex-linear for the standard
complex structures. -/
lemma isComplexLinearMap_equivRealProdCLM_symm :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule ℂ)
      Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap := by
  rw [← product_transport_equivRealProdCLM_symm_eq_ofComplexModule]
  exact AlmostComplexStructure.isComplexLinearMap_transport (AlmostComplexStructure.product ℝ)
    Complex.equivRealProdCLM.symm.toLinearEquiv

/-- The real-coordinate equivalence from `ℂ` to `ℝ × ℝ` is complex-linear for the standard
complex structures. -/
lemma isComplexLinearMap_equivRealProdCLM :
    IsComplexLinearMap (AlmostComplexStructure.ofComplexModule ℂ)
      (AlmostComplexStructure.product ℝ)
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap := by
  rw [← product_transport_equivRealProdCLM_symm_eq_ofComplexModule]
  exact AlmostComplexStructure.isComplexLinearMap_symm_transport (AlmostComplexStructure.product ℝ)
    Complex.equivRealProdCLM.symm.toLinearEquiv

/-- The standard symplectic form on `ℂ` is the usual coordinate area form. -/
@[simp]
lemma stdComplexSymplecticForm_apply (z w : ℂ) :
    stdComplexSymplecticForm z w = z.re * w.im - z.im * w.re := by
  simp [stdComplexSymplecticForm]
  ring

/-- The associated compatible metric on `ℂ` is the standard real dot product. -/
lemma stdComplexSymplecticForm_associatedBilinForm (z w : ℂ) :
    stdComplexSymplecticForm.associatedBilinForm (AlmostComplexStructure.ofComplexModule ℂ) z w =
      z.re * w.re + z.im * w.im := by
  simp [SymplecticForm.associatedBilinForm_apply, AlmostComplexStructure.ofComplexModule_apply]

/-- The real-coordinate equivalence from `ℝ × ℝ` to `ℂ` is a symplectomorphism for the
standard symplectic forms. -/
lemma isSymplectomorphism_equivRealProdCLM_symm :
    SymplecticForm.IsSymplectomorphism (stdSymplecticForm (V := ℝ)) stdComplexSymplecticForm
      Complex.equivRealProdCLM.symm.toLinearEquiv := by
  exact (SymplecticForm.isSymplectomorphism_iff_transport_eq
    (ω₁ := stdSymplecticForm (V := ℝ)) (ω₂ := stdComplexSymplecticForm)
    (e := Complex.equivRealProdCLM.symm.toLinearEquiv)).mpr rfl

/-- The real-coordinate equivalence from `ℂ` to `ℝ × ℝ` is a symplectomorphism for the
standard symplectic forms. -/
lemma isSymplectomorphism_equivRealProdCLM :
    SymplecticForm.IsSymplectomorphism stdComplexSymplecticForm (stdSymplecticForm (V := ℝ))
      Complex.equivRealProdCLM.toLinearEquiv :=
  isSymplectomorphism_equivRealProdCLM_symm.symm

/-- The standard symplectic form on `ℂ` is invariant under multiplication by `I`. -/
lemma stdComplexSymplecticForm_invariant :
    stdComplexSymplecticForm.Invariant (AlmostComplexStructure.ofComplexModule ℂ) := by
  rw [← product_transport_equivRealProdCLM_symm_eq_ofComplexModule]
  exact (stdSymplecticForm_invariant_product (V := ℝ)).transport
    Complex.equivRealProdCLM.symm.toLinearEquiv

/-- The standard symplectic form on `ℂ` tames multiplication by `I`. -/
lemma stdComplexSymplecticForm_tames :
    stdComplexSymplecticForm.Tames (AlmostComplexStructure.ofComplexModule ℂ) := by
  rw [← product_transport_equivRealProdCLM_symm_eq_ofComplexModule]
  exact (stdSymplecticForm_tames_product (V := ℝ)).transport
    Complex.equivRealProdCLM.symm.toLinearEquiv

/-- The standard symplectic area form on `ℂ` is compatible with the standard complex structure. -/
lemma stdComplexSymplecticForm_compatible :
    stdComplexSymplecticForm.Compatible (AlmostComplexStructure.ofComplexModule ℂ) := by
  rw [← product_transport_equivRealProdCLM_symm_eq_ofComplexModule]
  exact (stdSymplecticForm_compatible_product (V := ℝ)).transport
    Complex.equivRealProdCLM.symm.toLinearEquiv

/-- Every real one-dimensional subspace of the complex plane is Lagrangian for its
standard symplectic area form. -/
theorem isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one {L : Submodule ℝ ℂ}
    (hL : Module.finrank ℝ L = 1) : stdComplexSymplecticForm.IsLagrangian L :=
  (SymplecticForm.isIsotropic_of_finrank_le_one hL.le).isLagrangian_of_finrank (by simp [hL])

/-- The standard area form paired with the standard complex structure is the norm square. -/
theorem stdComplexSymplecticForm_apply_ofComplexModule (z : ℂ) :
    stdComplexSymplecticForm z (AlmostComplexStructure.ofComplexModule ℂ z) =
      Complex.normSq z := by
  simp [stdComplexSymplecticForm_apply, AlmostComplexStructure.ofComplexModule_apply,
    Complex.normSq_apply]

/-- The metric `ω(·, I ·)` of the standard compatible triple on `ℂ` is the real inner product. -/
theorem stdComplexSymplecticForm_apply_ofComplexModule_eq_inner (v w : ℂ) :
    stdComplexSymplecticForm v (AlmostComplexStructure.ofComplexModule ℂ w) = ⟪v, w⟫_ℝ := by
  simp [stdComplexSymplecticForm_apply, AlmostComplexStructure.ofComplexModule_apply, Complex.inner]
  ring

/-- On the complex line the metric area `|v ∧ w|_g` of the standard compatible triple is the
absolute value of the area form: `|v ∧ w|² = |v|² |w|² - ⟪v, w⟫² = ω(v, w)²` is Lagrange's
identity. So the Wirtinger inequality `ω(v, w) ≤ |v ∧ w|_g` is an equality exactly when
`ω(v, w) ≥ 0`. -/
@[simp]
theorem stdComplexSymplecticForm_wedgeNorm (v w : ℂ) :
    stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) v w =
      |stdComplexSymplecticForm v w| := by
  rw [SymplecticForm.wedgeNorm_def, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [stdComplexSymplecticForm_associatedBilinForm, stdComplexSymplecticForm_apply]
  ring

/-- A real-linear map `v ↦ α v - β ⟪z, v⟫ z` of `ℂ` scales the area form by its determinant
`α (α - β |z|²)`. -/
theorem stdComplexSymplecticForm_smul_sub_smul (α β : ℝ) (z v w : ℂ) :
    stdComplexSymplecticForm (α • v - (β * ⟪z, v⟫_ℝ) • z) (α • w - (β * ⟪z, w⟫_ℝ) • z) =
      α * (α - β * ‖z‖ ^ 2) * stdComplexSymplecticForm v w := by
  simp only [stdComplexSymplecticForm_apply, Complex.inner, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Multiplication by `u` scales the area form by `‖u‖²`, the determinant of `v ↦ u v`. In
particular rotations, multiplications by complex numbers of norm one, preserve it. -/
theorem stdComplexSymplecticForm_mul_mul (u v w : ℂ) :
    stdComplexSymplecticForm (u * v) (u * w) = ‖u‖ ^ 2 * stdComplexSymplecticForm v w := by
  simp only [stdComplexSymplecticForm_apply, Complex.mul_re, Complex.mul_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

open scoped ComplexConjugate in
/-- The area spanned by `u` and `v` is `Im (conj u v)`. -/
theorem stdComplexSymplecticForm_eq_im_conj_mul (u v : ℂ) :
    stdComplexSymplecticForm u v = (conj u * v).im := by
  simp only [stdComplexSymplecticForm_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

open scoped ComplexConjugate in
/-- The area spanned by `u w` and `v w` is `‖w‖² Im (conj u v)`. -/
theorem stdComplexSymplecticForm_mul_right (u v w : ℂ) :
    stdComplexSymplecticForm (u * w) (v * w) = ‖w‖ ^ 2 * (conj u * v).im := by
  rw [mul_comm u, mul_comm v, stdComplexSymplecticForm_mul_mul,
    stdComplexSymplecticForm_eq_im_conj_mul]

private noncomputable def planeBasis (J : AlmostComplexStructure ℂ) : Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank' ![1, J 1]
    (J.linearIndependent_pair one_ne_zero) (by simp)

private theorem planeBasis_apply (J : AlmostComplexStructure ℂ) :
    ⇑(planeBasis J) = ![1, J 1] :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- A plane complex structure cannot send one to a real vector: its square is minus the identity.
Thus there are exactly two choices of orientation for the scalar coefficient chart. -/
theorem AlmostComplexStructure.im_apply_one_ne_zero (J : AlmostComplexStructure ℂ) :
    (J 1).im ≠ 0 := by
  intro h
  have he := congrArg Complex.im ((planeBasis J).sum_repr Complex.I)
  simp [Fin.sum_univ_two, planeBasis_apply, h, Complex.real_smul] at he

/-- The orientation component of a complex structure on the real plane is detected at one.
The standard area form tames exactly the component for which `Im (J 1)` is positive. -/
theorem stdComplexSymplecticForm_tames_iff_im_pos (J : AlmostComplexStructure ℂ) :
    stdComplexSymplecticForm.Tames J ↔ 0 < (J 1).im := by
  constructor
  · intro h
    simpa using h 1 one_ne_zero
  · intro h z hz
    let x := (planeBasis J).repr z 0
    let y := (planeBasis J).repr z 1
    have he : z = x • (1 : ℂ) + y • J 1 := by
      simpa [x, y, Fin.sum_univ_two, planeBasis_apply] using
        ((planeBasis J).sum_repr z).symm
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hxy
      exact hz (by simpa [hxy.1, hxy.2] using he)
    have hsq : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with hx | hy
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
    rw [he, map_add, map_smul, map_smul, J.apply_apply]
    have ha : stdComplexSymplecticForm (x • (1 : ℂ) + y • J 1)
        (x • J 1 + y • -(1 : ℂ)) = (x ^ 2 + y ^ 2) * (J 1).im := by
      simp [stdComplexSymplecticForm_apply, Complex.real_smul]
      ring
    rw [ha]
    exact mul_pos hsq h

/-- The opposite standard structure lies outside the positive component. -/
theorem stdComplexSymplecticForm_not_tames_neg :
    ¬ stdComplexSymplecticForm.Tames (-(AlmostComplexStructure.ofComplexModule ℂ)) := by
  rw [stdComplexSymplecticForm_tames_iff_im_pos]
  simp [AlmostComplexStructure.ofComplexModule_apply]

/-- Conjugating the real chart puts exactly the negative component in the positive chart.
Thus the scalar unit-disc chart is used only after choosing the complex orientation. -/
theorem stdComplexSymplecticForm_tames_transport_conj_iff (J : AlmostComplexStructure ℂ) :
    stdComplexSymplecticForm.Tames (J.transport Complex.conjCLE.toLinearEquiv) ↔
      (J 1).im < 0 := by
  rw [stdComplexSymplecticForm_tames_iff_im_pos]
  simp

/-- Every plane complex structure belongs to the positive scalar chart after either keeping
or conjugating the real coordinates. -/
theorem stdComplexSymplecticForm_tames_or_tames_transport_conj (J : AlmostComplexStructure ℂ) :
    stdComplexSymplecticForm.Tames J ∨
      stdComplexSymplecticForm.Tames (J.transport Complex.conjCLE.toLinearEquiv) := by
  rw [stdComplexSymplecticForm_tames_iff_im_pos, stdComplexSymplecticForm_tames_transport_conj_iff]
  exact (lt_or_gt_of_ne (AlmostComplexStructure.im_apply_one_ne_zero J)).symm

open scoped ComplexConjugate in
/-- Transporting a structure along complex conjugation conjugates it: `v ↦ conj (J (conj v))`. -/
theorem AlmostComplexStructure.transport_conjCLE_apply (J : AlmostComplexStructure ℂ) (v : ℂ) :
    J.transport conjCLE.toLinearEquiv v = conj (J (conj v)) := by
  rw [AlmostComplexStructure.transport_apply, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    conjCLE_symm, ContinuousLinearEquiv.coe_toLinearEquiv, conjCLE_apply, conjCLE_apply]

open ContinuousLinearMap in
open scoped RealInnerProductSpace in
/-- **The complex line is the model of a tame plane.** A complex structure `K₀` on a real plane
`V`, tamed by an antisymmetric continuous bilinear form `σ`, admits a complex-linear isomorphism
`Φ₀ : ℂ → V` pulling `σ` back to `⟪i x, y⟫_ℝ`. -/
theorem exists_frame_of_tame_of_finrank_eq_two {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = 2) {σ : V →L[ℝ] V →L[ℝ] ℝ}
    {K₀ : V →L[ℝ] V} (hK₀sq : ∀ x, K₀ (K₀ x) = -x) (hσ : ∀ x y, σ x y = -σ y x)
    (htame : ∀ x, x ≠ 0 → 0 < σ x (K₀ x)) :
    ∃ Φ₀ : ℂ →L[ℝ] V, Φ₀.IsInvertible ∧ K₀ ∘L Φ₀ = Φ₀ ∘L lsmul ℝ ℂ I ∧
      ∀ x y, σ (Φ₀ x) (Φ₀ y) = ⟪lsmul ℝ ℂ I x, y⟫ := by
  have : Nontrivial V := nontrivial_of_finrank_eq_succ hV
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hc : 0 < σ x (K₀ x) := htame x hx
  set v := (√(σ x (K₀ x)))⁻¹ • x
  have hv : σ v (K₀ v) = 1 := by
    simp only [v, map_smul, smul_apply, smul_eq_mul]
    have := Real.mul_self_sqrt hc.le
    field_simp
    linarith
  have hσ0 (y : V) : σ y y = 0 := by linarith [hσ y y]
  have hvK : σ (K₀ v) v = -1 := by rw [hσ, hv]
  set Φ₀ : ℂ →L[ℝ] V := reCLM.smulRight v + imCLM.smulRight (K₀ v)
  have hΦ₀ (z : ℂ) : Φ₀ z = z.re • v + z.im • K₀ v := by simp [Φ₀]
  have hinj : Function.Injective Φ₀ := by
    refine (injective_iff_map_eq_zero Φ₀).2 fun z hz => ?_
    have h1 := congrArg (σ v) hz
    have h2 := congrArg (σ (K₀ v)) hz
    simp only [hΦ₀, map_add, map_smul, smul_eq_mul, hσ0, hv, hvK, map_zero] at h1 h2
    apply Complex.ext <;> simp <;> linarith
  let e : ℂ ≃L[ℝ] V := (LinearMap.linearEquivOfInjective (Φ₀ : ℂ →ₗ[ℝ] V) hinj
    (by rw [Complex.finrank_real_complex, hV])).toContinuousLinearEquiv
  refine ⟨Φ₀, ⟨e, by ext z; simp [e]⟩, ?_, fun x y => ?_⟩
  · ext z
    simp only [coe_comp, Function.comp_apply, hΦ₀, map_add, map_smul, hK₀sq,
      lsmul_apply, smul_eq_mul, I_mul_re, I_mul_im, neg_smul, smul_neg]
    abel
  · simp only [hΦ₀, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, hσ0, hv, hvK, lsmul_apply,
      Complex.inner, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
    ring

end TauCeti

namespace LinearMap.BilinForm

/-- **Nonvanishing on a frame forces injectivity.** If an alternating form `B` does not vanish on
the images `L 1` and `L I` of the frame `(1, I)` under a real-linear map `L : ℂ → V`, then `L` is
injective: these images are linearly independent, since `B` is alternating, and `(1, I)` spans
`ℂ`. -/
theorem IsAlt.injective_of_apply_one_I_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsAlt) {L : ℂ →ₗ[ℝ] V}
    (h : B (L 1) (L Complex.I) ≠ 0) : Function.Injective L := by
  refine LinearMap.injective_of_linearIndependent (v := ![1, Complex.I]) ?_ ?_
  · rw [← Complex.coe_basisOneI]
    exact Complex.basisOneI.span_eq
  · convert hB.linearIndependent_pair_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero h) using 1
    ext i
    fin_cases i <;> rfl

end LinearMap.BilinForm
