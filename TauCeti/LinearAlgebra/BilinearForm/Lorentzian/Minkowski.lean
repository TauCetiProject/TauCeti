/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone

/-!
# The Minkowski form

For a real inner product space `E`, the Minkowski form on `ℝ × E` is
`((t, x), (s, y)) ↦ -t s + ⟪x, y⟫`, the orthogonal sum of the negative-definite form `-t s` on
the time axis and the inner product on the spatial factor. Its quadratic form is `-t² + ‖x‖²`.
It is the scalar product of Minkowski space `ℝ^{1+n}` in the signature convention `(−, +, …, +)`,
and the model of every Lorentzian form: it is Lorentzian exactly when `E` is finite-dimensional.
The same form, as a continuous bilinear map, is the Lorentz form `TauCeti.lorentzForm`; the
Minkowski form is its underlying bilinear form.

## Main definitions

* `TauCeti.lorentzForm`: the Lorentz form on `ℝ × E`, as a continuous bilinear map.
* `TauCeti.minkowskiForm`: the Minkowski form on `ℝ × E`, the bilinear form of `lorentzForm`.

## Main results

* `TauCeti.toBilinForm_lorentzForm`: the bilinear form of `lorentzForm` is `minkowskiForm E`.
* `TauCeti.minkowskiForm_apply_self`: `minkowskiForm E v v = -v.1 ^ 2 + ‖v.2‖ ^ 2`.
* `TauCeti.lorentzForm_smul_sub_sum_eq_neg`: contracting a linear map `L` with the Lorentz form
  in an orthonormal frame of `ℝ × E` gives `-L p`.
* `TauCeti.ker_minkowskiForm`, `TauCeti.nondegenerate_minkowskiForm`: the Minkowski form has
  trivial radical, so it is nondegenerate, in every dimension.
* `TauCeti.sigPos_minkowskiForm`, `TauCeti.sigNeg_minkowskiForm`: for finite-dimensional `E` it
  has signature `(dim E, 1)`.
* `TauCeti.isLorentzian_minkowskiForm`: the Minkowski form of a finite-dimensional inner product
  space is Lorentzian.
* `TauCeti.isLorentzian_minkowskiForm_iff`: the Minkowski form is Lorentzian exactly when `E` is
  finite-dimensional.
* `Prod.isTimelike_minkowskiForm_iff`: a vector is timelike exactly when its spatial norm
  squared is less than its time coordinate squared.
* `Prod.isNull_minkowskiForm_iff` and `Prod.isCausal_minkowskiForm_iff`:
  for a nonzero vector, the spatial norm equals or is at most the absolute time coordinate,
  respectively.
* `Prod.isTimelike_minkowskiForm_and_fst_pos_iff` and
  `Prod.isCausal_minkowskiForm_and_fst_pos_iff`: the open and closed future cones
  `‖x‖ < t` and `‖x‖ ≤ t`, `v ≠ 0`.
* `TauCeti.timeCone_minkowskiForm_of_pos`: for `t > 0`, the time cone of `(t, 0)` is the open
  future cone `‖x‖ < t`.
* `Prod.isSpacelike_minkowskiForm_iff`: the zero vector and the vectors whose spatial
  norm exceeds the absolute time coordinate are spacelike.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.3.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lorentz form with negative time direction on `ℝ × E`, as a continuous bilinear map:
`((t, x), (s, y)) ↦ ⟪x, y⟫ - t s`. -/
noncomputable def lorentzForm : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E)
      (ContinuousLinearMap.snd ℝ ℝ E) -
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E)
      (ContinuousLinearMap.fst ℝ ℝ E)

/-- Evaluation of the Lorentz form. -/
@[simp] theorem lorentzForm_apply (p q : ℝ × E) :
    lorentzForm p q = ⟪p.2, q.2⟫_ℝ - p.1 * q.1 := by
  simp [lorentzForm, mul_comm]

/-- The Lorentz form is symmetric. -/
theorem lorentzForm_comm (p q : ℝ × E) : lorentzForm p q = lorentzForm q p := by
  simp [real_inner_comm, mul_comm]

/-- A linear map `L` on `ℝ × E`, contracted with the Lorentz form in an orthonormal frame
`(1, 0), (0, b₁), …` of `ℝ × E`, gives `-L p`:
`η(p, (1, 0)) • L(1, 0) - ∑ᵢ η(p, (0, bᵢ)) • L(0, bᵢ) = -L p`. -/
theorem lorentzForm_smul_sub_sum_eq_neg {ι F : Type*} [Fintype ι] [AddCommGroup F]
    [Module ℝ F] (p : ℝ × E) (b : OrthonormalBasis ι ℝ E) (L : ℝ × E →ₗ[ℝ] F) :
    lorentzForm p (1, 0) • L (1, 0) - ∑ i, lorentzForm p (0, b i) • L (0, b i) = -L p := by
  have hp : p = p.1 • ((1 : ℝ), (0 : E)) + ∑ i, ⟪b i, p.2⟫_ℝ • ((0 : ℝ), b i) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, b.sum_repr']
  conv_rhs => rw [hp, map_add, map_smul, map_sum]
  simp_rw [map_smul]
  simp only [lorentzForm_apply, inner_zero_right, mul_one, mul_zero, zero_sub, sub_zero, neg_smul,
    real_inner_comm (b _) p.2]
  abel

variable (E) in
/-- The Minkowski form on `ℝ × E`: `((t, x), (s, y)) ↦ -t s + ⟪x, y⟫`, the bilinear form of the
Lorentz form `TauCeti.lorentzForm`. -/
noncomputable def minkowskiForm : LinearMap.BilinForm ℝ (ℝ × E) :=
  lorentzForm.toBilinForm

/-- The bilinear form of the Lorentz form is the Minkowski form. -/
theorem toBilinForm_lorentzForm : (lorentzForm (E := E)).toBilinForm = minkowskiForm E :=
  (rfl)

@[simp]
theorem minkowskiForm_apply (v w : ℝ × E) :
    minkowskiForm E v w = -(v.1 * w.1) + ⟪v.2, w.2⟫_ℝ := by
  simp [minkowskiForm, neg_add_eq_sub]

/-- The quadratic form of the Minkowski form is `-t² + ‖x‖²`. -/
theorem minkowskiForm_apply_self (v : ℝ × E) : minkowskiForm E v v = -v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  simp [sq]

/-- The Minkowski form is symmetric. -/
theorem isSymm_minkowskiForm : (minkowskiForm E).IsSymm :=
  ⟨fun v w ↦ by
    rw [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, lorentzForm_comm]⟩

/-- The Minkowski form has trivial radical, in every dimension. -/
@[simp]
theorem ker_minkowskiForm : LinearMap.ker (minkowskiForm E) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have hv' := LinearMap.mem_ker.mp hv
  have h1 : v.1 = 0 := by simpa using congr($hv' (1, 0))
  have h2 : v.2 = 0 := by simpa using congr($hv' (0, v.2))
  exact Prod.ext h1 h2

/-- The Minkowski form is nondegenerate, in every dimension. -/
theorem nondegenerate_minkowskiForm : (minkowskiForm E).Nondegenerate :=
  (LinearMap.BilinForm.isSymm_iff.1 isSymm_minkowskiForm).isRefl.nondegenerate_iff_separatingLeft.2
    (LinearMap.separatingLeft_iff_ker_eq_bot.2 ker_minkowskiForm)

/-- The Minkowski form of a finite-dimensional inner product space is Lorentzian: the time
direction `(1, 0)` has square `-1` and the form is the inner product on its orthogonal complement
`0 × E`. -/
theorem isLorentzian_minkowskiForm [FiniteDimensional ℝ E] : (minkowskiForm E).IsLorentzian := by
  refine LinearMap.BilinForm.isLorentzian_iff_exists_apply_self_neg.mpr
    ⟨isSymm_minkowskiForm, (1, 0), by simp, fun w hw hw0 ↦ ?_⟩
  have hw1 : w.1 = 0 := by simpa using hw
  have hw2 : w.2 ≠ 0 := fun h ↦ hw0 (Prod.ext hw1 h)
  rw [minkowskiForm_apply_self, hw1]
  simpa using pow_pos (norm_pos_iff.mpr hw2) 2

/-- The Minkowski form of a finite-dimensional inner product space has negative index one. -/
@[simp]
theorem sigNeg_minkowskiForm [FiniteDimensional ℝ E] :
    sigNeg (minkowskiForm E).toQuadraticMap = 1 :=
  isLorentzian_minkowskiForm.sigNeg_eq_one

/-- The Minkowski form of a finite-dimensional inner product space `E` has positive index
`dim E`: its signature is `(dim E, 1)`. -/
@[simp]
theorem sigPos_minkowskiForm [FiniteDimensional ℝ E] :
    sigPos (minkowskiForm E).toQuadraticMap = Module.finrank ℝ E := by
  have h := isLorentzian_minkowskiForm.sigPos_add_one (b := minkowskiForm E)
  rw [Module.finrank_prod, Module.finrank_self, add_comm 1] at h
  exact Nat.add_right_cancel h

/-- The Minkowski form is Lorentzian exactly when the spatial factor is finite-dimensional. -/
theorem isLorentzian_minkowskiForm_iff :
    (minkowskiForm E).IsLorentzian ↔ FiniteDimensional ℝ E := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isLorentzian_minkowskiForm⟩
  have := h.finiteDimensional
  exact Module.Finite.of_surjective (LinearMap.snd ℝ ℝ E) LinearMap.snd_surjective

-- Not a `simp` lemma: keep `IsTimelike` abstract unless coordinates are explicitly requested.
/-- Timelikeness for `minkowskiForm` is equivalent to the spatial norm squared being less than
  the time coordinate squared. -/
theorem _root_.Prod.isTimelike_minkowskiForm_iff (v : ℝ × E) :
    (minkowskiForm E).IsTimelike v ↔ ‖v.2‖ ^ 2 < v.1 ^ 2 := by
  rw [LinearMap.BilinForm.isTimelike_iff, minkowskiForm_apply_self]
  rw [add_comm]
  norm_num [sub_eq_add_neg]

/-- A vector is null for `minkowskiForm` exactly when it is nonzero and its spatial norm
equals the absolute value of its time coordinate.

This is intentionally not @[simp]: keep `IsNull` abstract unless coordinates are requested. -/
theorem _root_.Prod.isNull_minkowskiForm_iff (v : ℝ × E) :
    (minkowskiForm E).IsNull v ↔ ‖v.2‖ = |v.1| ∧ v ≠ 0 := by
  rw [LinearMap.BilinForm.isNull_iff, minkowskiForm_apply_self, neg_add_eq_sub, sub_eq_zero]
  rw [sq_eq_sq_iff_abs_eq_abs, abs_norm]

/-- A vector is causal for `minkowskiForm` exactly when it is nonzero and its spatial norm
is at most the absolute value of its time coordinate.

This is intentionally not @[simp]: keep `IsCausal` abstract unless coordinates are requested. -/
theorem _root_.Prod.isCausal_minkowskiForm_iff (v : ℝ × E) :
    (minkowskiForm E).IsCausal v ↔ ‖v.2‖ ≤ |v.1| ∧ v ≠ 0 := by
  rw [LinearMap.BilinForm.isCausal_iff, minkowskiForm_apply_self, neg_add_eq_sub,
    sub_nonpos]
  rw [sq_le_sq, abs_norm]

/-- A vector is timelike for `minkowskiForm` with positive time coordinate exactly when its
spatial norm is less than its time coordinate: the open future cone `‖x‖ < t`. -/
theorem _root_.Prod.isTimelike_minkowskiForm_and_fst_pos_iff (v : ℝ × E) :
    (minkowskiForm E).IsTimelike v ∧ 0 < v.1 ↔ ‖v.2‖ < v.1 := by
  rw [Prod.isTimelike_minkowskiForm_iff]
  refine ⟨fun ⟨h, h1⟩ ↦ (pow_lt_pow_iff_left₀ (norm_nonneg _) h1.le two_ne_zero).mp h,
    fun h ↦ ⟨pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero, (norm_nonneg _).trans_lt h⟩⟩

/-- For `t > 0`, the time cone of `(t, 0)` for `minkowskiForm` is the open future cone
`{q | ‖q.2‖ < q.1}`. -/
theorem timeCone_minkowskiForm_of_pos {t : ℝ} (ht : 0 < t) :
    (minkowskiForm E).timeCone (t, (0 : E)) = {q : ℝ × E | ‖q.2‖ < q.1} := by
  ext q
  rw [LinearMap.BilinForm.mem_timeCone, Set.mem_ofPred_eq,
    ← Prod.isTimelike_minkowskiForm_and_fst_pos_iff, minkowskiForm_apply, inner_zero_left,
    add_zero, neg_lt_zero, mul_pos_iff_of_pos_left ht]

/-- A vector is causal for `minkowskiForm` with positive time coordinate exactly when it is
nonzero and its spatial norm is at most its time coordinate: the closed future cone
`‖x‖ ≤ t` without the origin. -/
theorem _root_.Prod.isCausal_minkowskiForm_and_fst_pos_iff (v : ℝ × E) :
    (minkowskiForm E).IsCausal v ∧ 0 < v.1 ↔ ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  rw [Prod.isCausal_minkowskiForm_iff]
  constructor
  · rintro ⟨⟨h, hv⟩, h1⟩
    exact ⟨h.trans_eq (abs_of_pos h1), hv⟩
  · rintro ⟨h, hv⟩
    -- A nonzero vector with `‖x‖ ≤ t` has `0 < t`, since `t = 0` would force `x = 0`.
    have h1 : 0 < v.1 := by
      refine ((norm_nonneg _).trans h).lt_of_ne fun h0 ↦ hv (Prod.ext h0.symm ?_)
      exact norm_le_zero_iff.mp (h.trans_eq h0.symm)
    exact ⟨⟨h.trans_eq (abs_of_pos h1).symm, hv⟩, h1⟩

/-- A vector is spacelike for `minkowskiForm` exactly when it is zero or its spatial norm
exceeds the absolute value of its time coordinate.

This is intentionally not @[simp]: keep `IsSpacelike` abstract unless coordinates are requested. -/
theorem _root_.Prod.isSpacelike_minkowskiForm_iff (v : ℝ × E) :
    (minkowskiForm E).IsSpacelike v ↔ |v.1| < ‖v.2‖ ∨ v = 0 := by
  rw [LinearMap.BilinForm.isSpacelike_iff, minkowskiForm_apply_self, neg_add_eq_sub,
    sub_pos]
  rw [sq_lt_sq, abs_norm]

end TauCeti
