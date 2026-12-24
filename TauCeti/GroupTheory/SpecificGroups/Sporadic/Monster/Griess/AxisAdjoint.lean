/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.Griess.Even
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The adjoint of an axis on the even part of the Griess algebra

The Monster attaches to its involution `x_r`, for a short element `r` of Conway's group `Q_x`,
the *axis* `v = 1 / 2 (λ_r ⊗ λ_r) - 2 X_r` of the Griess algebra
(`TauCeti.BinaryGolay.griessAxis`). The involution is recovered from its axis: the multiplication
by `v` is diagonalizable with the eigenvalues `16`, `0`, `4` and `1 / 2`, and `x_r` negates the
eigenspace for the eigenvalue `1 / 2` and fixes the three others. This is the correspondence
between the `2A` involutions of the Monster and the axes of the Griess algebra.

This file proves these statements on the even part `300_x ⊕ 98280_x` of the Griess algebra
(`TauCeti.BinaryGolay.GriessEven`), which contains the axes of the involutions `x_r`. In Conway's
construction the involution `x_r` fixes the summand `300_x` and acts on `98280_x` by the
conjugation by `r`, which multiplies Conway's vector `X_s` by the sign `(-1) ^ ⟨λ_r, λ_s⟩`. The
eigenvectors of the multiplication by `v` are:

```
eigenvalue  eigenvectors
16          v = 1 / 2 (λ_r ⊗ λ_r) - 2 X_r
0           1 / 2 (λ_r ⊗ λ_r) + 2 X_r, the axis of x_{-1} r
4           λ_r ⊗ y + y ⊗ λ_r for a vector y orthogonal to λ_r
0           the self-adjoint endomorphisms annihilating λ_r
0           X_s + X_{r s} when r s is short
4           X_s - X_{r s} when r s is short
1 / 2       X_s when r and s do not commute
0           X_s when r and s commute, r s is not short and s is neither r nor x_{-1} r
```

Minimal vectors `λ_r` and `λ_s` of the Leech lattice above `r` and `s` have inner product `±2`
in the rows with `r s` short, an odd inner product when `r` and `s` do not commute, and are
orthogonal in the last row.

The vectors `(0, f)` whose function `f` is negated by the conjugation by `r` are eigenvectors
with eigenvalue `1 / 2`: these functions vanish at the elements of `Q_x` commuting with `r`. A
vector `(A, f)` whose function is fixed by the conjugation is a sum of eigenvectors with the
eigenvalues `16`, `0` and `4`. To see this, subtract its components along `λ_r ⊗ λ_r` and
`X_r`, which are combinations of the first two rows of the table. On the remaining vectors `b`,
those with `tr(A (λ_r ⊗ λ_r)) = 0` and `f(r) = 0`, the multiplication `T` by `v` satisfies
`T (T b) = 4 T b`, so `b` is the sum of `b - T b / 4`, which `T` annihilates, and `T b / 4`, an
eigenvector with eigenvalue `4`. Since the eigenspaces of an endomorphism are independent, the
two kinds of vectors are exactly the eigenspace for `1 / 2` and the sum of the three other
eigenspaces.

## Main results

* `TauCeti.BinaryGolay.coe_fst_griessEvenMul_griessAxis`,
  `TauCeti.BinaryGolay.snd_griessEvenMul_griessAxis_apply`: the two components of the product of
  an axis with a vector.
* `TauCeti.BinaryGolay.griessEvenMul_griessAxis_shortVector_of_not_commute`,
  `TauCeti.BinaryGolay.griessEvenMul_griessAxis_shortVector_sub_shortVector_mul`,
  `TauCeti.BinaryGolay.griessEvenMul_griessAxis_shortVector_add_shortVector_mul`,
  `TauCeti.BinaryGolay.griessEvenMul_griessAxis_shortVector_eq_zero_of_commute_of_mul_notMem`:
  the eigenvectors in `98280_x`.
* `TauCeti.BinaryGolay.griessEvenMul_griessAxis_operator_eq_zero`,
  `TauCeti.BinaryGolay.griessEvenMul_griessAxis_operator_of_eq_smulRight_add_smulRight`: the
  eigenvectors in `300_x`.
* `TauCeti.BinaryGolay.griessEvenMul_griessAxis_griessAxis_ofLoop_neg_one_mul`,
  `TauCeti.BinaryGolay.griessEvenForm_griessAxis_griessAxis_ofLoop_neg_one_mul`: the axes of `r`
  and `x_{-1} r` have product zero and are orthogonal.
* `TauCeti.BinaryGolay.mem_eigenspace_griessEvenMul_griessAxis_half_iff`: the eigenspace for
  `1 / 2` consists of the vectors `(0, f)` with `f` negated by the conjugation by `r`.
* `TauCeti.BinaryGolay.mem_sup_eigenspace_griessEvenMul_griessAxis_iff`: the sum of the
  eigenspaces for `16`, `0` and `4` consists of the vectors `(A, f)` with `f` fixed by the
  conjugation by `r`.
* `TauCeti.BinaryGolay.sup_eigenspace_griessEvenMul_griessAxis_eq_top`: the four eigenspaces
  span the even part of the Griess algebra.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §§12 and 14.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1, Lemma 2.4.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable {θ : LoopFactorSet code}

/-! ### The product of an axis with a vector -/

/-- The component in `300_x` of the product of the axis `v` of a short element `r` with a vector
`(A, f)` of the even part of the Griess algebra is `P A + A P - 2 f(r) P`, for the operator
`P = λ_r ⊗ λ_r`. -/
theorem coe_fst_griessEvenMul_griessAxis (r : shortElements θ) (a : GriessEven θ) :
    ((griessEvenMul θ (griessAxis θ r) a).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * a.1 + a.1 * shortOperator θ r -
        (2 * (a.2 : DiagonalExtension θ → ℚ) r) •
          (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) := by
  classical
  have := Fintype.ofFinite (DiagonalExtension θ)
  have ha := apply_map_of_mem_oddSupported a.2.property (r : DiagonalExtension θ)
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) fun u ↦ (a.2 : DiagonalExtension θ → ℚ) u •
      (shortOperator θ u : Module.End ℚ (Fin 24 → ℚ))
  simp only [ha, shortOperator_ofLoop_neg_one_mul, one_smul] at hsum
  rw [coe_fst_griessEvenMul]
  simp only [fst_griessAxis, snd_griessAxis, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, mul_smul, ← Finset.smul_sum, coe_shortVector r, hsum, smul_mul_assoc,
    mul_smul_comm]
  module

/-- The component in `98280_x` of the product of the axis `v` of a short element `r` with a
vector `(A, f)` of the even part of the Griess algebra: its value at `t` is
`1 / 2 tr((λ_r ⊗ λ_r) (λ_t ⊗ λ_t)) f(t) - 2 tr(A (λ_t ⊗ λ_t)) X_r(t)`, minus `2 f(r t)` when `t`
is short. -/
theorem snd_griessEvenMul_griessAxis_apply (r : shortElements θ) (a : GriessEven θ)
    (t : DiagonalExtension θ) :
    ((griessEvenMul θ (griessAxis θ r) a).2 : DiagonalExtension θ → ℚ) t =
      1 / 2 * LinearMap.trace ℚ (Fin 24 → ℚ)
          ((shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ t) *
          (a.2 : DiagonalExtension θ → ℚ) t -
        2 * LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
          (shortVector ℚ θ r : DiagonalExtension θ → ℚ) t -
        2 * (shortElements θ).indicator
          (fun t ↦ (a.2 : DiagonalExtension θ → ℚ) ((r : DiagonalExtension θ) * t)) t := by
  classical
  have := Fintype.ofFinite (DiagonalExtension θ)
  -- The convolution of `X_r` with `f` is `t ↦ 2 f(r t)`.
  have hsum (t : DiagonalExtension θ) :
      ∑ s, (shortVector ℚ θ r : DiagonalExtension θ → ℚ) s *
          (a.2 : DiagonalExtension θ → ℚ) (s⁻¹ * t) =
        2 * (a.2 : DiagonalExtension θ → ℚ) ((r : DiagonalExtension θ) * t) := by
    have h := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
      (1 : ℚ) fun u ↦ (a.2 : DiagonalExtension θ → ℚ) (u⁻¹ * t)
    have h1 := inv_eq_self_of_mem_shortElements r.property
    have h2 := inv_eq_self_of_mem_shortElements
      (ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property)
    simp only [h1, h2, mul_assoc, apply_map_of_mem_oddSupported a.2.property, smul_eq_mul,
      one_mul, sub_neg_eq_add] at h
    rw [coe_shortVector r, h, two_mul]
  rw [snd_griessEvenMul_apply]
  simp only [fst_griessAxis, snd_griessAxis, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, hsum, smul_mul_assoc, map_smul]
  by_cases ht : t ∈ shortElements θ <;> simp [ht] <;> ring

/-- The product of the axis `v` of a short element `r` with Conway's vector `X_s` is
`1 / 2 tr((λ_r ⊗ λ_r) (λ_s ⊗ λ_s)) X_s - 2 X_r * X_s`. -/
theorem griessEvenMul_griessAxis_shortVector (r s : shortElements θ) :
    griessEvenMul θ (griessAxis θ r) (0, shortVector ℚ θ s) =
      (1 / 2 * LinearMap.trace ℚ (Fin 24 → ℚ)
          ((shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ s)) •
            ((0, shortVector ℚ θ s) : GriessEven θ) +
        (-2 : ℚ) • griessEvenMul θ (0, shortVector ℚ θ r) (0, shortVector ℚ θ s) := by
  simp only [griessAxis_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    griessEvenMul_operator_shortVector]
  refine Prod.ext ?_ ?_ <;> simp [mul_smul]
  module

/-- The component in `300_x` of the product of the axis of a short element `r` with a
self-adjoint endomorphism `A` is `P A + A P`, for the operator `P = λ_r ⊗ λ_r`. -/
theorem coe_fst_griessEvenMul_griessAxis_operator (r : shortElements θ)
    (A : leechLattice.form.selfAdjointSubmodule) :
    ((griessEvenMul θ (griessAxis θ r) (A, 0)).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * A + A * shortOperator θ r := by
  simp [coe_fst_griessEvenMul_griessAxis]

/-- The component in `98280_x` of the product of the axis of a short element `r` with a
self-adjoint endomorphism `A` is `-2 tr(A (λ_r ⊗ λ_r)) X_r`. -/
theorem snd_griessEvenMul_griessAxis_operator (r : shortElements θ)
    (A : leechLattice.form.selfAdjointSubmodule) :
    (griessEvenMul θ (griessAxis θ r) (A, 0)).2 =
      (-2 * LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ r)) • shortVector ℚ θ r := by
  rw [griessEvenMul_comm, griessAxis_eq]
  simp only [map_add, map_smul, griessEvenMul_operator_shortVector, Prod.snd_add, Prod.smul_snd,
    snd_griessEvenMul_operator_operator]
  module

/-! ### The eigenvectors in `98280_x` -/

/-- **Conway's vector `X_s` of a short element `s` that does not commute with `r` is an
eigenvector of the axis of `r` with eigenvalue `1 / 2`.** Minimal vectors of the Leech lattice
above `r` and `s` have inner product `1` or `-1`. -/
theorem griessEvenMul_griessAxis_shortVector_of_not_commute (r s : shortElements θ)
    (h : ¬Commute (r : DiagonalExtension θ) s) :
    griessEvenMul θ (griessAxis θ r) (0, shortVector ℚ θ s) =
      (1 / 2 : ℚ) • ((0, shortVector ℚ θ s) : GriessEven θ) := by
  have h1 : (r : DiagonalExtension θ) ≠ s := fun h' ↦ h (h' ▸ Commute.refl _)
  have h2 : (r : DiagonalExtension θ) ≠ DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ) :=
    fun h' ↦ h (h' ▸ DiagonalExtension.commute_ofLoop_neg_one_mul_self _)
  rw [griessEvenMul_griessAxis_shortVector,
    trace_shortOperator_mul_shortOperator_of_not_commute r.property s.property h,
    griessEvenMul_shortVector_shortVector_eq_zero_of_mul_notMem_of_ne_of_ne_ofLoop_neg_one_mul r s
      (fun hrs ↦ h (mul_comm_of_mem_shortElements_of_mul_mem r.property s.property hrs)) h1 h2]
  module

/-- **The product of the axis of a short element `r` with Conway's vector `X_s` is
`2 X_s - 2 X_{r s}` when `r s` is short.** Minimal vectors of the Leech lattice above `r` and `s`
have inner product `2` or `-2`. -/
theorem griessEvenMul_griessAxis_shortVector_of_mul_mem_shortElements (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∈ shortElements θ) :
    griessEvenMul θ (griessAxis θ r) (0, shortVector ℚ θ s) =
      (2 : ℚ) • ((0, shortVector ℚ θ s) : GriessEven θ) +
        (-2 : ℚ) • ((0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) : GriessEven θ) := by
  rw [griessEvenMul_griessAxis_shortVector,
    trace_shortOperator_mul_shortOperator_of_mul_mem_shortElements r.property s.property hrs,
    griessEvenMul_shortVector_shortVector_of_mul_mem_shortElements r s hrs]
  module

/-- **Conway's vector `X_s` of a short element `s` commuting with `r` is annihilated by the axis
of `r`** when `r s` is not short and `s` is neither `r` nor `x_{-1} r`. Minimal vectors of the
Leech lattice above `r` and `s` are orthogonal. -/
theorem griessEvenMul_griessAxis_shortVector_eq_zero_of_commute_of_mul_notMem
    (r s : shortElements θ) (hc : Commute (r : DiagonalExtension θ) s)
    (hrs : (r : DiagonalExtension θ) * s ∉ shortElements θ) (h1 : (r : DiagonalExtension θ) ≠ s)
    (h2 : (r : DiagonalExtension θ) ≠ DiagonalExtension.ofLoop (-1) * (s : DiagonalExtension θ)) :
    griessEvenMul θ (griessAxis θ r) (0, shortVector ℚ θ s) = 0 := by
  rw [griessEvenMul_griessAxis_shortVector,
    trace_shortOperator_mul_shortOperator_eq_zero_of_commute_of_mul_notMem r.property s.property
      hc hrs h1 h2,
    griessEvenMul_shortVector_shortVector_eq_zero_of_mul_notMem_of_ne_of_ne_ofLoop_neg_one_mul r s
      hrs h1 h2]
  module

/-- When `r s` is short, the product of the axis of `r` with Conway's vector `X_{r s}` is
`2 X_{r s} - 2 X_s`. -/
private theorem griessEvenMul_griessAxis_shortVector_mul (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∈ shortElements θ) :
    griessEvenMul θ (griessAxis θ r) (0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) =
      (2 : ℚ) • ((0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) : GriessEven θ) +
        (-2 : ℚ) • ((0, shortVector ℚ θ s) : GriessEven θ) := by
  have hs : (r : DiagonalExtension θ) * ((r : DiagonalExtension θ) * s) = s := by
    rw [← mul_assoc, mul_self_eq_one_of_mem_shortElements r.property, one_mul]
  have h := griessEvenMul_griessAxis_shortVector_of_mul_mem_shortElements r
    ⟨(r : DiagonalExtension θ) * s, hrs⟩ (by rw [hs]; exact s.property)
  simpa only [hs, Subtype.coe_eta] using h

/-- **The difference `X_s - X_{r s}` is an eigenvector of the axis of `r` with eigenvalue `4`**
when `r s` is short. -/
theorem griessEvenMul_griessAxis_shortVector_sub_shortVector_mul (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∈ shortElements θ) :
    griessEvenMul θ (griessAxis θ r)
        (0, shortVector ℚ θ s - shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) =
      (4 : ℚ) • ((0, shortVector ℚ θ s - shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) :
        GriessEven θ) := by
  have h0 : ((0, shortVector ℚ θ s - shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) :
      GriessEven θ) = (0, shortVector ℚ θ s) +
        (-1 : ℚ) • ((0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) : GriessEven θ) := by
    refine Prod.ext ?_ ?_ <;> simp
    module
  rw [h0, map_add, map_smul, griessEvenMul_griessAxis_shortVector_of_mul_mem_shortElements r s hrs,
    griessEvenMul_griessAxis_shortVector_mul r s hrs]
  module

/-- **The sum `X_s + X_{r s}` is annihilated by the axis of `r`** when `r s` is short. -/
theorem griessEvenMul_griessAxis_shortVector_add_shortVector_mul (r s : shortElements θ)
    (hrs : (r : DiagonalExtension θ) * s ∈ shortElements θ) :
    griessEvenMul θ (griessAxis θ r)
      (0, shortVector ℚ θ s + shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) = 0 := by
  have h0 : ((0, shortVector ℚ θ s + shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) :
      GriessEven θ) = (0, shortVector ℚ θ s) +
        ((0, shortVector ℚ θ ⟨(r : DiagonalExtension θ) * s, hrs⟩) : GriessEven θ) := by
    simp
  rw [h0, map_add, griessEvenMul_griessAxis_shortVector_of_mul_mem_shortElements r s hrs,
    griessEvenMul_griessAxis_shortVector_mul r s hrs]
  module

/-- The product of the axis of a short element `r` with Conway's vector `X_r` is
`-2 (λ_r ⊗ λ_r) + 8 X_r`. -/
@[simp]
theorem griessEvenMul_griessAxis_shortVector_self (r : shortElements θ) :
    griessEvenMul θ (griessAxis θ r) (0, shortVector ℚ θ r) =
      (-2 : ℚ) • ((shortOperator θ r, 0) : GriessEven θ) +
        (8 : ℚ) • ((0, shortVector ℚ θ r) : GriessEven θ) := by
  rw [griessEvenMul_griessAxis_shortVector, trace_shortOperator_mul_self r.property,
    griessEvenMul_shortVector_self]
  module

/-! ### The opposite axis -/

/-- The axis of the short element `x_{-1} r` is the axis of `r` plus `4 X_r`. -/
private theorem griessAxis_ofLoop_neg_one_mul_eq_add (r : shortElements θ) :
    griessAxis θ ⟨DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ),
        ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩ =
      griessAxis θ r + (4 : ℚ) • ((0, shortVector ℚ θ r) : GriessEven θ) := by
  rw [griessAxis_ofLoop_neg_one_mul, griessAxis_eq]
  module

/-- **The axes of the short elements `r` and `x_{-1} r` have product zero.** -/
@[simp]
theorem griessEvenMul_griessAxis_griessAxis_ofLoop_neg_one_mul (r : shortElements θ) :
    griessEvenMul θ (griessAxis θ r)
      (griessAxis θ ⟨DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ),
        ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩) = 0 := by
  rw [griessAxis_ofLoop_neg_one_mul_eq_add, map_add, map_smul, griessEvenMul_griessAxis_self,
    griessEvenMul_griessAxis_shortVector_self, griessAxis_eq]
  module

/-- **The axes of the short elements `r` and `x_{-1} r` are orthogonal.** -/
@[simp]
theorem griessEvenForm_griessAxis_griessAxis_ofLoop_neg_one_mul (r : shortElements θ) :
    griessEvenForm θ (griessAxis θ r)
      (griessAxis θ ⟨DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ),
        ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩) = 0 := by
  rw [griessAxis_ofLoop_neg_one_mul_eq_add, map_add, map_smul, griessEvenForm_griessAxis_self,
    (isSymm_griessEvenForm θ).eq]
  simp
  norm_num

/-! ### The eigenvectors in `300_x` -/

/-- **A self-adjoint endomorphism annihilating `λ_r` is annihilated by the axis of `r`.** -/
theorem griessEvenMul_griessAxis_operator_eq_zero {r : shortElements θ} {u : leechLattice}
    (hu : u ∈ leechLattice.vectorsOfNorm 4)
    (hr : (leechModTwoHom θ r).toAdd = Submodule.Quotient.mk u)
    {A : leechLattice.form.selfAdjointSubmodule}
    (hA : (A : Module.End ℚ (Fin 24 → ℚ)) (u : Fin 24 → ℚ) = 0) :
    griessEvenMul θ (griessAxis θ r) (A, 0) = 0 := by
  have hadj := (LinearMap.mem_selfAdjointSubmodule _).mp A.property
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [coe_fst_griessEvenMul_griessAxis_operator, coe_shortOperator_eq_smulRight hu hr]
    refine LinearMap.ext fun x ↦ ?_
    have h1 : leechLattice.form (u : Fin 24 → ℚ) ((A : Module.End ℚ (Fin 24 → ℚ)) x) = 0 := by
      rw [← hadj (u : Fin 24 → ℚ) x, hA, map_zero, LinearMap.zero_apply]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smulRight_apply, h1, map_smul,
      hA, zero_smul, smul_zero, add_zero, Prod.fst_zero, ZeroMemClass.coe_zero,
      LinearMap.zero_apply]
  · rw [snd_griessEvenMul_griessAxis_operator, trace_mul_shortOperator hu hr, hA]
    simp

/-- **The operator `λ_r ⊗ y + y ⊗ λ_r` of a vector `y` orthogonal to `λ_r` is an eigenvector of
the axis of `r` with eigenvalue `4`.** -/
theorem griessEvenMul_griessAxis_operator_of_eq_smulRight_add_smulRight {r : shortElements θ}
    {u : leechLattice} (hu : u ∈ leechLattice.vectorsOfNorm 4)
    (hr : (leechModTwoHom θ r).toAdd = Submodule.Quotient.mk u) {y : Fin 24 → ℚ}
    (hy : leechLattice.form (u : Fin 24 → ℚ) y = 0) {A : leechLattice.form.selfAdjointSubmodule}
    (hA : (A : Module.End ℚ (Fin 24 → ℚ)) = (leechLattice.form (u : Fin 24 → ℚ)).smulRight y +
      (leechLattice.form y).smulRight (u : Fin 24 → ℚ)) :
    griessEvenMul θ (griessAxis θ r) (A, 0) = (4 : ℚ) • ((A, 0) : GriessEven θ) := by
  have hy' : leechLattice.form y (u : Fin 24 → ℚ) = 0 := by rw [leechLattice.isSymm.eq, hy]
  have hn : leechLattice.form (u : Fin 24 → ℚ) (u : Fin 24 → ℚ) = 4 := by
    rw [← leechLattice.norm_apply, IntegralLattice.mem_vectorsOfNorm.mp hu]
  have hAu : (A : Module.End ℚ (Fin 24 → ℚ)) (u : Fin 24 → ℚ) = (4 : ℚ) • y := by
    simp only [hA, LinearMap.add_apply, LinearMap.smulRight_apply, hn, hy', zero_smul, add_zero]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [coe_fst_griessEvenMul_griessAxis_operator, coe_shortOperator_eq_smulRight hu hr]
    refine LinearMap.ext fun x ↦ ?_
    have h2 : (A : Module.End ℚ (Fin 24 → ℚ)) x = leechLattice.form (u : Fin 24 → ℚ) x • y +
        leechLattice.form y x • (u : Fin 24 → ℚ) := by
      simp only [hA, LinearMap.add_apply, LinearMap.smulRight_apply]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul,
      map_add, hAu, Prod.smul_fst, Submodule.coe_smul, LinearMap.smul_apply, h2, hy, hn]
    module
  · rw [snd_griessEvenMul_griessAxis_operator, trace_mul_shortOperator hu hr, hAu, map_smul, hy]
    simp

/-! ### The eigenspaces -/

/-- A function of `98280_x` vanishes at `r t` for a short element `r` and an element `t` of `Q_x`
that does not commute with `r`, when `t` is short: the product `r t` is then not short. -/
private theorem indicator_apply_mul_eq_zero_of_not_commute (r : shortElements θ)
    (f : shortModule ℚ θ) {t : DiagonalExtension θ} (h : ¬Commute t (r : DiagonalExtension θ)) :
    (shortElements θ).indicator
      (fun t ↦ (f : DiagonalExtension θ → ℚ) ((r : DiagonalExtension θ) * t)) t = 0 := by
  by_cases ht : t ∈ shortElements θ
  · rw [Set.indicator_of_mem ht]
    exact apply_eq_zero_of_mem_oddSupported f.property fun hrt ↦
      h (mul_comm_of_mem_shortElements_of_mul_mem r.property ht hrt).symm
  · exact Set.indicator_of_notMem ht _

/-- **A function of `98280_x` vanishing at the elements of `Q_x` that commute with `r` is an
eigenvector of the axis of `r` with eigenvalue `1 / 2`.** -/
private theorem griessEvenMul_griessAxis_of_forall_commute (r : shortElements θ)
    (f : shortModule ℚ θ)
    (hf : ∀ x, Commute x (r : DiagonalExtension θ) → (f : DiagonalExtension θ → ℚ) x = 0) :
    griessEvenMul θ (griessAxis θ r) (0, f) = (1 / 2 : ℚ) • ((0, f) : GriessEven θ) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · simp [coe_fst_griessEvenMul_griessAxis, hf r (Commute.refl _)]
  · have hind : (shortElements θ).indicator
        (fun t ↦ (f : DiagonalExtension θ → ℚ) ((r : DiagonalExtension θ) * t)) t = 0 := by
      by_cases hc : Commute t (r : DiagonalExtension θ)
      · exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hf _ ((Commute.refl _).mul_left hc)
      · exact indicator_apply_mul_eq_zero_of_not_commute r f hc
    rw [snd_griessEvenMul_griessAxis_apply, hind]
    by_cases hc : Commute t (r : DiagonalExtension θ)
    · simp [hf t hc]
    by_cases ht : t ∈ shortElements θ
    · simp [trace_shortOperator_mul_shortOperator_of_not_commute r.property ht
        fun h ↦ hc h.symm]
    · simp [apply_eq_zero_of_mem_oddSupported f.property ht]

/-- The vectors `(A, f)` of the even part of the Griess algebra with `tr(A (λ_r ⊗ λ_r)) = 0` and
`f(r) = 0`, whose function `f` vanishes at the elements of `Q_x` that do not commute with `r`.
On these vectors the square of the multiplication `T` by the axis of `r` is `4 T`. -/
private def IsAxisComplement (r : shortElements θ) (a : GriessEven θ) : Prop :=
  LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ r) = 0 ∧
    (a.2 : DiagonalExtension θ → ℚ) r = 0 ∧
    ∀ x, ¬Commute x (r : DiagonalExtension θ) → (a.2 : DiagonalExtension θ → ℚ) x = 0

/-- The component in `98280_x` of the product of the axis of `r` with a vector `(A, f)` such that
`tr(A (λ_r ⊗ λ_r)) = 0`. -/
private theorem snd_griessEvenMul_griessAxis_apply_of_trace_eq_zero (r : shortElements θ)
    (a : GriessEven θ) (h : LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ r) = 0)
    (t : DiagonalExtension θ) :
    ((griessEvenMul θ (griessAxis θ r) a).2 : DiagonalExtension θ → ℚ) t =
      1 / 2 * LinearMap.trace ℚ (Fin 24 → ℚ)
          ((shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ t) *
          (a.2 : DiagonalExtension θ → ℚ) t -
        2 * (shortElements θ).indicator
          (fun t ↦ (a.2 : DiagonalExtension θ → ℚ) ((r : DiagonalExtension θ) * t)) t := by
  classical
  -- Conway's vector `X_r` vanishes away from `r` and `x_{-1} r`, which have the operator of `r`.
  have hmid : LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ t) *
      (shortVector ℚ θ r : DiagonalExtension θ → ℚ) t = 0 := by
    by_cases e1 : t = r
    · rw [e1, h, zero_mul]
    by_cases e2 : t = DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ)
    · rw [e2, shortOperator_ofLoop_neg_one_mul, h, zero_mul]
    · rw [coe_shortVector, oddSingle_apply_of_ne_of_ne e1 e2, mul_zero]
  rw [snd_griessEvenMul_griessAxis_apply]
  linear_combination (-2 : ℚ) * hmid

/-- The component in `300_x` of the product of the axis of `r` with a vector `(A, f)` of
`TauCeti.BinaryGolay.IsAxisComplement` is `P A + A P`, for the operator `P = λ_r ⊗ λ_r`. -/
private theorem IsAxisComplement.coe_fst_griessEvenMul_griessAxis {r : shortElements θ}
    {a : GriessEven θ} (h : IsAxisComplement r a) :
    ((griessEvenMul θ (griessAxis θ r) a).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * a.1 + a.1 * shortOperator θ r := by
  rw [TauCeti.BinaryGolay.coe_fst_griessEvenMul_griessAxis, h.2.1, mul_zero, zero_smul, sub_zero]

/-- The multiplication by the axis of `r` preserves the vectors of
`TauCeti.BinaryGolay.IsAxisComplement`. -/
private theorem IsAxisComplement.griessEvenMul_griessAxis {r : shortElements θ}
    {a : GriessEven θ} (h : IsAxisComplement r a) :
    IsAxisComplement r (griessEvenMul θ (griessAxis θ r) a) := by
  have hfst := h.coe_fst_griessEvenMul_griessAxis
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · have e1 : LinearMap.trace ℚ (Fin 24 → ℚ) ((shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) *
        a.1 * shortOperator θ r) = 0 := by
      rw [shortOperator_mul_mul_shortOperator, h1, zero_smul, map_zero]
    have e2 : LinearMap.trace ℚ (Fin 24 → ℚ) ((a.1 : Module.End ℚ (Fin 24 → ℚ)) *
        shortOperator θ r * shortOperator θ r) = 0 := by
      rw [mul_assoc, shortOperator_mul_self, mul_smul_comm, map_smul, h1]
      exact smul_zero _
    rw [hfst, add_mul, map_add, e1, e2]
    exact add_zero _
  · rw [snd_griessEvenMul_griessAxis_apply_of_trace_eq_zero r a h1, h2,
      Set.indicator_of_mem r.property, mul_self_eq_one_of_mem_shortElements r.property,
      apply_eq_zero_of_mem_oddSupported a.2.property (one_notMem_shortElements θ)]
    ring
  · rw [snd_griessEvenMul_griessAxis_apply_of_trace_eq_zero r a h1, h3 x hx,
      indicator_apply_mul_eq_zero_of_not_commute r a.2 hx]
    ring

/-- The product of the axis of `r` with a vector `(A, f)` of
`TauCeti.BinaryGolay.IsAxisComplement` has the value `2 f(t) - 2 f(r t)` at a short element `t`
such that `r t` is short. -/
private theorem IsAxisComplement.snd_griessEvenMul_griessAxis_apply_of_mul_mem
    {r : shortElements θ} {a : GriessEven θ} (h : IsAxisComplement r a) {t : DiagonalExtension θ}
    (ht : t ∈ shortElements θ) (hrt : (r : DiagonalExtension θ) * t ∈ shortElements θ) :
    ((griessEvenMul θ (griessAxis θ r) a).2 : DiagonalExtension θ → ℚ) t =
      2 * (a.2 : DiagonalExtension θ → ℚ) t -
        2 * (a.2 : DiagonalExtension θ → ℚ) ((r : DiagonalExtension θ) * t) := by
  rw [snd_griessEvenMul_griessAxis_apply_of_trace_eq_zero r a h.1, Set.indicator_of_mem ht,
    trace_shortOperator_mul_shortOperator_of_mul_mem_shortElements r.property ht hrt]
  ring

/-- The product of the axis of `r` with a vector of `TauCeti.BinaryGolay.IsAxisComplement`
vanishes at a short element `t` such that `r t` is not short. -/
private theorem IsAxisComplement.snd_griessEvenMul_griessAxis_apply_of_mul_notMem
    {r : shortElements θ} {a : GriessEven θ} (h : IsAxisComplement r a) {t : DiagonalExtension θ}
    (ht : t ∈ shortElements θ) (hrt : (r : DiagonalExtension θ) * t ∉ shortElements θ) :
    ((griessEvenMul θ (griessAxis θ r) a).2 : DiagonalExtension θ → ℚ) t = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [snd_griessEvenMul_griessAxis_apply_of_trace_eq_zero r a h1, Set.indicator_of_mem ht,
    apply_eq_zero_of_mem_oddSupported a.2.property hrt]
  by_cases hc : Commute t (r : DiagonalExtension θ)
  · -- The function vanishes at `r` and at `x_{-1} r`, and the trace vanishes otherwise.
    by_cases e1 : (r : DiagonalExtension θ) = t
    · rw [← e1, h2]
      ring
    by_cases e2 : (r : DiagonalExtension θ) = DiagonalExtension.ofLoop (-1) * t
    · rw [e2, apply_map_of_mem_oddSupported a.2.property] at h2
      rw [neg_eq_zero.mp h2]
      ring
    · rw [trace_shortOperator_mul_shortOperator_eq_zero_of_commute_of_mul_notMem r.property ht
        hc.symm hrt e1 e2]
      ring
  · rw [h3 t hc]
    ring

/-- On the vectors of `TauCeti.BinaryGolay.IsAxisComplement` the multiplication `T` by the axis
of `r` satisfies `T (T a) = 4 T a`. -/
private theorem IsAxisComplement.griessEvenMul_griessAxis_griessEvenMul_griessAxis
    {r : shortElements θ} {a : GriessEven θ} (h : IsAxisComplement r a) :
    griessEvenMul θ (griessAxis θ r) (griessEvenMul θ (griessAxis θ r) a) =
      (4 : ℚ) • griessEvenMul θ (griessAxis θ r) a := by
  have h' := h.griessEvenMul_griessAxis
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · -- The component in `300_x`: `P (P A + A P) + (P A + A P) P = 4 (P A + A P)`.
    have e1 : (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * (shortOperator θ r * a.1) =
        (4 : ℚ) • ((shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * a.1) := by
      rw [← mul_assoc, shortOperator_mul_self, smul_mul_assoc]
    have e2 : (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)) * a.1 * shortOperator θ r = 0 := by
      rw [shortOperator_mul_mul_shortOperator, h.1, zero_smul]
    have e3 : (a.1 : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ r * shortOperator θ r =
        (4 : ℚ) • ((a.1 : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ r) := by
      rw [mul_assoc, shortOperator_mul_self, mul_smul_comm]
    simp only [h'.coe_fst_griessEvenMul_griessAxis, h.coe_fst_griessEvenMul_griessAxis, mul_add,
      add_mul, e1, ← mul_assoc, e2, e3, Prod.smul_fst, Submodule.coe_smul]
    module
  · -- The component in `98280_x`, at an element `t` of `Q_x`.
    rw [snd_griessEvenMul_griessAxis_apply_of_trace_eq_zero r _ h'.1 t]
    simp only [Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases ht : t ∈ shortElements θ
    swap
    · rw [Set.indicator_of_notMem ht, apply_eq_zero_of_mem_oddSupported
        (griessEvenMul θ (griessAxis θ r) a).2.property ht]
      ring
    rw [Set.indicator_of_mem ht]
    by_cases hrt : (r : DiagonalExtension θ) * t ∈ shortElements θ
    · -- The elements `t` and `r t` are exchanged, and the two values are opposite.
      have hrrt : (r : DiagonalExtension θ) * ((r : DiagonalExtension θ) * t) = t := by
        rw [← mul_assoc, mul_self_eq_one_of_mem_shortElements r.property, one_mul]
      have g := h.snd_griessEvenMul_griessAxis_apply_of_mul_mem hrt (by rw [hrrt]; exact ht)
      rw [trace_shortOperator_mul_shortOperator_of_mul_mem_shortElements r.property ht hrt,
        h.snd_griessEvenMul_griessAxis_apply_of_mul_mem ht hrt, g, hrrt]
      ring
    · -- The values at `t` and at `r t` vanish.
      rw [h.snd_griessEvenMul_griessAxis_apply_of_mul_notMem ht hrt,
        apply_eq_zero_of_mem_oddSupported (griessEvenMul θ (griessAxis θ r) a).2.property hrt]
      ring

/-- A vector `(A, f)` whose function `f` vanishes at the elements of `Q_x` that do not commute
with `r`, minus its components along `λ_r ⊗ λ_r` and `X_r`, is a vector of
`TauCeti.BinaryGolay.IsAxisComplement`. -/
private theorem isAxisComplement_add_smul_add_smul (r : shortElements θ) (a : GriessEven θ)
    (hf : ∀ x, ¬Commute x (r : DiagonalExtension θ) → (a.2 : DiagonalExtension θ → ℚ) x = 0) :
    IsAxisComplement r (a + (-(LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ r) / 16)) •
        ((shortOperator θ r, 0) : GriessEven θ) +
      (-(a.2 : DiagonalExtension θ → ℚ) r) • ((0, shortVector ℚ θ r) : GriessEven θ)) := by
  classical
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · simp [add_mul, trace_shortOperator_mul_self r.property]
  · simp
  · have e1 : x ≠ r := fun e ↦ hx (e ▸ Commute.refl _)
    have e2 : x ≠ DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ) := fun e ↦
      hx (e ▸ DiagonalExtension.commute_ofLoop_neg_one_mul_self _)
    simp [hf x hx, coe_shortVector r, oddSingle_apply_of_ne_of_ne e1 e2]

/-- **A vector `(A, f)` whose function `f` vanishes at the elements of `Q_x` that do not commute
with `r` is a sum of eigenvectors of the axis of `r` with the eigenvalues `16`, `0` and `4`.** -/
private theorem mem_sup_eigenspace_of_forall_not_commute (r : shortElements θ) (a : GriessEven θ)
    (hf : ∀ x, ¬Commute x (r : DiagonalExtension θ) → (a.2 : DiagonalExtension θ → ℚ) x = 0) :
    a ∈ Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 16 ⊔
      Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 0 ⊔
      Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 4 := by
  -- The vector `b` is `a` minus its components along `λ_r ⊗ λ_r` and `X_r`.
  have hsq := (isAxisComplement_add_smul_add_smul r a
    hf).griessEvenMul_griessAxis_griessEvenMul_griessAxis
  set α : ℚ := LinearMap.trace ℚ (Fin 24 → ℚ) (a.1 * shortOperator θ r) / 16
  set β : ℚ := (a.2 : DiagonalExtension θ → ℚ) r
  set b : GriessEven θ := a + (-α) • ((shortOperator θ r, 0) : GriessEven θ) +
    (-β) • ((0, shortVector ℚ θ r) : GriessEven θ) with hb
  -- The three eigenvectors: a multiple of the axis, a vector annihilated by the axis, and
  -- a quarter of the product of the axis with `b`.
  have ha : a = (α + (-1 / 4) * β) • griessAxis θ r +
      ((α + (1 / 4) * β) • griessAxis θ ⟨DiagonalExtension.ofLoop (-1) *
        (r : DiagonalExtension θ), ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩ +
          (b + (-1 / 4 : ℚ) • griessEvenMul θ (griessAxis θ r) b)) +
      (1 / 4 : ℚ) • griessEvenMul θ (griessAxis θ r) b := by
    rw [griessAxis_ofLoop_neg_one_mul, griessAxis_eq, hb]
    module
  rw [ha]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr (griessEvenMul_griessAxis_self r)))
    (add_mem (Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr ?_))
      (Module.End.mem_eigenspace_iff.mpr ?_))) (Module.End.mem_eigenspace_iff.mpr ?_)
  · rw [griessEvenMul_griessAxis_griessAxis_ofLoop_neg_one_mul, zero_smul]
  · rw [map_add, map_smul, hsq]
    module
  · rw [map_smul, hsq]
    module

/-- The eigenspace of the axis of `r` for the eigenvalue `1 / 2` meets the sum of the eigenspaces
for the eigenvalues `16`, `0` and `4` trivially. -/
private theorem disjoint_eigenspace_griessEvenMul_griessAxis (r : shortElements θ) :
    Disjoint (Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) (1 / 2))
      (Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 16 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 0 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 4) := by
  have h := Module.End.eigenspaces_iSupIndep (M := GriessEven θ)
    (griessEvenMul θ (griessAxis θ r)) (1 / 2)
  refine h.mono_right (sup_le (sup_le ?_ ?_) ?_)
  · exact le_iSup₂_of_le (16 : ℚ) (by norm_num) le_rfl
  · exact le_iSup₂_of_le (0 : ℚ) (by norm_num) le_rfl
  · exact le_iSup₂_of_le (4 : ℚ) (by norm_num) le_rfl

/-- Every vector of the even part of the Griess algebra is the sum of a vector `(0, g)` whose
function `g` is negated by the conjugation by `r`, an eigenvector of the axis of `r` with
eigenvalue `1 / 2`, and of a vector whose function is fixed by the conjugation, a sum of
eigenvectors with the eigenvalues `16`, `0` and `4`. -/
private theorem exists_add_eq_of_eigenspace (r : shortElements θ) (a : GriessEven θ) :
    ∃ n p : GriessEven θ, n + p = a ∧
      (n ∈ Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) (1 / 2) ∧
        n.1 = 0 ∧
        shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ n.2 = -n.2) ∧
      p ∈ Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 16 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 0 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 4 ∧
      shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ p.2 = p.2 := by
  have h2 : IsLeftRegular (2 : ℚ) := (IsRegular.of_ne_zero two_ne_zero).left
  -- The two halves of the function of `a`, negated and fixed by the conjugation by `r`.
  have hn : shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩
      ((1 / 2 : ℚ) • (a.2 - shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ),
        conj_mem_shortAut θ r⟩ a.2)) = -((1 / 2 : ℚ) • (a.2 - shortRep ℚ θ
          ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ a.2)) := by
    rw [map_smul, map_sub, shortRep_conj_apply_shortRep_conj_apply]
    module
  have hp : shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩
      ((1 / 2 : ℚ) • (a.2 + shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ),
        conj_mem_shortAut θ r⟩ a.2)) = (1 / 2 : ℚ) • (a.2 + shortRep ℚ θ
          ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ a.2) := by
    rw [map_smul, map_add, shortRep_conj_apply_shortRep_conj_apply]
    module
  refine ⟨(0, (1 / 2 : ℚ) • (a.2 - shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ),
      conj_mem_shortAut θ r⟩ a.2)), (a.1, (1 / 2 : ℚ) • (a.2 + shortRep ℚ θ
        ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ a.2)), ?_,
    ⟨Module.End.mem_eigenspace_iff.mpr (griessEvenMul_griessAxis_of_forall_commute r _
      ((shortRep_conj_apply_eq_neg_iff h2 _ _).mp hn)), rfl, hn⟩,
    mem_sup_eigenspace_of_forall_not_commute r _ ((shortRep_conj_apply_eq_self_iff h2 _ _).mp hp),
    hp⟩
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add]
  module

/-- **The eigenspace of an axis for the eigenvalue `1 / 2`**, in the even part
`300_x ⊕ 98280_x` of the Griess algebra: a vector `(A, f)` is an eigenvector of the axis of a
short element `r` with eigenvalue `1 / 2` exactly when `A = 0` and the conjugation by `r`
negates the function `f`. In Conway's construction the involution `x_r` of the Monster acts on
the even part by this conjugation on `98280_x`, so it negates exactly the eigenspace of its axis
for the eigenvalue `1 / 2`. -/
theorem mem_eigenspace_griessEvenMul_griessAxis_half_iff (r : shortElements θ)
    (a : GriessEven θ) :
    a ∈ Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) (1 / 2) ↔
      a.1 = 0 ∧
        shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ a.2 =
          -a.2 := by
  obtain ⟨n, p, rfl, ⟨hn, hn1, hn2⟩, hp, -⟩ := exists_add_eq_of_eigenspace r a
  constructor
  · intro ha
    -- The second summand lies in both families of eigenspaces, so it is zero.
    have hp' := add_mem ha (Submodule.smul_mem _ (-1 : ℚ) hn)
    rw [show n + p + (-1 : ℚ) • n = p by module] at hp'
    have hp0 : p = 0 :=
      (Submodule.disjoint_def.mp (disjoint_eigenspace_griessEvenMul_griessAxis r)) p hp' hp
    rw [hp0, add_zero]
    exact ⟨hn1, hn2⟩
  · rintro ⟨h1, h2⟩
    have h := (shortRep_conj_apply_eq_neg_iff (IsRegular.of_ne_zero two_ne_zero).left _ _).mp h2
    have ha : n + p = (0, (n + p).2) := Prod.ext h1 rfl
    rw [ha]
    exact Module.End.mem_eigenspace_iff.mpr (griessEvenMul_griessAxis_of_forall_commute r _ h)

/-- **The eigenspaces of an axis for the eigenvalues `16`, `0` and `4`**, in the even part
`300_x ⊕ 98280_x` of the Griess algebra: a vector `(A, f)` is a sum of eigenvectors of the axis
of a short element `r` with these eigenvalues exactly when the conjugation by `r` fixes the
function `f`. In Conway's construction the involution `x_r` of the Monster acts on the even part
by this conjugation on `98280_x`, so it fixes exactly the sum of these eigenspaces of its
axis. -/
theorem mem_sup_eigenspace_griessEvenMul_griessAxis_iff (r : shortElements θ)
    (a : GriessEven θ) :
    a ∈ Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 16 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 0 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 4 ↔
      shortRep ℚ θ ⟨MulAut.conj (r : DiagonalExtension θ), conj_mem_shortAut θ r⟩ a.2 = a.2 := by
  obtain ⟨n, p, rfl, ⟨hn, -, -⟩, hp, hp2⟩ := exists_add_eq_of_eigenspace r a
  constructor
  · intro ha
    -- The first summand lies in both families of eigenspaces, so it is zero.
    have hn' := add_mem ha (Submodule.smul_mem _ (-1 : ℚ) hp)
    rw [show n + p + (-1 : ℚ) • p = n by module] at hn'
    have hn0 : n = 0 :=
      (Submodule.disjoint_def.mp (disjoint_eigenspace_griessEvenMul_griessAxis r)) n hn hn'
    rw [hn0, zero_add]
    exact hp2
  · intro h
    exact mem_sup_eigenspace_of_forall_not_commute r _
      ((shortRep_conj_apply_eq_self_iff (IsRegular.of_ne_zero two_ne_zero).left _ _).mp h)

/-- **The even part of the Griess algebra is the sum of the eigenspaces of an axis for the
eigenvalues `16`, `0`, `4` and `1 / 2`.** -/
theorem sup_eigenspace_griessEvenMul_griessAxis_eq_top (r : shortElements θ) :
    Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 16 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 0 ⊔
        Module.End.eigenspace (M := GriessEven θ) (griessEvenMul θ (griessAxis θ r)) 4 ⊔
        Module.End.eigenspace (M := GriessEven θ)
            (griessEvenMul θ (griessAxis θ r)) (1 / 2) = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨n, p, rfl, ⟨hn, -, -⟩, hp, -⟩ := exists_add_eq_of_eigenspace r a
  rw [add_comm]
  exact Submodule.add_mem_sup hp hn

end TauCeti.BinaryGolay
