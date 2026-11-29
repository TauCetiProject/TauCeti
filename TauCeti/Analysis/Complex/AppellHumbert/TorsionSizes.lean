/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Valuation sizes of theta functions at torsion points

Let `L` be a `ℤ`-submodule of a complex normed space `V` (for a complex torus `V ⧸ L`, a full
lattice) and let `v : Valuation ℂ ℝ≥0` be a non-archimedean valuation on `ℂ`. This file measures
theta functions (`TauCeti.AppellHumbertData.thetaSpace`) at the torsion points of `V ⧸ L`
(`TauCeti.AppellHumbertData.torsionPoints`), i.e., the vectors `x ∈ V` with `n • x ∈ L` for some
`n ≠ 0`.

## Main definitions

* `TauCeti.AppellHumbertData.torsionPoints`: the `ℤ`-submodule of vectors `a ∈ V` with `n • a ∈ L`
  for some `n ≠ 0`.
* `TauCeti.AppellHumbertData.IsPositiveForm`: positivity of the Riemann form of a continuous
  `(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ`.
* `TauCeti.AppellHumbertData.IsAmple`: an Appell–Humbert datum `D` with positive Riemann form and
  a finite-order semicharacter on `L`.
* `TauCeti.AppellHumbertData.thetaSize`: the valuation size `v (exp (-(B x x / 2)) * f x)` of `f`
  in degree `B` at a torsion point `x`.
* `TauCeti.AppellHumbertData.thetaNorm`: the supremum of `thetaSize` over all torsion points.
* `TauCeti.AppellHumbertData.thetaSizes`: the set of size functions of degree `B` coming from
  theta functions of ample Appell–Humbert data with form `B`.
* `TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm`: multiplicativity of `iSup` on products
  of sizes.
* `TauCeti.AppellHumbertData.HasGoodReduction`: analytic good reduction of an ample datum at a
  valuation `v` with level `r ≥ 2`.
* `TauCeti.AppellHumbertData.HasShiftBound`: the shift inequality
  `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of degree `B`.

## Main results

* `TauCeti.AppellHumbertData.factorsThrough_mkQ_of_mem_thetaSizes`: sizes are periodic modulo `L`.
* `TauCeti.AppellHumbertData.mul_shift_mem_thetaSizes`: products of sizes with torsion translates
  of sizes are sizes of the sum of degrees.
* `TauCeti.AppellHumbertData.eq_zero_of_torsionPoints`: a continuous function on `V` that vanishes
  at all torsion points of a full lattice is zero.
* `TauCeti.AppellHumbertData.bddAbove_of_mem_thetaSizes`: every size of a full lattice is bounded
  above.
* `TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm.thetaNorm_mul`: under a multiplicative
  theta norm, the theta norm of a product of theta functions is the product of their theta norms.
* `TauCeti.AppellHumbertData.IsAmple.thetaNorm_pos`: a nonzero theta function of an ample datum has
  positive theta norm.
* `TauCeti.AppellHumbertData.HasGoodReduction.nsmul_pow`: good reduction passes from `D` to
  `r ^ j • D`.
* `TauCeti.AppellHumbertData.HasShiftBound.of_isPositiveForm_sub`: a shift bound on `D.thetaSpace`
  passes to any degree `B'` such that `D.form - B'` has positive Riemann form.
* `TauCeti.AppellHumbertData.mul_le_iSup_of_hasShiftBound`: with constant `1` at `y - x - w`,
  `φ x * ψ y ≤ ⨆ z, φ z * ψ (z + w)`.
* `TauCeti.AppellHumbertData.IsPositiveForm.eventually_nsmul_sub`: for a positive form `B` and any
  form `A`, `m • B - A` has positive Riemann form for all sufficiently large `m`.

## Provenance

Adapted from `New.ThetaTori.torsionPoints`, `New.ThetaTori.IsAmpleType`,
`New.ThetaTori.LatticeForm.sizeAt`, `New.ThetaTori.LatticeForm.thetaNorm`,
`New.ThetaTori.LatticeForm.sizes`, `New.ThetaTori.HasMultiplicativeNorm`,
`New.ThetaTori.HasGoodReduction`, `New.ThetaTori.LatticeForm.HasShiftBound`,
`New.ThetaTori.factorsThrough_mkQ_of_mem_sizes`, `New.ThetaTori.mul_shift_mem_sizes`,
`New.ThetaTori.eq_zero_of_small_mesh`, `New.ThetaTori.eq_zero_of_torsionPoints`,
`New.ThetaTori.LatticeForm.HasShiftBound.of_doubling`, `New.ThetaTori.bddAbove_of_mem_sizes`,
`New.ThetaTori.mul_le_iSup_of_hasShiftBound`, `New.ThetaTori.IsAmpleType.thetaNorm_pos`,
`New.ThetaTori.LatticeForm.HasShiftBound.of_isPosRiemann_sub` and
`New.ThetaTori.IsAmpleType.eventually_isPosRiemann_smul_sub` (file
`src/Lib/Shimura/GoodReduction/TorsionSizes.lean`) and `New.ThetaTori.HasGoodReduction.pow` (file
`src/Lib/Shimura/ThetaNormality/NormalGeneration.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The statements are restated for `TauCeti.AppellHumbertData` with Riemann form `E = Im H`, and
`eq_zero_of_torsionPoints` is stated for continuous functions.
-/

@[expose] public section

noncomputable section

open Complex Filter Function Module Set Submodule
open scoped NNReal Real

namespace TauCeti.AppellHumbertData

section TorsionPoints

variable {V : Type*} [AddCommGroup V]

/-- The `ℤ`-submodule of vectors `a ∈ V` with `n • a ∈ L` for some `n ≠ 0`: the preimage in `V` of
the torsion subgroup of `V ⧸ L`. -/
def torsionPoints (L : Submodule ℤ V) : Submodule ℤ V :=
  ((Submodule.torsion' ℤ (V ⧸ L) (nonZeroDivisors ℕ)).comap L.mkQ).copy
    {a : V | ∃ n ≠ (0 : ℕ), n • a ∈ L}
    (by
      ext a
      simp [mem_nonZeroDivisors_iff_ne_zero, ← Submodule.Quotient.mk_smul])

/-- A vector lies in `torsionPoints L` if and only if some positive natural multiple lies in `L`. -/
@[simp]
theorem mem_torsionPoints_iff {L : Submodule ℤ V} {a : V} :
    a ∈ torsionPoints L ↔ ∃ n ≠ (0 : ℕ), n • a ∈ L := Iff.rfl

/-- Every element of `L` is a torsion point modulo `L`. -/
theorem le_torsionPoints (L : Submodule ℤ V) : L ≤ torsionPoints L :=
  fun _ ha ↦ ⟨1, one_ne_zero, by simpa using ha⟩

/-- An element of `L` lies in `torsionPoints L`. -/
theorem mem_torsionPoints_of_mem {L : Submodule ℤ V} {a : V} (ha : a ∈ L) : a ∈ torsionPoints L :=
  le_torsionPoints L ha

end TorsionPoints

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-! ### Positive forms and ample Appell–Humbert data -/

/-- A continuous `(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ` has **positive Riemann form** if
`Im (B (u, i u) - B (i u, u)) / (2π) > 0` for all `u ≠ 0`. For an Appell–Humbert datum `D`, this
agrees with `D.IsPositive` (`isPositive_iff_isPositiveForm`). -/
def IsPositiveForm (B : V →L[ℝ] V →L[ℂ] ℂ) : Prop :=
  ∀ u : V, u ≠ 0 → 0 < (B u (I • u) - B (I • u) u).im / (2 * π)

/-- Unfolding lemma for `IsPositiveForm`. -/
theorem isPositiveForm_iff {B : V →L[ℝ] V →L[ℂ] ℂ} :
    IsPositiveForm B ↔ ∀ u : V, u ≠ 0 → 0 < (B u (I • u) - B (I • u) u).im / (2 * π) := Iff.rfl

/-- An Appell–Humbert datum has positive Riemann form if and only if its underlying form does. -/
@[simp]
theorem isPositive_iff_isPositiveForm {D : AppellHumbertData L} :
    D.IsPositive ↔ IsPositiveForm D.form := by
  simp only [isPositive_iff, riemannForm_apply, isPositiveForm_iff]

/-- The sum of two forms with positive Riemann form has positive Riemann form. -/
theorem IsPositiveForm.add {B B' : V →L[ℝ] V →L[ℂ] ℂ} (hB : IsPositiveForm B)
    (hB' : IsPositiveForm B') : IsPositiveForm (B + B') := fun u hu ↦ by
  have h : ((B + B') u (I • u) - (B + B') (I • u) u).im / (2 * π) =
      (B u (I • u) - B (I • u) u).im / (2 * π) +
        (B' u (I • u) - B' (I • u) u).im / (2 * π) := by
    simp only [_root_.add_apply, add_sub_add_comm, Complex.add_im, add_div]
  rw [h]
  exact add_pos (hB u hu) (hB' u hu)

/-- A positive natural multiple of a form with positive Riemann form has positive Riemann form. -/
theorem IsPositiveForm.nsmul {B : V →L[ℝ] V →L[ℂ] ℂ} (hB : IsPositiveForm B) {n : ℕ}
    (hn : n ≠ 0) : IsPositiveForm (n • B) := fun u hu ↦ by
  have h : ((n • B) u (I • u) - (n • B) (I • u) u).im / (2 * π) =
      (n : ℝ) * ((B u (I • u) - B (I • u) u).im / (2 * π)) := by
    simp only [_root_.smul_apply, nsmul_eq_mul, ← mul_sub, ← Complex.ofReal_natCast,
      Complex.im_ofReal_mul, mul_div_assoc]
  rw [h]
  exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (hB u hu)

/-- The sum of two positive Appell–Humbert data is positive. -/
theorem IsPositive.add {D D' : AppellHumbertData L} (hD : D.IsPositive) (hD' : D'.IsPositive) :
    (D + D').IsPositive :=
  isPositive_iff_isPositiveForm.mpr
    (IsPositiveForm.add (isPositive_iff_isPositiveForm.mp hD)
      (isPositive_iff_isPositiveForm.mp hD'))

/-- A positive natural multiple of a positive Appell–Humbert datum is positive. -/
theorem IsPositive.nsmul {D : AppellHumbertData L} (hD : D.IsPositive) {n : ℕ} (hn : n ≠ 0) :
    (n • D).IsPositive :=
  isPositive_iff_isPositiveForm.mpr
    (IsPositiveForm.nsmul (isPositive_iff_isPositiveForm.mp hD) hn)

/-- On a finite-dimensional space, a positive form is coercive on the diagonal `(i u, u)`. -/
theorem IsPositiveForm.exists_pos_mul_sq_le [FiniteDimensional ℂ V] {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hB : IsPositiveForm B) :
    ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ (B u (I • u) - B (I • u) u).im / (2 * π) := by
  let E : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ
    (fun u v ↦ (B v u - B u v).im / (2 * π))
    (fun u u' v ↦ by simp only [map_add, _root_.add_apply, Complex.sub_im, Complex.add_im]; ring)
    (fun c u v ↦ by
      simp only [map_smul, _root_.smul_apply, ContinuousLinearMap.map_smul_of_tower,
        Complex.real_smul, ← mul_sub, Complex.im_ofReal_mul]
      ring)
    (fun u v v' ↦ by simp only [map_add, _root_.add_apply, Complex.sub_im, Complex.add_im]; ring)
    (fun c u v ↦ by
      simp only [map_smul, _root_.smul_apply, ContinuousLinearMap.map_smul_of_tower,
        Complex.real_smul, ← mul_sub, Complex.im_ofReal_mul]
      ring)
  let b : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ E ∘ₗ
      ((I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ))
  have hb (u : V) : b u u = (B u (I • u) - B (I • u) u).im / (2 * π) := by simp [b, E]
  obtain ⟨c, hc, hle⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ b) continuousOn_const fun _ _ u hu ↦ by simpa only [hb] using hB u hu
  exact ⟨c, hc, fun u ↦ by simpa only [hb] using hle () rfl u⟩

/-- On a finite-dimensional space, if `B` has positive Riemann form and `A` is any continuous
`(ℝ, ℂ)`-bilinear form, then `m • B - A` has positive Riemann form for all sufficiently large
`m : ℕ`. -/
theorem IsPositiveForm.eventually_nsmul_sub [FiniteDimensional ℂ V] {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hB : IsPositiveForm B) (A : V →L[ℝ] V →L[ℂ] ℂ) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ IsPositiveForm (m • B - A) := by
  obtain ⟨c, hc, hB_lb⟩ := hB.exists_pos_mul_sq_le
  have hA (u : V) : |(A u (I • u) - A (I • u) u).im / (2 * π)| ≤ ‖A‖ / π * ‖u‖ ^ 2 := by
    have h1 : |(A u (I • u) - A (I • u) u).im| ≤ ‖A u (I • u) - A (I • u) u‖ :=
      Complex.abs_im_le_norm _
    have h2 : ‖A u (I • u)‖ ≤ ‖A‖ * ‖u‖ ^ 2 := by
      calc ‖A u (I • u)‖ ≤ ‖A u‖ * ‖I • u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ * ‖u‖) * ‖I • u‖ := by gcongr; exact ContinuousLinearMap.le_opNorm A u
        _ = ‖A‖ * ‖u‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul]; ring
    have h3 : ‖A (I • u) u‖ ≤ ‖A‖ * ‖u‖ ^ 2 := by
      calc ‖A (I • u) u‖ ≤ ‖A (I • u)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ * ‖I • u‖) * ‖u‖ := by gcongr; exact ContinuousLinearMap.le_opNorm A _
        _ = ‖A‖ * ‖u‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul]; ring
    rw [abs_div, abs_of_pos Real.two_pi_pos]
    calc |(A u (I • u) - A (I • u) u).im| / (2 * π)
        ≤ (‖A u (I • u)‖ + ‖A (I • u) u‖) / (2 * π) := by
          gcongr; exact h1.trans (norm_sub_le _ _)
      _ ≤ (‖A‖ * ‖u‖ ^ 2 + ‖A‖ * ‖u‖ ^ 2) / (2 * π) := by gcongr
      _ = ‖A‖ / π * ‖u‖ ^ 2 := by field_simp; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (‖A‖ / (π * c))
  refine eventually_atTop.mpr ⟨max M 1, fun m hm ↦ ⟨by omega, fun u hu ↦ ?_⟩⟩
  have hmM : ‖A‖ / (π * c) < (m : ℝ) := hM.trans_le (Nat.cast_le.mpr (le_of_max_le_left hm))
  have hmc : ‖A‖ / π < (m : ℝ) * c := by
    rw [div_lt_iff₀ (mul_pos Real.pi_pos hc)] at hmM
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have h_eq : ((m • B - A) u (I • u) - (m • B - A) (I • u) u).im / (2 * π) =
      (m : ℝ) * ((B u (I • u) - B (I • u) u).im / (2 * π)) -
        (A u (I • u) - A (I • u) u).im / (2 * π) := by
    simp only [_root_.sub_apply, _root_.smul_apply, nsmul_eq_mul, ← Complex.ofReal_natCast,
      Complex.sub_im, Complex.im_ofReal_mul]
    ring
  rw [h_eq, sub_pos]
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  calc (A u (I • u) - A (I • u) u).im / (2 * π)
      ≤ |(A u (I • u) - A (I • u) u).im / (2 * π)| := le_abs_self _
    _ ≤ ‖A‖ / π * ‖u‖ ^ 2 := hA u
    _ < ((m : ℝ) * c) * ‖u‖ ^ 2 := mul_lt_mul_of_pos_right hmc hu2
    _ = (m : ℝ) * (c * ‖u‖ ^ 2) := mul_assoc _ _ _
    _ ≤ (m : ℝ) * ((B u (I • u) - B (I • u) u).im / (2 * π)) := by
        gcongr
        exact hB_lb u

/-- For a positive Appell–Humbert datum `D` and any datum `A`, `m • D - A` is positive for all
sufficiently large `m : ℕ`. -/
theorem IsPositive.eventually_nsmul_sub [FiniteDimensional ℂ V] {D : AppellHumbertData L}
    (hD : D.IsPositive) (A : AppellHumbertData L) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ (m • D - A).IsPositive := by
  simpa only [isPositive_iff_isPositiveForm, form_sub, form_nsmul] using
    IsPositiveForm.eventually_nsmul_sub (isPositive_iff_isPositiveForm.mp hD) A.form

/-- An Appell–Humbert datum `D` is **ample** (of ample type) if its Riemann form is positive and
its semicharacter has finite order on `L`. -/
structure IsAmple (D : AppellHumbertData L) : Prop where
  /-- The Riemann form of `D` is positive. -/
  isPositive : D.IsPositive
  /-- The semicharacter of `D` has finite order on `L`. -/
  exists_semichar_pow_eq_one : ∃ n ≠ (0 : ℕ), ∀ l : L, D.semichar l ^ n = 1

/-- The sum of two ample Appell–Humbert data is ample. -/
theorem IsAmple.add {D D' : AppellHumbertData L} (hD : D.IsAmple) (hD' : D'.IsAmple) :
    (D + D').IsAmple := by
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  obtain ⟨m, hm, hχ'⟩ := hD'.exists_semichar_pow_eq_one
  refine ⟨hD.isPositive.add hD'.isPositive, n * m, mul_ne_zero hn hm, fun l ↦ ?_⟩
  simp only [semichar_add, Pi.mul_apply, mul_pow, pow_mul, hχ l, one_mul]
  rw [pow_right_comm, hχ' l, one_pow]

/-- A positive natural multiple of an ample Appell–Humbert datum is ample. -/
theorem IsAmple.nsmul {D : AppellHumbertData L} (hD : D.IsAmple) {n : ℕ} (hn : n ≠ 0) :
    (n • D).IsAmple := by
  obtain ⟨m, hm, hχ⟩ := hD.exists_semichar_pow_eq_one
  refine ⟨hD.isPositive.nsmul hn, m, hm, fun l ↦ ?_⟩
  rw [semichar_nsmul, Pi.pow_apply, pow_right_comm, hχ l, one_pow]

/-- If `D` and `D'` are ample and `D - D'` is positive, then `D - D'` is ample. -/
theorem IsAmple.sub {D D' : AppellHumbertData L} (hD : D.IsAmple) (hD' : D'.IsAmple)
    (hpos : (D - D').IsPositive) : (D - D').IsAmple := by
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  obtain ⟨m, hm, hχ'⟩ := hD'.exists_semichar_pow_eq_one
  refine ⟨hpos, n * m, mul_ne_zero hn hm, fun l ↦ ?_⟩
  simp only [semichar_sub, Pi.div_apply, div_pow, pow_mul, hχ l, one_pow]
  rw [pow_right_comm, hχ' l, one_pow, div_one]

/-- Twisting an ample datum by the Riemann character of a torsion point preserves ampleness. -/
theorem IsAmple.add_ofAddChar_riemannChar {D : AppellHumbertData L} (hD : D.IsAmple)
    (w : torsionPoints L) : (D + ofAddChar (D.riemannChar w)).IsAmple := by
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  obtain ⟨r, hr, hrw⟩ := w.property
  have hpos : (D + ofAddChar (D.riemannChar w)).IsPositive := by
    have hform : (D + ofAddChar (D.riemannChar w)).form = D.form := by
      rw [form_add, form_ofAddChar]
      ext u v
      simp only [_root_.add_apply, _root_.zero_apply]
      exact add_zero _
    rw [isPositive_iff_isPositiveForm, hform, ← isPositive_iff_isPositiveForm]
    exact hD.isPositive
  refine ⟨hpos, n * r, mul_ne_zero hn hr, fun l ↦ ?_⟩
  have hchar : (D.riemannChar w l) ^ r = 1 := by
    rw [riemannChar_apply, ← Circle.exp_nsmul]
    have hmul : r • (2 * π * D.riemannForm w l) = 2 * π * D.riemannForm (r • (w : V)) l := by
      simp [nsmul_eq_mul, mul_left_comm]
    rw [hmul]
    exact D.circleExp_two_pi_mul_riemannForm_eq_one ⟨r • (w : V), hrw⟩ l
  simp only [semichar_add, semichar_ofAddChar, Pi.mul_apply, mul_pow, pow_mul, hχ l, one_mul]
  rw [pow_right_comm, hchar, one_pow]

/-! ### Valuation sizes, theta norms, good reduction, and shift bounds -/

variable (L) (v : Valuation ℂ ℝ≥0) (B B' : V →L[ℝ] V →L[ℂ] ℂ)

/-- The **size** of a function `f : V → ℂ` in degree `B` at a torsion point `x` of `V ⧸ L`,
defined as `v (exp (-(B x x / 2)) * f x)`. -/
def thetaSize (f : V → ℂ) (x : torsionPoints L) : ℝ≥0 :=
  v (exp (-(B x x / 2)) * f x)

/-- The **theta norm** of `f : V → ℂ` in degree `B` at `v`: the supremum of `thetaSize L v B f`
over all torsion points of `V ⧸ L`.

This is meaningful when `thetaSize L v B f` is bounded above; following the `ℝ≥0` convention for
`iSup`, it is `0` otherwise. For theta functions of ample data on a full lattice the size is always
bounded (`bddAbove_of_mem_thetaSizes`). -/
def thetaNorm (f : V → ℂ) : ℝ≥0 :=
  ⨆ x : torsionPoints L, thetaSize L v B f x

/-- The set of **sizes of degree `B`** at `v`: the size functions `thetaSize L v B f` for theta
functions `f ∈ D.thetaSpace` of ample Appell–Humbert data `D` with form `B`. -/
def thetaSizes : Set (torsionPoints L → ℝ≥0) :=
  {φ | ∃ D : AppellHumbertData L, D.form = B ∧ D.IsAmple ∧
    ∃ f ∈ D.thetaSpace, φ = thetaSize L v B f}

/-- The analytic form of good reduction of `V ⧸ L` at `v`: the supremum norm is multiplicative on
products of bounded sizes of arbitrary degrees. (On a full lattice every size is bounded,
`bddAbove_of_mem_thetaSizes`.) -/
def HasMultiplicativeThetaNorm : Prop :=
  ∀ ⦃B C : V →L[ℝ] V →L[ℂ] ℂ⦄ ⦃φ ψ : torsionPoints L → ℝ≥0⦄,
    φ ∈ thetaSizes L v B → ψ ∈ thetaSizes L v C → BddAbove (range φ) → BddAbove (range ψ) →
      iSup (φ * ψ) = iSup φ * iSup ψ

/-- The **shift bound** for a torsion point `w` with constant `C` in degree `B`:
`φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for every bounded size `φ` of degree `B` and every torsion
point `y`. (On a full lattice every size is bounded, `bddAbove_of_mem_thetaSizes`.) -/
def HasShiftBound (w : torsionPoints L) (C : ℝ≥0) : Prop :=
  ∀ φ ∈ thetaSizes L v B, BddAbove (range φ) → ∀ y : torsionPoints L,
    φ y ^ 2 ≤ C * ⨆ x : torsionPoints L, φ x * φ (x + w)

variable {L v B B'}

/-- **Good reduction** of an Appell–Humbert datum `D` at a valuation `v` with level `r ≥ 2`: `D` is
ample, some natural number of valuation `1` kills the dual lattice modulo `L`, `v r = 1`, and `L`
has a multiplicative theta norm at `v`. -/
structure HasGoodReduction (D : AppellHumbertData L) (v : Valuation ℂ ℝ≥0) (r : ℕ) : Prop
    extends D.IsAmple where
  /-- Some natural number of valuation `1` multiplies the dual lattice of `L` into `L`. -/
  exists_val_eq_one_nsmul_mem :
    ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L
  /-- The level `r` has valuation `1`. -/
  val_level_eq_one : v r = 1
  /-- The level `r` is at least `2`. -/
  one_lt_level : 1 < r
  /-- The theta norm on torsion points is multiplicative. -/
  hasMultiplicativeThetaNorm : HasMultiplicativeThetaNorm L v

/-- Unfolding lemma for `thetaSize`. -/
theorem thetaSize_apply (f : V → ℂ) (x : torsionPoints L) :
    thetaSize L v B f x = v (exp (-(B x x / 2)) * f x) := rfl

/-- Unfolding lemma for `thetaNorm`. -/
theorem thetaNorm_def (f : V → ℂ) :
    thetaNorm L v B f = ⨆ x : torsionPoints L, thetaSize L v B f x := rfl

/-- The theta size of the zero function is `0`. -/
@[simp]
theorem thetaSize_zero (x : torsionPoints L) : thetaSize L v B 0 x = 0 := by
  simp [thetaSize]

/-- The theta norm of the zero function is `0`. -/
@[simp]
theorem thetaNorm_zero : thetaNorm L v B 0 = 0 := by
  simp [thetaNorm]

/-- Scaling `f` by `c : ℂ` scales `thetaSize` by `v c`. -/
@[simp]
theorem thetaSize_smul (c : ℂ) (f : V → ℂ) (x : torsionPoints L) :
    thetaSize L v B (c • f) x = v c * thetaSize L v B f x := by
  simp only [thetaSize_apply, Pi.smul_apply, smul_eq_mul, ← mul_left_comm c, map_mul]

/-- The size of a product in the sum of degrees is the product of the sizes. -/
@[simp]
theorem thetaSize_add_mul (f g : V → ℂ) :
    thetaSize L v (B + B') (f * g) = thetaSize L v B f * thetaSize L v B' g := by
  ext x
  simp only [thetaSize_apply, _root_.add_apply, Pi.mul_apply, add_div, neg_add, exp_add, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The size of `f ^ n` in degree `n • B` is the `n`-th power of the size of `f` in degree `B`. -/
@[simp]
theorem thetaSize_nsmul_pow (n : ℕ) (f : V → ℂ) :
    thetaSize L v (n • B) (f ^ n) = thetaSize L v B f ^ n := by
  ext x
  simp only [thetaSize_apply, _root_.smul_apply, nsmul_eq_mul, Pi.pow_apply, mul_div_assoc,
    ← mul_neg, exp_natCast_mul, ← mul_pow, map_pow]

/-- Unfolding lemma for membership in `thetaSizes`. -/
theorem mem_thetaSizes_iff {φ : torsionPoints L → ℝ≥0} :
    φ ∈ thetaSizes L v B ↔
      ∃ D : AppellHumbertData L, D.form = B ∧ D.IsAmple ∧
        ∃ f ∈ D.thetaSpace, φ = thetaSize L v B f := Iff.rfl

/-- The size of a theta function of an ample datum `D` lies in `thetaSizes L v D.form`. -/
theorem thetaSize_mem_thetaSizes {D : AppellHumbertData L} (hD : D.IsAmple) {f : V → ℂ}
    (hf : f ∈ D.thetaSpace) : thetaSize L v D.form f ∈ thetaSizes L v D.form :=
  ⟨D, rfl, hD, f, hf, rfl⟩

/-- For an Appell–Humbert datum `D`, `thetaSize` at `x` is `v ((D.twistedTranslate x f) 0)`. -/
theorem thetaSize_eq_valuation_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ)
    (x : torsionPoints L) :
    thetaSize L v D.form f x = v (D.twistedTranslate x f 0) := by
  simp [thetaSize_apply, twistedTranslate_apply]

/-! ### Products, translates, and periodicity of sizes -/

/-- At torsion points `a`, `b`, the phase `exp (-(π i E(a, b)))` is a root of unity, so it has
valuation `1`. -/
theorem valuation_exp_neg_pi_mul_I_riemannForm (D : AppellHumbertData L)
    (a b : torsionPoints L) :
    v (exp (-(π * I * D.riemannForm a b))) = 1 := by
  obtain ⟨a, n, hn, ha⟩ := a
  obtain ⟨b, m, hm, hb⟩ := b
  have hpow : exp (-(π * I * D.riemannForm a b)) ^ (2 * n * m) = 1 := by
    rw [← exp_natCast_mul]
    have h_eq : ((2 * n * m : ℕ) : ℂ) * -(π * I * D.riemannForm a b) =
        -((2 * π * D.riemannForm (n • a) (m • b) : ℝ) : ℂ) * I := by
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [h_eq, neg_mul, exp_neg, ← Circle.coe_exp,
      D.circleExp_two_pi_mul_riemannForm_eq_one ⟨n • a, ha⟩ ⟨m • b, hb⟩, Circle.coe_one, inv_one]
  simpa [hn, hm] using congrArg v hpow

/-- The size at `x` of the twisted translate `D.twistedTranslate w f` is the size of `f` at `x + w`,
for torsion points `w`, `x`. -/
theorem thetaSize_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ)
    (w x : torsionPoints L) :
    thetaSize L v D.form (D.twistedTranslate w f) x = thetaSize L v D.form f (x + w) := by
  rw [thetaSize_eq_valuation_twistedTranslate, D.twistedTranslate_twistedTranslate,
    Pi.smul_apply, smul_eq_mul, map_mul, valuation_exp_neg_pi_mul_I_riemannForm, one_mul,
    ← Submodule.coe_add, ← thetaSize_eq_valuation_twistedTranslate]

/-- Sizes are periodic modulo `L`: a size `φ` of degree `B` takes the same value at torsion points
with the same class in `V ⧸ L`. -/
theorem factorsThrough_mkQ_of_mem_thetaSizes {φ : torsionPoints L → ℝ≥0}
    (hφ : φ ∈ thetaSizes L v B) :
    FactorsThrough φ fun x : torsionPoints L ↦ L.mkQ x := by
  obtain ⟨D, rfl, hD, f, hf, rfl⟩ := hφ
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  intro x y h_mkQ
  have hxy : (x - y : V) ∈ L := (Submodule.Quotient.eq L).mp h_mkQ
  have hval : v (D.semichar ⟨x - y, hxy⟩ : ℂ) = 1 := by
    have hpow : (D.semichar ⟨x - y, hxy⟩ : ℂ) ^ n = 1 := by
      simpa using congrArg ((↑) : Circle → ℂ) (hχ ⟨x - y, hxy⟩)
    simpa [hn] using congrArg v hpow
  calc thetaSize L v D.form f x
      = thetaSize L v D.form (D.twistedTranslate (x - y : torsionPoints L) f) y := by
        rw [thetaSize_twistedTranslate, add_sub_cancel]
    _ = thetaSize L v D.form f y := by
        have htr : D.twistedTranslate ((x - y : torsionPoints L) : V) f =
            (D.semichar ⟨x - y, hxy⟩ : ℂ) • f :=
          twistedTranslate_eq_smul_of_mem_thetaSpace hf ⟨x - y, hxy⟩
        rw [htr, thetaSize_smul, hval, one_mul]

/-- For sizes `φ`, `ψ` of degrees `B`, `B'` and a torsion point `w`, the function
`x ↦ φ x * ψ (x + w)` is a size of degree `B + B'`. -/
theorem mul_shift_mem_thetaSizes {φ ψ : torsionPoints L → ℝ≥0} (hφ : φ ∈ thetaSizes L v B)
    (hψ : ψ ∈ thetaSizes L v B') (w : torsionPoints L) :
    (fun x : torsionPoints L ↦ φ x * ψ (x + w)) ∈ thetaSizes L v (B + B') := by
  obtain ⟨D, rfl, hD, f, hf, rfl⟩ := hφ
  obtain ⟨D', rfl, hD', g, hg, rfl⟩ := hψ
  refine ⟨D + (D' + ofAddChar (D'.riemannChar w)), ?_,
    hD.add (hD'.add_ofAddChar_riemannChar w), f * D'.twistedTranslate w g,
    mul_mem_thetaSpace_add hf (twistedTranslate_mem_thetaSpace hg w), ?_⟩
  · rw [form_add, form_add, form_ofAddChar]
    ext u v
    simp only [_root_.add_apply, _root_.zero_apply]
    exact congrArg (D.form u v + ·) (add_zero _)
  · ext x
    rw [thetaSize_add_mul, Pi.mul_apply, thetaSize_twistedTranslate]

/-- Good reduction passes from `D` to `r ^ j • D`, with the same valuation `v` and level `r`. -/
theorem HasGoodReduction.nsmul_pow {D : AppellHumbertData L} {r : ℕ}
    (hG : D.HasGoodReduction v r) (j : ℕ) : (r ^ j • D).HasGoodReduction v r := by
  have hr0 : r ≠ 0 := by have := hG.one_lt_level; omega
  have h_amp : (r ^ j • D).IsAmple := hG.toIsAmple.nsmul (pow_ne_zero j hr0)
  obtain ⟨N, hN_val, hN_kills⟩ := hG.exists_val_eq_one_nsmul_mem
  have h_dual : ∀ a ∈ (r ^ j • D).riemannForm.dualSubmodule L, (N * r ^ j) • a ∈ L := by
    intro a ha
    have ha' : r ^ j • a ∈ D.riemannForm.dualSubmodule L := by
      intro l hl
      have h1 := ha l hl
      rw [riemannForm_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, ← LinearMap.smul_apply,
        ← map_nsmul] at h1
      exact h1
    simpa [mul_smul] using hN_kills _ ha'
  exact
    { h_amp, hG with
      exists_val_eq_one_nsmul_mem := ⟨N * r ^ j, by simp [hN_val, hG.val_level_eq_one], h_dual⟩ }

/-- A fixed-point doubling argument for `HasShiftBound`: if some constant `D₀` serves every
`(B i, w i)`, and whenever `D` serves every `(B i, w i)` the constant `D * C` serves every
`(B i + B i, w i)`, then `C` serves every `(B i, w i)`. -/
theorem HasShiftBound.of_doubling {ι : Sort*} (B : ι → V →L[ℝ] V →L[ℂ] ℂ)
    (w : ι → torsionPoints L) {C : ℝ≥0}
    (h_nonempty : ∃ D₀ : ℝ≥0, ∀ i : ι, HasShiftBound L v (B i) (w i) D₀)
    (h_double : ∀ D : ℝ≥0, (∀ i : ι, HasShiftBound L v (B i) (w i) D) →
      ∀ i : ι, HasShiftBound L v (B i + B i) (w i) (D * C)) :
    ∀ i : ι, HasShiftBound L v (B i) (w i) C := by
  let P (D : ℝ≥0) : Prop := ∀ i : ι, HasShiftBound L v (B i) (w i) D
  have h_ne : Nonempty (Subtype P) := nonempty_subtype.mpr h_nonempty
  set D : ℝ≥0 := ⨅ D' : Subtype P, D'.val
  have hD : P D := fun i φ hφ hb y ↦
    NNReal.le_iInf_mul fun D' : Subtype P ↦ D'.property i φ hφ hb y
  have hsqrt : P (NNReal.sqrt (D * C)) := by
    intro i φ hφ hb y
    have h_sq_mem : (fun x ↦ φ x * φ (x + 0)) ∈ thetaSizes L v (B i + B i) :=
      mul_shift_mem_thetaSizes hφ hφ 0
    obtain ⟨M, hM⟩ := hb
    have h_sq_bdd : BddAbove (range fun x ↦ φ x * φ (x + 0)) :=
      ⟨M * M, forall_mem_range.mpr fun x ↦ mul_le_mul' (hM ⟨x, rfl⟩) (hM ⟨x + 0, rfl⟩)⟩
    have hstep := h_double D hD i _ h_sq_mem h_sq_bdd y
    have h1 : (φ y ^ 2) ^ 2 ≤ (D * C) * (⨆ x : torsionPoints L, φ x * φ (x + w i)) ^ 2 := by
      simpa only [add_zero, ← sq, mul_pow, NNReal.iSup_pow] using hstep
    rw [← NNReal.le_sqrt_iff_sq_le, NNReal.sqrt_mul, NNReal.sqrt_sq] at h1
    exact h1
  have hsq : D ^ 2 ≤ D * C :=
    NNReal.le_sqrt_iff_sq_le.mp (ciInf_le' Subtype.val (⟨_, hsqrt⟩ : Subtype P))
  have hDC : D ≤ C := by
    rcases eq_or_ne D 0 with hD0 | hD0
    · rw [hD0]
      exact zero_le
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) (pos_iff_ne_zero.mpr hD0)
  intro i φ hφ hb y
  calc φ y ^ 2 ≤ D * ⨆ x, φ x * φ (x + w i) := hD i φ hφ hb y
    _ ≤ C * ⨆ x, φ x * φ (x + w i) := by gcongr

/-- A function on `torsionPoints L` that factors through `V ⧸ L` takes finitely many values on the
points `x` with `n • x ∈ L`, for `n ≠ 0`, whenever `L` is finitely generated over `ℤ`. -/
theorem finite_range_nsmul_torsionPoints [Module.Finite ℤ L] {α : Type*} {p : torsionPoints L → α}
    {n : ℕ} (hn : n ≠ 0) (hp : p.FactorsThrough fun x : torsionPoints L ↦ L.mkQ x) :
    (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite := by
  let M : Submodule ℤ (V ⧸ L) :=
    L.map (L.mkQ ∘ₗ (((n : ℂ)⁻¹ • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℤ))
  have hM : (M : Set (V ⧸ L)).Finite := by
    have hLfg : L.FG := by
      simpa only [Submodule.map_top, Submodule.range_subtype] using
        (Module.Finite.fg_top (R := ℤ) (M := L)).map L.subtype
    have hfg : M.FG :=
      hLfg.map (L.mkQ ∘ₗ (((n : ℂ)⁻¹ • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℤ))
    obtain ⟨s, hs⟩ := hfg
    have hnM : ∀ y : V ⧸ L, y ∈ M → n • y = 0 := by
      rintro _ ⟨l, hl, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
        LinearMap.id_apply, mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
        one_smul]
      exact hl
    have hsub : (M : Set (V ⧸ L)) ⊆
        range fun c : s → Fin n ↦ ∑ a : s, (c a : ℕ) • (a : V ⧸ L) := by
      intro y hy
      rw [SetLike.mem_coe, ← hs, Finsupp.mem_span_iff_linearCombination] at hy
      obtain ⟨c, rfl⟩ := hy
      refine ⟨fun a ↦ ⟨(c a % (n : ℤ)).toNat, ?_⟩, ?_⟩
      · have hmod := Int.emod_lt_of_pos (c a) (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hnonneg := Int.emod_nonneg (c a) (Int.natCast_ne_zero.mpr hn)
        omega
      · rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype c (fun i a ↦ a • (i : V ⧸ L)) (fun _ ↦ zero_smul _ _)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have haM : (a : V ⧸ L) ∈ M := hs ▸ Submodule.subset_span a.property
        have hdiv : c a = (n : ℤ) * (c a / n) + c a % n := (Int.mul_ediv_add_emod (c a) n).symm
        have hnonneg : 0 ≤ c a % (n : ℤ) := Int.emod_nonneg (c a) (Int.natCast_ne_zero.mpr hn)
        calc ((c a % (n : ℤ)).toNat : ℕ) • (a : V ⧸ L)
            = (((c a % (n : ℤ)).toNat : ℤ)) • (a : V ⧸ L) := (natCast_zsmul _ _).symm
          _ = (c a % (n : ℤ)) • (a : V ⧸ L) := by rw [Int.toNat_of_nonneg hnonneg]
          _ = (c a / n) • ((n : ℤ) • (a : V ⧸ L)) + (c a % (n : ℤ)) • (a : V ⧸ L) := by
              rw [natCast_zsmul, hnM _ haM, smul_zero, zero_add]
          _ = ((n : ℤ) * (c a / n) + c a % n) • (a : V ⧸ L) := by
              rw [add_smul, mul_comm (n : ℤ), mul_smul]
          _ = c a • (a : V ⧸ L) := by rw [← hdiv]
    exact (Set.finite_range _).subset hsub
  refine (hM.image (extend (fun x : torsionPoints L ↦ L.mkQ x) p (p ∘ 0))).subset
    (range_subset_iff.mpr fun x ↦ ⟨L.mkQ x, ⟨n • (x : V), x.property, ?_⟩, hp.extend_apply ..⟩)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    LinearMap.id_apply, mkQ_apply]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- For an Appell–Humbert datum `D` whose semicharacter has order dividing `n`, the rescaled power
`z ↦ g (2 • z) ^ n` of a theta function `g` of `D` is a theta function of `(4 * n) • D`. -/
theorem comp_two_smul_pow_mem_thetaSpace {D : AppellHumbertData L} {g : V → ℂ} {n : ℕ}
    (hχn : ∀ l : L, D.semichar l ^ n = 1) (hg : g ∈ D.thetaSpace) :
    (fun z ↦ g ((2 : ℂ) • z) ^ n) ∈ ((4 * n) • D).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨?_, fun l z ↦ ?_⟩
  · have hdiff := differentiable_of_mem_thetaSpace hg
    exact (hdiff.comp (differentiable_id.const_smul (2 : ℂ))).pow n
  · have h2l : (2 : ℂ) • (l : V) = ((2 • l : L) : V) := by
      rw [AddSubmonoidClass.coe_nsmul, ofNat_smul_eq_nsmul ℂ]
    have hmul : (2 : ℂ) • (z + l) = (2 : ℂ) • z + ((2 • l : L) : V) := by
      rw [smul_add, h2l]
    have hχ2 : (D.semichar (2 • l) : ℂ) ^ n = 1 := by
      simpa using congrArg ((↑) : Circle → ℂ) (hχn (2 • l))
    have hχ4 : (D.semichar l : ℂ) ^ (4 * n) = 1 := by
      have h4 : D.semichar l ^ (4 * n) = 1 := by rw [pow_mul', hχn l, one_pow]
      simpa using congrArg ((↑) : Circle → ℂ) h4
    rw [hmul, apply_add_of_mem_thetaSpace hg (2 • l), factor_def, mul_pow, mul_pow, hχ2, one_mul,
      factor_nsmul, factor_def, mul_pow, hχ4, one_mul, ← exp_natCast_mul, ← exp_natCast_mul]
    congr 2
    have hform1 : D.form ((2 • l : L) : V) ((2 : ℂ) • z) = 4 * D.form l z := by
      rw [AddSubmonoidClass.coe_nsmul, map_nsmul, _root_.smul_apply, map_smul, smul_eq_mul,
        nsmul_eq_mul]
      push_cast
      ring
    have hform2 : D.form ((2 • l : L) : V) ((2 • l : L) : V) = 4 * D.form l l := by
      rw [AddSubmonoidClass.coe_nsmul, map_nsmul (D.form _), map_nsmul D.form, _root_.smul_apply,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hform1, hform2]
    push_cast
    ring

/-- The theta size in degree `(4 * n) • B` of `a • (z ↦ g (2 • z) ^ n)` at `y` is
`thetaSize L v B g (2 • y) ^ n * v a`. -/
theorem thetaSize_nsmul_comp_two_smul (a : ℂ) (g : V → ℂ) (n : ℕ) (y : torsionPoints L) :
    thetaSize L v ((4 * n) • B) (a • fun z ↦ g ((2 : ℂ) • z) ^ n) y =
      thetaSize L v B g (2 • y) ^ n * v a := by
  have h2y : (2 : ℂ) • (y : V) = ((2 • y : torsionPoints L) : V) := by
    rw [AddSubmonoidClass.coe_nsmul, ofNat_smul_eq_nsmul ℂ]
  have hform : B ((2 • y : torsionPoints L) : V) ((2 • y : torsionPoints L) : V) = 4 * B y y := by
    rw [AddSubmonoidClass.coe_nsmul, map_nsmul (B _), map_nsmul B, _root_.smul_apply,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [thetaSize_smul, mul_comm (v a), thetaSize_apply, thetaSize_apply, ← map_pow, mul_pow,
    ← exp_natCast_mul]
  congr 2
  simp only [h2y, _root_.smul_apply, nsmul_eq_mul, hform]
  congr 2
  push_cast
  ring

/-- If `D` and `D'` are Appell–Humbert data and `u₀, t ∈ V` satisfy
`D.riemannForm u₀ = D'.riemannForm t`, then the product of twisted translates
`D'.twistedTranslate (u₀ - t) f * (D - D').twistedTranslate u₀ g` lies in `D.thetaSpace`. -/
theorem twistedTranslate_mul_twistedTranslate_sub_mem_thetaSpace {D D' : AppellHumbertData L}
    {f g : V → ℂ} (hf : f ∈ D'.thetaSpace) (hg : g ∈ (D - D').thetaSpace) {u₀ t : V}
    (hu₀ : ∀ y : V, D.riemannForm u₀ y = D'.riemannForm t y) :
    D'.twistedTranslate (u₀ - t) f * (D - D').twistedTranslate u₀ g ∈ D.thetaSpace := by
  have h_char : D'.riemannChar (u₀ - t) * (D - D').riemannChar u₀ = 1 := by
    ext l
    simp only [mul_apply, riemannChar_apply, one_apply, ← Circle.exp_add, ← mul_add, map_sub,
      LinearMap.sub_apply, riemannForm_sub]
    have h0 : D'.riemannForm u₀ l - D'.riemannForm t l +
        (D.riemannForm u₀ l - D'.riemannForm u₀ l) = 0 := by
      linarith [hu₀ l]
    rw [h0, mul_zero, Circle.exp_zero]
  have h1 := mul_mem_thetaSpace_add (twistedTranslate_mem_thetaSpace hf (u₀ - t))
    (twistedTranslate_mem_thetaSpace hg u₀)
  have h_eq : D' + ofAddChar (D'.riemannChar (u₀ - t)) +
      ((D - D') + ofAddChar ((D - D').riemannChar u₀)) = D := by
    rw [add_add_add_comm, add_sub_cancel, ← ofAddChar_mul, h_char, ofAddChar_one, add_zero]
  rwa [h_eq] at h1

/-! ### Density, boundedness, and shift bounds for full lattices -/

section FullLattice

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- A continuous function on `V` that vanishes on lattices of arbitrarily small mesh is zero: if
for continuous `ℂ`-linear maps `d` arbitrarily close to `0` there is a left inverse `c` of `d`
such that `f` vanishes on `c ⁻¹' L`, then `f = 0`. -/
theorem eq_zero_of_small_mesh {f : V → ℂ} (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 := by
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ
  let K : Set V := Metric.closedBall 0 (∑ i, ‖b i‖)
  have hK : IsCompact K := isCompact_closedBall _ _
  have h_cover (x : V) : ∃ l ∈ L, x + l ∈ K := by
    refine ⟨-ZSpan.floor b x, ((Module.finBasis ℤ L).ofZLatticeBasis_span ℝ).le
      (-ZSpan.floor b x).property, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg]
    simpa only [ZSpan.fract_apply] using ZSpan.norm_fract_le b x
  funext z
  by_contra hz
  have h_open : IsOpen {p : (V →L[ℂ] V) × V | f (z - p.1 p.2) ≠ 0} := by
    have hcont : Continuous fun p : (V →L[ℂ] V) × V ↦ f (z - p.1 p.2) :=
      hf.comp (continuous_const.sub (isBoundedBilinearMap_apply.continuous))
    exact isOpen_compl_singleton.preimage hcont
  obtain ⟨U, W, hU, _, h0U, hKW, hUW⟩ :=
    generalized_tube_lemma (s := {(0 : V →L[ℂ] V)}) (t := K) isCompact_singleton hK h_open
      (by
        rintro ⟨d, u⟩ ⟨hd, _⟩
        simp only [Set.mem_singleton_iff] at hd
        subst hd
        simpa using hz)
  have h_ne : ∀ᶠ d : V →L[ℂ] V in nhds 0, ∀ u ∈ K, f (z - d u) ≠ 0 :=
    Filter.mem_of_superset (hU.mem_nhds (h0U rfl)) fun d hd u hu ↦
      hUW (Set.mk_mem_prod hd (hKW hu))
  refine h_small (h_ne.mono fun d hd ⟨c, hcd, h_zero⟩ ↦ ?_)
  obtain ⟨l, hl, hu⟩ := h_cover (c z)
  have hcz : c (z - d (c z + l)) ∈ L := by
    rw [map_sub, hcd, sub_add_cancel_left]
    exact neg_mem hl
  exact hd _ hu (h_zero _ hcz)

/-- A continuous function on `V` that vanishes at all torsion points of `V ⧸ L` is zero. -/
theorem eq_zero_of_torsionPoints {f : V → ℂ} (hf : Continuous f)
    (h_zero : ∀ x : torsionPoints L, f x = 0) : f = 0 := by
  have h_mesh : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (1 : V →L[ℂ] V)) atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const 1
  have h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0 := by
    refine h_mesh.frequently ((eventually_ne_atTop 0).frequently.mono fun n hn ↦ ?_)
    refine ⟨n • (1 : V →L[ℂ] V), fun y ↦ ?_, fun y hy ↦ h_zero ⟨y, n, hn, hy⟩⟩
    simp only [_root_.smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn), one_smul]
  exact eq_zero_of_small_mesh (L := L) hf h_small

/-- For an ample datum `D` with semicharacter of order dividing `n ≠ 0` on a full lattice `L` and
`g ∈ D.thetaSpace`, `g ^ (4 * n)` lies in the `ℂ`-span of the twisted translates of
`z ↦ g (2 • z) ^ n` by the dual lattice of `(4 * n) • D`. -/
theorem pow_mem_span_twistedTranslate_comp_two_smul {D : AppellHumbertData L} {g : V → ℂ} {n : ℕ}
    (hD : D.IsPositive) (hn : n ≠ 0) (hχn : ∀ l : L, D.semichar l ^ n = 1)
    (hg : g ∈ D.thetaSpace) :
    g ^ (4 * n) ∈ Submodule.span ℂ
      ((fun a ↦ ((4 * n) • D).twistedTranslate a (fun z ↦ g ((2 : ℂ) • z) ^ n)) ''
        (((4 * n) • D).riemannForm.dualSubmodule L : Set V)) := by
  have h4n : 4 * n ≠ 0 := mul_ne_zero (by norm_num) hn
  obtain rfl | hg0 := eq_or_ne g 0
  · rw [zero_pow h4n]
    exact Submodule.zero_mem _
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hg0
  have hg₂0 : (fun z ↦ g ((2 : ℂ) • z) ^ n) ≠ 0 :=
    Function.ne_iff.mpr ⟨(2 : ℂ)⁻¹ • w, by simpa [smul_smul] using pow_ne_zero n hw⟩
  exact (hD.nsmul h4n).thetaSpace_le_of_twistedTranslate_mem
    (comp_two_smul_pow_mem_thetaSpace hχn hg) hg₂0 _
    (fun a ha ↦ Submodule.subset_span (Set.mem_image_of_mem _ ha))
    (pow_mem_thetaSpace_nsmul hg (4 * n))

/-- Every size function of a full lattice is bounded above on the torsion points. -/
theorem bddAbove_of_mem_thetaSizes {φ : torsionPoints L → ℝ≥0} (hφ : φ ∈ thetaSizes L v B) :
    BddAbove (range φ) := by
  obtain ⟨D, rfl, hD, g, hg, rfl⟩ := hφ
  obtain ⟨n, hn, hχn⟩ := hD.exists_semichar_pow_eq_one
  have hpos4 : ((4 * n) • D).IsPositive := hD.isPositive.nsmul (mul_ne_zero (by norm_num) hn)
  obtain ⟨hN, hNL⟩ := ((4 * n) • D).relIndex_ne_zero_and_nsmul_relIndex_mem hpos4.nondegenerate
  set N := L.toAddSubgroup.relIndex (((4 * n) • D).riemannForm.dualSubmodule L).toAddSubgroup
  let g₂ : V → ℂ := fun z ↦ g ((2 : ℂ) • z) ^ n
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp
    (pow_mem_span_twistedTranslate_comp_two_smul hD.isPositive hn hχn hg)
  refine ⟨1 ⊔ iSup (v ∘ c), forall_mem_range.mpr fun ⟨x, m, hm, hx⟩ ↦ ?_⟩
  let H : Submodule ℤ (torsionPoints L) := L.comap ((N * m) • (torsionPoints L).subtype)
  have h_fin : (range fun z : H ↦ thetaSize L v D.form g z).Finite :=
    finite_range_nsmul_torsionPoints (mul_ne_zero hN hm)
      (factorsThrough_mkQ_of_mem_thetaSizes (thetaSize_mem_thetaSizes hD hg))
  set M : ℝ≥0 := ⨆ z : H, thetaSize L v D.form g z
  have h_le (z : torsionPoints L) (hz : z ∈ H) : thetaSize L v D.form g z ≤ M :=
    le_ciSup h_fin.bddAbove ⟨z, hz⟩
  have h_size_pow_le (z : H) :
      thetaSize L v ((4 * n) • D).form (g ^ (4 * n)) z ≤ M ^ n * iSup (v ∘ c) := by
    rw [← hc, thetaSize_eq_valuation_twistedTranslate, map_sum, Finset.sum_apply]
    refine v.map_sum_le fun i _ ↦ ?_
    let a : torsionPoints L := ⟨i, N, hN, hNL _ (ht i.property)⟩
    have ha : a ∈ H := by
      change (N * m) • (a : V) ∈ L
      rw [mul_comm, mul_smul]; exact nsmul_mem (hNL _ (ht i.property)) m
    rw [← map_smul, ← thetaSize_eq_valuation_twistedTranslate]
    calc thetaSize L v ((4 * n) • D).form (((4 * n) • D).twistedTranslate a (c i • g₂)) z
        = thetaSize L v ((4 * n) • D).form (c i • g₂) (z + a) :=
          thetaSize_twistedTranslate ((4 * n) • D) (c i • g₂) a z
      _ = thetaSize L v D.form g (2 • ((z : torsionPoints L) + a)) ^ n * v (c i) := by
          rw [form_nsmul]
          exact thetaSize_nsmul_comp_two_smul (c i) g n ((z : torsionPoints L) + a)
      _ ≤ M ^ n * iSup (v ∘ c) := by
          gcongr
          exacts [h_le _ (nsmul_mem (add_mem z.property ha) 2), Finite.le_ciSup (v ∘ c) i]
  have h_pow : M ^ (4 * n) ≤ M ^ n * iSup (v ∘ c) := by
    rw [NNReal.iSup_pow]
    refine ciSup_le' fun z ↦ ?_
    rw [show thetaSize L v D.form g z ^ (4 * n) =
      thetaSize L v ((4 * n) • D).form (g ^ (4 * n)) z by
        rw [form_nsmul, thetaSize_nsmul_pow, Pi.pow_apply]]
    exact h_size_pow_le z
  have hx_H : (⟨x, m, hm, hx⟩ : torsionPoints L) ∈ H := by
    change (N * m) • x ∈ L; rw [mul_smul]; exact nsmul_mem hx N
  refine (h_le _ hx_H).trans ?_
  obtain hM | hM := le_or_gt M 1
  · exact le_sup_of_le_left hM
  · refine le_sup_of_le_right (le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans hM) n))
    calc M ^ n * M = M ^ (n + 1) := (pow_succ M n).symm
      _ ≤ M ^ (4 * n) := pow_le_pow_right₀ hM.le (by omega)
      _ ≤ M ^ n * iSup (v ∘ c) := h_pow

/-- Every value of a size function is at most its supremum. -/
theorem le_iSup_of_mem_thetaSizes {φ : torsionPoints L → ℝ≥0} (hφ : φ ∈ thetaSizes L v B)
    (x : torsionPoints L) : φ x ≤ iSup φ :=
  le_ciSup (bddAbove_of_mem_thetaSizes hφ) x

/-- Under `HasMultiplicativeThetaNorm`, the theta norm of a product of theta functions of ample
data `D`, `D'` in the sum of degrees is the product of their theta norms. -/
theorem HasMultiplicativeThetaNorm.thetaNorm_mul (h : HasMultiplicativeThetaNorm L v)
    {D D' : AppellHumbertData L} (hD : D.IsAmple) (hD' : D'.IsAmple) {f g : V → ℂ}
    (hf : f ∈ D.thetaSpace) (hg : g ∈ D'.thetaSpace) :
    thetaNorm L v (D.form + D'.form) (f * g) =
      thetaNorm L v D.form f * thetaNorm L v D'.form g := by
  have hφ := thetaSize_mem_thetaSizes (v := v) hD hf
  have hψ := thetaSize_mem_thetaSizes (v := v) hD' hg
  rw [thetaNorm_def, thetaNorm_def, thetaNorm_def, thetaSize_add_mul]
  exact h hφ hψ (bddAbove_of_mem_thetaSizes hφ) (bddAbove_of_mem_thetaSizes hψ)

/-- The theta norm of a nonzero theta function of an ample datum is positive. -/
theorem IsAmple.thetaNorm_pos {D : AppellHumbertData L} (hD : D.IsAmple) {f : V → ℂ}
    (hf : f ∈ D.thetaSpace) (h_ne : f ≠ 0) : 0 < thetaNorm L v D.form f := by
  have h_not_zero : ¬∀ x : torsionPoints L, f x = 0 :=
    mt (eq_zero_of_torsionPoints (differentiable_of_mem_thetaSpace hf).continuous) h_ne
  push Not at h_not_zero
  obtain ⟨x, hx⟩ := h_not_zero
  rw [thetaNorm_def, lt_ciSup_iff (bddAbove_of_mem_thetaSizes (thetaSize_mem_thetaSizes hD hf))]
  refine ⟨x, ?_⟩
  rw [thetaSize_apply, map_mul]
  exact mul_pos (v.pos_iff.mpr (exp_ne_zero _)) (v.pos_iff.mpr hx)

/-- If `B + B'` satisfies the shift bound with constant `1` at `y - x - w`, then
`φ x * ψ y ≤ ⨆ z, φ z * ψ (z + w)` for all sizes `φ`, `ψ` of degrees `B`, `B'`. -/
theorem mul_le_iSup_of_hasShiftBound {φ ψ : torsionPoints L → ℝ≥0}
    (hφ : φ ∈ thetaSizes L v B) (hψ : ψ ∈ thetaSizes L v B') {x y w : torsionPoints L}
    (h_shift : HasShiftBound L v (B + B') (y - x - w) 1) :
    φ x * ψ y ≤ ⨆ z : torsionPoints L, φ z * ψ (z + w) := by
  set d : torsionPoints L := y - x - w with hd
  let ρ (k : ℕ) : ℝ≥0 := ⨆ z : torsionPoints L, φ z * ψ (z + (w + k • d))
  have h_le (k : ℕ) (z : torsionPoints L) : φ z * ψ (z + (w + k • d)) ≤ ρ k :=
    le_iSup_of_mem_thetaSizes (mul_shift_mem_thetaSizes hφ hψ _) z
  obtain ⟨n, hn, hnd⟩ := d.property
  have h_per : ρ 0 = ρ n := by
    refine iSup_congr fun z ↦ congrArg (φ z * ·) ?_
    refine factorsThrough_mkQ_of_mem_thetaSizes hψ ?_
    dsimp only
    rw [zero_smul, add_zero, Submodule.coe_add, Submodule.coe_add, Submodule.coe_add,
      AddSubmonoidClass.coe_nsmul, map_add, map_add, map_add,
      show L.mkQ (n • (d : V)) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hnd, add_zero]
  have h_convex (k : ℕ) : ρ (k + 1) * ρ (k + 1) ≤ ρ k * ρ (k + 1 + 1) := by
    let F (z : torsionPoints L) : ℝ≥0 := φ z * ψ (z + (w + (k + 1) • d))
    calc ρ (k + 1) * ρ (k + 1) = ⨆ z, F z ^ 2 := by rw [← sq, NNReal.iSup_pow]
      _ ≤ 1 * ⨆ z, F z * F (z + d) := ciSup_le' (h_shift _ (mul_shift_mem_thetaSizes hφ hψ _)
          (bddAbove_of_mem_thetaSizes (mul_shift_mem_thetaSizes hφ hψ _)))
      _ = ⨆ z, φ (z + d) * ψ (z + d + (w + k • d)) *
            (φ z * ψ (z + (w + (k + 1 + 1) • d))) := by
          rw [one_mul]
          refine iSup_congr fun z ↦ ?_
          have h1 : z + (w + (k + 1) • d) = z + d + (w + k • d) := by
            rw [succ_nsmul]; abel
          have h2 : z + d + (w + (k + 1) • d) = z + (w + (k + 1 + 1) • d) := by
            rw [add_nsmul d (k + 1) 1, one_smul]; abel
          dsimp only [F]
          rw [h1, h2]
          ring
      _ ≤ ρ k * ρ (k + 1 + 1) :=
          ciSup_le' fun z ↦ mul_le_mul' (h_le k (z + d)) (h_le (k + 1 + 1) z)
  by_contra! h_lt
  have h_step (k : ℕ) : ρ k < ρ (k + 1) := by
    induction k with
    | zero =>
      have hy : x + (w + 1 • d) = y := by
        rw [one_smul, hd]
        abel
      have h0 : ρ 0 < φ x * ψ y := by simpa [ρ] using h_lt
      exact h0.trans_le (hy ▸ h_le 1 x)
    | succ k ih =>
      have hpos : 0 < ρ (k + 1) := (zero_le : 0 ≤ ρ k).trans_lt ih
      have h1 : ρ k * ρ (k + 1) < ρ (k + 1) * ρ (k + 1) := mul_lt_mul_of_pos_right ih hpos
      have h2 : ρ k * ρ (k + 1) < ρ k * ρ (k + 1 + 1) := h1.trans_le (h_convex k)
      exact lt_of_mul_lt_mul_left h2 (zero_le : 0 ≤ ρ k)
  exact (strictMono_nat_of_lt_succ h_step (Nat.pos_of_ne_zero hn)).ne h_per

/-- If `D` is ample, `D.form - B'` has positive Riemann form, and the shift bound for `w` with
constant `C` holds for the sizes of all theta functions of `D`, then `HasShiftBound L v B' w C`
holds. -/
theorem HasShiftBound.of_isPositiveForm_sub {D : AppellHumbertData L} (hD : D.IsAmple)
    (h_pos : IsPositiveForm (D.form - B')) {w : torsionPoints L} {C : ℝ≥0}
    (h_shift : ∀ f ∈ D.thetaSpace, ∀ y : torsionPoints L,
      thetaSize L v D.form f y ^ 2 ≤
        C * ⨆ x : torsionPoints L, thetaSize L v D.form f x * thetaSize L v D.form f (x + w)) :
    HasShiftBound L v B' w C := by
  intro φ₀ hφ₀ _ x
  obtain ⟨D', rfl, hD', f, hf, rfl⟩ := hφ₀
  have hφ : thetaSize L v D'.form f ∈ thetaSizes L v D'.form := thetaSize_mem_thetaSizes hD' hf
  have h_ample' : (D - D').IsAmple :=
    hD.sub hD' (by simpa only [isPositive_iff_isPositiveForm, form_sub] using h_pos)
  obtain ⟨g, hg, hg0⟩ := h_ample'.isPositive.exists_mem_thetaSpace_ne_zero
  obtain ⟨hN, hNL⟩ := D.relIndex_ne_zero_and_nsmul_relIndex_mem hD.isPositive.nondegenerate
  set N := L.toAddSubgroup.relIndex (D.riemannForm.dualSubmodule L).toAddSubgroup
  have hσ : thetaSize L v (D - D').form g ∈ thetaSizes L v (D - D').form :=
    thetaSize_mem_thetaSizes h_ample' hg
  have hσ_pos : 0 < iSup (thetaSize L v (D - D').form g) := h_ample'.thetaNorm_pos hg hg0
  set φ : torsionPoints L → ℝ≥0 := thetaSize L v D'.form f
  set σ : torsionPoints L → ℝ≥0 := thetaSize L v (D - D').form g
  set S : ℝ≥0 := ⨆ z : torsionPoints L, φ z * φ (z + w)
  have h_sq_le (s : torsionPoints L) : φ x ^ 2 * σ s ^ 2 ≤ C * (S * iSup σ ^ 2) := by
    let t : torsionPoints L := s - x
    let u₀ : V := (D.riemannForm.toDual hD.isPositive.nondegenerate).symm (D'.riemannForm t)
    have hu₀ (y : V) : D.riemannForm u₀ y = D'.riemannForm t y := by simp [u₀]
    obtain ⟨r, hr, hrt⟩ := t.property
    have h_dual : r • u₀ ∈ D.riemannForm.dualSubmodule L := fun l hl ↦ by
      rw [show D.riemannForm (r • u₀) l = D'.riemannForm (r • (t : V)) l by simp [hu₀]]
      exact D'.le_dualSubmodule hrt l hl
    let u : torsionPoints L := ⟨u₀, N * r, mul_ne_zero hN hr,
      by simpa [mul_smul] using hNL _ h_dual⟩
    have h_mem : D'.twistedTranslate (u - t : torsionPoints L) f *
        (D - D').twistedTranslate u g ∈ D.thetaSpace :=
      twistedTranslate_mul_twistedTranslate_sub_mem_thetaSpace hf hg hu₀
    have h_size (y : torsionPoints L) :
        thetaSize L v D.form (D'.twistedTranslate (u - t : torsionPoints L) f *
          (D - D').twistedTranslate u g) y = φ (y + (u - t)) * σ (y + u) := by
      have hform : D.form = D'.form + (D - D').form := by
        ext a b; simp only [form_sub, _root_.add_apply, _root_.sub_apply, add_sub_cancel]
      rw [hform, thetaSize_add_mul, Pi.mul_apply, thetaSize_twistedTranslate,
        thetaSize_twistedTranslate]
    calc φ x ^ 2 * σ s ^ 2
        = (φ (s - u + (u - t)) * σ (s - u + u)) ^ 2 := by
            rw [show s - u + (u - t) = x by simp only [t]; abel, sub_add_cancel, mul_pow]
      _ ≤ C * ⨆ z, φ (z + (u - t)) * σ (z + u) * (φ (z + w + (u - t)) * σ (z + w + u)) := by
            simpa only [← h_size] using h_shift _ h_mem (s - u)
      _ ≤ C * (S * iSup σ ^ 2) := by
            gcongr
            refine ciSup_le' fun z ↦ ?_
            rw [mul_mul_mul_comm, add_right_comm z w, sq]
            gcongr
            exacts [le_iSup_of_mem_thetaSizes (mul_shift_mem_thetaSizes hφ hφ w) _,
              le_iSup_of_mem_thetaSizes hσ _, le_iSup_of_mem_thetaSizes hσ _]
  refine le_of_mul_le_mul_right ?_ (pow_pos hσ_pos 2)
  calc φ x ^ 2 * iSup σ ^ 2 = φ x ^ 2 * ⨆ s, σ s ^ 2 := by rw [NNReal.iSup_pow]
    _ ≤ C * (S * iSup σ ^ 2) := NNReal.mul_iSup_le h_sq_le
    _ = C * S * iSup σ ^ 2 := (mul_assoc C S _).symm

end FullLattice

end TauCeti.AppellHumbertData
