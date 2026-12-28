/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.DoubleDual
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.SelfDual

/-!
# The matrix of the double dual under a gauge

Let `P` be a system of F-symbols for which `a ↦ ā` gives duals (`TauCeti.FSymbols.IsDuality`), and
let `g` be a normalized gauge. It rescales the basis vector of the one-dimensional space
`S ā ⊗ S a ⟶ S u` by a unit `x_a`, and so the one of `S a ⊗ S ā ⟶ S u` by `y_a = x_ā`. This file
computes the matrices of the rotation and of the double dual for `g • P`:

* `Ρ^{abc}` becomes `(y_c / y_a) • g^{ab}_c * Ρ^{abc} * (g^{bc'}_{a'})⁻¹`, where `a'` and `c'` are
  the duals of `a` and `c`;
* `D^{ab}_c` becomes `(x_c y_a y_b) / (x_a x_b y_c) • g^{ab}_c * D^{ab}_c * (g^{ab}_c)⁻¹`.

If `g^{ab}_c` commutes with `D^{ab}_c`, for example if `g` changes only the basis vectors of the
spaces `S ā ⊗ S a ⟶ S u` or if `N_{ab}^c ≤ 1`, then `D^{ab}_c` is only multiplied by the scalar.

## Main definitions

* `TauCeti.FSymbols.IsDuality.gaugeScalar`: the unit `x_a`.

## Main results

* `TauCeti.FusionRules.gaugeGroup.smul_rotation`: the effect of a gauge on
  `TauCeti.PreFSymbols.rotation`.
* `TauCeti.FSymbols.IsDuality.rotation_smul`: the effect of a gauge on `Ρ^{abc}`.
* `TauCeti.FSymbols.IsDuality.doubleDual_smul`: the effect of a gauge on `D^{ab}_c`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the scalar `s_a`, §E.2.3, eq. (197), p. 77, for the maps
  that raise or lower one index of a fusion space, and §E.6.1, eqs. (239)–(242), pp. 90–91, for
  changes of the bases of the fusion spaces, all over `ℂ`.
-/

public section

noncomputable section

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R] {N : FusionRules ι}

namespace FusionRules.gaugeGroup

/-- The factor of the rotation matrix that comes from `(F^{a'ab}_b)⁻¹`, after a gauge. -/
private theorem smul_Finv_unit_col (g : N.gaugeGroup R) (P : PreFSymbols R N) (a a' b c : ι)
    [Subsingleton (Fin (N.N a' a N.unit))] (i₀ : Fin (N.N a' a N.unit)) :
    Matrix.of (fun i k ↦ (g • P).Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩) =
      (g.val a' a N.unit).inv i₀ i₀ • ((g.val a b c).val *
        Matrix.of (fun i k ↦ P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩) *
          (g.val a' c b).val.transpose) := by
  refine Matrix.ext fun i k ↦ ?_
  rw [Matrix.of_apply, smul_preFSymbols_Finv_apply, Fintype.sum_subsingleton _ i₀,
    Fintype.sum_subsingleton _ (N.unitLeft b), Finset.sum_comm]
  simp only [unit_left, Units.inv_eq_val_inv, inv_one, Units.val_one, Matrix.one_apply_eq, mul_one,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- The factor of the rotation matrix that comes from `(F^{a'cc'}_{a'})⁻¹`, after a gauge. -/
private theorem smul_Finv_unit_row (g : N.gaugeGroup R) (P : PreFSymbols R N) (a' b c c' : ι)
    [Subsingleton (Fin (N.N c c' N.unit))] (k₀ : Fin (N.N c c' N.unit)) :
    Matrix.of (fun k m ↦ (g • P).Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩) =
      (g.val c c' N.unit).val k₀ k₀ • ((g.val a' c b).inv.transpose *
        Matrix.of (fun k m ↦ P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩) *
          (g.val b c' a').inv) := by
  refine Matrix.ext fun k m ↦ ?_
  rw [Matrix.of_apply, smul_preFSymbols_Finv_apply, Finset.sum_comm]
  simp only [Fintype.sum_subsingleton _ k₀, Fintype.sum_subsingleton _ (N.unitRight a'),
    unit_right, Units.val_one, Matrix.one_apply_eq, mul_one, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- The rotation matrix is the product of its two factors. -/
private theorem rotation_eq_mul (P : PreFSymbols R N) (a a' b c c' : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) :
    P.rotation a a' b c c' i₀ k₀ =
      Matrix.of (fun i k ↦ P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩) *
        Matrix.of fun k m ↦ P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩ :=
  Matrix.ext fun i m ↦ by
    simp only [PreFSymbols.rotation_apply, Matrix.mul_apply, Matrix.of_apply]

/-- **The rotation matrix under a gauge.** A normalized gauge changes the bases of
`S a ⊗ S b ⟶ S c` and `S b ⊗ S c' ⟶ S a'`, multiplies by its scalar on `c ⊗ c' → u` and divides by
its scalar on `a' ⊗ a → u`. -/
theorem smul_rotation (g : N.gaugeGroup R) (P : PreFSymbols R N) (a a' b c c' : ι)
    (ha : N.N a' a N.unit ≤ 1) (hc : N.N c c' N.unit ≤ 1) (i₀ : Fin (N.N a' a N.unit))
    (k₀ : Fin (N.N c c' N.unit)) :
    (g • P).rotation a a' b c c' i₀ k₀ =
      ((g.val a' a N.unit).inv i₀ i₀ * (g.val c c' N.unit).val k₀ k₀) •
        ((g.val a b c).val * P.rotation a a' b c c' i₀ k₀ * (g.val b c' a').inv) := by
  have := Fin.subsingleton_iff_le_one.2 ha
  have := Fin.subsingleton_iff_le_one.2 hc
  -- The changes of the basis of `S a' ⊗ S c ⟶ S b` cancel.
  have hg : (g.val a' c b).val.transpose * (g.val a' c b).inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_val, Matrix.transpose_one]
  simp only [rotation_eq_mul, smul_Finv_unit_col, smul_Finv_unit_row, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g.val a' c b).val.transpose, hg, Matrix.one_mul,
    mul_comm ((g.val c c' N.unit).val k₀ k₀)]

end FusionRules.gaugeGroup

namespace FSymbols.IsDuality

variable {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (g : N.gaugeGroup R)

/-- An entry of an invertible matrix of size at most one is inverse to the entry of the inverse. -/
private theorem val_mul_inv_apply {n : ℕ} (hn : n ≤ 1) (A : (Matrix (Fin n) (Fin n) R)ˣ)
    (i : Fin n) : A.val i i * A.inv i i = 1 := by
  have := Fin.subsingleton_iff_le_one.2 hn
  have h := congrFun₂ A.val_inv i i
  rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ i, Matrix.one_apply_eq] at h

/-- The unit `x_a` by which the gauge `g` rescales the basis vector of `S ā ⊗ S a ⟶ S u`. Its value
at `ā` is the unit `y_a` for `S a ⊗ S ā ⟶ S u`. -/
def gaugeScalar (a : ι) : Rˣ where
  val := (g.val (bar a) a N.unit).val ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_bar_self_unit_pos rfl⟩
  inv := (g.val (bar a) a N.unit).inv ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_bar_self_unit_pos rfl⟩
  val_inv := val_mul_inv_apply (h.N_bar_self_unit a).le _ _
  inv_val := (mul_comm _ _).trans (val_mul_inv_apply (h.N_bar_self_unit a).le _ _)

/-- The defining property of `TauCeti.FSymbols.IsDuality.gaugeScalar`. The label `a'` is `bar a`; it
is a variable, so that the lemma also applies to `bar a` and its dual `a`. -/
theorem gauge_val_apply {a a' : ι} (ha : bar a = a') (i j : Fin (N.N a' a N.unit)) :
    (g.val a' a N.unit).val i j = h.gaugeScalar g a := by
  subst ha
  have := Fin.subsingleton_iff_le_one.2 (h.N_bar_self_unit a).le
  rw [Subsingleton.elim i ⟨0, h.N_bar_self_unit_pos rfl⟩,
    Subsingleton.elim j ⟨0, h.N_bar_self_unit_pos rfl⟩, gaugeScalar]

/-- The entry of the inverse gauge on `S ā ⊗ S a ⟶ S u` is the inverse of
`TauCeti.FSymbols.IsDuality.gaugeScalar`. -/
theorem gauge_inv_apply {a a' : ι} (ha : bar a = a') (i j : Fin (N.N a' a N.unit)) :
    (g.val a' a N.unit).inv i j = ↑(h.gaugeScalar g a)⁻¹ := by
  subst ha
  have := Fin.subsingleton_iff_le_one.2 (h.N_bar_self_unit a).le
  rw [Subsingleton.elim i ⟨0, h.N_bar_self_unit_pos rfl⟩,
    Subsingleton.elim j ⟨0, h.N_bar_self_unit_pos rfl⟩, gaugeScalar, Units.inv_mk]

/-- The matrix `Ρ^{abc}` in terms of `TauCeti.PreFSymbols.rotation`. -/
private theorem rotation_eq_smul {a a' c c' : ι} (ha : bar a = a') (hc : bar c = c') (b : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) :
    h.rotation ha hc b = (↑(h.scalar a')⁻¹ : R) • P.rotation a a' b c c' i₀ k₀ :=
  Matrix.ext fun i m ↦ by
    rw [h.rotation_apply ha hc b i₀ k₀, Matrix.smul_apply, PreFSymbols.rotation_apply, smul_eq_mul]

variable (h' : (g • P).IsDuality bar)

/-- The zigzag scalar `s_a` is multiplied by `x_a / y_a`. -/
private theorem scalar_eq (a : ι) :
    h'.scalar a = h.gaugeScalar g a / h.gaugeScalar g (bar a) * h.scalar a := by
  have hs := FusionRules.gaugeGroup.smul_F_unit_unit g P.toPreFSymbols (h.N_bar_self_unit a).le
    (h.N_self_bar_unit a).le ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩
  rw [← FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols, h'.F_unit_eq_scalar rfl,
    h.F_unit_eq_scalar rfl, h.gauge_val_apply g rfl, h.gauge_inv_apply g (h.involutive a)] at hs
  refine Units.ext (hs.trans ?_)
  rw [div_eq_mul_inv, mul_right_comm, Units.val_mul, Units.val_mul]

/-- **The matrix `Ρ^{abc}` under a gauge.** It becomes
`(y_c / y_a) • g^{ab}_c * Ρ^{abc} * (g^{bc'}_{a'})⁻¹`, where `a'` and `c'` are the duals of `a` and
`c`, and `y_a` and `y_c` are the values of `gaugeScalar` at `a'` and `c'`. -/
theorem rotation_smul {a a' c c' : ι} (ha : bar a = a') (hc : bar c = c') (b : ι) :
    h'.rotation ha hc b = (↑(h.gaugeScalar g c' / h.gaugeScalar g a') : R) •
      ((g.val a b c).val * h.rotation ha hc b * (g.val b c' a').inv) := by
  subst ha hc
  let i₀ : Fin (N.N (bar a) a N.unit) := ⟨0, h.N_bar_self_unit_pos rfl⟩
  let k₀ : Fin (N.N c (bar c) N.unit) := ⟨0, h.N_self_bar_unit_pos rfl⟩
  rw [h'.rotation_eq_smul rfl rfl b i₀ k₀, h.rotation_eq_smul rfl rfl b i₀ k₀,
    FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols,
    FusionRules.gaugeGroup.smul_rotation g _ _ _ _ _ _ (h.N_bar_self_unit a).le
      (h.N_self_bar_unit c).le,
    h.gauge_inv_apply g rfl, h.gauge_val_apply g (h.involutive c), h.scalar_eq g h', h.involutive a]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul]
  congr 2
  rw [mul_inv, inv_div]
  simp only [← div_eq_mul_inv, ← div_eq_inv_mul, div_div, div_mul_eq_mul_div, mul_div_assoc',
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- **The matrix of the double dual under a gauge.** The matrix `D^{ab}_c` becomes
`(x_c y_a y_b) / (x_a x_b y_c) • g^{ab}_c * D^{ab}_c * (g^{ab}_c)⁻¹`, where `x_a` is the value of
`gaugeScalar` at `a` and `y_a` the one at `bar a`. -/
theorem doubleDual_smul (a b c : ι) :
    h'.doubleDual a b c = (↑(h.gaugeScalar g c * h.gaugeScalar g (bar a) * h.gaugeScalar g (bar b) /
        (h.gaugeScalar g a * h.gaugeScalar g b * h.gaugeScalar g (bar c))) : R) •
      ((g.val a b c).val * h.doubleDual a b c * (g.val a b c).inv) := by
  -- The changes of the bases of the two intermediate fusion spaces cancel.
  have hg (a b c : ι) (m : Type) [Fintype m] (A : Matrix (Fin (N.N a b c)) m R) :
      (g.val a b c).inv * ((g.val a b c).val * A) = A := by
    rw [← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul]
  simp only [doubleDual_eq, h.rotation_smul g h', Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc, hg, ← Units.val_mul]
  congr 2
  simp only [h.scalar_eq g h', h.involutive _, ← div_eq_mul_inv, div_div, div_mul_eq_mul_div,
    mul_div_assoc', div_div_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- If `g^{ab}_c` commutes with `D^{ab}_c`, for example if `g^{ab}_c = 1`, then `D^{ab}_c` is
multiplied by `(x_c y_a y_b) / (x_a x_b y_c)`. -/
theorem doubleDual_smul_of_commute {a b c : ι}
    (hg : Commute (g.val a b c).val (h.doubleDual a b c)) :
    h'.doubleDual a b c = (↑(h.gaugeScalar g c * h.gaugeScalar g (bar a) * h.gaugeScalar g (bar b) /
        (h.gaugeScalar g a * h.gaugeScalar g b * h.gaugeScalar g (bar c))) : R) •
      h.doubleDual a b c := by
  rw [h.doubleDual_smul g h', hg.eq, Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]

/-- If `N_{ab}^c ≤ 1`, then `D^{ab}_c` is multiplied by `(x_c y_a y_b) / (x_a x_b y_c)`. -/
theorem doubleDual_smul_of_N_le_one {a b c : ι} (hN : N.N a b c ≤ 1) :
    h'.doubleDual a b c = (↑(h.gaugeScalar g c * h.gaugeScalar g (bar a) * h.gaugeScalar g (bar b) /
        (h.gaugeScalar g a * h.gaugeScalar g b * h.gaugeScalar g (bar c))) : R) •
      h.doubleDual a b c := by
  have := Fin.subsingleton_iff_le_one.2 hN
  refine h.doubleDual_smul_of_commute g h' (Matrix.ext fun i k ↦ ?_)
  obtain rfl : i = k := Subsingleton.elim i k
  simp only [Matrix.mul_apply, Fintype.sum_subsingleton _ i, mul_comm]

end FSymbols.IsDuality

end TauCeti
