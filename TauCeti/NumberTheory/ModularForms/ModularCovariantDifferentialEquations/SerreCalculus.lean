/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Local
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial

/-!
# Finite Serre operators and coefficient covariance

This file defines finite changing-weight Serre operators, their evaluation, Serre jets,
and coefficient conditions for slash equivariance. The derivative rules come from the local
Serre calculus. Companion systems and local lifting are treated in the Companion module.

The slash-equivariance results below consume the localized derivative calculus from
`TauCeti.NumberTheory.ModularForms.Derivative.Serre.Local`, where its adaptation of Seewoo Lee's
proofs is credited.
-/

open Matrix UpperHalfPlane
open _root_.Derivative
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

public noncomputable section

namespace ModularCovariantDifferentialEquations
/-- A finite Serre differential operator in the changing-weight basis. -/
structure SerreOperator (order : ℕ) where
  /-- The coefficient of `∂ₖ^[j]`; entries above `order` are definitionally absent. -/
  coeff : Fin (order + 1) → ℍ → ℂ

namespace SerreOperator

/-- Two finite Serre operators are equal when all coefficient functions agree. -/
@[ext]
theorem ext {r : ℕ} {L M : SerreOperator r}
    (h : ∀ j, L.coeff j = M.coeff j) : L = M := by
  cases L with
  | mk l =>
    cases M with
    | mk m =>
      congr 1
      funext j
      exact h j

/-- Evaluation of a finite Serre differential operator. -/
def apply {order : ℕ} (L : SerreOperator order) (k : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ j, L.coeff j z * serreIter k j f z

/-- Function-level evaluation in the changing-weight Serre basis. -/
theorem apply_eq_sum {r : ℕ} (L : SerreOperator r) (k : ℂ) (f : ℍ → ℂ) :
    (fun z ↦ L.apply k f z) = ∑ j, L.coeff j * serreIter k j f := by
  funext z
  simp [apply]

/-- Pointwise evaluation in the changing-weight Serre basis. -/
theorem apply_apply {r : ℕ} (L : SerreOperator r) (k : ℂ) (f : ℍ → ℂ) (z : ℍ) :
    L.apply k f z = ∑ j, L.coeff j z * serreIter k j f z := by
  simpa only [Finset.sum_apply, Pi.mul_apply] using congrFun (apply_eq_sum L k f) z

/-- A Serre operator sends the zero function to zero. -/
@[simp]
theorem apply_zero {r : ℕ} (L : SerreOperator r) (k : ℂ) (z : ℍ) :
    L.apply k 0 z = 0 := by
  simp [apply_apply]

/-- A Serre operator commutes with scalar multiplication of its input. -/
@[simp]
theorem apply_smul {r : ℕ} (L : SerreOperator r) (k : ℂ) (c : ℂ) (f : ℍ → ℂ) (z : ℍ) :
    L.apply k (c • f) z = c * L.apply k f z := by
  simp only [apply_apply, serreIter_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A Serre operator is additive on functions holomorphic on an open set `U`. -/
theorem apply_add_eqOn {r : ℕ} (L : SerreOperator r) (k : ℂ) {f g : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hf : MDiff[U] f) (hg : MDiff[U] g) :
    Set.EqOn (fun z ↦ L.apply k (f + g) z) (fun z ↦ L.apply k f z + L.apply k g z) U := by
  intro z hz
  simp only [apply_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [serreIter_add_eqOn k hU hf hg j hz, Pi.add_apply]
  ring

/-- A Serre operator is additive on holomorphic functions. -/
theorem apply_add {r : ℕ} (L : SerreOperator r) (k : ℂ) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) (z : ℍ) :
    L.apply k (f + g) z = L.apply k f z + L.apply k g z :=
  apply_add_eqOn L k isOpen_univ (mdifferentiableOn_univ.mpr hf)
    (mdifferentiableOn_univ.mpr hg) (Set.mem_univ z)

/-- A Serre operator preserves differences of functions holomorphic on an open set `U`. -/
theorem apply_sub_eqOn {r : ℕ} (L : SerreOperator r) (k : ℂ) {f g : ℍ → ℂ} {U : Set ℍ}
    (hU : IsOpen U) (hf : MDiff[U] f) (hg : MDiff[U] g) :
    Set.EqOn (fun z ↦ L.apply k (f - g) z) (fun z ↦ L.apply k f z - L.apply k g z) U := by
  intro z hz
  simp only [apply_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [serreIter_sub_eqOn k hU hf hg j hz, Pi.sub_apply]
  ring

/-- A Serre operator preserves differences of holomorphic functions. -/
theorem apply_sub {r : ℕ} (L : SerreOperator r) (k : ℂ) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) (z : ℍ) :
    L.apply k (f - g) z = L.apply k f z - L.apply k g z :=
  apply_sub_eqOn L k isOpen_univ (mdifferentiableOn_univ.mpr hf)
    (mdifferentiableOn_univ.mpr hg) (Set.mem_univ z)

/-- Applying an operator whose coefficients are holomorphic on an open set `U` to a function
holomorphic on `U` gives a function holomorphic on `U`. -/
theorem mdifferentiableOn_apply {order : ℕ} (L : SerreOperator order) (k : ℂ)
    (f : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hL : ∀ j, MDiff[U] (L.coeff j)) (hf : MDiff[U] f) :
    MDiff[U] (fun z ↦ L.apply k f z) := by
  have happ : (fun z ↦ L.apply k f z) =
      ∑ j, L.coeff j * serreIter k j f := apply_eq_sum L k _
  rw [happ]
  exact MDifferentiableOn.sum fun j _ ↦
    (hL j).mul (mdifferentiableOn_serreIter k hU hf j)

/-- Applying an operator with holomorphic coefficients to a holomorphic function remains
holomorphic. -/
theorem mdifferentiable_apply {order : ℕ} (L : SerreOperator order) (k : ℂ)
    (f : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hf : MDiff f) :
    MDiff (fun z ↦ L.apply k f z) := by
  rw [← mdifferentiableOn_univ]
  exact mdifferentiableOn_apply L k f isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) (mdifferentiableOn_univ.mpr hf)

/-- A Serre operator is monic when its top coefficient is identically one. -/
def IsMonic {order : ℕ} (L : SerreOperator order) : Prop := L.coeff (Fin.last order) = 1

/-- Monicity is exactly the characteristic top-coefficient equation. -/
theorem isMonic_iff {r : ℕ} (L : SerreOperator r) :
    L.IsMonic ↔ L.coeff (Fin.last r) = 1 := Iff.rfl

/-- A monic Serre operator evaluates to the monic Serre expression
`monicSerreOperator` in the changing-weight iterates, so the indicial and cofactor
results stated for `monicSerreOperator` apply to it. -/
theorem apply_eq_monicSerreOperator {s : ℕ} (L : SerreOperator s) (hL : L.IsMonic)
    (k : ℂ) (f : ℍ → ℂ) :
    (fun z ↦ L.apply k f z) =
      monicSerreOperator s (fun j ↦ L.coeff j.castSucc) (fun j ↦ serreIter k j f) := by
  funext z
  rw [apply_apply, Fin.sum_univ_castSucc, (isMonic_iff L).mp hL, monicSerreOperator_apply]
  simp [Fin.val_last, add_comm]

/-- The changing-weight Serre jet of length `r`.  This is the initial datum used by the
first-order system attached to a monic order-`r` Serre equation. -/
def jet (r : ℕ) (k : ℂ) (y : ℍ → ℂ) (z : ℍ) : Fin r → ℂ :=
  fun j ↦ serreIter k j y z

/-- Coordinates of the changing-weight Serre jet. -/
@[simp]
theorem jet_apply (r : ℕ) (k : ℂ) (y : ℍ → ℂ) (z : ℍ) (j : Fin r) :
    jet r k y z j = serreIter k j y z := (rfl)

/-- The changing-weight Serre jet as a function of its index. -/
theorem jet_eq (r : ℕ) (k : ℂ) (y : ℍ → ℂ) (z : ℍ) :
    jet r k y z = fun j : Fin r ↦ serreIter k j y z := (rfl)

/-- The Serre jet of the zero function is zero. -/
@[simp]
theorem jet_zero (r : ℕ) (k : ℂ) (z : ℍ) : jet r k 0 z = 0 := by
  funext j
  simp

/-- The Serre jet commutes with scalar multiplication. -/
@[simp]
theorem jet_smul (r : ℕ) (k : ℂ) (c : ℂ) (y : ℍ → ℂ) (z : ℍ) :
    jet r k (c • y) z = c • jet r k y z := by
  funext j
  simp

/-- The Serre jet is additive on functions holomorphic on an open set `U`. -/
theorem jet_add_eqOn (r : ℕ) (k : ℂ) {f g : ℍ → ℂ} {U : Set ℍ} (hU : IsOpen U)
    (hf : MDiff[U] f) (hg : MDiff[U] g) :
    Set.EqOn (jet r k (f + g)) (jet r k f + jet r k g) U := by
  intro z hz
  funext j
  simpa only [jet_apply, Pi.add_apply] using serreIter_add_eqOn k hU hf hg j hz

/-- The Serre jet is additive on holomorphic functions. -/
theorem jet_add (r : ℕ) (k : ℂ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    jet r k (f + g) = jet r k f + jet r k g := by
  rw [← Set.eqOn_univ]
  exact jet_add_eqOn r k isOpen_univ (mdifferentiableOn_univ.mpr hf)
    (mdifferentiableOn_univ.mpr hg)

/-- The Serre jet preserves differences of functions holomorphic on an open set `U`. -/
theorem jet_sub_eqOn (r : ℕ) (k : ℂ) {f g : ℍ → ℂ} {U : Set ℍ} (hU : IsOpen U)
    (hf : MDiff[U] f) (hg : MDiff[U] g) :
    Set.EqOn (jet r k (f - g)) (jet r k f - jet r k g) U := by
  intro z hz
  funext j
  simpa only [jet_apply, Pi.sub_apply] using serreIter_sub_eqOn k hU hf hg j hz

/-- The Serre jet preserves differences of holomorphic functions. -/
theorem jet_sub (r : ℕ) (k : ℂ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    jet r k (f - g) = jet r k f - jet r k g := by
  rw [← Set.eqOn_univ]
  exact jet_sub_eqOn r k isOpen_univ (mdifferentiableOn_univ.mpr hf)
    (mdifferentiableOn_univ.mpr hg)

/-- Coefficientwise covariance with a declared output order `t`: the coefficient of `∂ₖ^[j]`
has weight `2 * (t - j)`.  The declared order may exceed the formal order, as for zero-padded
operators. -/
def CoeffCovariant {order : ℕ} (L : SerreOperator order) (t : ℤ)
    (γ : SL(2, ℤ)) : Prop :=
  ∀ j : Fin (order + 1), L.coeff j ∣[2 * (t - (j : ℤ))] γ = L.coeff j

/-- Coefficientwise slash equality on an arbitrary subset `U`; `U` is not assumed open or
`γ`-invariant. -/
def CoeffCovariantOn {order : ℕ} (L : SerreOperator order) (U : Set ℍ) (t : ℤ)
    (γ : SL(2, ℤ)) : Prop :=
  ∀ j : Fin (order + 1), Set.EqOn (L.coeff j ∣[2 * (t - (j : ℤ))] γ) (L.coeff j) U

/-- Coefficient covariance restricts to any smaller subset. -/
theorem CoeffCovariantOn.mono {r : ℕ} {L : SerreOperator r} {U V : Set ℍ}
    {t : ℤ} {γ : SL(2, ℤ)} (h : L.CoeffCovariantOn U t γ) (hVU : V ⊆ U) :
    L.CoeffCovariantOn V t γ := fun j ↦ (h j).mono hVU

/-- Global coefficient covariance holds on any subset. -/
theorem CoeffCovariant.coeffCovariantOn {r : ℕ} {L : SerreOperator r} {t : ℤ}
    {γ : SL(2, ℤ)} (h : L.CoeffCovariant t γ) (U : Set ℍ) :
    L.CoeffCovariantOn U t γ := fun j _ _ ↦ congrFun (h j) _

/-- Characteristic equations for global coefficient covariance. -/
theorem coeffCovariant_iff {r : ℕ} (L : SerreOperator r) (t : ℤ) (γ : SL(2, ℤ)) :
    L.CoeffCovariant t γ ↔
      ∀ j : Fin (r + 1), L.coeff j ∣[2 * (t - (j : ℤ))] γ = L.coeff j := Iff.rfl

/-- Characteristic equations for coefficient covariance on a subset. -/
theorem coeffCovariantOn_iff {r : ℕ} (L : SerreOperator r) (U : Set ℍ)
    (t : ℤ) (γ : SL(2, ℤ)) :
    L.CoeffCovariantOn U t γ ↔
      ∀ j : Fin (r + 1), Set.EqOn (L.coeff j ∣[2 * (t - (j : ℤ))] γ) (L.coeff j) U := Iff.rfl

/-- Coefficient covariance on all of `ℍ` is global coefficient covariance. -/
@[simp]
theorem coeffCovariantOn_univ_iff {r : ℕ} (L : SerreOperator r) (t : ℤ) (γ : SL(2, ℤ)) :
    L.CoeffCovariantOn Set.univ t γ ↔ L.CoeffCovariant t γ :=
  forall_congr' fun _ ↦ Set.eqOn_univ _ _

/-- A coefficient-covariant Serre operator intertwines slash actions where its coefficient
covariance domain meets the inverse image of its input's open holomorphy domain. -/
theorem apply_slash_eqOn {r : ℕ} (L : SerreOperator r) (k t : ℤ)
    {U V : Set ℍ} (hU : IsOpen U) (γ : SL(2, ℤ))
    (hL : L.CoeffCovariantOn V t γ) (y : ℍ → ℂ) (hy : MDiff[U] y) :
    Set.EqOn ((fun z ↦ L.apply k y z) ∣[k + 2 * t] γ)
      (fun z ↦ L.apply k (y ∣[k] γ) z) (V ∩ (fun z : ℍ ↦ γ • z) ⁻¹' U) := by
  have happ : (fun z ↦ L.apply k y z) = ∑ j, L.coeff j * serreIter k j y := apply_eq_sum L k _
  have happ' : (fun z ↦ L.apply k (y ∣[k] γ) z) =
      ∑ j, L.coeff j * serreIter k j (y ∣[k] γ) := apply_eq_sum L k _
  intro z hz
  rw [happ, happ', SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show k + 2 * t =
      2 * (t - (j : ℤ)) + (k + 2 * (j : ℤ)) by ring,
    ModularForm.mul_slash_SL2]
  simp only [Pi.mul_apply]
  rw [hL j hz.1, serreIter_slash_eqOn k hU hy γ j hz.2]

/-- A coefficient-covariant Serre operator intertwines the slash actions on its input and
output weights. -/
theorem apply_slash {r : ℕ} (L : SerreOperator r) (k t : ℤ)
    (γ : SL(2, ℤ)) (hL : L.CoeffCovariant t γ)
    (y : ℍ → ℂ) (hy : MDiff y) :
    (fun z ↦ L.apply k y z) ∣[k + 2 * t] γ =
      fun z ↦ L.apply k (y ∣[k] γ) z := by
  rw [← Set.eqOn_univ]
  simpa only [Set.preimage_univ, Set.univ_inter] using
    apply_slash_eqOn L k t isOpen_univ γ
      ((coeffCovariantOn_univ_iff L t γ).mpr hL) y (mdifferentiableOn_univ.mpr hy)

end SerreOperator

end ModularCovariantDifferentialEquations

end

end TauCeti
