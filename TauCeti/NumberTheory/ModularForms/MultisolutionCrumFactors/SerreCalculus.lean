/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Derivative
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.Algebra.BigOperators.Fin

/-!
# Finite Serre operators and coefficient covariance

Finite operator evaluation, jets and coefficient covariance for multisolution Crum
factorization. Derivative calculus is imported from the reusable Derivative module;
companion systems and local lifting are provided by the downstream Companion module.

The slash-equivariance results below consume the localized derivative calculus from
`TauCeti.NumberTheory.ModularForms.Derivative`, where its adaptation of Seewoo Lee's proofs is
credited.
-/

open Matrix UpperHalfPlane TauCeti.Derivative TauCeti.ModularForm
open _root_.Derivative
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

public noncomputable section

namespace MultisolutionCrum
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
def apply {order : ℕ} (L : SerreOperator order) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ j, L.coeff j z * serreIterate k j f z

/-- Function-level evaluation in the changing-weight Serre basis. -/
theorem apply_eq_sum {r : ℕ} (L : SerreOperator r) (k : ℤ) (f : ℍ → ℂ) :
    (fun z ↦ L.apply k f z) = ∑ j, L.coeff j * serreIterate k j f := by
  funext z
  simp [apply]

/-- Pointwise evaluation, without exposing the implementation body. -/
theorem apply_apply {r : ℕ} (L : SerreOperator r) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    L.apply k f z = ∑ j, L.coeff j z * serreIterate k j f z := by
  simpa only [Finset.sum_apply, Pi.mul_apply] using congrFun (apply_eq_sum L k f) z

/-- Applying an operator whose coefficients are holomorphic on an open set `U` to a function
holomorphic on `U` gives a function holomorphic on `U`. -/
theorem apply_mdifferentiableOn {order : ℕ} (L : SerreOperator order) (k : ℤ)
    (f : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hL : ∀ j, MDiff[U] (L.coeff j)) (hf : MDiff[U] f) :
    MDiff[U] (fun z ↦ L.apply k f z) := by
  have happ : (fun z ↦ L.apply k f z) =
      ∑ j, L.coeff j * serreIterate k j f := apply_eq_sum L k _
  rw [happ]
  exact MDifferentiableOn.sum fun j _ ↦
    (hL j).mul (serreIterate_mdifferentiableOn k hU hf j)

/-- Applying an operator with holomorphic coefficients to a holomorphic function remains
holomorphic. -/
theorem apply_mdifferentiable {order : ℕ} (L : SerreOperator order) (k : ℤ)
    (f : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hf : MDiff f) :
    MDiff (fun z ↦ L.apply k f z) := by
  rw [← mdifferentiableOn_univ]
  exact apply_mdifferentiableOn L k f isOpen_univ
    (fun j ↦ mdifferentiableOn_univ.mpr (hL j)) (mdifferentiableOn_univ.mpr hf)

/-- A Serre operator is monic when its top coefficient is identically one. -/
def IsMonic {order : ℕ} (L : SerreOperator order) : Prop := L.coeff (Fin.last order) = 1

/-- Monicity is exactly the characteristic top-coefficient equation. -/
theorem isMonic_iff {r : ℕ} (L : SerreOperator r) :
    L.IsMonic ↔ L.coeff (Fin.last r) = 1 := Iff.rfl

/-- The changing-weight Serre jet of length `r`.  This is the initial datum used by the
first-order system attached to a monic order-`r` Serre equation. -/
def jet (r : ℕ) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) : Fin r → ℂ :=
  fun j ↦ serreIterate k j y z

/-- Coordinates of the changing-weight Serre jet. -/
@[simp]
theorem jet_apply (r : ℕ) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) (j : Fin r) :
    jet r k y z j = serreIterate k j y z := (rfl)

/-- Function-level jet coordinates, without exposing the implementation body. -/
theorem jet_eq (r : ℕ) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) :
    jet r k y z = fun j : Fin r ↦ serreIterate k j y z := (rfl)

/-- Coefficientwise covariance with a declared output order.  Usually `t` is the formal order,
but keeping it separate is essential for zero-padded composition monomials. -/
def CoeffCovariant {order : ℕ} (L : SerreOperator order) (t : ℤ)
    (γ : SL(2, ℤ)) : Prop :=
  ∀ j : Fin (order + 1), L.coeff j ∣[2 * (t - (j : ℤ))] γ = L.coeff j

/-- Coefficientwise slash equality on an arbitrary subset `U`. Openness and invariance
are supplied separately by the theorems that need them. -/
def CoeffCovariantOn {order : ℕ} (L : SerreOperator order) (U : Set ℍ) (t : ℤ)
    (γ : SL(2, ℤ)) : Prop :=
  ∀ j : Fin (order + 1), Set.EqOn (L.coeff j ∣[2 * (t - (j : ℤ))] γ) (L.coeff j) U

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
theorem coeffCovariantOn_univ_iff {r : ℕ} (L : SerreOperator r) (t : ℤ) (γ : SL(2, ℤ)) :
    L.CoeffCovariantOn Set.univ t γ ↔ L.CoeffCovariant t γ :=
  forall_congr' fun _ ↦ Set.eqOn_univ _ _

/-- A coefficient-covariant Serre operator intertwines slash actions on an invariant open
regular domain, without requiring its coefficients or input to be globally holomorphic. -/
theorem apply_slash_equivariantOn {r : ℕ} (L : SerreOperator r) (k t : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (γ : SL(2, ℤ))
    (hγU : Set.MapsTo (fun z : ℍ ↦ γ • z) U U)
    (hL : L.CoeffCovariantOn U t γ) (y : ℍ → ℂ) (hy : MDiff[U] y) :
    Set.EqOn ((fun z ↦ L.apply k y z) ∣[k + 2 * t] γ)
      (fun z ↦ L.apply k (y ∣[k] γ) z) U := by
  have happ : (fun z ↦ L.apply k y z) = ∑ j, L.coeff j * serreIterate k j y := apply_eq_sum L k _
  have happ' : (fun z ↦ L.apply k (y ∣[k] γ) z) =
      ∑ j, L.coeff j * serreIterate k j (y ∣[k] γ) := apply_eq_sum L k _
  intro z hz
  rw [happ, happ', SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show k + 2 * t =
      2 * (t - (j : ℤ)) + (k + 2 * (j : ℤ)) by ring,
    ModularForm.mul_slash_SL2]
  simp only [Pi.mul_apply]
  rw [hL j hz, serreIterate_slash_equivariantOn k hU hy γ hγU j hz]

/-- A coefficient-covariant Serre operator intertwines the slash actions on its input and
output weights. -/
theorem apply_slash_equivariant {r : ℕ} (L : SerreOperator r) (k t : ℤ)
    (γ : SL(2, ℤ)) (hL : L.CoeffCovariant t γ)
    (y : ℍ → ℂ) (hy : MDiff y) :
    (fun z ↦ L.apply k y z) ∣[k + 2 * t] γ =
      fun z ↦ L.apply k (y ∣[k] γ) z := by
  rw [← Set.eqOn_univ]
  exact apply_slash_equivariantOn L k t isOpen_univ γ (Set.mapsTo_univ _ Set.univ)
    ((coeffCovariantOn_univ_iff L t γ).mpr hL) y (mdifferentiableOn_univ.mpr hy)

end SerreOperator

end MultisolutionCrum

end

end TauCeti
