/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic

/-!
# Central Laurent coefficients of a based chart

A faithful chart with a frozen summand in the radical of its form can be read over the
Laurent ring in those frozen coordinates whenever that ring acts centrally on the ambient
algebra through the chart. The retained monomials remain independent over the enlarged
coefficient ring by expanding each Laurent coefficient in its monomial basis.
-/

public section

namespace TauCeti

open AddMonoidAlgebra

variable {R I J B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  [Algebra (LaurentRing R J) B] [IsScalarTower R (LaurentRing R J) B]

local notation "Rz" => LaurentRing R J
local notation "inLeft" => Finsupp.lmapDomain ℤ ℤ (Sum.inl : I → I ⊕ J)

namespace BasedChart

variable {u : Rˣ} {Λ : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)}
  (M : BasedChart u Λ B)
  (hΛ : ∀ a b, Λ (Finsupp.sumElim 0 b) a = 0)
  (hscalar : ∀ b : J →₀ ℤ,
    algebraMap (LaurentRing R J) B (single b (1 : R)) = (M.monomial (Finsupp.sumElim 0 b) : B))

include hΛ hscalar

/-- Multiplication by a scalar monomial inserts its frozen exponent in the chart. -/
theorem single_smul_monomial_sumElim_zero (a : I →₀ ℤ) (b : J →₀ ℤ) (r : R) :
    (single b r : Rz) • (M.monomial (a.sumElim 0) : B) =
      r • (M.monomial (a.sumElim b) : B) := by
  have hs : single b r = r • (single b 1 : Rz) := by simp
  have hab : Finsupp.sumElim 0 b + a.sumElim 0 = a.sumElim b := by
    simpa only [zero_add, add_zero] using (Finsupp.sumElim_add 0 a b 0).symm
  rw [hs, smul_assoc, Algebra.smul_def (R := Rz), hscalar,
    val_monomial_mul, hΛ, zpow_zero, Units.val_one, one_smul, hab]

/-- Regrouping the coefficients of a linear combination along the two summands gives the
same ambient element. -/
private theorem linearCombination_absorbFrozen (f : (I →₀ ℤ) →₀ LaurentRing R J) :
    Finsupp.linearCombination Rz (fun a ↦ (M.monomial (Finsupp.sumElim a 0) : B)) f =
      Finsupp.linearCombination R
        (fun p : (I →₀ ℤ) × (J →₀ ℤ) ↦ (M.monomial (p.1.sumElim p.2) : B))
        (f.mapRange coeff coeff_zero).uncurry := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_uncurry_index' (f.mapRange coeff coeff_zero)
      (fun a b r ↦ r • (M.monomial (a.sumElim b) : B)),
    Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [← sum_coeff_single (f a)]
  simp only [Finsupp.sum, Finset.sum_smul, M.single_smul_monomial_sumElim_zero hΛ hscalar]

/-- A based chart over the Laurent coefficient ring obtained by absorbing the right summand.
The coefficient action must realize the frozen monomials, and that summand must be orthogonal
to the exponent lattice. -/
noncomputable def absorbFrozen :
    BasedChart (Units.map (algebraMap R Rz).toMonoidHom u) (Λ.comp inLeft inLeft) B where
  monomial a := M.monomial (a.sumElim 0)
  monomial_zero := by simp
  monomial_mul a b := by
    have hl (a : I →₀ ℤ) : inLeft a = a.sumElim 0 := by
      simp [Finsupp.lmapDomain_apply, Finsupp.sumElim_eq_add]
    rw [M.monomial_mul, LinearMap.BilinForm.comp_apply, hl, hl, ← map_zpow]
    have hab : (a + b).sumElim (0 : J →₀ ℤ) = a.sumElim 0 + b.sumElim 0 := by
      rw [← hl, map_add, hl, hl]
    rw [hab]
    congr 1
    apply Units.ext
    simp only [Units.coe_map]
    exact IsScalarTower.algebraMap_apply R Rz B (↑(u ^ (Λ (a.sumElim 0) (b.sumElim 0))) : R)
  linearIndependent := by
    let e := Finsupp.sumFinsuppAddEquivProdFinsupp (α := I) (β := J) (M := ℤ)
    have hcomp := M.linearIndependent.comp e.symm e.symm.injective
    have he (p : (I →₀ ℤ) × (J →₀ ℤ)) : e.symm p = p.1.sumElim p.2 := by
      ext (_ | _) <;> simp [e, Finsupp.sumElim_inl, Finsupp.sumElim_inr]
    simp only [Function.comp_def, he] at hcomp
    rw [linearIndependent_iff_injective_finsuppLinearCombination] at hcomp ⊢
    intro f g h
    rw [linearCombination_absorbFrozen M hΛ hscalar,
      linearCombination_absorbFrozen M hΛ hscalar] at h
    exact Finsupp.mapRange_injective coeff coeff_zero coeffEquiv.injective
      (Finsupp.curryEquiv.symm.injective (hcomp h))

@[simp]
theorem absorbFrozen_monomial (a : I →₀ ℤ) :
    (M.absorbFrozen hΛ hscalar).monomial a = M.monomial (a.sumElim 0) := (rfl)

end BasedChart

end TauCeti
