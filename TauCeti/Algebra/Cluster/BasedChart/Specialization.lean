/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Basic

/-!
# Specialization of central frozen coordinates

The pullback of a form to an exponent lattice with additional coordinates pairs only
the original exponents. Forgetting the added exponents therefore induces an algebra
map on normalized monomials, which can be evaluated in a based chart.
-/

public section

namespace TauCeti.BasedChart

variable {R I J B : Type*} [CommSemiring R] [Semiring B] [Algebra R B] {u : Rˣ}

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

/-- In a torus whose form is the pullback from the original coordinates, setting the
extra frozen coordinates to one projects each normalized monomial and evaluates it
in the original chart. -/
noncomputable def specializeFrozen
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π) :
    QuantumTorus R (I ⊕ J →₀ ℤ) u Λ' →ₐ[R] B :=
  QuantumTorus.lift u Λ' (fun a ↦ (M.monomial (π a) : B)) (by simp) fun a b ↦ by
    rw [M.val_monomial_mul, h, LinearMap.BilinForm.comp_apply, map_add]

/-- Specializing a normalized monomial discards the added exponents. -/
@[simp]
theorem specializeFrozen_monomial
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π)
    (a : I ⊕ J →₀ ℤ) :
    M.specializeFrozen h (QuantumTorus.monomial u Λ' a) = M.monomial (π a) :=
  QuantumTorus.lift_monomial ..

/-- Setting the added frozen coordinates to one lands in the evaluation range of the original
chart. -/
theorem specializeFrozen_mem_range
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π)
    (a : QuantumTorus R (I ⊕ J →₀ ℤ) u Λ') :
    M.specializeFrozen h a ∈ M.eval.range := by
  let f : QuantumTorus R (I ⊕ J →₀ ℤ) u Λ' →ₐ[R] QuantumTorus R (I →₀ ℤ) u Λ :=
    QuantumTorus.lift u Λ' (fun b ↦ QuantumTorus.monomial u Λ (π b))
      (by simp) fun b c ↦ by
        rw [QuantumTorus.monomial_mul_monomial, h, LinearMap.BilinForm.comp_apply, map_add]
  refine ⟨f a, ?_⟩
  have hcomp : M.eval.comp f = M.specializeFrozen h :=
    QuantumTorus.algHom_ext fun b ↦ by simp [f]
  exact AlgHom.congr_fun hcomp a

end TauCeti.BasedChart
