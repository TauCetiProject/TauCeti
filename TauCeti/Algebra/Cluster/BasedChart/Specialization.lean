/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Basic

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.QuantumTorus.Specialization

/-!
# Specialization of central frozen coordinates

The pullback of a form to an exponent lattice with additional coordinates pairs only
the original exponents. Forgetting the added exponents therefore induces an algebra
map on normalized monomials, which can be evaluated in a based chart.
-/

public section

namespace TauCeti.BasedChart

variable {R I J B : Type*} [CommSemiring R] {u : Rˣ}

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

variable [Semiring B] [Algebra R B]

/-- In a torus whose form is the pullback from the original coordinates, setting the
extra frozen coordinates to one projects each normalized monomial and evaluates it
in the original chart. -/
noncomputable def specializeFrozen
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π) :
    QuantumTorus R (I ⊕ J →₀ ℤ) u Λ' →ₐ[R] B :=
  M.eval.comp (QuantumTorus.specializeFrozen h)

/-- Specializing a normalized monomial discards the added exponents. -/
@[simp]
theorem specializeFrozen_monomial
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π)
    (a : I ⊕ J →₀ ℤ) :
    M.specializeFrozen h (QuantumTorus.monomial u Λ' a) = M.monomial (π a) := by
  simp only [specializeFrozen, AlgHom.comp_apply,
    QuantumTorus.specializeFrozen_monomial, eval_monomial]

/-- Setting the added frozen coordinates to one has exactly the evaluation range of the
original chart. -/
@[simp]
theorem specializeFrozen_range
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π) :
    (M.specializeFrozen h).range = M.eval.range := by
  rw [specializeFrozen, AlgHom.range_comp,
    (AlgHom.range_eq_top _).mpr (QuantumTorus.specializeFrozen_surjective h), Algebra.map_top]

end TauCeti.BasedChart
