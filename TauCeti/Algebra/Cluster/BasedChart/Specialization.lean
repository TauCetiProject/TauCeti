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

variable {R I J B : Type*} [CommSemiring R] {u : Rˣ}

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

private noncomputable def specializeFrozenTorus
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)}
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π) :
    QuantumTorus R (I ⊕ J →₀ ℤ) u Λ' →ₐ[R] QuantumTorus R (I →₀ ℤ) u Λ :=
  QuantumTorus.lift u Λ' (fun a ↦ QuantumTorus.monomial u Λ (π a)) (by simp) fun a b ↦ by
    rw [QuantumTorus.monomial_mul_monomial, h, LinearMap.BilinForm.comp_apply, map_add]

variable [Semiring B] [Algebra R B]

/-- In a torus whose form is the pullback from the original coordinates, setting the
extra frozen coordinates to one projects each normalized monomial and evaluates it
in the original chart. -/
noncomputable def specializeFrozen
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π) :
    QuantumTorus R (I ⊕ J →₀ ℤ) u Λ' →ₐ[R] B :=
  M.eval.comp (specializeFrozenTorus h)

/-- Specializing a normalized monomial discards the added exponents. -/
@[simp]
theorem specializeFrozen_monomial
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π)
    (a : I ⊕ J →₀ ℤ) :
    M.specializeFrozen h (QuantumTorus.monomial u Λ' a) = M.monomial (π a) := by
  simp only [specializeFrozen, AlgHom.comp_apply, specializeFrozenTorus,
    QuantumTorus.lift_monomial, eval_monomial]

/-- Setting the added frozen coordinates to one has exactly the evaluation range of the
original chart. -/
@[simp]
theorem specializeFrozen_range
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ B)
    {Λ' : LinearMap.BilinForm ℤ (I ⊕ J →₀ ℤ)} (h : Λ' = Λ.comp π π) :
    (M.specializeFrozen h).range = M.eval.range := by
  let e : I ↪ I ⊕ J := Function.Embedding.inl
  have hπ (a : I →₀ ℤ) : π (a.embDomain e) = a :=
    Finsupp.comapDomain_embDomain e a
  let liftBack : QuantumTorus R (I →₀ ℤ) u Λ →ₐ[R] QuantumTorus R (I ⊕ J →₀ ℤ) u Λ' :=
    QuantumTorus.lift u Λ (fun a ↦ QuantumTorus.monomial u Λ' (a.embDomain e))
      (by simp) fun a b ↦ by
        rw [QuantumTorus.monomial_mul_monomial, h, LinearMap.BilinForm.comp_apply, hπ, hπ,
          Finsupp.embDomain_add]
  have hcomp : (M.specializeFrozen h).comp liftBack = M.eval := by
    apply QuantumTorus.algHom_ext
    intro a
    simp [liftBack, hπ]
  exact le_antisymm (AlgHom.range_comp_le_range _ _) (hcomp ▸ AlgHom.range_comp_le_range _ _)

end TauCeti.BasedChart
