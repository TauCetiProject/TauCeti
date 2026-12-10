/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PDivisor.Cartier
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass

/-!
# The cycle of a `P`-divisor

On a Noetherian integral scheme, the cycle of a `P`-divisor is the cycle of its associated
Cartier divisor. Its coefficient is the order of the defining function outside the open on
which the divisor is trivial, and zero on that open. It is supported in codimension one and,
on a scheme of dimension `n` locally of finite type over a field, is an `(n - 1)`-cycle.

Its closed support is contained in the support read on the normalization. They agree on a normal
scheme, and also when the defining function is regular off the trivializing open. On a singular
scheme with positive and negative orders on different branches, the cycle can lose support
through cancellation; the `P`-divisor retains that support.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011, Definition 1.1, Remark 1.2 and Definition 1.5.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace TauCeti.AlgebraicGeometry.PDivisor

universe u

variable {M : Scheme.{u}} [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization]

section LocallyNoetherian

variable [IsLocallyNoetherian M]

open Classical in
/-- The order of the associated Cartier divisor is the order of the defining function off
the trivializing open, and zero on that open. -/
theorem orderAt_toCartierDivisor (D : PDivisor M) (x : CodimensionOnePoint M) :
    D.toCartierDivisor.orderAt x =
      if (x : M) ∈ D.U' then 0 else M.ord (D.definingFunction : M.functionField) x := by
  classical
  split_ifs with hx
  · exact Scheme.CartierDivisor.orderAt_eq_zero_of_restrict_eq_zero _ x D.U' hx
      D.toCartierDivisor_restrict_U'
  · obtain ⟨U, hU, hcov, hunit⟩ := D.exists_open
    have : Nonempty U := hU.to_subtype
    have hxU : (x : M) ∈ U := by
      have : (x : M) ∈ U ⊔ D.U' := hcov ▸ Opens.mem_top x
      exact this.resolve_right hx
    simpa only [SchemeWeilDivisor.orderAt_apply, toMul_ofMul] using
      Scheme.CartierDivisor.orderAt_eq_of_restrict_eq_rationalUnitClass _ x U hxU
      (Additive.ofMul D.definingFunction) (D.toCartierDivisor_restrict U hunit)

end LocallyNoetherian

section Noetherian

variable [IsNoetherian M]

/-- The divisor cycle `[D]` of a `P`-divisor, obtained from the associated Cartier divisor by
taking local orders. Its coefficients are characterized by `cycle_apply`. -/
def cycle (D : PDivisor M) : AlgebraicCycle M ℤ :=
  SchemeWeilDivisor.toAlgebraicCycle D.toCartierDivisor.toWeilDivisor

/-- The cycle is the associated Weil divisor extended by zero away from codimension one. -/
theorem cycle_eq_toAlgebraicCycle (D : PDivisor M) :
    D.cycle = SchemeWeilDivisor.toAlgebraicCycle D.toCartierDivisor.toWeilDivisor :=
  (rfl)

open Classical in
/-- The coefficients of a `P`-divisor cycle are the orders of its defining function off the
trivializing open, and zero on that open. -/
@[simp]
theorem cycle_apply (D : PDivisor M) (x : M) :
    D.cycle x = if x ∈ D.U' then 0 else M.ord (D.definingFunction : M.functionField) x := by
  classical
  by_cases hx : coheight x = 1
  · exact (SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨x, hx⟩).trans
      ((Scheme.CartierDivisor.coeff_toWeilDivisor _ ⟨x, hx⟩).trans
        (orderAt_toCartierDivisor D ⟨x, hx⟩))
  · rw [cycle_eq_toAlgebraicCycle,
      SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx,
      M.ord_eq_zero_of_coheight_neq_one hx]
    split_ifs <;> rfl

/-- The cycle of a `P`-divisor is supported in codimension one. -/
theorem isWeilDivisor_cycle (D : PDivisor M) : D.cycle.IsWeilDivisor :=
  SchemeWeilDivisor.isWeilDivisor_toAlgebraicCycle _

/-- The cycle is supported on the support of the `P`-divisor. The reverse inclusion can fail
because orders on different branches of a singular scheme can cancel. -/
theorem support_cycle_subset (D : PDivisor M) : D.cycle.support ⊆ D.support := by
  classical
  intro x hx
  rw [mem_support_iff]
  intro hxU
  exact hx (by simp [hxU])

/-- The closed support of the cycle is contained in the support read on the normalization. -/
theorem closure_support_cycle_subset (D : PDivisor M) :
    closure D.cycle.support ⊆ D.support :=
  closure_minimal D.support_cycle_subset D.isClosed_support

private theorem closure_support_cycle_eq_of_cartierSupport_eq (D : PDivisor M)
    (h : M.cartierSupport D.U' D.definingFunction =
      closure {p | p ∉ D.U' ∧ M.ord (D.definingFunction : M.functionField) p ≠ 0}) :
    closure D.cycle.support = D.support := by
  classical
  rw [D.support_eq_compl, ← D.cartierSupport_eq, h]
  congr 1
  ext p
  by_cases hp : p ∈ D.U' <;> simp [Function.mem_support, hp]

/-- On a normal scheme the closed support of the cycle equals the support of the `P`-divisor. -/
theorem closure_support_cycle_eq (D : PDivisor M) [IsNormalScheme M] :
    closure D.cycle.support = D.support :=
  closure_support_cycle_eq_of_cartierSupport_eq D (M.cartierSupport_eq_closure _ _)

/-- If the defining function is regular off the trivializing open on a scheme locally of
finite type over a field, no cancellation of orders occurs on the normalization. The closed
support of the cycle is therefore the support of the `P`-divisor. -/
theorem closure_support_cycle_eq_of_regular (D : PDivisor M) {k : Type u} [Field k]
    (s : M ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hreg : ∀ p ∉ D.U', ∃ a : M.presheaf.stalk p,
      algebraMap _ M.functionField a = D.definingFunction) :
    closure D.cycle.support = D.support :=
  closure_support_cycle_eq_of_cartierSupport_eq D
    (M.cartierSupport_eq_closure_of_forall_exists_algebraMap_eq s hreg)

/-- On an integral `n`-dimensional scheme locally of finite type over a field, the cycle of a
`P`-divisor has dimension `n - 1`. This includes `n = 0`, when the cycle is zero. -/
theorem cycle_mem_cyclesOfDimension (D : PDivisor M) (k : Type u) [Field k]
    [M.Over (Spec (.of k))] [LocallyOfFiniteType (M ↘ Spec (.of k))]
    {n : ℕ} (hdim : topologicalKrullDim M = n) :
    D.cycle ∈ Chow.cyclesOfDimension M (n - 1) := by
  rw [Chow.mem_cyclesOfDimension_iff]
  intro x hx
  exact (Chow.coheight_eq_one_iff_mem_pointsOfDimension k hdim).mp
    (D.isWeilDivisor_cycle.coheight_eq_one hx)

end Noetherian

end TauCeti.AlgebraicGeometry.PDivisor
