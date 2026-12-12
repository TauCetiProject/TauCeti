/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PDivisor.Cartier
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# The cycle of a `P`-divisor

On a locally Noetherian integral scheme, the cycle of a `P`-divisor is defined by local
orders of its associated Cartier divisor. Its coefficient is the order of the defining function
outside the open on which the divisor is trivial, and zero on that open. It is supported in
codimension one and, on a scheme of dimension `n` locally of finite type over a field, is an
`(n - 1)`-cycle.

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

open Classical in
/-- The divisor cycle `[D]` of a `P`-divisor, obtained by taking local orders off the
trivializing open. Its support is locally finite, and its coefficients are characterized by
`cycle_apply`. -/
def cycle (D : PDivisor M) : AlgebraicCycle M ℤ where
  toFun x := if x ∈ D.U' then 0 else M.ord (D.definingFunction : M.functionField) x
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord D.definingFunction z
    refine ⟨t, ht, hfin.subset ?_⟩
    rintro x ⟨hxt, hx⟩
    refine ⟨hxt, ?_⟩
    simp only [Function.mem_support] at hx ⊢
    intro h
    simp [h] at hx

open Classical in
/-- The coefficients of a `P`-divisor cycle are the orders of its defining function off the
trivializing open, and zero on that open. -/
@[simp]
theorem cycle_apply (D : PDivisor M) (x : M) :
    D.cycle x = if x ∈ D.U' then 0 else M.ord (D.definingFunction : M.functionField) x :=
  (rfl)

/-- The cycle of a `P`-divisor is supported in codimension one. -/
theorem isWeilDivisor_cycle (D : PDivisor M) : D.cycle.IsWeilDivisor := by
  classical
  intro x hx
  by_contra h
  exact hx (by simp [M.ord_eq_zero_of_coheight_neq_one h])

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

/-- If the defining function is regular off the trivializing open, no cancellation of orders
occurs on the normalization. The closed support of the cycle is therefore the support of the
`P`-divisor. -/
theorem closure_support_cycle_eq_of_regular (D : PDivisor M)
    (hreg : ∀ p ∉ D.U', ∃ a : M.presheaf.stalk p,
      algebraMap _ M.functionField a = D.definingFunction) :
    closure D.cycle.support = D.support := by
  classical
  refine D.closure_support_cycle_subset.antisymm fun p hp ↦ ?_
  obtain ⟨a, ha⟩ := hreg p ((mem_support_iff (D := D)).mp hp)
  have ha0 : a ≠ 0 := fun h ↦ D.definingFunction.ne_zero (by rw [← ha, h, map_zero])
  -- A unit germ would pull back to a unit along every normalization branch through `p`.
  have haunit : ¬ IsUnit a := by
    intro hu
    have hp' := hp
    rw [D.support_eq_compl, ← D.cartierSupport_eq] at hp'
    obtain ⟨w, -, hw0, hwp⟩ := Scheme.mem_cartierSupport_iff.mp hp'
    let ν := (M.fromSpecStalk (genericPoint M)).fromNormalization
    let b := (M.presheaf.stalkSpecializes hwp).hom a
    have hbunit := (hu.map (M.presheaf.stalkSpecializes hwp).hom).map (ν.stalkMap w).hom
    have heq : ν.functionFieldMap.hom (D.definingFunction : M.functionField) =
        algebraMap _ _ (ν.stalkMap w b) := by
      rw [← Scheme.Hom.functionFieldMap_algebraMap_stalk]
      dsimp only [b]
      rw [Scheme.algebraMap_stalkSpecializes, ha]
    have hw1 : coheight w = 1 := by
      by_contra h
      exact hw0 (_root_.AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one h _)
    apply hw0
    rw [heq, Scheme.ord_algebraMap_stalk hw1, Ring.ord_of_isUnit hbunit]
    rfl
  -- A nonunit regular germ vanishes along a codimension-one generization of `p`.
  obtain ⟨η, hη1, hηp, hηpos⟩ := Scheme.exists_coheight_eq_one_specializes_ord_pos
    ((IsLocalRing.mem_maximalIdeal _).mpr haunit) ha0
  rw [ha] at hηpos
  have hηU' : η ∉ D.U' := by
    intro hηU'
    obtain ⟨U, -, hcov, hunit⟩ := D.exists_open
    have hpU : p ∈ U := ((hcov ▸ Opens.mem_top p) : p ∈ U ⊔ D.U').resolve_right
      ((mem_support_iff (D := D)).mp hp)
    obtain ⟨b, hbunit, hb⟩ := hunit η ⟨hηp.mem_open U.isOpen hpU, hηU'⟩
    rw [← hb, Scheme.ord_algebraMap_stalk hη1, Ring.ord_of_isUnit hbunit] at hηpos
    simp at hηpos
  exact hηp.mem_closed isClosed_closure (subset_closure (by simp [hηU', hηpos.ne']))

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

end LocallyNoetherian

/-- On a Noetherian scheme the cycle is the associated finite Weil divisor extended by zero
away from codimension one. -/
theorem cycle_eq_toAlgebraicCycle [IsNoetherian M] (D : PDivisor M) :
    D.cycle = SchemeWeilDivisor.toAlgebraicCycle D.toCartierDivisor.toWeilDivisor := by
  classical
  ext x
  by_cases hx : coheight x = 1
  · exact (cycle_apply D x).trans
      ((orderAt_toCartierDivisor D ⟨x, hx⟩).symm.trans
        ((Scheme.CartierDivisor.coeff_toWeilDivisor _ ⟨x, hx⟩).symm.trans
          (SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨x, hx⟩).symm))
  · rw [cycle_apply, SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx,
      M.ord_eq_zero_of_coheight_neq_one hx]
    split_ifs <;> rfl

end TauCeti.AlgebraicGeometry.PDivisor
