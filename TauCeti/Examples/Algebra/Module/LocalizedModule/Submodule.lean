/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.LinearAlgebra.Quotient.RankTwoIndex

/-!
# Examples of gluing quotients of lattices in the plane

Let `O` be a domain with fraction field `K`, and view `O × O` as a lattice in `K × K`. For every
`a : O` the line `O ∙ (1, a)` is saturated: it is the intersection of `O × O` with the line
`K ∙ (1, a)`. This lets `Submodule.isTorsion'_quotient_comap_sup_comap_iff` decide when the quotient
of `O × O` by the sum of two such lines is torsion:

* the lines through `(1, 0)` and `(0, 1)` span `O × O`, and the quotient is zero;
* for `π ≠ 0` the lines through `(1, 0)` and `(1, π)` have complementary rational spans, so the
  quotient is torsion; it is `O ⧸ (π)` by `TauCeti.quotientSpanSupSpanProdEquiv`, hence nonzero
  when `π` is not a unit;
* when both lines are the line through `(1, 0)` their rational spans do not span `K × K`, and
  the quotient is not torsion, so the complementarity hypothesis cannot be dropped.
-/

public section

open Submodule TauCeti nonZeroDivisors

namespace TauCeti.Examples.GluingQuotient

variable {O : Type*} [CommRing O]

/-- The line `O ∙ (1, a)` in `O × O` is the preimage of the line `K ∙ (1, a)` under the map
to `K × K`, where `K = FractionRing O` is the total ring of fractions. -/
theorem comap_span_singleton_one_prod (a : O) :
    ((FractionRing O ∙ ((1 : FractionRing O), algebraMap O (FractionRing O) a)).restrictScalars
        O).comap ((Algebra.linearMap O (FractionRing O)).prodMap
          (Algebra.linearMap O (FractionRing O))) = O ∙ ((1 : O), a) := by
  ext ⟨x, y⟩
  simp only [mem_comap, restrictScalars_mem, LinearMap.prodMap_apply, Algebra.linearMap_apply,
    mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
  constructor
  · rintro ⟨c, rfl, hy⟩
    refine ⟨x, rfl, IsFractionRing.injective O (FractionRing O) ?_⟩
    rw [map_mul, hy]
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨algebraMap O _ c, rfl, (map_mul _ _ _).symm⟩

variable [IsDomain O]

-- The lines through `(1, 0)` and `(0, 1)` span `O × O`, so the quotient is zero.
example : Subsingleton ((O × O) ⧸ (O ∙ ((1 : O), (0 : O)) ⊔ O ∙ ((0 : O), (1 : O)))) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨x, y⟩ -
  refine mem_sup.2 ⟨x • (1, 0), smul_mem _ _ (mem_span_singleton_self _), y • (0, 1),
    smul_mem _ _ (mem_span_singleton_self _), ?_⟩
  simp

-- For `π ≠ 0` the lines through `(1, 0)` and `(1, π)` have complementary rational spans, so the
-- quotient is a torsion `O`-module.
example {π : O} (hπ : π ≠ 0) :
    Module.IsTorsion O ((O × O) ⧸ (O ∙ ((1 : O), (0 : O)) ⊔ O ∙ ((1 : O), π))) := by
  rw [← comap_span_singleton_one_prod (0 : O), ← comap_span_singleton_one_prod π]
  refine (isTorsion_quotient_comap_sup_comap_iff _ _ _).2 ?_
  rw [map_zero, span_sup_span_prod_eq_comap_snd, Ideal.span_singleton_eq_top.2
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective O _)).2 hπ)), comap_top]

-- For a nonunit `π` this torsion quotient is `O ⧸ (π)`, which is nonzero.
example {π : O} (hπ : ¬ IsUnit π) :
    Nontrivial ((O × O) ⧸ (O ∙ ((1 : O), (0 : O)) ⊔ O ∙ ((1 : O), π))) :=
  have : Nontrivial (O ⧸ Ideal.span {π}) :=
    Ideal.Quotient.nontrivial_iff.2 (mt Ideal.span_singleton_eq_top.1 hπ)
  (quotientSpanSupSpanProdEquiv π).toEquiv.nontrivial

-- When both lines are the line through `(1, 0)`, their rational spans do not span `K × K`, and
-- the quotient is not torsion.
example : ¬ Module.IsTorsion O ((O × O) ⧸ (O ∙ ((1 : O), (0 : O)) ⊔ O ∙ ((1 : O), (0 : O)))) := by
  rw [← comap_span_singleton_one_prod (0 : O), isTorsion_quotient_comap_sup_comap_iff,
    map_zero, span_sup_span_prod_eq_comap_snd, Ideal.span_singleton_eq_bot.2 rfl, eq_top_iff]
  intro h
  simpa using h (mem_top (x := ((0 : FractionRing O), (1 : FractionRing O))))

end TauCeti.Examples.GluingQuotient
