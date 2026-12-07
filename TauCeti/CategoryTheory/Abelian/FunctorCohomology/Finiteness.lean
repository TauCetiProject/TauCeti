/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete

import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Finiteness of derived-complete functor cohomology from a short exact reduction sequence

If `0 → Φ —a→ Φ —q→ G → 0` is a short exact reduction sequence (`TauCeti.ModShortExact a q`) for
`Φ : C ⥤ ModuleCat S` with `a ∈ I` in a derived `I`-complete ring `S`, and if `Extⁿ(N, Φ)` is
derived `I`-complete while `Extⁿ(N, G)` is finite, then `Extⁿ(N, Φ)` is a finitely generated
`S`-module (`TauCeti.ModShortExact.finite_extWithAction`).

Specializing to `S = ℤ_[p]`, `a = p`, and base change to `ℚ_[p]` yields `ℤ_[p]`-finiteness of
`Extⁿ(N, Φ)` (`TauCeti.ModShortExact.finite_extWithAction_padicInt`) and
`ℚ_[p]`-finite-dimensionality of `ℚ_[p] ⊗[ℤ_[p]] Extⁿ(N, Φ)`
(`TauCeti.ModShortExact.finite_baseChange_extWithAction_padic`).

## References

* Adapted from `New.Variety.finite_H_ellAdicCoeff` in
  `src/Lib/Cohomology/Etale/EllAdicCohomology.lean` and `New.Variety.finite_padic_cohomology` in
  `src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` of grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open CategoryTheory Abelian TauCeti.Abelian
open scoped Pointwise TensorProduct

universe t w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C]

section General

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {S : Type w} [CommRing S] {I : Ideal S} {Φ : C ⥤ ModuleCat.{w} S}
  {N G : C ⥤ AddCommGrpCat.{w}} {a : S} {q : Functor.moduleCoeff Φ ⟶ G} {n : ℕ}

/-- **Finiteness lifting for derived-complete functor cohomology.** If `0 → Φ —a→ Φ —q→ G → 0` is
a short exact reduction sequence (`ModShortExact a q`) with `a ∈ I`, both `S` and `Extⁿ(N, Φ)` are
derived `I`-complete, and `Extⁿ(N, G)` is finite, then `Extⁿ(N, Φ)` is a finitely generated
`S`-module. -/
theorem ModShortExact.finite_extWithAction (hq : ModShortExact a q) (ha : a ∈ I)
    (hS : IsDerivedComplete I S)
    (hH : IsDerivedComplete I (ExtWithAction (Functor.moduleScalarAction Φ) N n))
    (hfin : Finite (Ext.{t} N G n)) :
    Module.Finite S (ExtWithAction (Functor.moduleScalarAction Φ) N n) := by
  let red (x : ExtWithAction (Functor.moduleScalarAction Φ) N n) : Ext.{t} N G n :=
    (ExtWithAction.toExt _ x).comp (Ext.mk₀ q) (add_zero n)
  refine hS.finite_of_le_span_sup_smul hH ha (Set.finite_range (Function.invFun red)) fun x _ ↦ ?_
  have hred : (ExtWithAction.toExt _ (x - Function.invFun red (red x))).comp
      (Ext.mk₀ q) (add_zero n) = 0 := by
    rw [map_sub, Ext.sub_comp, sub_eq_zero]
    exact (Function.invFun_eq (f := red) ⟨x, rfl⟩).symm
  obtain ⟨z, hz⟩ := hq.exists_smul_eq_of_comp_mk₀_eq_zero _ hred
  have hdecomp : x = Function.invFun red (red x) + a • z := by rw [hz, add_sub_cancel]
  rw [hdecomp]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨red x, rfl⟩)
    (Submodule.smul_mem_pointwise_smul z a _ Submodule.mem_top)

end General

section Padic

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{0})] {p : ℕ} [Fact p.Prime] {Φp : C ⥤ ModuleCat.{0} ℤ_[p]}
  {Np Gp : C ⥤ AddCommGrpCat.{0}} {qp : Functor.moduleCoeff Φp ⟶ Gp} {n : ℕ}

/-- If `0 → Φp —p→ Φp —qp→ Gp → 0` is a short exact reduction sequence (`ModShortExact p qp`),
`Extⁿ(Np, Φp)` is derived `p`-complete, and `Extⁿ(Np, Gp)` is finite, then `Extⁿ(Np, Φp)` is a
finitely generated `ℤ_[p]`-module. -/
theorem ModShortExact.finite_extWithAction_padicInt
    (hq : ModShortExact (p : ℤ_[p]) qp)
    (hH : IsDerivedComplete (Ideal.span {(p : ℤ_[p])})
      (ExtWithAction (Functor.moduleScalarAction Φp) Np n))
    (hfin : Finite (Ext.{t} Np Gp n)) :
    Module.Finite ℤ_[p] (ExtWithAction (Functor.moduleScalarAction Φp) Np n) :=
  hq.finite_extWithAction (Ideal.subset_span rfl)
    (IsDerivedComplete.of_isAdicComplete (I := Ideal.span {(p : ℤ_[p])}) (M := ℤ_[p])) hH hfin

/-- Under the hypotheses of `ModShortExact.finite_extWithAction_padicInt`, the rational `p`-adic
cohomology `ℚ_[p] ⊗[ℤ_[p]] Extⁿ(Np, Φp)` is finite-dimensional over `ℚ_[p]`. -/
theorem ModShortExact.finite_baseChange_extWithAction_padic
    (hq : ModShortExact (p : ℤ_[p]) qp)
    (hH : IsDerivedComplete (Ideal.span {(p : ℤ_[p])})
      (ExtWithAction (Functor.moduleScalarAction Φp) Np n))
    (hfin : Finite (Ext.{t} Np Gp n)) :
    Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] ExtWithAction (Functor.moduleScalarAction Φp) Np n) := by
  have := hq.finite_extWithAction_padicInt hH hfin
  infer_instance

end Padic

end TauCeti
