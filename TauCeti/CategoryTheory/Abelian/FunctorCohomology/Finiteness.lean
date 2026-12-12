/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete

import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Finiteness of derived-complete functor cohomology from a short exact reduction sequence

For an arbitrary derived `I`-complete ring `S` and `a ∈ I`, lifting `Module.Finite` from the
quotient `M ⧸ a • M` to a derived `I`-complete `S`-module `M` is given by
`TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul`.

This file applies that lifting to functor cohomology with a short exact reduction sequence
`0 → Φ —a→ Φ —q→ G → 0` (`TauCeti.ModShortExact a q`): the reduction map `Extⁿ(N, Φ) → Extⁿ(N, G)`
has kernel `a • ⊤`, so finiteness of `Extⁿ(N, G)` implies finiteness of `Extⁿ(N, Φ) ⧸ a • ⊤`, and
hence `Module.Finite S (Extⁿ(N, Φ))` (`TauCeti.ModShortExact.finite_extWithAction`). Specializing
to `S = ℤ_[p]` and `a = p` yields `ℤ_[p]`-finiteness of `Extⁿ(N, Φ)`
(`TauCeti.ModShortExact.finite_extWithAction_padicInt`); `ℚ_[p]`-finite-dimensionality of
`ℚ_[p] ⊗[ℤ_[p]] Extⁿ(N, Φ)` then follows directly from Mathlib's `Module.Finite.base_change`.

## References

* Adapted from `New.Variety.finite_H_ellAdicCoeff` in
  `src/Lib/Cohomology/Etale/EllAdicCohomology.lean` and `New.Variety.finite_padic_cohomology` in
  `src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` of grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open CategoryTheory Abelian TauCeti.Abelian
open scoped Pointwise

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
`S`-module. For an arbitrary `S`-module `M` where `M ⧸ a • M` is finitely generated (not
necessarily a finite set), see `TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul`. -/
theorem ModShortExact.finite_extWithAction (hq : ModShortExact a q) (ha : a ∈ I)
    (hS : IsDerivedComplete I S)
    (hH : IsDerivedComplete I (ExtWithAction (Functor.moduleScalarAction Φ) N n))
    (hfin : Finite (Ext.{t} N G n)) :
    Module.Finite S (ExtWithAction (Functor.moduleScalarAction Φ) N n) := by
  let M := ExtWithAction (Functor.moduleScalarAction Φ) N n
  let ψ : (M ⧸ a • (⊤ : Submodule S M)) → Ext.{t} N G n :=
    fun x ↦ (ExtWithAction.toExt _ x.out).comp (Ext.mk₀ q) (add_zero n)
  have hψ : Function.Injective ψ := fun x y hxy ↦ by
    have hzero : (ExtWithAction.toExt _ (x.out - y.out)).comp (Ext.mk₀ q) (add_zero n) = 0 := by
      rw [map_sub, Ext.sub_comp, sub_eq_zero]
      exact hxy
    obtain ⟨z, hz⟩ := hq.exists_smul_eq_of_comp_mk₀_eq_zero _ hzero
    have hmem : x.out - y.out ∈ a • (⊤ : Submodule S M) :=
      hz ▸ Submodule.smul_mem_pointwise_smul z a _ Submodule.mem_top
    rw [← Submodule.Quotient.mk_out x, ← Submodule.Quotient.mk_out y]
    exact (Submodule.Quotient.eq _).mpr hmem
  have : Finite (M ⧸ a • (⊤ : Submodule S M)) := Finite.of_injective ψ hψ
  exact hS.finite_of_finite_quotient_smul hH ha Module.Finite.of_finite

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

end Padic

end TauCeti
