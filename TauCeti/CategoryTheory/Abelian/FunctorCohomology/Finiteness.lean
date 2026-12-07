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

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Finiteness of derived-complete functor cohomology from finiteness modulo an element

If `q : Functor.moduleCoeff Φ ⟶ G` exhibits `G` as the reduction of `Φ : C ⥤ ModuleCat S` modulo
an element `a ∈ I` of an ideal `I` of a derived `I`-complete ring `S`, and if
`Extⁿ(N, Φ)` is derived `I`-complete while `Extⁿ(N, G)` is finite, then `Extⁿ(N, Φ)` is a
finitely generated `S`-module (`TauCeti.ModShortExact.finite_extWithAction`), and its base change
`K ⊗[S] Extⁿ(N, Φ)` to any commutative `S`-algebra `K` is a finitely generated `K`-module
(`TauCeti.ModShortExact.finite_baseChange_extWithAction`).

Specializing to `S = ℤ_[p]`, `a = p`, and `K = ℚ_[p]` yields `ℤ_[p]`-finiteness of `Extⁿ(N, Φ)`
(`TauCeti.ModShortExact.finite_extWithAction_padicInt`) and `ℚ_[p]`-finite-dimensionality of
`ℚ_[p] ⊗[ℤ_[p]] Extⁿ(N, Φ)` (`TauCeti.ModShortExact.finite_padic_tensor_extWithAction`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4)*, Exposé XIV, Lecture Notes in Math. 305 (1973).
* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), e1,
  Theorem 1.1.
* Adapted from `New.Variety.finite_H_ellAdicCoeff` in
  `src/Lib/Cohomology/Etale/EllAdicCohomology.lean` and `New.Variety.finite_padic_cohomology` in
  `src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` of grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open CategoryTheory Abelian TauCeti.Abelian
open scoped TensorProduct

universe t w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C]

section General

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {S : Type w} [CommRing S] {I : Ideal S} {Φ : C ⥤ ModuleCat.{w} S}
  {N G : C ⥤ AddCommGrpCat.{w}} {a : S} {q : Functor.moduleCoeff Φ ⟶ G} {n : ℕ}

/-- **Finiteness lifting for derived-complete functor cohomology.** If `q` exhibits `G` as the
reduction of `Φ` modulo `a ∈ I`, both `S` and `Extⁿ(N, Φ)` are derived `I`-complete, and
`Extⁿ(N, G)` is finite, then `Extⁿ(N, Φ)` is a finitely generated `S`-module. -/
theorem ModShortExact.finite_extWithAction (hq : ModShortExact a q) (ha : a ∈ I)
    (hS : IsDerivedComplete I S)
    (hH : IsDerivedComplete I (ExtWithAction (Functor.moduleScalarAction Φ) N n))
    (hfin : Finite (Ext.{t} N G n)) :
    Module.Finite S (ExtWithAction (Functor.moduleScalarAction Φ) N n) := by
  classical
  let _ : Fintype (Ext.{t} N G n) := Fintype.ofFinite _
  let H := ExtWithAction (Functor.moduleScalarAction Φ) N n
  let red : H →+ Ext.{t} N G n :=
    { toFun x := (ExtWithAction.toExt _ x).comp (Ext.mk₀ q) (add_zero n)
      map_zero' := by simp
      map_add' x y := by simp [Ext.add_comp] }
  let b := Pi.basisFun S (Ext.{t} N G n)
  let f : (Ext.{t} N G n → S) →ₗ[S] H := b.constr S (Function.invFun red)
  have hsurj : Function.Surjective f := by
    intro y
    have hmem : y ∈ (LinearMap.range f : Set H) :=
      IsDerivedComplete.subset_range_of_subset_range_add_smul
        (IsDerivedComplete.pi fun _ ↦ hS) hH ha f (S := Set.univ) (fun x _ ↦ by
          have hred : (ExtWithAction.toExt _ (x - Function.invFun red (red x))).comp
              (Ext.mk₀ q) (add_zero n) = 0 := by
            have hx : red (x - Function.invFun red (red x)) = 0 := by
              rw [map_sub, Function.invFun_eq (f := red) ⟨x, rfl⟩, sub_self]
            exact hx
          obtain ⟨z, hz⟩ := hq.exists_smul_eq_of_comp_mk₀_eq_zero _ hred
          refine ⟨f (b (red x)), ⟨b (red x), rfl⟩, a • z, ⟨z, trivial, rfl⟩, ?_⟩
          dsimp only
          rw [b.constr_basis, hz, add_sub_cancel]) trivial
    exact hmem
  exact Module.Finite.of_surjective f hsurj

/-- Under the hypotheses of `ModShortExact.finite_extWithAction`, the base change
`K ⊗[S] Extⁿ(N, Φ)` to any commutative `S`-algebra `K` is a finitely generated `K`-module. -/
theorem ModShortExact.finite_baseChange_extWithAction (hq : ModShortExact a q) (ha : a ∈ I)
    (hS : IsDerivedComplete I S)
    (hH : IsDerivedComplete I (ExtWithAction (Functor.moduleScalarAction Φ) N n))
    (hfin : Finite (Ext.{t} N G n)) (K : Type*) [CommRing K] [Algebra S K] :
    Module.Finite K (K ⊗[S] ExtWithAction (Functor.moduleScalarAction Φ) N n) := by
  have := hq.finite_extWithAction ha hS hH hfin
  infer_instance

end General

section Padic

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{0})] {p : ℕ} [Fact p.Prime] {Φp : C ⥤ ModuleCat.{0} ℤ_[p]}
  {Np Gp : C ⥤ AddCommGrpCat.{0}} {qp : Functor.moduleCoeff Φp ⟶ Gp} {n : ℕ}

/-- If `qp` exhibits `Gp` as the reduction of `Φp : C ⥤ ModuleCat ℤ_[p]` modulo `p`,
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
theorem ModShortExact.finite_padic_tensor_extWithAction
    (hq : ModShortExact (p : ℤ_[p]) qp)
    (hH : IsDerivedComplete (Ideal.span {(p : ℤ_[p])})
      (ExtWithAction (Functor.moduleScalarAction Φp) Np n))
    (hfin : Finite (Ext.{t} Np Gp n)) :
    Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] ExtWithAction (Functor.moduleScalarAction Φp) Np n) :=
  hq.finite_baseChange_extWithAction (Ideal.subset_span rfl)
    (IsDerivedComplete.of_isAdicComplete (I := Ideal.span {(p : ℤ_[p])}) (M := ℤ_[p])) hH hfin
    ℚ_[p]

end Padic

end TauCeti
