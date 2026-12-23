/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle.DegreeOne

/-!
# Grothendieck's symbol in degree one is a boundary

In degree `1`, Grothendieck's symbol `[dT/T] ∈ H^1_Hdg(𝔸^1, 𝔸^1 ∖ 0)` is the image of the form
`dT/T` on `𝔸^1 ∖ 0` under the connecting map of the long exact sequence of the pair
`(𝔸^1, 𝔸^1 ∖ 0)`. Here `dT/T` is the map `ℤ[𝔸^1 ∖ 0] ⟶ ⋀` sending a unit `a + m` of `A ⊕ A^ι` to
`m / a ∈ A^ι ⊆ ⋀_A A^ι`.

## Main statements

* `TauCeti.CommAlgCat.HodgePair.exists_toExt_symbolClass_one`: there is a map
  `ω : ℤ[𝔸^1 ∖ 0] ⟶ ⋀` with `ω(a + m) = w` for some `w` with `a w = m`, whose image under the
  connecting map of `0 → ℤ[𝔸^1 ∖ 0] → ℤ[𝔸^1] → ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0] → 0` is `symbolClass 1`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC): declaration
  `New.Variety.symbolClass_one` in `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` and
  `New.Variety.exists_map_extClass_comp` in `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`.
  Mathlib's `CategoryTheory.ShortComplex.ShortExact.extClass_naturality` replaces the latter, in
  `CategoryTheory.Witnessed.exists_cocycleClass_one`.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian TauCeti.Abelian TauCeti.FunctorOfPoints
open TrivSqZeroExt

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- **Grothendieck's symbol in degree one is a boundary.** Write `U` for the unimodular vectors of
`𝔸^1` on square-zero extensions, that is the units `a + m` of `A ⊕ A^ι`. There is a map
`ω : ℤ[U] ⟶ ⋀` sending `a + m` to some `w ∈ A^ι` with `a w = m` (so `ω = dT/T`), such that
`symbolClass 1` is the image of `ω` under the connecting map of the short exact sequence
`0 → ℤ[U] → ℤ[𝔸^1] → ℤ[𝔸^1] / ℤ[U] → 0`, transported along
`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`. -/
theorem exists_toExt_symbolClass_one :
    ∃ ω : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft sqZeroExt).toFunctor ⋙
        AddCommGrpCat.free ⟶ exteriorAddCommGrp,
      (∀ (X : HodgePair.{u} k)
        (v : ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft sqZeroExt).toFunctor.obj X),
        ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
          ω.app X (AddCommGrpCat.freeMk v) =
            (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))) ∧
      ExtWithAction.toExt _ (symbolClass.{t} (k := k) 1) =
        (Ext.mk₀ ((unimodular.{u, 0, u} k (Fin 1)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
          ((((unimodular.{u, 0, u} k (Fin 1)).whiskerLeft sqZeroExt).shortExact_free.extClass).comp
            (Ext.mk₀ ω) (add_zero 1)) (zero_add 1) := by
  obtain ⟨τ, hτ, hcl⟩ := Witnessed.exists_cocycleClass_one.{t} (exists_symbolRel (k := k) 1)
  refine ⟨τ ≫ symbolCocycle 1, fun X v ↦ ?_, by rw [toExt_symbolClass, hcl]⟩
  obtain ⟨l, hl⟩ := exists_symbolRel 1 X v.val v.property
  have hl₁ : (l 0).fst * (v.val 0).fst = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one] using mem_symbolRel_iff.1 hl
  refine ⟨(l 0).fst • (v.val 0).snd, by rw [smul_smul, mul_comm, hl₁, one_smul], ?_⟩
  let t : (Witnessed.functor (symbolRel (k := k) 1) 1).obj X := ⟨(v.val, fun _ ↦ l), fun _ ↦ hl⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hτ X v t rfl, ← NatTrans.comp_app_apply,
    cokernel_π_symbolCocycle, symbolCochain_app_freeMk]
  -- The witnesses of `t` are `l`, and its point is `v`.
  dsimp only [t]
  have h : Matrix.det (fun _ j ↦ (l j).fst) • (ExteriorAlgebra.ιMulti X.baseAlg 1
      (fun j ↦ (v.val j).snd) : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) =
      ExteriorAlgebra.ι X.baseAlg ((l 0).fst • (v.val 0).snd) :=
    (congrArg₂ (· • ·) (Matrix.det_unique _)
      (by simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one])).trans (map_smul _ _ _).symm
  -- The goal is `h`, read in `exteriorAddCommGrp.obj X`, whose carrier is `⋀_A A^ι`.
  exact h

end TauCeti.CommAlgCat.HodgePair
