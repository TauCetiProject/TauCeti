/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol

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

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`, declaration `New.Variety.symbolClass_one`.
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
  set U := (unimodular.{u, 0, u} k (Fin 1)).whiskerLeft sqZeroExt
  let R := symbolRel (k := k) 1
  let S := ShortComplex.mk (Functor.whiskerRight U.ι AddCommGrpCat.free)
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) (cokernel.condition _)
  let T := ShortComplex.mk (Witnessed.boundaryFromCoker R 0)
    (cokernel.π (Witnessed.boundary R 0)) (Witnessed.boundaryFromCoker_comp_cokernel_π R 0)
  have hS : S.ShortExact := U.shortExact_free
  have hT : T.ShortExact := Witnessed.shortExact_boundaryFromCoker (R := R) 0
  have := hT.mono_f
  -- A map `φ` from the sequence of the pair `(𝔸^1, U)` to that of the witnessed chains.
  let τ₂ : S.X₂ ⟶ T.X₂ := Functor.whiskerRight (Witnessed.functorZeroIso R).inv AddCommGrpCat.free
  have h₃ : τ₂ ≫ T.g = S.g ≫ Witnessed.fromRelative (exists_symbolRel 1) :=
    (Witnessed.cokernel_π_fromRelative _).symm
  have h₁ : (S.f ≫ τ₂) ≫ T.g = 0 := by rw [Category.assoc, h₃, ← Category.assoc, S.zero, zero_comp]
  let τ₁ : S.X₁ ⟶ T.X₁ := hT.exact.lift _ h₁
  let φ : S ⟶ T := ShortComplex.homMk τ₁ τ₂ (Witnessed.fromRelative (exists_symbolRel 1))
    (hT.exact.lift_f _ h₁) h₃
  refine ⟨τ₁ ≫ symbolCocycle 1, fun X v ↦ ?_, ?_⟩
  · obtain ⟨l, hl⟩ := exists_symbolRel 1 X v.val v.property
    have hl₁ : (l 0).fst * (v.val 0).fst = 1 := by
      simpa only [dotProduct, Fin.sum_univ_one] using mem_symbolRel_iff.1 hl
    refine ⟨(l 0).fst • (v.val 0).snd, by rw [smul_smul, mul_comm, hl₁, one_smul], ?_⟩
    let t : (Witnessed.functor R 1).obj X := ⟨(v.val, fun _ ↦ l), fun _ ↦ hl⟩
    have ht : τ₁.app X (AddCommGrpCat.freeMk v) =
        (cokernel.π (Witnessed.boundary R 1)).app X (AddCommGrpCat.freeMk t) := by
      refine (AddCommGrpCat.mono_iff_injective (T.f.app X)).1 inferInstance ?_
      -- `T.X₁` is the cokernel of `Witnessed.boundary R (0 + 1)`, that is of `boundary R 1`.
      have hc : cokernel.π (Witnessed.boundary R 1) ≫ T.f = Witnessed.boundary R 0 :=
        Witnessed.cokernel_π_boundaryFromCoker R 0
      rw [← NatTrans.comp_app_apply, hT.exact.lift_f, ← NatTrans.comp_app_apply, hc,
        Subfunctor.whiskerRight_ι_free_comp_app_freeMk, Witnessed.boundary_zero]
      simp only [τ₂, Functor.whiskerRight_app]
      rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
      -- Both are the point `v` with the empty tuple of witnesses.
      refine congrArg AddCommGrpCat.freeMk (Subtype.ext (Prod.ext ?_ (funext fun i ↦ Fin.elim0 i)))
      rw [Witnessed.functorZeroIso_inv_app_fst, Witnessed.reindex_app_fst]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ht, ← NatTrans.comp_app_apply,
      cokernel_π_symbolCocycle, symbolCochain_app_freeMk]
    -- The witnesses of `t` are `l`, and its point is `v`.
    change Matrix.det (fun _ j ↦ (l j).fst) • (ExteriorAlgebra.ιMulti X.baseAlg 1
      (fun j ↦ (v.val j).snd) : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) = _
    exact (congrArg₂ (· • ·) (Matrix.det_unique _)
      (by simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one])).trans (map_smul _ _ _).symm
  · have key : hS.extClass.comp (Ext.mk₀ τ₁) (add_zero 1) =
        (Ext.mk₀ (Witnessed.fromRelative (exists_symbolRel 1))).comp hT.extClass (zero_add 1) :=
      hS.extClass_naturality hT φ
    rw [toExt_symbolClass, Witnessed.cocycleClass_apply, Witnessed.universalClass_succ,
      Witnessed.universalClass_zero, ← Ext.mk₀_comp_mk₀ τ₁, ← Ext.comp_assoc_of_second_deg_zero,
      key]

end TauCeti.CommAlgCat.HodgePair
