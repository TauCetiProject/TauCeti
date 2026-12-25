/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

/-!
# Witnessed cocycle classes in degree one

For a subfunctor `U` of `V` whose points have witnesses in `R`, the cohomology class
`CategoryTheory.Witnessed.cocycleClass hU F 1 y` of a degree-one cocycle
`y : coker(∂_1) ⟶ F` is the image of a degree-zero class on `U` under the connecting map of the
short exact sequence `0 → ℤ[U] → ℤ[V] → ℤ[V] / ℤ[U] → 0` of the pair `(V, U)`.

## Main statements

* `CategoryTheory.Witnessed.exists_cocycleClass_one`: there is `τ : ℤ[U] ⟶ coker(∂_1)` sending a
  point `x` of `U` to the class of any witnessed point `(x, (l))` over `x`, such that
  `cocycleClass hU F 1 y` is the image of `τ ≫ y` under the connecting map, for every `y`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC): declaration
  `New.Variety.symbolClass_one` in `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` and
  `New.Variety.exists_map_extClass_comp` in `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`.
  Mathlib's `CategoryTheory.ShortComplex.ShortExact.extClass_naturality` replaces the latter here.
-/

public section

open CategoryTheory Limits Abelian MonoidalCategory

universe t u v w

namespace CategoryTheory.Witnessed

variable {C : Type u} [Category.{v} C] {V L : C ⥤ Type w} {R : Subfunctor (V ⊗ L)}
  {U : Subfunctor V} [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- **Degree-one cocycle classes are boundaries.** When every point of `U` admits a witness in
`R`, there is `τ : ℤ[U] ⟶ coker(∂_1)` sending a point `x` of `U` to the class of any witnessed
point `(x, (l))` over `x`, such that for every cocycle `y : coker(∂_1) ⟶ F` the class
`cocycleClass hU F 1 y` is the image of `τ ≫ y` under the connecting map of
`0 → ℤ[U] → ℤ[V] → ℤ[V] / ℤ[U] → 0`. -/
theorem exists_cocycleClass_one
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    ∃ τ : U.toFunctor ⋙ AddCommGrpCat.free ⟶ cokernel (boundary R 1),
      (∀ (A : C) (x : U.toFunctor.obj A) (t : (functor R 1).obj A), t.val.fst = x.val →
        τ.app A (AddCommGrpCat.freeMk x) =
          (cokernel.π (boundary R 1)).app A (AddCommGrpCat.freeMk t)) ∧
      ∀ (F : C ⥤ AddCommGrpCat.{w}) (y : cokernel (boundary R 1) ⟶ F),
        cocycleClass hU F 1 y =
          U.shortExact_free.extClass.comp (Ext.mk₀ (τ ≫ y)) (add_zero 1) := by
  let S := ShortComplex.mk (Functor.whiskerRight U.ι AddCommGrpCat.free)
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) (cokernel.condition _)
  let T := ShortComplex.mk (boundaryFromCoker R 0) (cokernel.π (boundary R 0))
    (boundaryFromCoker_comp_cokernel_π R 0)
  have hS : S.ShortExact := U.shortExact_free
  have hT : T.ShortExact := shortExact_boundaryFromCoker (R := R) 0
  have := hT.mono_f
  -- A map `φ` from the sequence of the pair `(V, U)` to that of the witnessed chains.
  let τ₂ : S.X₂ ⟶ T.X₂ := Functor.whiskerRight (functorZeroIso R).inv AddCommGrpCat.free
  have h₃ : τ₂ ≫ T.g = S.g ≫ fromRelative hU := (cokernel_π_fromRelative hU).symm
  have h₁ : (S.f ≫ τ₂) ≫ T.g = 0 := by rw [Category.assoc, h₃, ← Category.assoc, S.zero, zero_comp]
  let τ : S.X₁ ⟶ T.X₁ := hT.exact.lift _ h₁
  let φ : S ⟶ T := ShortComplex.homMk τ τ₂ (fromRelative hU) (hT.exact.lift_f _ h₁) h₃
  refine ⟨τ, fun A x t ht ↦ ?_, fun F y ↦ ?_⟩
  · refine (AddCommGrpCat.mono_iff_injective (T.f.app A)).1 inferInstance ?_
    -- `T.X₁` is the cokernel of `boundary R (0 + 1)`, that is of `boundary R 1`.
    have hc : cokernel.π (boundary R 1) ≫ T.f = boundary R 0 := cokernel_π_boundaryFromCoker R 0
    rw [← NatTrans.comp_app_apply, hT.exact.lift_f, ← NatTrans.comp_app_apply, hc,
      Subfunctor.whiskerRight_ι_free_comp_app_freeMk, boundary_zero]
    simp only [τ₂, Functor.whiskerRight_app]
    rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
    -- Both are the point `x` with the empty tuple of witnesses.
    refine congrArg AddCommGrpCat.freeMk (Subtype.ext (Prod.ext ?_ (funext fun i ↦ Fin.elim0 i)))
    rw [functorZeroIso_inv_app_fst, reindex_app_fst, ht]
  · have key : hS.extClass.comp (Ext.mk₀ τ) (add_zero 1) =
        (Ext.mk₀ (fromRelative hU)).comp hT.extClass (zero_add 1) :=
      hS.extClass_naturality hT φ
    rw [cocycleClass_apply, universalClass_succ, universalClass_zero, ← Ext.mk₀_comp_mk₀ τ,
      ← Ext.comp_assoc_of_second_deg_zero, key]

end CategoryTheory.Witnessed
