/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Kunneth.LerayHirsch

/-!
# The Künneth formula for functors built from corepresentable ones

Let `k` be a field of characteristic zero, so that the exterior algebras are flat over `ℤ`. Let
`N` and `N'` be functors from commutative `k`-algebras to abelian groups whose restrictions to
Hodge pairs lie in every closed class containing the free functors `ℤ[h_c]`, the restriction of
`N` having flat values. Then every Hodge class on `N ⊗ N'` is a finite sum of cross products of
Hodge classes on `N` and on `N'`. This follows from the Leray–Hirsch property of the products with
the Hodge classes of `N` (`lerayHirsch_crossClass_bijective`), since a Leray–Hirsch product is an
external product (`comp_map_of_crossClass`). The objectwise tensor product `M ⊗ M'` of two
functors in every such closed class, with `M'` having flat values, is again in every such class.

## Main results

* `TauCeti.CommAlgCat.HodgePair.mem_closure_hodgeCohomologyCross`: the Künneth formula for such
  `N` and `N'`.
* `TauCeti.CommAlgCat.HodgePair.prop_tensor_of_forall_isClosedClass`: closure under tensor
  products with a factor that has flat values.
* `TauCeti.CommAlgCat.HodgePair.mem_closure_raisedHodgeCohomologyCross`: the Künneth formula for
  such `N` and `N'` and classes with raised coefficients.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/Kunneth.lean` (declarations `New.Variety.cross_comp_eq_comp_cross`,
  `New.Variety.bijective_lerayHirsch_reprBy`, `New.Variety.kunneth`); Apache 2.0, Copyright 2026
  Anthropic, PBC. The statements are adapted from these declarations.
-/

public section

open CategoryTheory Limits Opposite Abelian DirectSum TauCeti.Abelian

universe t t' u

namespace TauCeti.CommAlgCat.HodgePair

section CrossClass

variable {k : Type u} [CommRing k] [Algebra ℚ k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- The Leray–Hirsch product of `v` with the class `crossClass x` is the external product of `x`
and `v` along the wedge product. -/
lemma comp_map_of_crossClass {M M' : HodgePair.{u} k ⥤ AddCommGrpCat.{u}} [M.HasFlatValues]
    {a e n : ℕ} (x : Ext.{t} M exteriorAddCommGrp a) (v : Ext.{t} M' exteriorAddCommGrp e)
    (h : a + e = n) :
    TotalExt.comp (TotalExt.map ((objectwiseTensor _).obj M) (DirectSum.of _ e v))
        (crossClass x) =
      DirectSum.of _ n (Ext.externalProduct exteriorMulPairing x v h) := by
  rw [crossClass_def, ← TotalExt.comp_assoc, ← TotalExt.externalProduct_apply]
  exact TotalExt.externalProduct_of_of_comp_mk₀ exteriorMulPairing x v h

end CrossClass

variable {k : Type u} [Field k] [CharZero k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- **The Künneth formula for functors built from corepresentable ones.** Let `k` be a field of
characteristic zero, and let `N` and `N'` be functors from commutative `k`-algebras to abelian
groups whose restrictions to Hodge pairs lie in every closed class containing the free abelian
functors `ℤ[h_c]`, the restriction of `N` having flat values. Then every Hodge class of degree `n`
on `N ⊗ N'` is a finite sum of cross products `x × y` of Hodge classes on `N` and on `N'` of
degrees `a` and `b` with `a + b = n`. -/
theorem mem_closure_hodgeCohomologyCross {N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(sqZeroExt ⋙ N).HasFlatValues]
    (hN : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P (sqZeroExt ⋙ N))
    (hN' : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P (sqZeroExt ⋙ N'))
    {n : ℕ} (w : (((objectwiseTensor _).obj N).obj N').HodgeCohomology.{t} n) :
    w ∈ AddSubmonoid.closure {v | ∃ (a b : ℕ) (h : a + b = n) (x : N.HodgeCohomology.{t} a)
      (y : N'.HodgeCohomology.{t} b), v = Functor.hodgeCohomologyCross x y h} := by
  set M := sqZeroExt ⋙ N
  set M' := sqZeroExt ⋙ N'
  -- `sqZeroExt ⋙ (N ⊗ N')` is `M ⊗ M'` by `objectwiseTensor.comp_obj_obj`, which holds by `rfl`
  have hid : eqToHom (objectwiseTensor.comp_obj_obj sqZeroExt N N') = 𝟙 _ := rfl
  let Ψ : TotalExt.{t} (((objectwiseTensor _).obj M).obj M') exteriorAddCommGrp →+
      (((objectwiseTensor _).obj N).obj N').HodgeCohomology.{t} n :=
    (ExtWithAction.toExt _).symm.toAddMonoidHom.comp (DFinsupp.evalAddMonoidHom n)
  -- `Ψ` reads off the component of degree `n`; this is the definition of `Ψ` unfolded
  have hΨ (m : ℕ) (X : Ext.{t} (((objectwiseTensor _).obj M).obj M') exteriorAddCommGrp m) :
      Ψ (DirectSum.of _ m X) =
        (ExtWithAction.toExt _).symm ((DirectSum.of _ m X : TotalExt.{t} _ _) n) :=
    rfl
  obtain ⟨s, hs⟩ := (lerayHirsch_crossClass_bijective M hN hN').2
    (DirectSum.of _ n (ExtWithAction.toExt _ w))
  have hw : w = Ψ (TotalExt.lerayHirsch ((objectwiseTensor _).obj M)
      (fun i : HodgeBasisIndex.{t} M ↦ crossClass (hodgeBasisClass M i)) M' s) := by
    rw [hs]
    exact ((congrArg (ExtWithAction.toExt _).symm (DirectSum.of_eq_same n _)).trans
      ((ExtWithAction.toExt _).symm_apply_apply w)).symm
  rw [hw]
  clear hw hs
  classical
  induction s using DirectSum.induction_on with
  | zero => simp [zero_mem]
  | add s s' hs hs' => rw [map_add, map_add]; exact add_mem hs hs'
  | of i v =>
    rw [TotalExt.lerayHirsch_of]
    induction v using DirectSum.induction_on with
    | zero => simp [zero_mem]
    | add v v' hv hv' =>
      rw [map_add, map_add, _root_.add_apply, map_add]
      exact add_mem hv hv'
    | of e v =>
      rw [comp_map_of_crossClass (hodgeBasisClass M i) v rfl]
      by_cases he : i.1 + e = n
      · subst he
        refine AddSubmonoid.subset_closure ⟨i.1, e, rfl,
          (ExtWithAction.toExt _).symm (hodgeBasisClass M i), (ExtWithAction.toExt _).symm v, ?_⟩
        apply (ExtWithAction.toExt _).injective
        rw [Functor.toExt_hodgeCohomologyCross, hid]
        refine Eq.trans ?_ (Ext.mk₀_id_comp _).symm
        rw [hΨ, DirectSum.of_eq_same, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        -- the two `ExtWithAction` types agree by `objectwiseTensor.comp_obj_obj`
        exact AddEquiv.apply_symm_apply _ _
      · rw [hΨ, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he), map_zero]
        exact zero_mem _

end TauCeti.CommAlgCat.HodgePair

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- The objectwise tensor product `M ⊗ M'` of two functors in every closed class containing the
free functors `ℤ[h_c]`, where `M'` has flat values, is again in every such class:
`ℤ[h_c] ⊗ ℤ[h_c'] ≅ ℤ[h_c × h_c']` is `ℤ[h_(c ⊔ c')]` for the coproduct `c ⊔ c'` of Hodge
pairs. -/
theorem prop_tensor_of_forall_isClosedClass
    {M M' : HodgePair.{u} k ⥤ AddCommGrpCat.{u}} [M'.HasFlatValues]
    (hM : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P M)
    (hM' : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P M')
    (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass]
    (hP : ∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) :
    P (((objectwiseTensor _).obj M).obj M') := by
  have h₁ (c : HodgePair.{u} k) :
      P (((objectwiseTensor _).obj (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)).obj M') :=
    hM' (P.inverseImage ((objectwiseTensor _).obj (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)))
      fun c' ↦ P.prop_of_iso ((Functor.isoWhiskerRight
        (coprodCorepresentableBy c c').toIso.symm AddCommGrpCat.free).symm ≪≫
          Functor.freeProdToTensorIso _ _) (hP _)
  exact hM (P.inverseImage ((objectwiseTensor _).flip.obj M')) h₁

end TauCeti.CommAlgCat.HodgePair

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [Field k] [CharZero k]
  [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]

/-- **The Künneth formula for functors built from corepresentable ones, with raised
coefficients.** If `N` and `N'` have flat values on Hodge pairs and their restrictions to Hodge
pairs lie in every closed class containing the free abelian functors `ℤ[h_c]`, then every raised
Hodge class of degree `n` on `N ⊗ N'` is a finite sum of raised cross products `x × y` of raised
Hodge classes on `N` and on `N'` of degrees `a` and `b` with `a + b = n`. -/
theorem mem_closure_raisedHodgeCohomologyCross
    {N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(sqZeroExt ⋙ N).HasFlatValues] [(sqZeroExt ⋙ N').HasFlatValues]
    (hN : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P (sqZeroExt ⋙ N))
    (hN' : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P (sqZeroExt ⋙ N'))
    {n : ℕ} (w : (((objectwiseTensor _).obj N).obj N').RaisedHodgeCohomology.{t'} n) :
    w ∈ AddSubmonoid.closure {v | ∃ (a b : ℕ) (h : a + b = n) (x : N.RaisedHodgeCohomology.{t'} a)
      (y : N'.RaisedHodgeCohomology.{t'} b), v = Functor.raisedHodgeCohomologyCross x y h} := by
  -- the statement does not mention unraised `Ext` groups, so any choice of them will do
  have := HasExt.standard (HodgePair.{u} k ⥤ AddCommGrpCat.{u})
  obtain ⟨w, rfl⟩ := (Functor.raiseHodgeCohomology_bijective
    (N := ((objectwiseTensor _).obj N).obj N')
    (prop_tensor_of_forall_isClosedClass hN hN') n).2 w
  induction mem_closure_hodgeCohomologyCross hN hN' w using AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨a, b, h, x, y, rfl⟩ := hv
    exact AddSubmonoid.subset_closure
      ⟨a, b, h, _, _, Functor.raiseHodgeCohomology_hodgeCohomologyCross x y h⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'

end TauCeti.CommAlgCat.HodgePair
