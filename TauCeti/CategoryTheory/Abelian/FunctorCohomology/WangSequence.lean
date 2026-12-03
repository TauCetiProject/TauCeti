/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Data.Finsupp.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The Wang short exact sequence for functors on `C × Bℕ`

Write `Bℕ = SingleObj (Multiplicative ℕ)` and `TimesBNat C = C × Bℕ`. Restriction along
`incl : C ⥤ TimesBNat C` admits an exact left adjoint `ind` sending `N` to `(c, ∗) ↦ (ℕ →₀ N(c))`
with `k ∈ ℕ` acting by translation (`indAdj`). For any `N, F : C ⥤ AddCommGrpCat`, the counit
`indProj N : ind N ⟶ proj ⋙ N` induces bijections `Extⁿ(N, F) → Extⁿ(ind N, proj ⋙ F)` in every
degree (`bijective_extComparison_indProj`). For any `M : TimesBNat C ⥤ AddCommGrpCat`, the Wang
sequence `0 ⟶ ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M ⟶ 0` is objectwise split short exact
(`shortExact_wangComplex`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (declarations `New.Variety.TimesBNat`, `New.Variety.TimesBNat.fst`, `New.Variety.TimesBNat.incl`,
  `New.Variety.TimesBNat.isLine_fst`, `New.Variety.TimesBNat.wangSub`,
  `New.Variety.TimesBNat.wangPow`, `New.Variety.TimesBNat.wangComplex`,
  `New.Variety.TimesBNat.shortExact_wangComplex`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Generalized from free abelian functors `ℤ[Y]` to arbitrary abelian-group-valued functors on
  `C × Bℕ` via the exact induction adjunction `ind ⊣ incl^*`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Functor

universe t t' w v u

namespace CategoryTheory

/-- The product category `C × Bℕ`, where `Bℕ` is the one-object category of the additive monoid
`ℕ`. A functor on `TimesBNat C` is a functor on `C` together with an endomorphism. -/
abbrev TimesBNat (C : Type u) : Type u := C × SingleObj (Multiplicative ℕ)

namespace TimesBNat

variable (C : Type u) [Category.{v} C]

/-- The projection functor `C × Bℕ ⥤ C`. -/
abbrev proj : TimesBNat C ⥤ C := Prod.fst C (SingleObj (Multiplicative ℕ))

/-- The inclusion functor `C ⥤ C × Bℕ` sending `c` to `(c, ∗)` and `f` to `(f, 0)`. -/
abbrev incl : C ⥤ TimesBNat C where
  obj c := (c, SingleObj.star _)
  map f := (f, 𝟙 _)

/-- The endomorphism `(𝟙 c, k)` of `(c, ∗)` in `TimesBNat C`. -/
abbrev shiftHom {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (c, SingleObj.star (Multiplicative ℕ)) ⟶ (c, SingleObj.star _) :=
  Prod.mkHom (𝟙 c) (Multiplicative.ofAdd k)

/-- The induction functor `(C ⥤ AddCommGrpCat) ⥤ (TimesBNat C ⥤ AddCommGrpCat)` sending `N` to
`(c, ∗) ↦ (ℕ →₀ N(c))`, with `k ∈ ℕ` acting by translation `n ↦ n + k`. -/
@[expose] noncomputable def ind :
    (C ⥤ AddCommGrpCat.{w}) ⥤ (TimesBNat C ⥤ AddCommGrpCat.{w}) where
  obj N :=
    { obj p := AddCommGrpCat.of (ℕ →₀ N.obj p.fst)
      map f := AddCommGrpCat.ofHom
        ((Finsupp.mapDomain.addMonoidHom (· + Multiplicative.toAdd f.snd)).comp
          (Finsupp.mapRange.addMonoidHom (N.map f.fst).hom))
      map_id p := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
        simp [Finsupp.mapDomain_single, SingleObj.id_as_one]
      map_comp f g := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦
        AddMonoidHom.ext fun x ↦ by
          have hadd : Multiplicative.toAdd (f ≫ g).snd =
              Multiplicative.toAdd f.snd + Multiplicative.toAdd g.snd :=
            (toAdd_mul (g.snd : Multiplicative ℕ) (f.snd : Multiplicative ℕ)).trans (add_comm _ _)
          have hmap : (N.map (f ≫ g).fst).hom x = (N.map g.fst).hom ((N.map f.fst).hom x) :=
            ConcreteCategory.congr_hom (N.map_comp f.fst g.fst) x
          have hl : Finsupp.mapDomain (· + Multiplicative.toAdd (f ≫ g).snd)
              (Finsupp.mapRange (N.map (f ≫ g).fst).hom (map_zero _) (Finsupp.single k x)) =
              Finsupp.single (k + Multiplicative.toAdd (f ≫ g).snd)
                ((N.map (f ≫ g).fst).hom x) := by
            simp [Finsupp.mapDomain_single]
          have hr : Finsupp.mapDomain (· + Multiplicative.toAdd g.snd)
              (Finsupp.mapRange (N.map g.fst).hom (map_zero _)
                (Finsupp.mapDomain (· + Multiplicative.toAdd f.snd)
                  (Finsupp.mapRange (N.map f.fst).hom (map_zero _) (Finsupp.single k x)))) =
              Finsupp.single (k + Multiplicative.toAdd f.snd + Multiplicative.toAdd g.snd)
                ((N.map g.fst).hom ((N.map f.fst).hom x)) := by
            simp [Finsupp.mapDomain_single]
          exact hl.trans <| (congrArg₂ Finsupp.single
            ((congrArg (k + ·) hadd).trans (add_assoc ..).symm) hmap).trans hr.symm }
  map α :=
    { app p := AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom (α.app p.fst).hom)
      naturality p q f := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦
        AddMonoidHom.ext fun x ↦ by
          simp [Finsupp.mapDomain_single, NatTrans.naturality_apply] }
  map_id N := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp
  map_comp α β := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp

/-- Induction `ind C` is left adjoint to restriction along `incl C`. -/
noncomputable def indAdj :
    ind.{w} C ⊣ (whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C) := by
  let R := (whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)
  let η : 𝟭 (C ⥤ AddCommGrpCat.{w}) ⟶ ind.{w} C ⋙ R :=
    { app N :=
        { app c := AddCommGrpCat.ofHom (Finsupp.singleAddHom 0)
          naturality c d f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
            have h1 : Finsupp.mapDomain
                (fun n : ℕ ↦ n + Multiplicative.toAdd
                  (𝟙 (SingleObj.star (Multiplicative ℕ)) : Multiplicative ℕ))
                (Finsupp.mapRange (N.map f).hom (map_zero _) (Finsupp.single 0 x)) =
                Finsupp.single 0 ((N.map f).hom x) := by
              rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, SingleObj.id_as_one,
                toAdd_one, add_zero]
            exact h1.symm }
      naturality N₁ N₂ α := NatTrans.ext <| funext fun c ↦ AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun x ↦ (Finsupp.mapRange_single (hf := map_zero _)).symm }
  let ε : R ⋙ ind.{w} C ⟶ 𝟭 (TimesBNat C ⥤ AddCommGrpCat.{w}) :=
    { app M :=
        { app p := AddCommGrpCat.ofHom
            (Finsupp.liftAddHom fun k : ℕ ↦
              (M.map (Prod.mkHom (𝟙 p.fst) (Multiplicative.ofAdd k) :
                (p.fst, SingleObj.star _) ⟶ p)).hom)
          naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ AddCommGrpCat.hom_ext <|
            Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
              let g₁ : (c, SingleObj.star (Multiplicative ℕ)) ⟶ (d, SingleObj.star _) :=
                Prod.mkHom f.fst (𝟙 _)
              let g₂ := shiftHom d (k + Multiplicative.toAdd f.snd)
              have h : g₁ ≫ g₂ = shiftHom c k ≫ f := by
                ext
                · simp [g₁, g₂]
                · exact (mul_one (Multiplicative.ofAdd (k + Multiplicative.toAdd f.snd))).trans <|
                    (ofAdd_add k (Multiplicative.toAdd f.snd)).trans <|
                      by rw [ofAdd_toAdd, mul_comm]; rfl
              have hmap : (M.map g₂).hom ((M.map g₁).hom x) =
                  (M.map f).hom ((M.map (shiftHom c k)).hom x) :=
                (ConcreteCategory.congr_hom (M.map_comp g₁ g₂).symm x).trans
                  (by rw [h]; exact ConcreteCategory.congr_hom (M.map_comp _ f) x)
              have hl : (Finsupp.liftAddHom fun n : ℕ ↦ (M.map (shiftHom d n)).hom)
                  (Finsupp.mapDomain (· + Multiplicative.toAdd f.snd)
                    (Finsupp.mapRange (M.map g₁).hom (map_zero _) (Finsupp.single k x))) =
                  (M.map g₂).hom ((M.map g₁).hom x) := by
                rw [Finsupp.mapRange_single, Finsupp.mapDomain_single,
                  Finsupp.liftAddHom_apply_single]
              have hr : (M.map f).hom ((Finsupp.liftAddHom fun n : ℕ ↦ (M.map (shiftHom c n)).hom)
                  (Finsupp.single k x)) = (M.map f).hom ((M.map (shiftHom c k)).hom x) := by
                rw [Finsupp.liftAddHom_apply_single]
              exact hl.trans (hmap.trans hr.symm) }
      naturality M₁ M₂ β := NatTrans.ext <| funext fun ⟨c, ⟨⟩⟩ ↦ AddCommGrpCat.hom_ext <|
        Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
          have hl : (Finsupp.liftAddHom fun n : ℕ ↦ (M₂.map (shiftHom c n)).hom)
              (Finsupp.mapRange (β.app (c, SingleObj.star _)).hom (map_zero _)
                (Finsupp.single k x)) =
              (M₂.map (shiftHom c k)).hom ((β.app (c, SingleObj.star _)).hom x) := by
            rw [Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single]
          have hr : (β.app (c, SingleObj.star _)).hom
              ((Finsupp.liftAddHom fun n : ℕ ↦ (M₁.map (shiftHom c n)).hom) (Finsupp.single k x)) =
              (β.app (c, SingleObj.star _)).hom ((M₁.map (shiftHom c k)).hom x) := by
            rw [Finsupp.liftAddHom_apply_single]
          exact hl.trans <|
            (ConcreteCategory.congr_hom (β.naturality (shiftHom c k)) x).symm.trans hr.symm }
  refine Adjunction.mkOfUnitCounit
    { unit := η
      counit := ε
      left_triangle := NatTrans.ext <| funext fun N ↦ NatTrans.ext <| funext fun ⟨c, ⟨⟩⟩ ↦ by
        have hhom : ((Finsupp.liftAddHom fun n : ℕ ↦
            ((Finsupp.mapDomain.addMonoidHom (· + n)).comp
              (Finsupp.mapRange.addMonoidHom (N.map (𝟙 c)).hom))).comp
            (Finsupp.mapRange.addMonoidHom (Finsupp.singleAddHom (0 : ℕ)))) =
            AddMonoidHom.id (ℕ →₀ N.obj c) :=
          Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
            have hid : (N.map (𝟙 c)).hom x = x := ConcreteCategory.congr_hom (N.map_id c) x
            have h1 : Finsupp.mapDomain (· + k)
                (Finsupp.mapRange (N.map (𝟙 c)).hom (map_zero _) (Finsupp.single 0 x)) =
                Finsupp.single k x := by
              rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, zero_add, hid]
            exact (congrArg (Finsupp.liftAddHom _)
              (Finsupp.mapRange_single (hf := map_zero _))).trans <|
              (Finsupp.liftAddHom_apply_single ..).trans h1
        refine AddCommGrpCat.hom_ext ?_
        rw [NatTrans.comp_app, NatTrans.comp_app, whiskerRight_app, NatTrans.comp_app,
          NatTrans.comp_app, whiskerLeft_app]
        dsimp [Functor.associator, ind, incl, η, ε]
        exact hhom
      right_triangle := NatTrans.ext <| funext fun M ↦ NatTrans.ext <| funext fun c ↦
        AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
          (Finsupp.liftAddHom_apply_single ..).trans <|
            ConcreteCategory.congr_hom (M.map_id (c, SingleObj.star _)) x }

instance : (ind.{w} C).IsLeftAdjoint := (indAdj.{w} C).isLeftAdjoint

instance : (ind.{w} C).Additive := (indAdj.{w} C).left_adjoint_additive

instance : PreservesFiniteLimits (ind.{w} C) := by
  refine preservesFiniteLimits_of_evaluation _ fun p ↦ ?_
  have : ∀ {X Y : C ⥤ AddCommGrpCat.{w}} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0)
        (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p) := by
    intro X Y f
    refine preservesLimit_of_preserves_limit_cone (kernelIsKernel f) ?_
    let isLim : IsLimit (KernelFork.ofι ((kernel.ι f).app p.fst)
        (by rw [← NatTrans.comp_app, kernel.condition]; rfl)) :=
      (isLimitMapConeForkEquiv ((evaluation C AddCommGrpCat.{w}).obj p.fst)
        (kernel.condition f |>.trans (by simp))).toFun
        (isLimitOfPreserves ((evaluation C AddCommGrpCat.{w}).obj p.fst) (kernelIsKernel f))
    have : Mono ((kernel.ι f).app p.fst) :=
      ((evaluation C AddCommGrpCat.{w}).obj p.fst).map_mono (kernel.ι f)
    have hmono : Function.Injective ((kernel.ι f).app p.fst) :=
      ConcreteCategory.injective_of_mono_of_preservesPullback _
    let forkOf {W : AddCommGrpCat.{w}}
        (s : W ⟶ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).obj X)
        (hs : s ≫ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).map f = 0)
        (k : ℕ) : KernelFork (f.app p.fst) :=
      KernelFork.ofι (AddCommGrpCat.ofHom ((Finsupp.applyAddHom k).comp s.hom)) (by
        refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
        exact congrArg (fun g : ℕ →₀ _ ↦ g k) (ConcreteCategory.congr_hom hs u))
    have hfac {W : AddCommGrpCat.{w}}
        (s : W ⟶ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).obj X)
        (hs : s ≫ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).map f = 0)
        (k : ℕ) (t : W) :
        ((kernel.ι f).app p.fst).hom ((isLim.lift (forkOf s hs k)).hom t) =
          Finsupp.applyAddHom k (s.hom t) :=
      ConcreteCategory.congr_hom (isLim.fac (forkOf s hs k) WalkingParallelPair.zero) t
    refine (isLimitMapConeForkEquiv _ (kernel.condition f |>.trans (by simp))).invFun <|
      Fork.IsLimit.mk _
        (fun s ↦
          have hs : s.ι ≫ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).map f =
              0 := s.condition.trans (by simp)
          AddCommGrpCat.ofHom
            { toFun t :=
                { toFun k := (isLim.lift (forkOf s.ι hs k)).hom t
                  support := (s.ι.hom t : ℕ →₀ X.obj p.fst).support
                  mem_support_toFun k := by
                    let st : ℕ →₀ X.obj p.fst := s.ι.hom t
                    have hst : ((kernel.ι f).app p.fst).hom ((isLim.lift (forkOf s.ι hs k)).hom t) =
                        st k := hfac s.ι hs k t
                    rw [Finsupp.mem_support_iff (f := st), ne_eq, ne_eq]
                    exact ⟨fun hk h0 ↦ hk (hst.symm.trans (by rw [h0, map_zero])),
                      fun h0 hk ↦ h0 (hmono (hst.trans (by rw [hk, map_zero])))⟩ }
              map_zero' := Finsupp.ext fun k ↦ map_zero (isLim.lift (forkOf s.ι hs k)).hom
              map_add' t₁ t₂ := Finsupp.ext fun k ↦
                _root_.map_add (isLim.lift (forkOf s.ι hs k)).hom t₁ t₂ })
        (fun s ↦
          have hs : s.ι ≫ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).map f =
              0 := s.condition.trans (by simp)
          AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦ Finsupp.ext fun k ↦ hfac s.ι hs k t)
        (fun s m hm ↦
          have hs : s.ι ≫ (ind.{w} C ⋙ (evaluation (TimesBNat C) AddCommGrpCat.{w}).obj p).map f =
              0 := s.condition.trans (by simp)
          AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦ Finsupp.ext fun k ↦
            hmono <| (congrArg (Finsupp.applyAddHom k)
              (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hm) t)).trans
              (hfac s.ι hs k t).symm)
  exact Functor.preservesFiniteLimits_of_preservesKernels _

variable {C}

/-- The projection `ind N ⟶ proj ⋙ N` sending `single k x ↦ x`. -/
noncomputable def indProj (N : C ⥤ AddCommGrpCat.{w}) : (ind.{w} C).obj N ⟶ proj C ⋙ N :=
  (indAdj.{w} C).counit.app (proj C ⋙ N)

/-- For any `N, F : C ⥤ AddCommGrpCat`, the projection `ind N ⟶ proj ⋙ N` induces bijections
`Extⁿ(N, F) → Extⁿ(ind N, proj ⋙ F)` in every degree. -/
theorem bijective_extComparison_indProj
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) n) := by
  have hcomp : ((indAdj.{w} C).extEquiv (X := N) (Y := proj C ⋙ F) (n := n)) ∘
      extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) n = id := by
    funext x
    have h1 : extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) n x =
        (Ext.mk₀ (indProj N)).comp
          (x.mapExactFunctor ((whiskeringLeft (TimesBNat C) C AddCommGrpCat.{w}).obj (proj C)))
          (zero_add n) :=
      (extComparison_apply _ _ _ _).trans <|
        congrArg ((Ext.mk₀ (indProj N)).comp · (zero_add n))
          (Ext.comp_mk₀_id (x.mapExactFunctor
            ((whiskeringLeft (TimesBNat C) C AddCommGrpCat.{w}).obj (proj C))))
    have hfun : (x.mapExactFunctor
        ((whiskeringLeft (TimesBNat C) C AddCommGrpCat.{w}).obj (proj C))).mapExactFunctor
        ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)) = x := by
      rw [← Ext.comp_mapExactFunctor]
      exact Ext.id_mapExactFunctor x
    have hunit : (indAdj.{w} C).unit.app N ≫
        ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).map (indProj N) =
        𝟙 N :=
      (indAdj.{w} C).right_triangle_components (proj C ⋙ N)
    rw [Function.comp_apply, id_eq, h1, Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, hfun]
    exact (congrArg (fun g : N ⟶ N ↦ (Ext.mk₀ g).comp x (zero_add n)) hunit).trans
      (Ext.mk₀_id_comp x)
  exact ((indAdj.{w} C).extEquiv.bijective.of_comp_iff' _).mp (hcomp ▸ Function.bijective_id)

/-- The first map of the Wang sequence: `single k x ↦ single k (γ x) - single (k + 1) x`, where
`γ = M(𝟙, 1)`. -/
noncomputable def wangSub (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (ind.{w} C).obj (incl C ⋙ M) ⟶ (ind.{w} C).obj (incl C ⋙ M) where
  app p := AddCommGrpCat.ofHom
    ((Finsupp.mapRange.addMonoidHom
        (M.map (Prod.mkHom (𝟙 p.fst) (Multiplicative.ofAdd 1) : p ⟶ p)).hom) -
      (Finsupp.mapDomain.addMonoidHom Nat.succ))
  naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
      let x' : M.obj (c, SingleObj.star _) := x
      let g₁ : (c, SingleObj.star (Multiplicative ℕ)) ⟶ (d, SingleObj.star _) :=
        Prod.mkHom f.fst (𝟙 _)
      let δq : (ℕ →₀ M.obj (d, SingleObj.star _)) →+ (ℕ →₀ M.obj (d, SingleObj.star _)) :=
        Finsupp.mapRange.addMonoidHom (M.map (shiftHom d 1)).hom -
          Finsupp.mapDomain.addMonoidHom Nat.succ
      let δp : (ℕ →₀ M.obj (c, SingleObj.star _)) →+ (ℕ →₀ M.obj (c, SingleObj.star _)) :=
        Finsupp.mapRange.addMonoidHom (M.map (shiftHom c 1)).hom -
          Finsupp.mapDomain.addMonoidHom Nat.succ
      have h : g₁ ≫ shiftHom d 1 = shiftHom c 1 ≫ g₁ := by
        ext
        · simp [g₁]
        · exact (mul_one (Multiplicative.ofAdd 1)).trans (one_mul _).symm
      have h1 : (M.map (shiftHom d 1)).hom ((M.map g₁).hom x') =
          (M.map g₁).hom ((M.map (shiftHom c 1)).hom x') :=
        (ConcreteCategory.congr_hom (M.map_comp g₁ _).symm x').trans
          (by rw [h]; exact ConcreteCategory.congr_hom (M.map_comp _ g₁) x')
      have hl : δq (Finsupp.mapDomain (· + Multiplicative.toAdd f.snd)
            (Finsupp.mapRange (M.map g₁).hom (map_zero _) (Finsupp.single k x'))) =
          Finsupp.single (k + Multiplicative.toAdd f.snd)
            ((M.map (shiftHom d 1)).hom ((M.map g₁).hom x')) -
          Finsupp.single (k + Multiplicative.toAdd f.snd + 1) ((M.map g₁).hom x') := by
        rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
        simp [δq, Finsupp.mapDomain_single]
      have hr : Finsupp.mapDomain (· + Multiplicative.toAdd f.snd)
          (Finsupp.mapRange (M.map g₁).hom (map_zero _) (δp (Finsupp.single k x'))) =
          Finsupp.single (k + Multiplicative.toAdd f.snd)
            ((M.map g₁).hom ((M.map (shiftHom c 1)).hom x')) -
          Finsupp.single (k + 1 + Multiplicative.toAdd f.snd) ((M.map g₁).hom x') := by
        have hδp : δp (Finsupp.single k x') =
            Finsupp.single k ((M.map (shiftHom c 1)).hom x') - Finsupp.single (k + 1) x' := by
          simp [δp, Finsupp.mapDomain_single]
        rw [hδp, Finsupp.mapRange_sub (_root_.map_sub (M.map g₁).hom), Finsupp.mapDomain_sub,
          Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.mapDomain_single,
          Finsupp.mapDomain_single]
      exact hl.trans <| (congrArg₂ (· - ·) (congrArg _ h1)
        (congrArg (Finsupp.single · _) (by omega))).trans hr.symm

/-- The second map of the Wang sequence: `single k x ↦ γᵏ x`. -/
noncomputable def wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (ind.{w} C).obj (incl C ⋙ M) ⟶ M :=
  (indAdj.{w} C).counit.app M

/-- The two maps of the Wang sequence compose to zero. -/
lemma wangSub_comp_wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    wangSub M ≫ wangPow M = 0 := NatTrans.ext <| funext fun ⟨c, ⟨⟩⟩ ↦ by
  let δ : (ℕ →₀ M.obj (c, SingleObj.star _)) →+ (ℕ →₀ M.obj (c, SingleObj.star _)) :=
    Finsupp.mapRange.addMonoidHom (M.map (shiftHom c 1)).hom -
      Finsupp.mapDomain.addMonoidHom Nat.succ
  let pow : (ℕ →₀ M.obj (c, SingleObj.star _)) →+ M.obj (c, SingleObj.star _) :=
    Finsupp.liftAddHom fun n : ℕ ↦ (M.map (shiftHom c n)).hom
  have hcomp : (wangSub M ≫ wangPow M).app (c, PUnit.unit) = AddCommGrpCat.ofHom (pow.comp δ) := rfl
  have hzero : (0 : (ind.{w} C).obj (incl C ⋙ M) ⟶ M).app (c, PUnit.unit) = AddCommGrpCat.ofHom 0 :=
    rfl
  rw [hcomp, hzero]
  refine AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ ?_
  have h : shiftHom c 1 ≫ shiftHom c k = shiftHom c (k + 1) := by
    ext
    · simp
    · exact (ofAdd_add k 1).symm
  have hmap : (M.map (shiftHom c k)).hom ((M.map (shiftHom c 1)).hom x) =
      (M.map (shiftHom c (k + 1))).hom x :=
    (ConcreteCategory.congr_hom (M.map_comp _ _).symm x).trans (by rw [h])
  have hδ : δ (Finsupp.single k x) =
      Finsupp.single k ((M.map (shiftHom c 1)).hom x) - Finsupp.single (k + 1) x := by
    simp [δ, Finsupp.mapDomain_single]
  have hl : pow (δ (Finsupp.single k x)) =
      (M.map (shiftHom c k)).hom ((M.map (shiftHom c 1)).hom x) -
        (M.map (shiftHom c (k + 1))).hom x := by
    rw [hδ, _root_.map_sub]
    exact congrArg₂ (· - ·) (Finsupp.liftAddHom_apply_single _ k _)
      (Finsupp.liftAddHom_apply_single _ (k + 1) _)
  exact hl.trans (sub_eq_zero.mpr hmap)

/-- The Wang short complex `ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M`. -/
noncomputable def wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk (wangSub M) (wangPow M) (wangSub_comp_wangPow M)

/-- Algebraic splitting identity for the Wang retraction at a single object:
`δ ∘ ret + single 0 ∘ pow = id` on `ℕ →₀ M(c, ∗)`. -/
lemma wangSplitting_id (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) :
    let γ := (M.map (shiftHom c 1)).hom
    let δ : (ℕ →₀ M.obj (c, SingleObj.star _)) →+ (ℕ →₀ M.obj (c, SingleObj.star _)) :=
      Finsupp.mapRange.addMonoidHom γ - Finsupp.mapDomain.addMonoidHom Nat.succ
    let ret : ℕ → M.obj (c, SingleObj.star _) →+ (ℕ →₀ M.obj (c, SingleObj.star _)) :=
      Nat.rec 0 fun k ih ↦ ih.comp γ - Finsupp.singleAddHom k
    let pow : (ℕ →₀ M.obj (c, SingleObj.star _)) →+ M.obj (c, SingleObj.star _) :=
      Finsupp.liftAddHom fun n : ℕ ↦ (M.map (shiftHom c n)).hom
    δ.comp (Finsupp.liftAddHom ret) + (Finsupp.singleAddHom 0).comp pow =
      AddMonoidHom.id (ℕ →₀ M.obj (c, SingleObj.star _)) := by
  intro γ δ ret pow
  refine Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    Finsupp.singleAddHom_apply, Finsupp.singleAddHom_apply]
  induction k generalizing x with
  | zero =>
    have h0 : δ (Finsupp.liftAddHom ret (Finsupp.single 0 x)) +
        Finsupp.single 0 (pow (Finsupp.single 0 x)) =
        Finsupp.single 0 ((M.map (shiftHom c 0)).hom x) := by
      rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
      simp [ret]
    have h2 : (M.map (shiftHom c 0)).hom x = x := by
      have hid : shiftHom c 0 = 𝟙 (c, SingleObj.star (Multiplicative ℕ)) := rfl
      rw [hid, M.map_id]; rfl
    exact h0.trans (congrArg (Finsupp.single 0) h2)
  | succ k ih =>
    have h : shiftHom c 1 ≫ shiftHom c k = shiftHom c (k + 1) := by
      ext
      · simp
      · exact (ofAdd_add k 1).symm
    have hstep : (M.map (shiftHom c (k + 1))).hom x = (M.map (shiftHom c k)).hom (γ x) :=
      ((ConcreteCategory.congr_hom (M.map_comp _ _) x).symm.trans (by rw [h])).symm
    have ih' : δ (ret k (γ x)) + Finsupp.single 0 ((M.map (shiftHom c k)).hom (γ x)) =
        Finsupp.single k (γ x) := by
      rw [← Finsupp.liftAddHom_apply_single ret k (γ x),
        ← Finsupp.liftAddHom_apply_single (fun n : ℕ ↦ (M.map (shiftHom c n)).hom) k (γ x)]
      exact ih (γ x)
    rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    have hδ : δ (Finsupp.single k x) = Finsupp.single k (γ x) - Finsupp.single (k + 1) x := by
      simp [δ, Finsupp.mapDomain_single]
    have hret : ret (k + 1) x = ret k (γ x) - Finsupp.single k x := rfl
    rw [hret, _root_.map_sub, hδ, hstep, sub_add_eq_add_sub, ih', sub_sub_cancel]

/-- For any `M : TimesBNat C ⥤ AddCommGrpCat`, the Wang sequence
`0 ⟶ ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M ⟶ 0` is short exact. -/
theorem shortExact_wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (wangComplex M).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun ⟨c, ⟨⟩⟩ ↦ ?_
  let p : TimesBNat C := (c, SingleObj.star _)
  let γ := (M.map (shiftHom c 1)).hom
  let δ : (ℕ →₀ M.obj p) →+ (ℕ →₀ M.obj p) :=
    Finsupp.mapRange.addMonoidHom γ - Finsupp.mapDomain.addMonoidHom Nat.succ
  let ret : ℕ → M.obj p →+ (ℕ →₀ M.obj p) :=
    Nat.rec 0 fun k ih ↦ ih.comp γ - Finsupp.singleAddHom k
  let pow : (ℕ →₀ M.obj p) →+ M.obj p :=
    Finsupp.liftAddHom fun n : ℕ ↦ (M.map (shiftHom c n)).hom
  let S : ShortComplex AddCommGrpCat.{w} := (wangComplex M).map ((evaluation _ _).obj p)
  let rHom : S.X₂ ⟶ S.X₁ := AddCommGrpCat.ofHom (Finsupp.liftAddHom ret)
  let sHom : S.X₃ ⟶ S.X₂ := AddCommGrpCat.ofHom (Finsupp.singleAddHom 0)
  have hsplit : ShortComplex.Splitting S :=
    { r := rHom
      s := sHom
      f_r := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
        let x' : M.obj p := x
        have hδ : δ (Finsupp.single k x') =
            Finsupp.single k (γ x') - Finsupp.single (k + 1) x' := by
          simp [δ, Finsupp.mapDomain_single]
        have h1 : Finsupp.liftAddHom ret (δ (Finsupp.single k x')) = Finsupp.single k x' := by
          rw [hδ, _root_.map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
          simp [ret]
        exact h1
      s_g := by
        have hsg : sHom ≫ S.g = AddCommGrpCat.ofHom (pow.comp (Finsupp.singleAddHom 0)) := rfl
        rw [hsg]
        refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_
        have h2 : (M.map (shiftHom c 0)).hom x = x := by
          have hid : shiftHom c 0 = 𝟙 p := rfl
          rw [hid, M.map_id]; rfl
        exact (Finsupp.liftAddHom_apply_single _ 0 x).trans h2
      id := by
        have hf : rHom ≫ S.f = AddCommGrpCat.ofHom (δ.comp (Finsupp.liftAddHom ret)) := rfl
        have hg : S.g ≫ sHom = AddCommGrpCat.ofHom ((Finsupp.singleAddHom 0).comp pow) := rfl
        have hid1 : 𝟙 S.X₂ = AddCommGrpCat.ofHom (AddMonoidHom.id (ℕ →₀ M.obj p)) := rfl
        have hsum : AddCommGrpCat.ofHom (δ.comp (Finsupp.liftAddHom ret)) +
            AddCommGrpCat.ofHom ((Finsupp.singleAddHom 0).comp pow) =
            AddCommGrpCat.ofHom (AddMonoidHom.id (ℕ →₀ M.obj p)) := by
          refine AddCommGrpCat.hom_ext ?_
          rw [AddCommGrpCat.hom_add, AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_ofHom,
            AddCommGrpCat.hom_ofHom]
          exact wangSplitting_id M c
        exact (congrArg₂ (· + ·) hf hg).trans (hsum.trans hid1.symm) }
  exact hsplit.shortExact

end TimesBNat

end CategoryTheory
