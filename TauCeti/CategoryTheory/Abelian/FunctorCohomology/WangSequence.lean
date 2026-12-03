/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# The Wang short exact sequence for functors on `C × Bℕ`

Write `Bℕ = SingleObj (Multiplicative ℕ)` and `TimesBNat C = C × Bℕ`. Together, the Wang short
exact sequence and the `Ext` bijection for `indProj` allow `Ext` on `C × Bℕ` to be computed from
`Ext` on `C` via the long exact `Ext` sequence, providing the input to the acyclicity criterion
for lines.

Restriction along `incl : C ⥤ TimesBNat C` admits an exact left adjoint `ind` sending `N` to
`(c, ∗) ↦ (ℕ →₀ N(c))` with `k ∈ ℕ` acting by translation (`indAdj`). For any
`N, F : C ⥤ AddCommGrpCat`, the counit `indProj N : ind N ⟶ proj ⋙ N` induces bijections
`Extⁿ(N, F) → Extⁿ(ind N, proj ⋙ F)` in every degree (`isExtComparisonBijective_indProj`).
For any `M : TimesBNat C ⥤ AddCommGrpCat`, the Wang sequence
`0 ⟶ ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M ⟶ 0` admits an explicit objectwise splitting
(`wangSplitting`) and is therefore short exact (`shortExact_wangComplex`).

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
`ℕ`. A functor on `TimesBNat C` is a functor on `C` together with a natural endomorphism of it. -/
abbrev TimesBNat (C : Type u) : Type u := C × SingleObj (Multiplicative ℕ)

namespace TimesBNat

variable (C : Type u) [Category.{v} C]

/-- The projection functor `C × Bℕ ⥤ C`. -/
abbrev proj : TimesBNat C ⥤ C := Prod.fst C (SingleObj (Multiplicative ℕ))

/-- The inclusion functor `C ⥤ C × Bℕ` sending `c` to `(c, ∗)` and `f` to `(f, 0)`. -/
abbrev incl : C ⥤ TimesBNat C := Prod.sectL C (SingleObj.star (Multiplicative ℕ))

/-- The endomorphism `(𝟙 c, k)` of `(c, ∗)` in `TimesBNat C`. -/
def shiftHom {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (c, SingleObj.star (Multiplicative ℕ)) ⟶ (c, SingleObj.star _) :=
  Prod.mkHom (𝟙 c) (Multiplicative.ofAdd k)

/-- Shifting by `0` is the identity morphism in `TimesBNat C`. -/
@[simp]
lemma shiftHom_zero {C : Type u} [Category.{v} C] (c : C) :
    shiftHom c 0 = 𝟙 (c, SingleObj.star (Multiplicative ℕ)) := by
  ext
  · rfl
  · exact ofAdd_zero

/-- Composing two shift endomorphisms adds their shifts. -/
@[reassoc]
lemma shiftHom_comp_shiftHom {C : Type u} [Category.{v} C] (c : C) (m n : ℕ) :
    shiftHom c m ≫ shiftHom c n = shiftHom c (m + n) := by
  ext
  · simp [shiftHom]
  · exact (ofAdd_add n m).symm.trans (congrArg Multiplicative.ofAdd (add_comm n m))

/-- Any morphism from `C` included into `TimesBNat C` commutes with `shiftHom`. -/
@[reassoc]
lemma incl_map_comp_shiftHom {c d : C} (f : c ⟶ d) (k : ℕ) :
    (incl C).map f ≫ shiftHom d k = shiftHom c k ≫ (incl C).map f := by
  ext
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact (mul_one (Multiplicative.ofAdd k)).trans (one_mul _).symm

/-- Decomposing `shiftHom p.fst k ≫ f` into `(incl C).map f.fst` followed by a shift. -/
@[reassoc]
lemma incl_map_comp_shiftHom_add {p q : TimesBNat C} (f : p ⟶ q) (k : ℕ) :
    (incl C).map f.fst ≫ shiftHom q.fst (k + Multiplicative.toAdd f.snd) =
      shiftHom p.fst k ≫ f := by
  ext
  · exact (Category.comp_id f.fst).trans (Category.id_comp f.fst).symm
  · exact (mul_one (Multiplicative.ofAdd (k + Multiplicative.toAdd f.snd))).trans <|
      (ofAdd_add k (Multiplicative.toAdd f.snd)).trans <|
        (congrArg (Multiplicative.ofAdd k * ·) (ofAdd_toAdd f.snd)).trans (mul_comm _ _)

/-- Applying `M.map (shiftHom c m)` then `M.map (shiftHom c n)` equals applying
`M.map (shiftHom c (m + n))`. -/
lemma map_shiftHom_comp {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (m n : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c n) (M.map (shiftHom c m) x) = M.map (shiftHom c (m + n)) x :=
  (ConcreteCategory.congr_hom (M.map_comp (shiftHom c m) (shiftHom c n)).symm x).trans <|
    by rw [shiftHom_comp_shiftHom]

/-- The induction functor `(C ⥤ AddCommGrpCat) ⥤ (TimesBNat C ⥤ AddCommGrpCat)` sending `N` to
`(c, ∗) ↦ (ℕ →₀ N(c))`, with `k ∈ ℕ` acting by translation `n ↦ n + k`. -/
-- Exposed so `((ind C).obj N).obj p` is definitionally `AddCommGrpCat.of (ℕ →₀ N.obj p.fst)`
-- for the `Finsupp.single` API lemmas below.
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
          have hmap : (N.map (f ≫ g).fst) x = (N.map g.fst) ((N.map f.fst) x) :=
            ConcreteCategory.congr_hom (N.map_comp f.fst g.fst) x
          simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
            Finsupp.singleAddHom_apply, Finsupp.mapRange.addMonoidHom_apply,
            Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]
          rw [hadd, add_assoc]
          exact congrArg (Finsupp.single _) hmap }
  map α :=
    { app p := AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom (α.app p.fst).hom)
      naturality p q f := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦
        AddMonoidHom.ext fun x ↦ by
          simp [Finsupp.mapDomain_single, NatTrans.naturality_apply] }
  map_id N := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp
  map_comp α β := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp

/-- On objects, `ind C` evaluates `N` at `p` to the finitely supported functions `ℕ →₀ N(p.fst)`. -/
lemma ind_obj_obj (N : C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    ((ind.{w} C).obj N).obj p = AddCommGrpCat.of (ℕ →₀ N.obj p.fst) :=
  rfl

/-- Two morphisms out of `((ind C).obj N).obj p` agree if they agree on all
`Finsupp.single k x`. -/
lemma ind_hom_ext {C : Type u} [Category.{v} C] {N : C ⥤ AddCommGrpCat.{w}} {p : TimesBNat C}
    {A : AddCommGrpCat.{w}} {f g : ((ind.{w} C).obj N).obj p ⟶ A}
    (h : ∀ k x, f (Finsupp.single k x) = g (Finsupp.single k x)) : f = g :=
  AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ h k x

/-- On morphisms, `(ind C).obj N` sends `single k x` to
`single (k + toAdd f.snd) (N.map f.fst x)`. -/
@[simp]
lemma ind_obj_map_single (N : C ⥤ AddCommGrpCat.{w}) {p q : TimesBNat C} (f : p ⟶ q)
    (k : ℕ) (x : N.obj p.fst) :
    ((ind.{w} C).obj N).map f (Finsupp.single k x) =
      Finsupp.single (k + Multiplicative.toAdd f.snd) (N.map f.fst x) := by
  exact (Finsupp.mapRange_single (hf := map_zero _) (f := (N.map f.fst).hom) (a := k) (b := x) ▸
    Finsupp.mapDomain_single : _)

/-- On natural transformations, `(ind C).map α` applies `α.app p.fst` pointwise via `mapRange`. -/
@[simp]
lemma ind_map_app_apply {N₁ N₂ : C ⥤ AddCommGrpCat.{w}} (α : N₁ ⟶ N₂) (p : TimesBNat C)
    (s : ℕ →₀ N₁.obj p.fst) :
    ((ind.{w} C).map α).app p s = Finsupp.mapRange (α.app p.fst) (map_zero _) s :=
  rfl

/-- On a single generator, `(ind C).map α` sends `single k x` to `single k (α.app p.fst x)`. -/
lemma ind_map_app_single {N₁ N₂ : C ⥤ AddCommGrpCat.{w}} (α : N₁ ⟶ N₂) (p : TimesBNat C)
    (k : ℕ) (x : N₁.obj p.fst) :
    ((ind.{w} C).map α).app p (Finsupp.single k x) = Finsupp.single k (α.app p.fst x) := by
  rw [ind_map_app_apply, Finsupp.mapRange_single]

/-- The universal-property equivalence `((ind C).obj N ⟶ M) ≃ (N ⟶ incl C ⋙ M)`. -/
-- Exposed so `indAdj` can unfold `indHomEquiv` for naturality and unit/counit lemmas.
@[expose] noncomputable def indHomEquiv
    (N : C ⥤ AddCommGrpCat.{w}) (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    ((ind.{w} C).obj N ⟶ M) ≃
      (N ⟶ ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).obj M) where
  toFun φ :=
    { app c := AddCommGrpCat.ofHom (Finsupp.singleAddHom 0) ≫ φ.app (c, SingleObj.star _)
      naturality c d f := ConcreteCategory.hom_ext _ _ fun x ↦ by
        have h : φ.app (d, SingleObj.star _)
            (((ind.{w} C).obj N).map (Prod.mkHom f (𝟙 _)) (Finsupp.single 0 x)) =
            M.map (Prod.mkHom f (𝟙 _)) (φ.app (c, SingleObj.star _) (Finsupp.single 0 x)) :=
          ConcreteCategory.congr_hom (φ.naturality ((incl C).map f)) (Finsupp.single 0 x)
        rw [ind_obj_map_single] at h
        simp only [SingleObj.id_as_one, toAdd_one, add_zero] at h
        exact h }
  invFun ψ :=
    { app p := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun k : ℕ ↦
        (ψ.app p.fst ≫ M.map (shiftHom p.fst k)).hom)
      naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ ind_hom_ext fun k x ↦ by
        have hnat : ψ.app d (N.map f.fst x) = M.map ((incl C).map f.fst) (ψ.app c x) :=
          ConcreteCategory.congr_hom (ψ.naturality f.fst) x
        have hshift : M.map (shiftHom d (k + Multiplicative.toAdd f.snd))
            (M.map ((incl C).map f.fst) (ψ.app c x)) =
            M.map f (M.map (shiftHom c k) (ψ.app c x)) :=
          (ConcreteCategory.congr_hom (M.map_comp ((incl C).map f.fst) _).symm (ψ.app c x)).trans <|
            by rw [incl_map_comp_shiftHom_add C f k]
               exact ConcreteCategory.congr_hom (M.map_comp (shiftHom c k) f) (ψ.app c x)
        have h1 : (Finsupp.liftAddHom fun n : ℕ ↦ (ψ.app d ≫ M.map (shiftHom d n)).hom)
            (((ind.{w} C).obj N).map f (Finsupp.single k x)) =
            M.map (shiftHom d (k + Multiplicative.toAdd f.snd)) (ψ.app d (N.map f.fst x)) :=
          (congrArg (Finsupp.liftAddHom _) (ind_obj_map_single C N f k x)).trans
            (Finsupp.liftAddHom_apply_single _ _ _)
        exact h1.trans <| (congrArg (M.map _) hnat).trans <| hshift.trans <|
          congrArg (M.map f)
            (Finsupp.liftAddHom_apply_single (fun n ↦ (ψ.app c ≫ M.map (shiftHom c n)).hom)
              k x).symm }
  left_inv φ := NatTrans.ext <| funext fun ⟨c, ⟨⟩⟩ ↦ ind_hom_ext fun k x ↦ by
    have h : φ.app (c, SingleObj.star _)
        (((ind.{w} C).obj N).map (shiftHom c k) (Finsupp.single 0 x)) =
        M.map (shiftHom c k) (φ.app (c, SingleObj.star _) (Finsupp.single 0 x)) :=
      ConcreteCategory.congr_hom (φ.naturality (shiftHom c k)) (Finsupp.single 0 x)
    rw [ind_obj_map_single] at h
    simp only [shiftHom, toAdd_ofAdd, zero_add, N.map_id, AddCommGrpCat.id_apply] at h
    exact (Finsupp.liftAddHom_apply_single _ k x).trans h.symm
  right_inv ψ := NatTrans.ext <| funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    (Finsupp.liftAddHom_apply_single _ 0 x).trans <| by
      have hid : M.map (shiftHom c 0) (ψ.app c x) = ψ.app c x := by
        rw [shiftHom_zero, M.map_id]
        rfl
      exact hid

/-- Induction `ind C` is left adjoint to restriction along `incl C`. -/
noncomputable def indAdj :
    ind.{w} C ⊣ (whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := indHomEquiv.{w} C
      homEquiv_naturality_left_symm := fun {_ _ Y} α ψ ↦ NatTrans.ext <| funext fun p ↦
        ind_hom_ext fun k x ↦ by
          let g : ℕ → _ →+ _ := fun n ↦ (ψ.app p.fst ≫ Y.map (shiftHom p.fst n)).hom
          exact (Finsupp.liftAddHom_apply_single _ k x).trans <|
            (Finsupp.liftAddHom_apply_single g k (α.app p.fst x)).symm.trans <|
              congrArg (Finsupp.liftAddHom g) (ind_map_app_single C α p k x).symm
      homEquiv_naturality_right _ _ := NatTrans.ext <| funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

/-- The unit of `indAdj` sends `x` to `single 0 x`. -/
lemma indAdj_unit_app_app (N : C ⥤ AddCommGrpCat.{w}) (c : C) (x : N.obj c) :
    ((indAdj.{w} C).unit.app N).app c x = Finsupp.single 0 x := by
  -- Unfolds `Adjunction.mkOfHomEquiv`'s unit `homEquiv (𝟙 _)`.
  rfl

/-- The counit of `indAdj` sends `single k x` to `M.map (shiftHom p.fst k) x`. -/
lemma indAdj_counit_app_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    ((indAdj.{w} C).counit.app M).app p (Finsupp.single k x) = M.map (shiftHom p.fst k) x := by
  -- Unfolds `Adjunction.mkOfHomEquiv`'s counit `(homEquiv).symm (𝟙 _)`.
  dsimp [indAdj]
  exact Finsupp.liftAddHom_apply_single (fun n : ℕ ↦ (M.map (shiftHom p.fst n)).hom) k x

instance : (ind.{w} C).IsLeftAdjoint := (indAdj.{w} C).isLeftAdjoint

instance : (ind.{w} C).Additive := (indAdj.{w} C).left_adjoint_additive

instance : (ind.{w} C).PreservesMonomorphisms where
  preserves f _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro p
    rw [AddCommGrpCat.mono_iff_injective]
    have h : Function.Injective (f.app p.fst) :=
      (AddCommGrpCat.mono_iff_injective _).mp inferInstance
    exact Finsupp.mapRange_injective (f.app p.fst) (map_zero _) h

instance : PreservesFiniteLimits (ind.{w} C) :=
  (ind.{w} C).preservesFiniteLimits_of_preservesMonomorphisms

variable {C}

/-- The projection `ind N ⟶ proj ⋙ N` sending `single k x ↦ x`. -/
noncomputable def indProj (N : C ⥤ AddCommGrpCat.{w}) : (ind.{w} C).obj N ⟶ proj C ⋙ N :=
  (indAdj.{w} C).counit.app (proj C ⋙ N)

/-- On a single generator, `indProj N` sends `single k x` to `x`. -/
lemma indProj_app_single (N : C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : N.obj p.fst) :
    (indProj N).app p (Finsupp.single k x) = x :=
  (indAdj_counit_app_app_single C (proj C ⋙ N) p k x).trans <| by simp [shiftHom]

/-- For any `N, F : C ⥤ AddCommGrpCat`, the projection `ind N ⟶ proj ⋙ N` induces bijections
`Extⁿ(N, F) → Extⁿ(ind N, proj ⋙ F)` in every degree. -/
theorem isExtComparisonBijective_indProj
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) := by
  intro n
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
    ((Finsupp.mapRange.addMonoidHom (M.map (shiftHom p.fst 1)).hom) -
      (Finsupp.mapDomain.addMonoidHom Nat.succ))
  naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ ind_hom_ext fun k x ↦ by
    let x' : M.obj (c, SingleObj.star _) := x
    let y : M.obj (d, SingleObj.star _) := M.map ((incl C).map f.fst) x'
    let y' : M.obj (d, SingleObj.star _) := M.map ((incl C).map f.fst) (M.map (shiftHom c 1) x')
    let δc : (ℕ →₀ M.obj (c, SingleObj.star _)) →+ (ℕ →₀ M.obj (c, SingleObj.star _)) :=
      Finsupp.mapRange.addMonoidHom (M.map (shiftHom c 1)).hom -
        Finsupp.mapDomain.addMonoidHom Nat.succ
    let δd : (ℕ →₀ M.obj (d, SingleObj.star _)) →+ (ℕ →₀ M.obj (d, SingleObj.star _)) :=
      Finsupp.mapRange.addMonoidHom (M.map (shiftHom d 1)).hom -
        Finsupp.mapDomain.addMonoidHom Nat.succ
    have hcomm : M.map (shiftHom d 1) y = y' :=
      (ConcreteCategory.congr_hom (M.map_comp ((incl C).map f.fst) (shiftHom d 1)).symm x').trans <|
        (ConcreteCategory.congr_hom (congrArg M.map (incl_map_comp_shiftHom C f.fst 1)) x').trans
          (ConcreteCategory.congr_hom (M.map_comp (shiftHom c 1) ((incl C).map f.fst)) x')
    have hl : δd (((ind.{w} C).obj (incl C ⋙ M)).map f (Finsupp.single k x')) =
        Finsupp.single (k + Multiplicative.toAdd f.snd) (M.map (shiftHom d 1) y) -
        Finsupp.single (k + Multiplicative.toAdd f.snd + 1) y := by
      rw [ind_obj_map_single]
      exact congrArg₂ (· - ·)
        (Finsupp.mapRange_single (hf := map_zero _) (f := (M.map (shiftHom d 1)).hom)
          (a := k + Multiplicative.toAdd f.snd) (b := y))
        Finsupp.mapDomain_single
    have hr : ((ind.{w} C).obj (incl C ⋙ M)).map f (δc (Finsupp.single k x')) =
        Finsupp.single (k + Multiplicative.toAdd f.snd) y' -
        Finsupp.single (k + 1 + Multiplicative.toAdd f.snd) y := by
      have h0 : δc (Finsupp.single k x') =
          Finsupp.single k (M.map (shiftHom c 1) x') - Finsupp.single (k + 1) x' := by
        simp [δc, Finsupp.mapDomain_single]
      rw [h0]
      refine (_root_.map_sub (((ind.{w} C).obj (incl C ⋙ M)).map f).hom _ _).trans ?_
      exact congrArg₂ (· - ·) (ind_obj_map_single C (incl C ⋙ M) f k _)
        (ind_obj_map_single C (incl C ⋙ M) f (k + 1) x')
    have hm : Finsupp.single (k + Multiplicative.toAdd f.snd) (M.map (shiftHom d 1) y) -
        Finsupp.single (k + Multiplicative.toAdd f.snd + 1) y =
        Finsupp.single (k + Multiplicative.toAdd f.snd) y' -
        Finsupp.single (k + 1 + Multiplicative.toAdd f.snd) y := by
      rw [hcomm, Nat.add_right_comm]
    exact hl.trans (hm.trans hr.symm)

/-- On a single generator, `wangSub M` sends `single k x` to
`single k (M.map (shiftHom p.fst 1) x) - single (k + 1) x`. -/
@[simp]
lemma wangSub_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSub M).app p (Finsupp.single k x) =
      Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x := by
  exact congrArg₂ (· - ·)
    (Finsupp.mapRange_single (hf := map_zero _) (f := (M.map (shiftHom p.fst 1)).hom) (a := k)
      (b := x))
    Finsupp.mapDomain_single

/-- The second map of the Wang sequence: `single k x ↦ γᵏ x`. -/
noncomputable def wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (ind.{w} C).obj (incl C ⋙ M) ⟶ M :=
  (indAdj.{w} C).counit.app M

/-- On a single generator, `wangPow M` sends `single k x` to `M.map (shiftHom p.fst k) x`. -/
@[simp]
lemma wangPow_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangPow M).app p (Finsupp.single k x) = M.map (shiftHom p.fst k) x :=
  indAdj_counit_app_app_single C M p k x

/-- The two maps of the Wang sequence compose to zero. -/
lemma wangSub_comp_wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    wangSub M ≫ wangPow M = 0 :=
  NatTrans.ext <| funext fun p ↦ ind_hom_ext fun k x ↦ by
    let x' : M.obj (p.fst, SingleObj.star _) := x
    have h : M.map (shiftHom p.fst k) (M.map (shiftHom p.fst 1) x') =
        M.map (shiftHom p.fst (k + 1)) x' :=
      (map_shiftHom_comp M p.fst 1 k x').trans (by rw [add_comm])
    have h1 : (wangPow M).app p ((wangSub M).app p (Finsupp.single k x')) = 0 := by
      rw [wangSub_app_single]
      refine (_root_.map_sub ((wangPow M).app p).hom _ _).trans ?_
      exact (congrArg₂ (· - ·) (wangPow_app_single M p k _)
        (wangPow_app_single M p (k + 1) x')).trans (sub_eq_zero.mpr h)
    exact h1

/-- The Wang short complex `ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M`. -/
-- Exposed so `(wangComplex M).Xᵢ` are defeq to `ind (incl ⋙ M)` and `M` for `@[simps]`.
@[expose, simps]
noncomputable def wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk (wangSub M) (wangPow M) (wangSub_comp_wangPow M)

/-- The objectwise retraction on `ℕ →₀ M(p)` splitting the Wang sequence at `p`, defined
recursively by `single 0 x ↦ 0` and `single (k + 1) x ↦ ret (single k (γ x)) - single k x`. -/
noncomputable def wangRet (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    AddCommGrpCat.of (ℕ →₀ M.obj (p.fst, SingleObj.star _)) ⟶
      AddCommGrpCat.of (ℕ →₀ M.obj (p.fst, SingleObj.star _)) :=
  AddCommGrpCat.ofHom <| Finsupp.liftAddHom <|
    Nat.rec 0 fun k ih ↦ ih.comp (M.map (shiftHom p.fst 1)).hom - Finsupp.singleAddHom k

/-- `wangRet` vanishes on degree-0 generators. -/
@[simp]
lemma wangRet_single_zero (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj (p.fst, SingleObj.star _)) :
    wangRet M p (Finsupp.single 0 x) = 0 :=
  Finsupp.liftAddHom_apply_single _ 0 x

/-- Recursion formula for `wangRet` on `single (k + 1) x`. -/
@[simp]
lemma wangRet_single_succ (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    wangRet M p (Finsupp.single (k + 1) x) =
      wangRet M p (Finsupp.single k (M.map (shiftHom p.fst 1) x)) - Finsupp.single k x :=
  (Finsupp.liftAddHom_apply_single _ (k + 1) x).trans <|
    congrArg (· - Finsupp.single k x) (Finsupp.liftAddHom_apply_single _ k _).symm

/-- The explicit objectwise splitting of `wangComplex M` at `p`, with retraction `wangRet M p`
and section `x ↦ single 0 x`. -/
noncomputable def wangSplitting (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    ShortComplex.Splitting ((wangComplex M).map ((evaluation _ _).obj p)) where
  r := wangRet M p
  s := AddCommGrpCat.ofHom (Finsupp.singleAddHom 0)
  f_r := ind_hom_ext fun k x ↦ by
    let x' : M.obj (p.fst, SingleObj.star _) := x
    have h : wangRet M p ((wangSub M).app p (Finsupp.single k x')) = Finsupp.single k x' := by
      rw [wangSub_app_single, _root_.map_sub, wangRet_single_succ, sub_sub_cancel]
    exact h
  s_g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let x' : M.obj (p.fst, SingleObj.star _) := x
    have h : (wangPow M).app p (Finsupp.single 0 x') = x' := by
      rw [wangPow_app_single, shiftHom_zero, M.map_id, AddCommGrpCat.id_apply]
    exact h
  id := ind_hom_ext fun k x ↦ by
    let subHom : (ℕ →₀ M.obj (p.fst, SingleObj.star _)) →+
        (ℕ →₀ M.obj (p.fst, SingleObj.star _)) := ((wangSub M).app p).hom
    let powHom : (ℕ →₀ M.obj (p.fst, SingleObj.star _)) →+
        M.obj (p.fst, SingleObj.star _) := ((wangPow M).app p).hom
    suffices ∀ n (x' : M.obj (p.fst, SingleObj.star _)),
        subHom (wangRet M p (Finsupp.single n x')) +
          Finsupp.single (0 : ℕ) (powHom (Finsupp.single n x')) =
        Finsupp.single n x' from this k x
    intro n x'
    induction n generalizing x' with
    | zero =>
      rw [wangRet_single_zero, _root_.map_zero, zero_add]
      exact congrArg (Finsupp.single 0) <|
        (wangPow_app_single M p 0 x').trans <| by rw [shiftHom_zero, M.map_id]; rfl
    | succ n ih =>
      have hstep : M.map (shiftHom p.fst (n + 1)) x' =
          M.map (shiftHom p.fst n) (M.map (shiftHom p.fst 1) x') :=
        ((map_shiftHom_comp M p.fst 1 n x').trans (by rw [add_comm])).symm
      rw [wangRet_single_succ, _root_.map_sub]
      have hsub : subHom (Finsupp.single n x') =
          Finsupp.single n (M.map (shiftHom p.fst 1) x') - Finsupp.single (n + 1) x' :=
        wangSub_app_single M p n x'
      have hpow : powHom (Finsupp.single (n + 1) x') =
          powHom (Finsupp.single n (M.map (shiftHom p.fst 1) x')) :=
        (wangPow_app_single M p (n + 1) x').trans <|
          hstep.trans (wangPow_app_single M p n _).symm
      rw [hsub, hpow, sub_add_eq_add_sub, ih (M.map (shiftHom p.fst 1) x'), sub_sub_cancel]

/-- For any `M : TimesBNat C ⥤ AddCommGrpCat`, the Wang sequence
`0 ⟶ ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M ⟶ 0` is short exact. -/
theorem shortExact_wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (wangComplex M).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun p ↦ (wangSplitting M p).shortExact

end TimesBNat

end CategoryTheory
