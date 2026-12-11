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
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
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

/-- Restricting along `incl C` after projecting along `proj C` is the identity functor on `C`. -/
@[simp]
lemma incl_comp_proj : incl C ⋙ proj C = 𝟭 C :=
  rfl

/-- The endomorphism `(𝟙 c, k)` of `(c, ∗)` in `TimesBNat C`. -/
def shiftHom {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (c, SingleObj.star (Multiplicative ℕ)) ⟶ (c, SingleObj.star _) :=
  Prod.mkHom (𝟙 c) (Multiplicative.ofAdd k)

/-- The first component of `shiftHom c k` is `𝟙 c`. -/
@[simp]
lemma shiftHom_fst {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (shiftHom c k).fst = 𝟙 c := by
  rfl

/-- The second component of `shiftHom c k` is `Multiplicative.ofAdd k`. -/
@[simp]
lemma shiftHom_snd {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (shiftHom c k).snd = Multiplicative.ofAdd k := by
  rfl

/-- `φ.prod (𝟭 _)` sends `shiftHom c k` to `shiftHom (φ.obj c) k`. -/
@[simp]
theorem prod_map_shiftHom {C : Type u} [Category.{v} C] {C' : Type*} [Category* C']
    (φ : C' ⥤ C) (c : C') (k : ℕ) :
    (φ.prod (𝟭 (SingleObj (Multiplicative ℕ)))).map (shiftHom c k) = shiftHom (φ.obj c) k := by
  apply Prod.hom_ext
  · simp [shiftHom_fst]
  · simp [shiftHom_snd]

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
  · simp only [shiftHom, prod_comp, SingleObj.comp_as_mul, ofAdd_add]
    exact mul_comm (Multiplicative.ofAdd n) (Multiplicative.ofAdd m)

/-- Any morphism from `C` included into `TimesBNat C` commutes with `shiftHom`. -/
@[reassoc]
lemma incl_map_comp_shiftHom {c d : C} (f : c ⟶ d) (k : ℕ) :
    (incl C).map f ≫ shiftHom d k = shiftHom c k ≫ (incl C).map f := by
  dsimp [incl, Prod.sectL]
  ext
  · simp [shiftHom]
  · simp [shiftHom, SingleObj.comp_as_mul, SingleObj.id_as_one]

/-- Decomposing `shiftHom p.fst k ≫ f` into `(incl C).map f.fst` followed by a shift. -/
@[reassoc]
lemma incl_map_comp_shiftHom_add {p q : TimesBNat C} (f : p ⟶ q) (k : ℕ) :
    (incl C).map f.fst ≫ shiftHom q.fst (k + Multiplicative.toAdd f.snd) =
      shiftHom p.fst k ≫ f := by
  dsimp [incl, Prod.sectL]
  ext
  · simp [shiftHom]
  · simp only [shiftHom, SingleObj.comp_as_mul, SingleObj.id_as_one, mul_one,
      ofAdd_add, ofAdd_toAdd]
    exact mul_comm (Multiplicative.ofAdd k) f.snd

/-- Applying `M.map (shiftHom c 0)` is the identity. -/
lemma map_shiftHom_zero_apply {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c 0) x = x := by
  rw [shiftHom_zero, M.map_id, AddCommGrpCat.id_apply]

/-- Applying `M.map (shiftHom c m)` then `M.map (shiftHom c n)` equals applying
`M.map (shiftHom c (m + n))`. -/
lemma map_shiftHom_comp {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (m n : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c n) (M.map (shiftHom c m) x) = M.map (shiftHom c (m + n)) x :=
  (ConcreteCategory.congr_hom (M.map_comp (shiftHom c m) (shiftHom c n)).symm x).trans <|
    by rw [shiftHom_comp_shiftHom]

/-- Shifting by `k + 1` applies the unit shift `shiftHom c 1` followed by `shiftHom c k`. -/
lemma map_shiftHom_succ {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (k : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c (k + 1)) x = M.map (shiftHom c k) (M.map (shiftHom c 1) x) := by
  rw [map_shiftHom_comp, add_comm]

/-- Applying `M.map (shiftHom d k)` commutes with `M.map ((incl C).map f)`. -/
lemma map_incl_map_shiftHom_apply {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) {c d : C} (f : c ⟶ d) (k : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom d k) (M.map ((incl C).map f) x) =
      M.map ((incl C).map f) (M.map (shiftHom c k) x) :=
  (ConcreteCategory.congr_hom (M.map_comp ((incl C).map f) (shiftHom d k)).symm x).trans <|
    (ConcreteCategory.congr_hom (congrArg M.map (incl_map_comp_shiftHom C f k)) x).trans <|
      ConcreteCategory.congr_hom (M.map_comp (shiftHom c k) ((incl C).map f)) x

/-- Applying `M.map ((incl C).map f.fst)` followed by `M.map (shiftHom q.fst (k + toAdd f.snd))`
equals applying `M.map (shiftHom p.fst k)` followed by `M.map f`. -/
lemma map_shiftHom_add_apply {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) {p q : TimesBNat C} (f : p ⟶ q) (k : ℕ)
    (x : M.obj (p.fst, SingleObj.star _)) :
    M.map (shiftHom q.fst (k + Multiplicative.toAdd f.snd)) (M.map ((incl C).map f.fst) x) =
      M.map f (M.map (shiftHom p.fst k) x) :=
  (ConcreteCategory.congr_hom
    (M.map_comp ((incl C).map f.fst) (shiftHom q.fst (k + Multiplicative.toAdd f.snd))).symm
    x).trans <|
    (ConcreteCategory.congr_hom (congrArg M.map (incl_map_comp_shiftHom_add C f k)) x).trans <|
      ConcreteCategory.congr_hom (M.map_comp (shiftHom p.fst k) f) x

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
  exact (AddCommGrpCat.ofHom_apply _ (Finsupp.single k x)).trans <| by
    simp [Finsupp.mapDomain_single]

/-- On `shiftHom c k`, `(ind C).obj N` shifts a degree-`0` generator to degree `k`. -/
@[simp]
lemma ind_obj_map_shiftHom_single (N : C ⥤ AddCommGrpCat.{w}) (c : C) (k : ℕ) (x : N.obj c) :
    ((ind.{w} C).obj N).map (shiftHom c k) (Finsupp.single 0 x) = Finsupp.single k x := by
  rw [ind_obj_map_single]
  simp [shiftHom_fst, shiftHom_snd]
  rfl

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
noncomputable def indHomEquiv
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
      naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ by
        dsimp [ind, incl, Prod.sectL]
        refine AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ ?_
        have hnat := ConcreteCategory.congr_hom (ψ.naturality f.fst) x
        dsimp [incl, Prod.sectL] at hnat
        simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
          Finsupp.singleAddHom_apply, Finsupp.mapRange.addMonoidHom_apply,
          Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single,
          Finsupp.liftAddHom_apply_single]
        exact (congrArg (M.map _) hnat).trans (map_shiftHom_add_apply M f k (ψ.app c x)) }
  left_inv φ := NatTrans.ext <| funext fun ⟨c, ⟨⟩⟩ ↦ ind_hom_ext fun k x ↦ by
    have h : φ.app (c, SingleObj.star _)
        (((ind.{w} C).obj N).map (shiftHom c k) (Finsupp.single 0 x)) =
        M.map (shiftHom c k) (φ.app (c, SingleObj.star _) (Finsupp.single 0 x)) :=
      ConcreteCategory.congr_hom (φ.naturality (shiftHom c k)) (Finsupp.single 0 x)
    rw [ind_obj_map_single] at h
    simp only [shiftHom_fst, shiftHom_snd, toAdd_ofAdd, zero_add, N.map_id,
      AddCommGrpCat.id_apply] at h
    exact (Finsupp.liftAddHom_apply_single _ k x).trans h.symm
  right_inv ψ := NatTrans.ext <| funext fun c ↦ by
    dsimp [ind, incl, Prod.sectL]
    refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
      Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single]
    exact map_shiftHom_zero_apply M c (ψ.app c x)

/-- Evaluating `indHomEquiv` on a morphism `φ` restricts along `x ↦ single 0 x`. -/
lemma indHomEquiv_apply_app {C : Type u} [Category.{v} C]
    {N : C ⥤ AddCommGrpCat.{w}} {M : TimesBNat C ⥤ AddCommGrpCat.{w}}
    (φ : (ind.{w} C).obj N ⟶ M) (c : C) (x : N.obj c) :
    (indHomEquiv C N M φ).app c x = φ.app (c, SingleObj.star _) (Finsupp.single 0 x) := by
  rfl

/-- Evaluating `(indHomEquiv C N M).symm ψ` on a single generator `single k x`. -/
lemma indHomEquiv_symm_apply_app_single {C : Type u} [Category.{v} C]
    {N : C ⥤ AddCommGrpCat.{w}} {M : TimesBNat C ⥤ AddCommGrpCat.{w}}
    (ψ : N ⟶ ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).obj M)
    (p : TimesBNat C) (k : ℕ) (x : N.obj p.fst) :
    ((indHomEquiv C N M).symm ψ).app p (Finsupp.single k x) =
      M.map (shiftHom p.fst k) (ψ.app p.fst x) :=
  Finsupp.liftAddHom_apply_single (fun n : ℕ ↦ (ψ.app p.fst ≫ M.map (shiftHom p.fst n)).hom) k x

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

/-- The hom-set equivalence of `indAdj C` is `indHomEquiv C`. -/
@[simp]
lemma indAdj_homEquiv (N : C ⥤ AddCommGrpCat.{w}) (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (indAdj.{w} C).homEquiv N M = indHomEquiv.{w} C N M :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) N) M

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
  (indAdj_counit_app_app_single C (proj C ⋙ N) p k x).trans <| by simp

/-- For any `N, F : C ⥤ AddCommGrpCat`, the projection `ind N ⟶ proj ⋙ N` induces bijections
`Extⁿ(N, F) → Extⁿ(ind N, proj ⋙ F)` in every degree. -/
theorem isExtComparisonBijective_indProj
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) := by
  rw [isExtComparisonBijective_iff]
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
      -- Since `incl C ⋙ proj C = 𝟭 C` definitionally (`incl_comp_proj`), whiskering along
      -- `proj C` followed by `incl C` is definitionally `𝟭 (C ⥤ AddCommGrpCat.{w})`.
      exact Ext.id_mapExactFunctor x
    have hunit : (indAdj.{w} C).unit.app N ≫
        ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).map (indProj N) =
        𝟙 N :=
      -- Since `incl C ⋙ proj C = 𝟭 C` definitionally (`incl_comp_proj`),
      -- `incl C ⋙ proj C ⋙ N` is definitionally `N`.
      (indAdj.{w} C).right_triangle_components (proj C ⋙ N)
    rw [Function.comp_apply, id_eq, h1, Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, hfun]
    exact (congrArg (fun g : N ⟶ N ↦ (Ext.mk₀ g).comp x (zero_add n)) hunit).trans
      (Ext.mk₀_id_comp x)
  exact ((indAdj.{w} C).extEquiv.bijective.of_comp_iff' _).mp (hcomp ▸ Function.bijective_id)

/-- The objectwise homomorphism `single k x ↦ single k (γ x) - single (k + 1) x` underlying
`wangSub`. -/
private noncomputable def wangSubHom (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    (ℕ →₀ M.obj (p.fst, SingleObj.star _)) →+ (ℕ →₀ M.obj (p.fst, SingleObj.star _)) :=
  Finsupp.mapRange.addMonoidHom (M.map (shiftHom p.fst 1)).hom -
    Finsupp.mapDomain.addMonoidHom Nat.succ

private lemma wangSubHom_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    wangSubHom M p (Finsupp.single k x) =
      Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x := by
  simp [wangSubHom, Finsupp.mapDomain_single]

/-- The first map of the Wang sequence: `single k x ↦ single k (γ x) - single (k + 1) x`, where
`γ = M(𝟙, 1)`. -/
noncomputable def wangSub (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (ind.{w} C).obj (incl C ⋙ M) ⟶ (ind.{w} C).obj (incl C ⋙ M) where
  app p := AddCommGrpCat.ofHom (wangSubHom M p)
  naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ ind_hom_ext fun k (x : M.obj (c, SingleObj.star _)) ↦ by
    have hl : wangSubHom M (d, SingleObj.star _)
        (((ind.{w} C).obj (incl C ⋙ M)).map f (Finsupp.single k x)) =
        Finsupp.single (k + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) (M.map (shiftHom c 1) x)) -
        Finsupp.single (k + 1 + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) x) :=
      (congrArg (wangSubHom M (d, SingleObj.star _))
        (ind_obj_map_single C (incl C ⋙ M) f k x)).trans <|
        (wangSubHom_single M (d, SingleObj.star _) _ _).trans <| by
          have hmap : ((incl C ⋙ M).map f.fst) x = M.map ((incl C).map f.fst) x := rfl
          rw [hmap, map_incl_map_shiftHom_apply, Nat.add_right_comm]
          -- Reduces `(c, PUnit.unit).1` to `c`.
          rfl
    have hr : ((ind.{w} C).obj (incl C ⋙ M)).map f
        (wangSubHom M (c, SingleObj.star _) (Finsupp.single k x)) =
        Finsupp.single (k + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) (M.map (shiftHom c 1) x)) -
        Finsupp.single (k + 1 + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) x) :=
      (congrArg (((ind.{w} C).obj (incl C ⋙ M)).map f)
        (wangSubHom_single M (c, SingleObj.star _) k x)).trans <|
        (_root_.map_sub (((ind.{w} C).obj (incl C ⋙ M)).map f).hom _ _).trans <|
          congrArg₂ (· - ·) (ind_obj_map_single C (incl C ⋙ M) f k _)
            (ind_obj_map_single C (incl C ⋙ M) f (k + 1) x)
    exact hl.trans hr.symm

/-- On a single generator, `wangSub M` sends `single k x` to
`single k (M.map (shiftHom p.fst 1) x) - single (k + 1) x`. -/
@[simp]
lemma wangSub_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSub M).app p (Finsupp.single k x) =
      Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x :=
  wangSubHom_single M p k x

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
@[reassoc (attr := simp)]
lemma wangSub_comp_wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    wangSub M ≫ wangPow M = 0 :=
  NatTrans.ext <| funext fun p ↦ ind_hom_ext fun k (x : M.obj (p.fst, SingleObj.star _)) ↦
    calc ((wangSub M ≫ wangPow M).app p) (Finsupp.single k x)
      _ = (wangPow M).app p ((wangSub M).app p (Finsupp.single k x)) := rfl
      _ = (wangPow M).app p
            (Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x) :=
          congrArg _ (wangSub_app_single M p k x)
      _ = 0 := (_root_.map_sub ((wangPow M).app p).hom _ _).trans <| sub_eq_zero.mpr <|
          (wangPow_app_single M p k _).trans <|
            (map_shiftHom_succ M p.fst k x).symm.trans (wangPow_app_single M p (k + 1) x).symm

/-- The Wang short complex `ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M`. -/
noncomputable abbrev wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk (wangSub M) (wangPow M) (wangSub_comp_wangPow M)

/-- The objectwise retraction on `ℕ →₀ M(p)` splitting the Wang sequence at `p`, defined
recursively by `single 0 x ↦ 0` and `single (k + 1) x ↦ ret (single k (γ x)) - single k x`. -/
private noncomputable def wangRet (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    AddCommGrpCat.of (ℕ →₀ M.obj (p.fst, SingleObj.star _)) ⟶
      AddCommGrpCat.of (ℕ →₀ M.obj (p.fst, SingleObj.star _)) :=
  AddCommGrpCat.ofHom <| Finsupp.liftAddHom <|
    Nat.rec 0 fun k ih ↦ ih.comp (M.map (shiftHom p.fst 1)).hom - Finsupp.singleAddHom k

/-- `wangRet` vanishes on degree-0 generators. -/
@[simp]
private lemma wangRet_single_zero (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj (p.fst, SingleObj.star _)) :
    wangRet M p (Finsupp.single 0 x) = 0 :=
  Finsupp.liftAddHom_apply_single _ 0 x

/-- Recursion formula for `wangRet` on `single (k + 1) x`. -/
@[simp]
private lemma wangRet_single_succ (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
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
  f_r := ind_hom_ext fun k (x : M.obj (p.fst, SingleObj.star _)) ↦
    calc (((wangComplex M).map ((evaluation _ _).obj p)).f ≫ wangRet M p)
          (Finsupp.single k x)
      _ = wangRet M p ((wangSub M).app p (Finsupp.single k x)) := rfl
      _ = wangRet M p
            (Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x) :=
          congrArg _ (wangSub_app_single M p k x)
      _ = Finsupp.single k x := by rw [_root_.map_sub, wangRet_single_succ, sub_sub_cancel]
  s_g := ConcreteCategory.hom_ext _ _ fun x ↦
    (wangPow_app_single M p 0 x).trans (map_shiftHom_zero_apply M p.fst x)
  id := ind_hom_ext fun k x ↦ by
    suffices ∀ n (y : M.obj (p.fst, SingleObj.star _)),
        wangSubHom M p (wangRet M p (Finsupp.single n y)) +
          Finsupp.single (0 : ℕ) (M.map (shiftHom p.fst n) y) =
        Finsupp.single n y from
      (congrArg (wangSubHom M p (wangRet M p (Finsupp.single k x)) + ·)
        (congrArg (Finsupp.single 0) (wangPow_app_single M p k x))).trans (this k x)
    intro n y
    induction n generalizing y with
    | zero =>
      rw [wangRet_single_zero, _root_.map_zero, zero_add, map_shiftHom_zero_apply]
    | succ n ih =>
      rw [wangRet_single_succ, _root_.map_sub, wangSubHom_single, map_shiftHom_succ M p.fst n y,
        sub_add_eq_add_sub, ih (M.map (shiftHom p.fst 1) y), sub_sub_cancel]

/-- The section of `wangSplitting M p` sends `x` to `single 0 x`. -/
lemma wangSplitting_s_apply (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj p) :
    (wangSplitting M p).s x = Finsupp.single 0 x := by
  rfl

/-- The retraction of `wangSplitting M p` vanishes on degree-0 generators. -/
lemma wangSplitting_r_single_zero (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSplitting M p).r (Finsupp.single 0 x) = 0 :=
  wangRet_single_zero M p x

/-- Recursion formula for the retraction of `wangSplitting M p` on `single (k + 1) x`. -/
lemma wangSplitting_r_single_succ (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSplitting M p).r (Finsupp.single (k + 1) x) =
      Sub.sub ((wangSplitting M p).r (Finsupp.single k (M.map (shiftHom p.fst 1) x)))
        (Finsupp.single k x) :=
  wangRet_single_succ M p k x

/-- For any `M : TimesBNat C ⥤ AddCommGrpCat`, the Wang sequence
`0 ⟶ ind (incl ⋙ M) ⟶ ind (incl ⋙ M) ⟶ M ⟶ 0` is short exact. -/
theorem shortExact_wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (wangComplex M).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun p ↦ (wangSplitting M p).shortExact

section BaseChange

variable {C' : Type*} [Category* C']

/-- Functorial map `ind (incl ⋙ M') ⟶ φ.prod (𝟭 _) ⋙ ind (incl ⋙ M)` induced by a morphism
`α : M' ⟶ φ.prod (𝟭 _) ⋙ M` on `TimesBNat`. -/
noncomputable def indCompMap (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    (ind.{w} C').obj (incl C' ⋙ M') ⟶ φ.prod (𝟭 _) ⋙ (ind.{w} C).obj (incl C ⋙ M) :=
  ((indAdj.{w} C').homEquiv (incl C' ⋙ M') (φ.prod (𝟭 _) ⋙ (ind.{w} C).obj (incl C ⋙ M))).symm
    ((incl C').whiskerLeft α ≫ φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M)))

/-- Evaluating `indCompMap φ α` on a generator `Finsupp.single k x`. -/
@[simp]
theorem indCompMap_app_single (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) (p : TimesBNat C') (k : ℕ)
    (x : M'.obj (p.fst, SingleObj.star _)) :
    (indCompMap φ α).app p (Finsupp.single k x) =
      Finsupp.single k (α.app (p.fst, SingleObj.star _) x) := by
  have h := indHomEquiv_symm_apply_app_single
    (ψ := ((incl C').whiskerLeft α ≫ φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M)) :
      incl C' ⋙ M' ⟶ incl C' ⋙ (φ.prod (𝟭 _) ⋙ (ind.{w} C).obj (incl C ⋙ M)))) p k x
  have h1 : (((incl C').whiskerLeft α ≫
        φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M))).app p.fst) x =
      Finsupp.single 0 (α.app (p.fst, SingleObj.star _) x) :=
    indAdj_unit_app_app C (incl C ⋙ M) (φ.obj p.fst) (α.app (p.fst, SingleObj.star _) x)
  rw [indCompMap, indAdj_homEquiv]
  refine h.trans ((congrArg _ h1).trans ?_)
  rw [Functor.comp_map, prod_map_shiftHom]
  exact ind_obj_map_shiftHom_single C (incl C ⋙ M) (φ.obj p.fst) k
    (α.app (p.fst, SingleObj.star _) x)

/-- `indCompMap φ α` intertwines `indProj` on `C'` and `C`. -/
theorem indCompMap_comp_indProj (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (indProj (incl C ⋙ M)) =
      indProj (incl C' ⋙ M') ≫ (proj C').whiskerLeft ((incl C').whiskerLeft α) := by
  ext p : 2
  refine ind_hom_ext fun k x ↦ ?_
  have hL : ((indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (indProj (incl C ⋙ M))).app p)
      (Finsupp.single k x) = α.app (p.fst, SingleObj.star _) x :=
    (congrArg ((indProj (incl C ⋙ M)).app ((φ.prod (𝟭 _)).obj p))
      (indCompMap_app_single φ α p k x)).trans
      (indProj_app_single (incl C ⋙ M) ((φ.prod (𝟭 _)).obj p) k _)
  have hR : ((indProj (incl C' ⋙ M') ≫ (proj C').whiskerLeft ((incl C').whiskerLeft α)).app p)
      (Finsupp.single k x) = α.app (p.fst, SingleObj.star _) x :=
    congrArg (α.app (p.fst, SingleObj.star _)) (indProj_app_single (incl C' ⋙ M') p k x)
  exact hL.trans hR.symm

private lemma natTrans_map_shiftHom (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) (c : C') (k : ℕ) (x : M'.obj (c, SingleObj.star _)) :
    α.app (c, SingleObj.star _) (M'.map (shiftHom c k) x) =
      M.map (shiftHom (φ.obj c) k) (α.app (c, SingleObj.star _) x) := by
  have h := ConcreteCategory.congr_hom (α.naturality (shiftHom c k)) x
  rw [Functor.comp_map, prod_map_shiftHom] at h
  exact h

private lemma indCompMap_comp_wangSub (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (wangSub M) =
      wangSub M' ≫ indCompMap φ α := by
  ext ⟨c, ⟨⟩⟩ : 2
  refine ind_hom_ext fun k x ↦ ?_
  let y : M.obj (φ.obj c, SingleObj.star _) := α.app (c, SingleObj.star _) x
  let y' : M.obj (φ.obj c, SingleObj.star _) :=
    α.app (c, SingleObj.star _) (M'.map (shiftHom c 1) x)
  have hL : ((indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (wangSub M)).app
        (c, SingleObj.star _)) (Finsupp.single k x) =
      Finsupp.single k (M.map (shiftHom (φ.obj c) 1) y) - Finsupp.single (k + 1) y :=
    (congrArg ((wangSub M).app ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)))
      (indCompMap_app_single φ α (c, SingleObj.star _) k x)).trans
      (wangSub_app_single M ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)) k y)
  have hR : ((wangSub M' ≫ indCompMap φ α).app (c, SingleObj.star _)) (Finsupp.single k x) =
      Finsupp.single k y' - Finsupp.single (k + 1) y :=
    (congrArg ((indCompMap φ α).app (c, SingleObj.star _))
      (wangSub_app_single M' (c, SingleObj.star _) k x)).trans <|
      (_root_.map_sub _ _ _).trans <|
        congrArg₂ (· - ·) (indCompMap_app_single φ α (c, SingleObj.star _) k _)
          (indCompMap_app_single φ α (c, SingleObj.star _) (k + 1) x)
  exact hL.trans ((congrArg
      (fun z : M.obj (φ.obj c, SingleObj.star _) ↦ Finsupp.single k z - Finsupp.single (k + 1) y)
    (natTrans_map_shiftHom φ α c 1 x).symm).trans hR.symm)

private lemma indCompMap_comp_wangPow (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (wangPow M) =
      wangPow M' ≫ α := by
  ext ⟨c, ⟨⟩⟩ : 2
  refine ind_hom_ext fun k x ↦ ?_
  have hL : ((indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (wangPow M)).app
        (c, SingleObj.star _)) (Finsupp.single k x) =
      M.map (shiftHom (φ.obj c) k) (α.app (c, SingleObj.star _) x) :=
    (congrArg ((wangPow M).app ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)))
      (indCompMap_app_single φ α (c, SingleObj.star _) k x)).trans
      (wangPow_app_single M ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)) k _)
  have hR : ((wangPow M' ≫ α).app (c, SingleObj.star _)) (Finsupp.single k x) =
      α.app (c, SingleObj.star _) (M'.map (shiftHom c k) x) :=
    congrArg (α.app (c, SingleObj.star _)) (wangPow_app_single M' (c, SingleObj.star _) k x)
  exact hL.trans ((natTrans_map_shiftHom φ α c k x).symm.trans hR.symm)

/-- `indCompMap φ α` yields a morphism of short complexes from `wangComplex M'` to the restriction
of `wangComplex M` along `φ.prod (𝟭 _)`. -/
noncomputable def wangComplexMap (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    wangComplex M' ⟶
      (wangComplex M).map ((Functor.whiskeringLeft _ _ AddCommGrpCat.{w}).obj (φ.prod (𝟭 _))) :=
  ShortComplex.homMk (indCompMap φ α) (indCompMap φ α) α
    (indCompMap_comp_wangSub φ α) (indCompMap_comp_wangPow φ α)

/-- The first component of `wangComplexMap φ α` is `indCompMap φ α`. -/
@[simp]
theorem wangComplexMap_τ₁ (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    (wangComplexMap φ α).τ₁ = indCompMap φ α := by
  rfl

/-- The middle component of `wangComplexMap φ α` is `indCompMap φ α`. -/
@[simp]
theorem wangComplexMap_τ₂ (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    (wangComplexMap φ α).τ₂ = indCompMap φ α := by
  rfl

/-- The third component of `wangComplexMap φ α` is `α`. -/
@[simp]
theorem wangComplexMap_τ₃ (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    (wangComplexMap φ α).τ₃ = α := by
  rfl

end BaseChange

end TimesBNat

namespace ObjectProperty.IsClosedClass

/-- A closed class `P` on `TimesBNat C ⥤ AddCommGrpCat` containing `ind (incl ⋙ M)` also contains
`M`, by the short exact Wang sequence `TimesBNat.shortExact_wangComplex M`. -/
theorem prop_of_ind {C : Type u} [Category.{v} C]
    {P : ObjectProperty (TimesBNat C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w})
    (h : P ((TimesBNat.ind.{w} C).obj (TimesBNat.incl C ⋙ M))) : P M :=
  (prop_X₂_iff_prop_X₃ (TimesBNat.shortExact_wangComplex M) h).mp h

end ObjectProperty.IsClosedClass

end CategoryTheory
