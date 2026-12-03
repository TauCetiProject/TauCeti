/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Cohomology over a space via its category of elements

For a set-valued functor `X : C ⥤ Type w`, let `π := Functor.Elements.π X : X.Elements ⥤ C` be the
projection from its category of elements. Restriction of abelian-group-valued functors along `π`
admits an exact left adjoint `CategoryTheory.Functor.elementsLeftKan X`, sending `M` to the functor
`c ↦ ⨁ x : X.obj c, M.obj (c, x)`.

From the resulting adjunction `CategoryTheory.Functor.elementsLeftKanAdjunction` and Mathlib's
exact-functor `Ext` adjunction (`CategoryTheory.Adjunction.extEquiv`), we obtain the general
comparison criterion `CategoryTheory.Functor.bijective_extComparison_of_elementsLeftKanIso` and
the two slice comparison theorems for cohomology over `X`:

* `CategoryTheory.Functor.bijective_extComparison_tensorTautologicalSection`: for any functors
  `N, F : C ⥤ AddCommGrpCat.{w}`, restricting along `π` and pulling back along
  `n ↦ n ⊗ₜ [x]` gives bijections `Extⁿ(N ⊗ ℤ[X], F) → Extⁿ(π ⋙ N, π ⋙ F)` in every degree `n`.
* `CategoryTheory.Functor.bijective_extComparison_tautologicalSection` and
  `CategoryTheory.Functor.bijective_extComparison_relTautologicalSection`: for any subfunctor
  `U : Subfunctor X` and coefficient `G : C ⥤ AddCommGrpCat.{w}`, restricting along `π` and pulling
  back along the tautological section `pt ⟶ π ⋙ X` gives bijections
  `Extⁿ(ℤ[X], G) → Extⁿ(ℤ[pt], π ⋙ G)` and `Extⁿ(ℤ[X] / ℤ[U], G) → Extⁿ(ℤ[pt] / ℤ[U'], π ⋙ G)`
  in every degree `n`, where `U'` is the preimage of `U` along the tautological section.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/TorsionTheories.lean` (declarations `New.Variety.tautologicalSection`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations and
  proved uniformly via the exact left adjoint `elementsLeftKan`.
-/

public section

open CategoryTheory Abelian Limits

universe t t' w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

section LeftKan

variable (X : C ⥤ Type w)

open Classical in
/-- The exact left adjoint to restriction along `Functor.Elements.π X : X.Elements ⥤ C` on
abelian-group-valued functors: it sends `M` to `c ↦ ⨁ x : X.obj c, M.obj (c, x)`. -/
@[expose] noncomputable def elementsLeftKan :
    (X.Elements ⥤ AddCommGrpCat.{w}) ⥤ (C ⥤ AddCommGrpCat.{w}) where
  obj M :=
    { obj c := AddCommGrpCat.of (DirectSum (X.obj c) fun x : X.obj c ↦ M.obj (X.elementsMk c x))
      map {c c'} f := AddCommGrpCat.ofHom <| DirectSum.toAddMonoid fun x ↦
        (DirectSum.of (fun y : X.obj c' ↦ M.obj (X.elementsMk c' y)) (X.map f x)).comp
          (M.map ⟨f, rfl⟩).hom
      map_id c := by
        apply AddCommGrpCat.hom_ext
        apply DirectSum.addHom_ext
        intro x m
        simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of,
          AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
        have aux : ∀ (y : X.obj c) (hy : X.map (𝟙 c) x = y), y = x →
            DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) y (M.map ⟨𝟙 c, hy⟩ m) =
              DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) x m := by
          rintro y hy rfl
          exact congrArg (DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) y)
            (ConcreteCategory.congr_hom (M.map_id (X.elementsMk c y)) m)
        exact aux _ rfl (X.map_id_apply c x)
      map_comp {c₁ c₂ c₃} f g := by
        apply AddCommGrpCat.hom_ext
        apply DirectSum.addHom_ext
        intro x m
        simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
          DirectSum.toAddMonoid_of]
        let u : X.elementsMk c₁ x ⟶ X.elementsMk c₂ (X.map f x) := ⟨f, rfl⟩
        let v : X.elementsMk c₂ (X.map f x) ⟶ X.elementsMk c₃ (X.map g (X.map f x)) := ⟨g, rfl⟩
        have aux : ∀ (y : X.obj c₃) (hy : X.map (f ≫ g) x = y), y = X.map g (X.map f x) →
            DirectSum.of (fun z : X.obj c₃ ↦ M.obj (X.elementsMk c₃ z)) y
              (M.map ⟨f ≫ g, hy⟩ m) =
              DirectSum.of (fun z : X.obj c₃ ↦ M.obj (X.elementsMk c₃ z)) (X.map g (X.map f x))
                (M.map v (M.map u m)) := by
          rintro _ hy rfl
          exact congrArg
            (DirectSum.of (fun z : X.obj c₃ ↦ M.obj (X.elementsMk c₃ z)) (X.map g (X.map f x)))
            (ConcreteCategory.congr_hom (M.map_comp u v) m)
        exact aux _ rfl (X.map_comp_apply f g x) }
  map {M N} α :=
    { app c := AddCommGrpCat.ofHom <| DirectSum.toAddMonoid fun x ↦
        (DirectSum.of (fun y : X.obj c ↦ N.obj (X.elementsMk c y)) x).comp
          (α.app (X.elementsMk c x)).hom
      naturality {c c'} f := by
        apply AddCommGrpCat.hom_ext
        apply DirectSum.addHom_ext
        intro x m
        simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
          DirectSum.toAddMonoid_of]
        let u : X.elementsMk c x ⟶ X.elementsMk c' (X.map f x) := ⟨f, rfl⟩
        exact congrArg (DirectSum.of (fun y : X.obj c' ↦ N.obj (X.elementsMk c' y)) (X.map f x))
          (NatTrans.naturality_apply α u m) }
  map_id M := by
    refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun x m ↦ ?_))
    simp [DirectSum.toAddMonoid_of]
  map_comp α β := by
    refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun x m ↦ ?_))
    simp [DirectSum.toAddMonoid_of]

open Classical in
/-- Inclusion of the `x`-th summand into `((elementsLeftKan X).obj M).obj c`. -/
noncomputable def elementsLeftKan.ι (M : X.Elements ⥤ AddCommGrpCat.{w}) (c : C) (x : X.obj c) :
    M.obj (X.elementsMk c x) ⟶ ((elementsLeftKan X).obj M).obj c :=
  AddCommGrpCat.ofHom (DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) x)

/-- Extensionality for morphisms out of `((elementsLeftKan X).obj M).obj c`. -/
lemma elementsLeftKan.hom_ext {M : X.Elements ⥤ AddCommGrpCat.{w}} {A : AddCommGrpCat.{w}} {c : C}
    {f g : ((elementsLeftKan X).obj M).obj c ⟶ A}
    (h : ∀ x : X.obj c, elementsLeftKan.ι X M c x ≫ f = elementsLeftKan.ι X M c x ≫ g) :
    f = g := by
  classical
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext
  intro x m
  exact ConcreteCategory.congr_hom (h x) m

open Classical in
/-- Action of `((elementsLeftKan X).obj M).map f` on the summand inclusion `elementsLeftKan.ι`. -/
lemma elementsLeftKan.ι_comp_map (M : X.Elements ⥤ AddCommGrpCat.{w}) {c c' : C}
    (f : c ⟶ c') (x : X.obj c) (y : X.obj c') (h : X.map f x = y) :
    elementsLeftKan.ι X M c x ≫ ((elementsLeftKan X).obj M).map f =
      M.map ⟨f, h⟩ ≫ elementsLeftKan.ι X M c' y := by
  subst h
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
  exact DirectSum.toAddMonoid_of
    (fun z : X.obj c ↦
      (DirectSum.of (fun w : X.obj c' ↦ M.obj (X.elementsMk c' w)) (X.map f z)).comp
        (M.map ⟨f, rfl⟩).hom) x m

open Classical in
/-- Action of `((elementsLeftKan X).map α).app c` on the summand inclusion `elementsLeftKan.ι`. -/
@[simp]
lemma elementsLeftKan.ι_comp_map_app {M N : X.Elements ⥤ AddCommGrpCat.{w}} (α : M ⟶ N)
    (c : C) (x : X.obj c) :
    elementsLeftKan.ι X M c x ≫ ((elementsLeftKan X).map α).app c =
      α.app (X.elementsMk c x) ≫ elementsLeftKan.ι X N c x := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
  exact DirectSum.toAddMonoid_of
    (fun z : X.obj c ↦
      (DirectSum.of (fun w : X.obj c ↦ N.obj (X.elementsMk c w)) z).comp
        (α.app (X.elementsMk c z)).hom) x m

open Classical in
/-- Universal morphism out of `((elementsLeftKan X).obj M).obj c` given by a family of morphisms on
summands. -/
noncomputable def elementsLeftKan.desc {M : X.Elements ⥤ AddCommGrpCat.{w}} {A : AddCommGrpCat.{w}}
    {c : C} (φ : ∀ x : X.obj c, M.obj (X.elementsMk c x) ⟶ A) :
    ((elementsLeftKan X).obj M).obj c ⟶ A :=
  AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun x ↦ (φ x).hom)

open Classical in
@[simp]
lemma elementsLeftKan.ι_comp_desc {M : X.Elements ⥤ AddCommGrpCat.{w}} {A : AddCommGrpCat.{w}}
    {c : C} (φ : ∀ x : X.obj c, M.obj (X.elementsMk c x) ⟶ A) (x : X.obj c) :
    elementsLeftKan.ι X M c x ≫ elementsLeftKan.desc X φ = φ x := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
  exact DirectSum.toAddMonoid_of (fun z : X.obj c ↦ (φ z).hom) x m

/-- `elementsLeftKan X` is left adjoint to restriction along `Functor.Elements.π X`. -/
noncomputable def elementsLeftKanAdjunction :
    elementsLeftKan X ⊣ (whiskeringLeft X.Elements C AddCommGrpCat.{w}).obj (Elements.π X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv M G :=
        { toFun α :=
            { app a := elementsLeftKan.ι X M a.obj a.val ≫ α.app a.obj
              naturality a b f := by
                rcases f with ⟨f, hf⟩
                have h := α.naturality f
                rw [← Category.assoc,
                  ← elementsLeftKan.ι_comp_map X M f a.val b.val hf,
                  Category.assoc, h]
                rfl }
          invFun β :=
            { app c := elementsLeftKan.desc X fun x ↦ β.app (X.elementsMk c x)
              naturality c c' f := by
                apply elementsLeftKan.hom_ext
                intro x
                rw [← Category.assoc, elementsLeftKan.ι_comp_map X M f x (X.map f x) rfl,
                  Category.assoc, elementsLeftKan.ι_comp_desc, ← Category.assoc,
                  elementsLeftKan.ι_comp_desc]
                exact β.naturality (⟨f, rfl⟩ : X.elementsMk c x ⟶ X.elementsMk c' (X.map f x)) }
          left_inv α := by
            refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
            exact elementsLeftKan.ι_comp_desc X _ x
          right_inv β := by
            refine NatTrans.ext (funext fun a ↦ ?_)
            exact elementsLeftKan.ι_comp_desc X _ a.val }
      homEquiv_naturality_left_symm {M M' G} α β := by
        refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
        dsimp only [Equiv.coe_fn_symm_mk, NatTrans.comp_app]
        rw [elementsLeftKan.ι_comp_desc, ← Category.assoc, elementsLeftKan.ι_comp_map_app,
          Category.assoc, elementsLeftKan.ι_comp_desc]
      homEquiv_naturality_right {M G G'} α γ := by
        refine NatTrans.ext (funext fun a ↦ ?_)
        simp }

instance : (elementsLeftKan X).Additive where
  map_add {M N} α β := by
    refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
    simp [Preadditive.comp_add, Preadditive.add_comp]

noncomputable instance : PreservesFiniteColimits (elementsLeftKan X) := by
  have : (elementsLeftKan X).IsLeftAdjoint := (elementsLeftKanAdjunction X).isLeftAdjoint
  infer_instance

open Classical in
noncomputable instance : PreservesFiniteLimits (elementsLeftKan X) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (elementsLeftKan X)).mpr
    fun S hS ↦ ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
      (elementsLeftKan X)).mp inferInstance S hS).left, ?_⟩
  have : Mono S.f := hS.mono_f
  have hmono : ∀ c : C, Mono (((elementsLeftKan X).map S.f).app c) := fun c ↦ by
    rw [AddCommGrpCat.mono_iff_injective]
    intro u v huv
    apply DFinsupp.ext
    intro x
    have hmap : (((elementsLeftKan X).map S.f).app c).hom =
        DirectSum.map fun y : X.obj c ↦ (S.f.app (X.elementsMk c y)).hom := by
      apply DirectSum.addHom_ext
      intro y m
      have h := ConcreteCategory.congr_hom (elementsLeftKan.ι_comp_map_app X S.f c y) m
      exact h.trans (DirectSum.map_of (fun z : X.obj c ↦ (S.f.app (X.elementsMk c z)).hom) y m).symm
    have hx : (DirectSum.map fun y : X.obj c ↦ (S.f.app (X.elementsMk c y)).hom) u x =
        (DirectSum.map fun y : X.obj c ↦ (S.f.app (X.elementsMk c y)).hom) v x := by
      rw [← hmap]
      exact congrArg (fun w : DirectSum (X.obj c) fun y : X.obj c ↦
        S.X₂.obj (X.elementsMk c y) ↦ w x) huv
    have hinj : Function.Injective (S.f.app (X.elementsMk c x)) :=
      (AddCommGrpCat.mono_iff_injective _).mp inferInstance
    exact hinj hx
  exact NatTrans.mono_of_mono_app _

/-- If `e : (elementsLeftKan X).obj M ≅ N` is an isomorphism compatible with `α : M ⟶ π ⋙ N` via
the adjunction unit, then restricting along `π` and pulling back along `α` induces bijections
`Extⁿ(N, G) → Extⁿ(M, π ⋙ G)` in every degree `n`. -/
theorem bijective_extComparison_of_elementsLeftKanIso
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    {M : X.Elements ⥤ AddCommGrpCat.{w}} {N : C ⥤ AddCommGrpCat.{w}}
    (e : (elementsLeftKan X).obj M ≅ N) {α : M ⟶ Elements.π X ⋙ N}
    (hα : (elementsLeftKanAdjunction X).unit.app M ≫ (Elements.π X).whiskerLeft e.hom = α)
    (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G)) α n) := by
  have hcomp : ⇑(extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G)) α n) =
      ⇑((elementsLeftKanAdjunction X).extEquiv (X := M) (Y := G) (n := n)) ∘
        ⇑(extComparison.{t, t} (𝟭 C) (𝟙 G) e.hom n) := by
    ext β
    rw [Function.comp_apply, extComparison_id_apply, extComparison_apply,
      Adjunction.extEquiv_apply]
    simp only [whiskeringLeft_obj_obj, Ext.comp_mk₀_id, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      whiskeringLeft_obj_map, hα]
  have hbij : Function.Bijective (extComparison.{t, t} (𝟭 C) (𝟙 G) e.hom n) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨extComparison (𝟭 C) (𝟙 G) e.inv n,
        fun x ↦ by
          rw [extComparison_id_apply, extComparison_id_apply]
          simp only [Ext.comp_mk₀_id, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
            Iso.inv_hom_id, Ext.mk₀_id_comp],
        fun x ↦ by
          rw [extComparison_id_apply, extComparison_id_apply]
          simp only [Ext.comp_mk₀_id, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
            Iso.hom_inv_id, Ext.mk₀_id_comp]⟩
  rw [hcomp]
  exact ((elementsLeftKanAdjunction X).extEquiv).bijective.comp hbij

end LeftKan

section Slice

variable (X : C ⥤ Type w)

/-- The tautological section `(c, x) ↦ x` of `Functor.Elements.π X ⋙ X` from the constant
one-point functor on `X.Elements`. -/
def tautologicalSection : (Functor.const X.Elements).obj PUnit.{w + 1} ⟶ Elements.π X ⋙ X where
  app a := TypeCat.ofHom fun _ ↦ a.val
  naturality _ _ f := by
    ext
    exact f.map_val.symm

/-- For `N : C ⥤ AddCommGrpCat.{w}`, the natural map `π ⋙ N ⟶ π ⋙ (N ⊗ ℤ[X])` sending `n` at
`(c, x)` to `n ⊗ₜ [x]`. -/
noncomputable def tensorTautologicalSection (N : C ⥤ AddCommGrpCat.{w}) :
    Elements.π X ⋙ N ⟶
      Elements.π X ⋙ ((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free) where
  app a := AddCommGrpCat.ofHom
    ((TensorProduct.mk ℤ (N.obj a.obj) (FreeAddCommGroup (X.obj a.obj))).flip
      (FreeAddCommGroup.of a.val)).toAddMonoidHom
  naturality a b f := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ ?_)
    have h := objectwiseTensor.obj_obj_map_tmul N (X ⋙ AddCommGrpCat.free) f.hom n
      (FreeAddCommGroup.of a.val)
    have hmap : (X ⋙ AddCommGrpCat.free).map f.hom (FreeAddCommGroup.of a.val) =
        FreeAddCommGroup.of b.val :=
      (FreeAddCommGroup.map_of_apply (f := X.map f.hom) a.val).trans
        (congrArg FreeAddCommGroup.of f.map_val)
    rw [hmap] at h
    exact h.symm

/-- Natural isomorphism `(elementsLeftKan X).obj (π ⋙ N) ≅ N ⊗ ℤ[X]` sending the summand at `x`
to `n ⊗ₜ [x]`. -/
noncomputable def elementsLeftKanCompIso (N : C ⥤ AddCommGrpCat.{w}) :
    (elementsLeftKan X).obj (Elements.π X ⋙ N) ≅
      ((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free) :=
  let φ (c : C) : ∀ x : X.obj c, (Elements.π X ⋙ N).obj (X.elementsMk c x) ⟶
      (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj c :=
    fun x ↦ AddCommGrpCat.ofHom
      ((TensorProduct.mk ℤ (N.obj c) (FreeAddCommGroup (X.obj c))).flip
        (FreeAddCommGroup.of x)).toAddMonoidHom
  NatIso.ofComponents
    (fun c ↦
      let hom : ((elementsLeftKan X).obj (Elements.π X ⋙ N)).obj c ⟶
          (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj c :=
        elementsLeftKan.desc X (M := Elements.π X ⋙ N) (φ c)
      let invBil : N.obj c →ₗ[ℤ] FreeAddCommGroup (X.obj c) →ₗ[ℤ]
          ((elementsLeftKan X).obj (Elements.π X ⋙ N)).obj c :=
        { toFun n := (FreeAddCommGroup.lift fun x ↦
            (elementsLeftKan.ι X (Elements.π X ⋙ N) c x).hom n).toIntLinearMap
          map_add' n₁ n₂ := by
            apply LinearMap.toAddMonoidHom_injective
            apply FreeAddCommGroup.lift_ext
            intro x
            simp
          map_smul' r n := by
            apply LinearMap.toAddMonoidHom_injective
            apply FreeAddCommGroup.lift_ext
            intro x
            simp }
      let inv : (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj c ⟶
          ((elementsLeftKan X).obj (Elements.π X ⋙ N)).obj c :=
        AddCommGrpCat.ofHom (TensorProduct.lift invBil).toAddMonoidHom
      { hom := hom
        inv := inv
        hom_inv_id := by
          apply elementsLeftKan.hom_ext
          intro x
          rw [← Category.assoc, elementsLeftKan.ι_comp_desc X (M := Elements.π X ⋙ N) (φ c) x,
            Category.comp_id]
          refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ ?_)
          exact (TensorProduct.lift.tmul (f' := invBil) n (FreeAddCommGroup.of x)).trans
            (FreeAddCommGroup.lift_apply_of
              (fun y ↦ (elementsLeftKan.ι X (Elements.π X ⋙ N) c y).hom n) x)
        inv_hom_id := by
          let f : TensorProduct ℤ (N.obj c) (FreeAddCommGroup (X.obj c)) →+
              TensorProduct ℤ (N.obj c) (FreeAddCommGroup (X.obj c)) :=
            (inv ≫ hom).hom
          have hfg : f = AddMonoidHom.id _ := AddMonoidHom.ext fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul n s =>
              induction s using FreeAddCommGroup.induction_on with
              | zero => simp
              | of x =>
                have hι := ConcreteCategory.congr_hom
                  (elementsLeftKan.ι_comp_desc X (M := Elements.π X ⋙ N) (φ c) x) n
                have hinv : inv.hom (n ⊗ₜ[ℤ] FreeAddCommGroup.of x) =
                    (elementsLeftKan.ι X (Elements.π X ⋙ N) c x).hom n :=
                  (TensorProduct.lift.tmul (f' := invBil) n (FreeAddCommGroup.of x)).trans
                    (FreeAddCommGroup.lift_apply_of
                      (fun y ↦ (elementsLeftKan.ι X (Elements.π X ⋙ N) c y).hom n) x)
                exact (congrArg hom.hom hinv).trans hι
              | neg _ ih =>
                rw [TensorProduct.tmul_neg, _root_.map_neg, _root_.map_neg, ih]
              | add _ _ ihx ihy =>
                rw [TensorProduct.tmul_add, _root_.map_add, _root_.map_add, ihx, ihy]
            | add _ _ ih₁ ih₂ =>
              rw [_root_.map_add, _root_.map_add, ih₁, ih₂]
          exact AddCommGrpCat.hom_ext hfg })
    (fun {c c'} f ↦ by
      apply elementsLeftKan.hom_ext
      intro x
      rw [← Category.assoc, elementsLeftKan.ι_comp_map X (Elements.π X ⋙ N) f x (X.map f x) rfl,
        Category.assoc]
      dsimp only
      rw [elementsLeftKan.ι_comp_desc, ← Category.assoc, elementsLeftKan.ι_comp_desc]
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ ?_)
      have h := objectwiseTensor.obj_obj_map_tmul N (X ⋙ AddCommGrpCat.free) f n
        (FreeAddCommGroup.of x)
      have hmap : (X ⋙ AddCommGrpCat.free).map f (FreeAddCommGroup.of x) =
          FreeAddCommGroup.of (X.map f x) := FreeAddCommGroup.map_of_apply x
      rw [hmap] at h
      exact h.symm)

/-- **Slice comparison for `N ⊗ ℤ[X]`.** Restricting along `π : X.Elements ⥤ C` and pulling back
along `n ↦ n ⊗ₜ [x]` (`tensorTautologicalSection X N`) induces bijections
`Extⁿ(N ⊗ ℤ[X], F) → Extⁿ(π ⋙ N, π ⋙ F)` in every degree `n`. -/
theorem bijective_extComparison_tensorTautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ F))
        (tensorTautologicalSection X N) n) :=
  bijective_extComparison_of_elementsLeftKanIso X (elementsLeftKanCompIso X N) (by
    refine NatTrans.ext (funext fun a ↦ ?_)
    have hunit : ((elementsLeftKanAdjunction X).unit.app (Elements.π X ⋙ N)).app a =
        elementsLeftKan.ι X (Elements.π X ⋙ N) a.obj a.val := Category.comp_id _
    rw [NatTrans.comp_app, whiskerLeft_app, hunit]
    exact elementsLeftKan.ι_comp_desc X (M := Elements.π X ⋙ N) _ a.val) F n

/-- Natural isomorphism `(elementsLeftKan X).obj (ℤ[U']) ≅ ℤ[U]` for a subfunctor `U` of `X`,
where `U'` is the preimage of `U` along `tautologicalSection X`. -/
noncomputable def elementsLeftKanFreeSubfunctorIso (U : Subfunctor X) :
    (elementsLeftKan X).obj
        (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ⋙
          AddCommGrpCat.free) ≅
      U.toFunctor ⋙ AddCommGrpCat.free :=
  NatIso.ofComponents
    (fun c ↦
      { hom := elementsLeftKan.desc X fun x ↦
          AddCommGrpCat.free.map (TypeCat.ofHom fun h ↦
            ⟨x, (Subfunctor.mem_whiskerLeft_obj_iff (Elements.π X) U
              (A := X.elementsMk c x) x).mp h.property⟩)
        inv := (AddCommGrpCat.adj.homEquiv (U.toFunctor.obj c) _).symm <| TypeCat.ofHom fun u ↦
          (AddCommGrpCat.adj.homEquiv _ _
            (elementsLeftKan.ι X
              (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ⋙
                AddCommGrpCat.free) c u.val))
            ⟨PUnit.unit,
              (Subfunctor.mem_whiskerLeft_obj_iff (Elements.π X) U
                (A := X.elementsMk c u.val) u.val).mpr u.property⟩
        hom_inv_id := by
          apply elementsLeftKan.hom_ext
          intro x
          rw [← Category.assoc, elementsLeftKan.ι_comp_desc, Category.comp_id]
          apply (AddCommGrpCat.adj.homEquiv _ _).injective
          rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
          ext h
          cases h with | mk p hp => cases p; rfl
        inv_hom_id := by
          apply (AddCommGrpCat.adj.homEquiv _ _).injective
          dsimp only [Functor.comp_obj]
          rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
          ext u
          let hu : ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor.obj
              (X.elementsMk c u.val) :=
            ⟨PUnit.unit, (Subfunctor.mem_whiskerLeft_obj_iff (Elements.π X) U
              (A := X.elementsMk c u.val) u.val).mpr u.property⟩
          let f : (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor.obj
              (X.elementsMk c u.val)) ⟶ U.toFunctor.obj c :=
            TypeCat.ofHom fun h ↦
              ⟨u.val, (Subfunctor.mem_whiskerLeft_obj_iff (Elements.π X) U
                (A := X.elementsMk c u.val) u.val).mp h.property⟩
          have hι := ConcreteCategory.congr_hom
            (elementsLeftKan.ι_comp_desc X
              (M := ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ⋙
                AddCommGrpCat.free)
              (fun x ↦ AddCommGrpCat.free.map (TypeCat.ofHom
                fun (h : ((U.whiskerLeft (Elements.π X)).preimage
                    (tautologicalSection X)).toFunctor.obj (X.elementsMk c x)) ↦
                  (⟨x, (Subfunctor.mem_whiskerLeft_obj_iff (Elements.π X) U
                    (A := X.elementsMk c x) x).mp h.property⟩ : U.toFunctor.obj c))) u.val)
            (AddCommGrpCat.adj.unit.app _ hu)
          have hnat := ConcreteCategory.congr_hom (AddCommGrpCat.adj.unit.naturality f) hu
          exact hι.trans hnat.symm })
    (fun {c c'} f ↦ by
      apply elementsLeftKan.hom_ext
      intro x
      rw [← Category.assoc, elementsLeftKan.ι_comp_map X _ f x (X.map f x) rfl,
        Category.assoc, elementsLeftKan.ι_comp_desc, ← Category.assoc,
        elementsLeftKan.ι_comp_desc]
      apply (AddCommGrpCat.adj.homEquiv _ _).injective
      ext h
      cases h with | mk p hp => cases p; rfl)

/-- Natural isomorphism `(elementsLeftKan X).obj ℤ[pt] ≅ ℤ[X]`. -/
noncomputable def elementsLeftKanFreeConstIso :
    (elementsLeftKan X).obj ((Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free) ≅
      X ⋙ AddCommGrpCat.free :=
  NatIso.ofComponents
    (fun c ↦
      { hom := elementsLeftKan.desc X fun x ↦
          AddCommGrpCat.free.map (TypeCat.ofHom fun _ : PUnit.{w + 1} ↦ x)
        inv := (AddCommGrpCat.adj.homEquiv (X.obj c) _).symm <| TypeCat.ofHom fun x ↦
          (AddCommGrpCat.adj.homEquiv _ _
            (elementsLeftKan.ι X
              ((Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free) c x))
            PUnit.unit
        hom_inv_id := by
          apply elementsLeftKan.hom_ext
          intro x
          rw [← Category.assoc, elementsLeftKan.ι_comp_desc, Category.comp_id]
          apply (AddCommGrpCat.adj.homEquiv _ _).injective
          rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
          ext p
          cases p
          rfl
        inv_hom_id := by
          apply (AddCommGrpCat.adj.homEquiv _ _).injective
          dsimp only [Functor.comp_obj]
          rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
          ext x
          let f : PUnit.{w + 1} ⟶ X.obj c := TypeCat.ofHom fun _ ↦ x
          have hι := ConcreteCategory.congr_hom
            (elementsLeftKan.ι_comp_desc X
              (M := (Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free)
              (fun z ↦ AddCommGrpCat.free.map (TypeCat.ofHom fun _ : PUnit.{w + 1} ↦ z)) x)
            (AddCommGrpCat.adj.unit.app PUnit.{w + 1} PUnit.unit)
          have hnat := ConcreteCategory.congr_hom (AddCommGrpCat.adj.unit.naturality f) PUnit.unit
          exact hι.trans hnat.symm })
    (fun {c c'} f ↦ by
      apply elementsLeftKan.hom_ext
      intro x
      rw [← Category.assoc, elementsLeftKan.ι_comp_map X _ f x (X.map f x) rfl,
        Category.assoc, elementsLeftKan.ι_comp_desc, ← Category.assoc,
        elementsLeftKan.ι_comp_desc]
      apply (AddCommGrpCat.adj.homEquiv _ _).injective
      ext p
      cases p
      rfl)

/-- **Cohomology of `X` on its category of elements.** Restricting along `π : X.Elements ⥤ C` and
pulling back along `tautologicalSection X` induces bijections
`Extⁿ(ℤ[X], G) → Extⁿ(ℤ[pt], π ⋙ G)` in every degree `n`. -/
theorem bijective_extComparison_tautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G))
        (whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom) n) :=
  bijective_extComparison_of_elementsLeftKanIso X (elementsLeftKanFreeConstIso X) (by
    refine NatTrans.ext (funext fun a ↦ ?_)
    have h := elementsLeftKan.ι_comp_desc X
      (M := (Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free)
      (fun z ↦ AddCommGrpCat.free.map (TypeCat.ofHom fun _ : PUnit.{w + 1} ↦ z)) a.val
    simpa [elementsLeftKanAdjunction, elementsLeftKanFreeConstIso, tautologicalSection] using
      h.trans (Category.comp_id _).symm) G n

/-- The induced map of relative chains `ℤ[pt] / ℤ[U'] ⟶ π ⋙ (ℤ[X] / ℤ[U])` for a subfunctor
`U : Subfunctor X`, where `U'` is the preimage of `U` along `tautologicalSection X`. -/
noncomputable def relTautologicalSection (U : Subfunctor X) :
    cokernel (whiskerRight
        ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι AddCommGrpCat.free) ⟶
      Elements.π X ⋙ cokernel (whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.desc _
    (whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
      (Functor.associator _ _ _).hom ≫
      (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free))) <| by
    refine NatTrans.ext (funext fun a ↦ (AddCommGrpCat.adj.homEquiv _ _).injective ?_)
    ext h
    cases h with | mk p hp =>
    cases p
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (cokernel.condition (whiskerRight U.ι AddCommGrpCat.free)) a.obj)
      (FreeAddCommGroup.of ⟨a.val,
        (Subfunctor.mem_whiskerLeft_obj_iff (Elements.π X) U (A := a) a.val).mp hp⟩)
    simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, whiskerLeft_app,
      AddCommGrpCat.free_map, tautologicalSection, NatTrans.app_zero,
      AddCommGrpCat.hom_zero] at hcond ⊢
    exact hcond

/-- **Relative cohomology of `(X, U)` on the category of elements of `X`.** For a subfunctor
`U : Subfunctor X`, restricting along `π : X.Elements ⥤ C` and pulling back along
`relTautologicalSection X U` gives bijections
`Extⁿ(ℤ[X] / ℤ[U], G) → Extⁿ(ℤ[pt] / ℤ[U'], π ⋙ G)` in every degree `n`. -/
theorem bijective_extComparison_relTautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (U : Subfunctor X) (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G))
        (relTautologicalSection X U) n) := by
  let U' : Subfunctor ((Functor.const X.Elements).obj PUnit.{w + 1}) :=
    (U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)
  let L := elementsLeftKan X
  let eU := elementsLeftKanFreeSubfunctorIso X U
  let eX := elementsLeftKanFreeConstIso X
  have hsq : L.map (whiskerRight U'.ι AddCommGrpCat.free) ≫ eX.hom =
      eU.hom ≫ whiskerRight U.ι AddCommGrpCat.free := by
    refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
    dsimp only [L, eU, eX, NatTrans.comp_app, elementsLeftKanFreeSubfunctorIso,
      elementsLeftKanFreeConstIso, NatIso.ofComponents_hom_app]
    rw [← Category.assoc, elementsLeftKan.ι_comp_map_app, Category.assoc,
      elementsLeftKan.ι_comp_desc, ← Category.assoc, elementsLeftKan.ι_comp_desc]
    apply (AddCommGrpCat.adj.homEquiv _ _).injective
    ext h
    cases h with | mk p hp => cases p; rfl
  let eQ : L.obj (cokernel (whiskerRight U'.ι AddCommGrpCat.free)) ≅
      cokernel (whiskerRight U.ι AddCommGrpCat.free) :=
    (PreservesCokernel.iso L (whiskerRight U'.ι AddCommGrpCat.free)) ≪≫
      cokernel.mapIso (L.map (whiskerRight U'.ι AddCommGrpCat.free))
        (whiskerRight U.ι AddCommGrpCat.free) eU eX hsq
  refine bijective_extComparison_of_elementsLeftKanIso X eQ ?_ G n
  apply (cancel_epi (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free))).mp
  have hnat := (elementsLeftKanAdjunction X).unit.naturality
    (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free))
  dsimp only [Functor.id_map, Functor.comp_map, whiskeringLeft_obj_map] at hnat
  have hπ : L.map (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free)) ≫ eQ.hom =
      eX.hom ≫ cokernel.π (whiskerRight U.ι AddCommGrpCat.free) := by
    simp [eQ]
  rw [← Category.assoc, hnat, Category.assoc, ← Functor.whiskerLeft_comp, hπ,
    Functor.whiskerLeft_comp, ← Category.assoc, relTautologicalSection, cokernel.π_desc,
    ← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun a ↦ ?_)
  have h := elementsLeftKan.ι_comp_desc X
    (M := (Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free)
    (fun z ↦ AddCommGrpCat.free.map (TypeCat.ofHom fun _ : PUnit.{w + 1} ↦ z)) a.val
  simpa [eX, elementsLeftKanAdjunction, elementsLeftKanFreeConstIso, tautologicalSection] using
    h.trans (Category.comp_id _).symm

end Slice

end CategoryTheory.Functor
