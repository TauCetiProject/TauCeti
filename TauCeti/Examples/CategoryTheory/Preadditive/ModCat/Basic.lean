/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ArrowQuiver
public import TauCeti.CategoryTheory.Preadditive.ModCat.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.CategoryTheory.Preadditive.Opposite
import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# Modules over the `k`-linear quiver `1 → 2` and over `ℤ`

Two checks on modules over a preadditive category, `TauCeti.ModCat C`.

**The quiver `1 → 2`.** Let `k` be a commutative ring and `TauCeti.ArrowQuiverCat k` the
`k`-linear path category of `1 → 2`. A module `F` over it is contravariant, so the arrow acts as an
additive map `F(2) → F(1)`. With the scalar actions of `k` on `F(1)` and `F(2)` given by
`r • 𝟙`, this map is `k`-linear: `TauCeti.ArrowQuiverCat.arrowLinearMap F` is the arrow action as
a morphism of `k`-modules, and `TauCeti.ArrowQuiverCat.map_smul_id_comp_map_arrow` is the
scalar-commutation identity behind it. Over the opposite category the arrow acts by a `k`-linear
map `V₁ → V₂` (`TauCeti.ArrowQuiverCat.arrowLinearMapOp`).

Conversely, every `k`-linear map `f : V₂ → V₁` is the arrow action of a module: in
`LinearMap.toArrowQuiverMod f` the values at `1` and `2` are identified with `V₁` and `V₂`
(`LinearMap.toArrowQuiverModOneEquiv`, `LinearMap.toArrowQuiverModTwoEquiv`), and under these
identifications the arrow acts as `f` and `r • 𝟙` as multiplication by `r`. Likewise every
`f : V₁ → V₂` gives the module `LinearMap.toArrowQuiverModOp f` over the opposite category; it is
obtained from the first construction through the vertex reversal `TauCeti.ArrowQuiverCat.rev`.
This file does not show that the two passages are mutually inverse up to isomorphism.

The two representable modules, which are projective, are `Hom(-, 1) = (0 → k)` and
`Hom(-, 2) = (k → k)`, the latter with a bijective arrow action
(`TauCeti.ArrowQuiverCat.isZero_yoneda_one_obj_two`,
`TauCeti.ArrowQuiverCat.yoneda_two_map_arrow_bijective`).

**The ring `ℤ`.** The module docstring of `TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic`
states that over the ring `ℤ`, seen as a preadditive category with one object, the free module `ℤ²`
is a finite sum of representable functors but not a quotient of a single one; this file proves it.
Over `SingleObj ℤᵐᵒᵖ`, whose modules are the abelian groups (`TauCeti.moduleCatEquivModCat`), `ℤ²`
is finitely presented by finite sums of representable functors
(`TauCeti.isFinitelyPresentedFunctor_intSquare`), but it is not a quotient of a single
representable functor, since `ℤ²` is not cyclic
(`CategoryTheory.SingleObj.not_exists_epi_preadditiveYoneda_obj_intSquare`). Finite biproducts in
`C` suffice for the single-representable form of finite presentation
(`TauCeti.isFinitelyPresentedFunctor_iff_exists_single`); this example shows that it can fail
without them.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace TauCeti.ArrowQuiverCat

variable {k : Type u} [CommRing k]

/-! ### Modules give `k`-linear maps -/

variable (F : ModCat.{v} (ArrowQuiverCat k)) (G : ModCat.{v} (ArrowQuiverCat k)ᵒᵖ)

/-- The action of the arrow `1 → 2` on a module `F`, as a `k`-linear map `F(2) → F(1)` between the
values with the scalar actions given by `r • 𝟙`. -/
noncomputable abbrev arrowLinearMap :
    (AdditiveFunctor.liftToModuleCat k F).obj (op (two k)) ⟶
      (AdditiveFunctor.liftToModuleCat k F).obj (op (one k)) :=
  (AdditiveFunctor.liftToModuleCat k F).map (arrow k).op

/-- The `k`-linear arrow map acts as the arrow action of `F`. -/
theorem arrowLinearMap_apply (x : (AdditiveFunctor.liftToModuleCat k F).obj (op (two k))) :
    (arrowLinearMap F).hom x = F.obj.map (arrow k).op x :=
  AdditiveFunctor.liftToModuleCat_map_apply k F _ x

/-- The action of the arrow on a module `G` over the opposite category, as a `k`-linear map
`G(1) → G(2)`. -/
noncomputable abbrev arrowLinearMapOp :
    (AdditiveFunctor.liftToModuleCat k G).obj (op (op (one k))) ⟶
      (AdditiveFunctor.liftToModuleCat k G).obj (op (op (two k))) :=
  (AdditiveFunctor.liftToModuleCat k G).map (arrow k).op.op

/-- The `k`-linear arrow map acts as the arrow action of `G`. -/
theorem arrowLinearMapOp_apply
    (x : (AdditiveFunctor.liftToModuleCat k G).obj (op (op (one k)))) :
    (arrowLinearMapOp G).hom x = G.obj.map (arrow k).op.op x :=
  AdditiveFunctor.liftToModuleCat_map_apply k G _ x

/-- The scalar-commutation identity for the arrow action of a module: `F(arrow)` commutes with
the actions of `r ∈ k` through `r • 𝟙`. It is the linearity of `arrowLinearMap F`. -/
theorem map_smul_id_comp_map_arrow (r : k) :
    F.obj.map (r • 𝟙 (two k)).op ≫ F.obj.map (arrow k).op =
      F.obj.map (arrow k).op ≫ F.obj.map (r • 𝟙 (one k)).op := by
  have h := (AdditiveFunctor.smulEnd k r F).hom.naturality (arrow k).op
  rw [AdditiveFunctor.smulEnd_hom_app, AdditiveFunctor.smulEnd_hom_app] at h
  exact h.symm

/-- The scalar-commutation identity for the arrow action of a module over the opposite category.
It is the linearity of `arrowLinearMapOp G`. -/
theorem map_arrow_comp_map_smul_id_of_op (r : k) :
    G.obj.map (arrow k).op.op ≫ G.obj.map (r • 𝟙 (two k)).op.op =
      G.obj.map (r • 𝟙 (one k)).op.op ≫ G.obj.map (arrow k).op.op := by
  have h := (AdditiveFunctor.smulEnd k r G).hom.naturality (arrow k).op.op
  rw [AdditiveFunctor.smulEnd_hom_app, AdditiveFunctor.smulEnd_hom_app] at h
  exact h

/-! ### Linear maps give modules -/

section Construction

variable {V₁ V₂ : Type v} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

private theorem val_eq_zero_of_vertex {X Y : ArrowQuiverCat k} (f : X ⟶ Y) (hY : Y.vertex = 0)
    (hX : X.vertex ≠ 0) : f.val = 0 :=
  val_eq_zero_of_lt f (by rw [hY]; exact Fin.pos_iff_ne_zero.mpr hX)

private theorem val_smul_id (r : k) (X : ArrowQuiverCat k) : Subtype.val (r • 𝟙 X) = r :=
  mul_one r

variable (V₁ V₂) in
/-- The copy of `V₁` (at `i = 0`) or of `V₂` (at `i = 1`) inside `V₁ × V₂`. -/
private def valueSubmodule (i : Fin 2) : Submodule k (V₁ × V₂) :=
  if i = 0 then LinearMap.range (LinearMap.inl k V₁ V₂) else LinearMap.range (LinearMap.inr k V₁ V₂)

private theorem mem_valueSubmodule {i : Fin 2} {x : V₁ × V₂} :
    x ∈ valueSubmodule (k := k) V₁ V₂ i ↔ if i = 0 then x.2 = 0 else x.1 = 0 := by
  unfold valueSubmodule
  split_ifs <;> simp [LinearMap.range_inl, LinearMap.range_inr]

/- The action of a morphism with coefficient `c` on the module of `f : V₂ → V₁`, as a map into the
value at the vertex `i`, the source of the morphism (the target of its action):
`c (a, b) = (c (a + f b), 0)` at `1` and `(0, c b)` at `2`. -/
private def contraAction (f : V₂ →ₗ[k] V₁) (i : Fin 2) (c : k) : (V₁ × V₂) →ₗ[k] (V₁ × V₂) :=
  if i = 0 then c • (LinearMap.inl k V₁ V₂ ∘ₗ (LinearMap.fst k V₁ V₂ + f ∘ₗ LinearMap.snd k V₁ V₂))
  else c • (LinearMap.inr k V₁ V₂ ∘ₗ LinearMap.snd k V₁ V₂)

private theorem contraAction_apply (f : V₂ →ₗ[k] V₁) (i : Fin 2) (c : k) (x : V₁ × V₂) :
    contraAction f i c x = if i = 0 then (c • (x.1 + f x.2), 0) else (0, c • x.2) := by
  unfold contraAction
  split_ifs <;> simp

private theorem contraAction_mem (f : V₂ →ₗ[k] V₁) (i : Fin 2) (c : k) (x : V₁ × V₂) :
    contraAction f i c x ∈ valueSubmodule (k := k) V₁ V₂ i := by
  rw [mem_valueSubmodule, contraAction_apply]
  split_ifs <;> simp

/-- The value at `1`, the copy of `V₁`, is `V₁`. -/
private def fstEquiv : valueSubmodule (k := k) V₁ V₂ 0 ≃+ V₁ where
  toFun x := x.val.1
  invFun a := ⟨(a, 0), mem_valueSubmodule.mpr (by simp)⟩
  left_inv x := Subtype.ext (Prod.ext rfl (by simpa using (mem_valueSubmodule.mp x.property).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The value at `2`, the copy of `V₂`, is `V₂`. -/
private def sndEquiv : valueSubmodule (k := k) V₁ V₂ 1 ≃+ V₂ where
  toFun x := x.val.2
  invFun b := ⟨(0, b), mem_valueSubmodule.mpr (by simp)⟩
  left_inv x := Subtype.ext (Prod.ext (by simpa using (mem_valueSubmodule.mp x.property).symm) rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl

end Construction

end TauCeti.ArrowQuiverCat

namespace LinearMap

open TauCeti TauCeti.ArrowQuiverCat

variable {k : Type u} [CommRing k] {V₁ V₂ : Type v} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- **The module of a `k`-linear map `f : V₂ → V₁`** over the quiver `1 → 2`. Its values are the
copies of `V₁` and `V₂` in `V₁ × V₂`; under the identifications `toArrowQuiverModOneEquiv` and
`toArrowQuiverModTwoEquiv`, the arrow acts as `f` and `r • 𝟙` as multiplication by `r`. -/
def toArrowQuiverMod (f : V₂ →ₗ[k] V₁) : ModCat.{v} (ArrowQuiverCat k) where
  obj :=
    { obj X := AddCommGrpCat.of (valueSubmodule V₁ V₂ X.unop.vertex)
      map g := AddCommGrpCat.ofHom ((contraAction f _ g.unop.val).restrict
        fun x _ ↦ contraAction_mem f _ _ x).toAddMonoidHom
      map_id X := by
        ext ⟨x, hx⟩ <;> rw [mem_valueSubmodule] at hx <;>
          simp [contraAction_apply] <;> split_ifs at hx ⊢ <;> simp_all
      map_comp {X Y Z} g h := by
        ext ⟨x, hx⟩ <;> rw [mem_valueSubmodule] at hx <;>
          simp [contraAction_apply, val_comp] <;> split_ifs at hx ⊢ <;>
          simp_all [val_eq_zero_of_vertex, smul_smul, mul_comm] }
  property := (additiveFunctor_iff _).2 ⟨fun {X Y} g g' ↦ by
    ext ⟨x, hx⟩ <;> simp [contraAction_apply] <;> split_ifs <;> simp [add_smul]
    abel⟩

/-- The value of `f.toArrowQuiverMod` at `1` is `V₁`. -/
noncomputable def toArrowQuiverModOneEquiv (f : V₂ →ₗ[k] V₁) :
    (f.toArrowQuiverMod).obj.obj (op (one k)) ≃+ V₁ :=
  fstEquiv

/-- The value of `f.toArrowQuiverMod` at `2` is `V₂`. -/
noncomputable def toArrowQuiverModTwoEquiv (f : V₂ →ₗ[k] V₁) :
    (f.toArrowQuiverMod).obj.obj (op (two k)) ≃+ V₂ :=
  sndEquiv

/-- In the module of `f`, the arrow acts as `f`. -/
@[simp]
theorem toArrowQuiverMod_map_arrow (f : V₂ →ₗ[k] V₁) (b : V₂) :
    f.toArrowQuiverModOneEquiv (((f.toArrowQuiverMod).obj.map (arrow k).op).hom
      (f.toArrowQuiverModTwoEquiv.symm b)) = f b := by
  -- By construction, a morphism acts on the copies by `contraAction`.
  change (contraAction f 0 (Subtype.val (arrow k)) (0, b)).1 = f b
  simp [contraAction_apply]

/-- In the module of `f`, `r • 𝟙` acts on the value at `1` as multiplication by `r`. -/
@[simp]
theorem toArrowQuiverMod_map_smul_one (f : V₂ →ₗ[k] V₁) (r : k) (a : V₁) :
    f.toArrowQuiverModOneEquiv (((f.toArrowQuiverMod).obj.map (r • 𝟙 (op (one k)))).hom
      (f.toArrowQuiverModOneEquiv.symm a)) = r • a := by
  -- By construction, a morphism acts on the copies by `contraAction`.
  change (contraAction f 0 (Subtype.val (r • 𝟙 (one k))) (a, 0)).1 = r • a
  simp [contraAction_apply, val_smul_id]

/-- In the module of `f`, `r • 𝟙` acts on the value at `2` as multiplication by `r`. -/
@[simp]
theorem toArrowQuiverMod_map_smul_two (f : V₂ →ₗ[k] V₁) (r : k) (b : V₂) :
    f.toArrowQuiverModTwoEquiv (((f.toArrowQuiverMod).obj.map (r • 𝟙 (op (two k)))).hom
      (f.toArrowQuiverModTwoEquiv.symm b)) = r • b := by
  -- By construction, a morphism acts on the copies by `contraAction`.
  change (contraAction f 1 (Subtype.val (r • 𝟙 (two k))) (0, b)).2 = r • b
  simp [contraAction_apply, val_smul_id]

/-- **The module over the opposite of the quiver `1 → 2` of a `k`-linear map `f : V₁ → V₂`**: the
module `f.toArrowQuiverMod` over the quiver (with the roles of `V₁` and `V₂` exchanged) read
through the vertex reversal `TauCeti.ArrowQuiverCat.rev`. -/
def toArrowQuiverModOp (f : V₁ →ₗ[k] V₂) : ModCat.{v} (ArrowQuiverCat k)ᵒᵖ :=
  ⟨unopUnop (ArrowQuiverCat k) ⋙ rev k ⋙ (f.toArrowQuiverMod).obj,
    (additiveFunctor_iff _).2 inferInstance⟩

/-- The value of `f.toArrowQuiverModOp` at `1` is `V₁`. -/
noncomputable def toArrowQuiverModOpOneEquiv (f : V₁ →ₗ[k] V₂) :
    (f.toArrowQuiverModOp).obj.obj (op (op (one k))) ≃+ V₁ :=
  f.toArrowQuiverModTwoEquiv

/-- The value of `f.toArrowQuiverModOp` at `2` is `V₂`. -/
noncomputable def toArrowQuiverModOpTwoEquiv (f : V₁ →ₗ[k] V₂) :
    (f.toArrowQuiverModOp).obj.obj (op (op (two k))) ≃+ V₂ :=
  f.toArrowQuiverModOneEquiv

/-- In the module of `f` over the opposite category, the arrow acts as `f`. -/
@[simp]
theorem toArrowQuiverModOp_map_arrow (f : V₁ →ₗ[k] V₂) (a : V₁) :
    f.toArrowQuiverModOpTwoEquiv (((f.toArrowQuiverModOp).obj.map (arrow k).op.op).hom
      (f.toArrowQuiverModOpOneEquiv.symm a)) = f a :=
  -- The reversal sends the arrow to the opposite of the arrow (`rev_map_arrow`).
  f.toArrowQuiverMod_map_arrow a

/-- In the module of `f` over the opposite category, `r • 𝟙` acts on the value at `1` as
multiplication by `r`. -/
@[simp]
theorem toArrowQuiverModOp_map_smul_one (f : V₁ →ₗ[k] V₂) (r : k) (a : V₁) :
    f.toArrowQuiverModOpOneEquiv (((f.toArrowQuiverModOp).obj.map (r • 𝟙 (op (op (one k))))).hom
      (f.toArrowQuiverModOpOneEquiv.symm a)) = r • a :=
  -- The reversal keeps coefficients and sends `1` to `2`.
  f.toArrowQuiverMod_map_smul_two r a

/-- In the module of `f` over the opposite category, `r • 𝟙` acts on the value at `2` as
multiplication by `r`. -/
@[simp]
theorem toArrowQuiverModOp_map_smul_two (f : V₁ →ₗ[k] V₂) (r : k) (b : V₂) :
    f.toArrowQuiverModOpTwoEquiv (((f.toArrowQuiverModOp).obj.map (r • 𝟙 (op (op (two k))))).hom
      (f.toArrowQuiverModOpTwoEquiv.symm b)) = r • b :=
  -- The reversal keeps coefficients and sends `2` to `1`.
  f.toArrowQuiverMod_map_smul_one r b

end LinearMap

namespace TauCeti.ArrowQuiverCat

variable {k : Type u} [CommRing k]

/-! ### The two projective representable modules -/

/-- The representable module `Hom(-, 1)` vanishes at `2`, so `Hom(-, 1) = (0 → k)`. -/
theorem isZero_yoneda_one_obj_two :
    IsZero (((ModCat.yoneda (ArrowQuiverCat k)).obj (one k)).obj.obj (op (two k))) :=
  @AddCommGrpCat.isZero_of_subsingleton _ (inferInstanceAs (Subsingleton (two k ⟶ one k)))

/-- The representable module `Hom(-, 2)` is `k → k`: the arrow acts by `x ↦ arrow ≫ x`, which is
the identification of `Hom(2, 2)` with `k` followed by the inverse identification of `Hom(1, 2)`
with `k`. -/
theorem yoneda_two_map_arrow_bijective :
    Function.Bijective
      (((ModCat.yoneda (ArrowQuiverCat k)).obj (two k)).obj.map (arrow k).op).hom := by
  have h12 : (one k).vertex ≤ (two k).vertex := show (0 : Fin 2) ≤ 1 by decide
  have hmap (x : two k ⟶ two k) :
      (((ModCat.yoneda (ArrowQuiverCat k)).obj (two k)).obj.map (arrow k).op).hom x =
        arrow k ≫ x :=
    preadditiveYoneda_obj_map_apply (arrow k).op x
  have h : ⇑(((ModCat.yoneda (ArrowQuiverCat k)).obj (two k)).obj.map (arrow k).op).hom =
      (homLinearEquiv h12).symm ∘ homLinearEquiv (X := two k) (Y := two k) le_rfl := by
    funext (x : two k ⟶ two k)
    refine (hmap x).trans ((homLinearEquiv h12).injective ?_)
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply, homLinearEquiv_apply,
      homLinearEquiv_apply, val_comp, val_arrow, mul_one]
  rw [h]
  exact (homLinearEquiv _).symm.bijective.comp (homLinearEquiv _).bijective

end TauCeti.ArrowQuiverCat

namespace TauCeti

/-! ### `ℤ²` over `SingleObj ℤᵐᵒᵖ` -/

/-- The free abelian group `ℤ²` as a module over the one-object category `SingleObj ℤᵐᵒᵖ`. -/
noncomputable abbrev intSquare : ModCat.{0} (SingleObj ℤᵐᵒᵖ) :=
  (moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ (Fin 2 → ℤ))

/-- `ℤ²` is finitely presented by finite sums of representable functors. -/
theorem isFinitelyPresentedFunctor_intSquare : IsFinitelyPresentedFunctor intSquare.obj :=
  (ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff _).mpr inferInstance

end TauCeti

namespace CategoryTheory.SingleObj

open TauCeti

/-- `ℤ²` is not a quotient of a single representable functor: such a quotient map would make the
group `ℤ²` cyclic. -/
theorem not_exists_epi_preadditiveYoneda_obj_intSquare (Y : SingleObj ℤᵐᵒᵖ) :
    ¬ ∃ p : preadditiveYoneda.obj Y ⟶ intSquare.obj, Epi p := by
  rintro ⟨p, hp⟩
  let h : ℤᵐᵒᵖ →+ (Fin 2 → ℤ) := (p.app (op Y)).hom
  have hs : Function.Surjective h := (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  let e := (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv
  have : IsAddCyclic (ℤ × ℤ) := isAddCyclic_of_surjective
    (e.toAddMonoidHom.comp (h.comp (MulOpposite.opAddEquiv : ℤ ≃+ ℤᵐᵒᵖ).toAddMonoidHom))
    (e.surjective.comp (hs.comp (MulOpposite.opAddEquiv : ℤ ≃+ ℤᵐᵒᵖ).surjective))
  exact not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ this

end CategoryTheory.SingleObj
