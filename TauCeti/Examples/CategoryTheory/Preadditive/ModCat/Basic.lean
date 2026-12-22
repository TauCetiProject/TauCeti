/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ArrowQuiver
public import TauCeti.CategoryTheory.Preadditive.ModCat.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
public import TauCeti.CategoryTheory.Preadditive.ModCat.Semiperfect
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.CategoryTheory.Preadditive.Opposite

/-!
# Modules over the `k`-linear quiver `1 → 2` and over `ℤ`

Two checks on modules over a preadditive category, `TauCeti.ModCat C`.

**The quiver `1 → 2`.** Let `k` be a commutative ring and `TauCeti.ArrowQuiverCat k` the
`k`-linear path category of `1 → 2`. A module `F` over it is contravariant, so the arrow acts as an
additive map `F(2) → F(1)`. With the scalar actions of `k` on `F(1)` and `F(2)` given by
`r • 𝟙`, this map is `k`-linear: `TauCeti.ArrowQuiverCat.arrowLinearMap F` is the arrow action as
a morphism of `k`-modules, and `TauCeti.ArrowQuiverCat.map_smul_id_comp_map_arrow` is the
scalar-commutation identity behind it. Over the opposite category the arrow acts by a `k`-linear
map `V₁ → V₂` (`TauCeti.ArrowQuiverCat.arrowLinearMapOp`), the arrow map of the module
`TauCeti.ArrowQuiverCat.revMod G` read through the vertex reversal.

Conversely, every `k`-linear map `f : V₂ → V₁` is the arrow action of a module: in
`LinearMap.toArrowQuiverMod f` the values at `1` and `2` are identified with `V₁` and `V₂`
(`LinearMap.toArrowQuiverModOneEquiv`, `LinearMap.toArrowQuiverModTwoEquiv`), and under these
identifications the arrow acts as `f` and `r • 𝟙` as multiplication by `r`. Likewise every
`f : V₁ → V₂` gives the module `LinearMap.toArrowQuiverModOp f` over the opposite category; it is
obtained from the first construction through the vertex reversal `TauCeti.ArrowQuiverCat.rev`.

Every module is recovered from its arrow map: `TauCeti.ArrowQuiverCat.isoToArrowQuiverMod F` is an
isomorphism `F ≅ (arrowLinearMap F).hom.toArrowQuiverMod` whose components at `1` and `2` become
the identity after applying the value identifications with `V₁` and `V₂`, and
`TauCeti.ArrowQuiverCat.isoToArrowQuiverModOp G` is the same statement over the opposite category.
So every module over the quiver is isomorphic to one constructed from a linear map
`V₂ → V₁`, and every module over the opposite category to one constructed from a linear map
`V₁ → V₂`.

The two representable modules, which are projective, are `Hom(-, 1) = (0 → k)` and
`Hom(-, 2) = (k → k)`, the latter with a bijective arrow action
(`TauCeti.ArrowQuiverCat.isZero_yoneda_one_obj_two`,
`TauCeti.ArrowQuiverCat.yoneda_two_map_arrow_bijective`).
When `k` is local, both vertices have local endomorphism ring `k`, so every finitely generated
projective module is a finite sum of these two representables
(`TauCeti.ArrowQuiverCat.isFiniteFree_of_proj`). More generally, when `k` is semiperfect, the
finitely generated projective modules form a Krull-Schmidt category
(`TauCeti.ArrowQuiverCat.isKrullSchmidt_proj`).

**The ring `ℤ`.** The module docstring of `TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic`
cites the free module `ℤ²` over the ring `ℤ`, seen as a preadditive category with one object. This
file proves the two facts about it: it is finitely presented by finite sums of representable
functors, and no single representable functor maps onto it. Over `SingleObj ℤᵐᵒᵖ`, whose modules
are the abelian groups (`TauCeti.moduleCatEquivModCat`), `ℤ²` is finitely presented by finite sums
of representable functors (`TauCeti.isFinitelyPresentedFunctor_intSquare`), but no representable
functor has an epimorphism onto it, since `ℤ²` is not cyclic
(`CategoryTheory.SingleObj.not_exists_epi_preadditiveYoneda_obj_intSquare`). Finite biproducts in
`C` suffice for the single-representable form of finite presentation
(`TauCeti.isFinitelyPresentedFunctor_iff_exists_single`); this example shows that it can fail
without them. The other finite-presentation conditions also hold for `ℤ²`: it is the cokernel of
a morphism between finitely generated projective modules (`TauCeti.presented_proj_intSquare`), it
is finitely presentable in the module category (`TauCeti.isFinitelyPresentable_intSquare`), and
the abelian group `Fin 2 → ℤ` is a finitely presented `ℤ`-module (a Mathlib instance).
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

/-- A module `G` over the opposite category read through the vertex reversal: a module over the
quiver whose value at `1` is `G(2)` and whose value at `2` is `G(1)`. -/
abbrev revMod : ModCat.{v} (ArrowQuiverCat k) :=
  ⟨(rev k).op ⋙ G.obj, (additiveFunctor_iff _).2 inferInstance⟩

/-- The action of the arrow on a module `G` over the opposite category, as a `k`-linear map
`G(1) → G(2)`: the arrow map of `revMod G`. -/
noncomputable abbrev arrowLinearMapOp :
    (AdditiveFunctor.liftToModuleCat k (revMod G)).obj (op (two k)) ⟶
      (AdditiveFunctor.liftToModuleCat k (revMod G)).obj (op (one k)) :=
  arrowLinearMap (revMod G)

/-- The `k`-linear arrow map acts as the arrow action of `G`. -/
theorem arrowLinearMapOp_apply (x : G.obj.obj (op (op (one k)))) :
    (arrowLinearMapOp G).hom x = G.obj.map (arrow k).op.op x :=
  -- The reversal sends the arrow to the opposite of the arrow (`rev_map_arrow`).
  arrowLinearMap_apply (revMod G) x

/-- The scalars act on the values of `G` through `revMod G` by `r • 𝟙`. -/
theorem revMod_smul {X : ArrowQuiverCat k} (r : k)
    (x : (AdditiveFunctor.liftToModuleCat k (revMod G)).obj (op X)) :
    r • x = G.obj.map (r • 𝟙 (⟨X.vertex.rev⟩ : ArrowQuiverCat k)).op.op x := by
  rw [AdditiveFunctor.liftToModuleCat_smul]
  rfl

/-- The scalar-commutation identity for the arrow action of a module: `F(arrow)` commutes with
the actions of `r ∈ k` through `r • 𝟙`. It is the linearity of `arrowLinearMap F`. -/
theorem map_smul_id_comp_map_arrow (r : k) :
    F.obj.map (r • 𝟙 (two k)).op ≫ F.obj.map (arrow k).op =
      F.obj.map (arrow k).op ≫ F.obj.map (r • 𝟙 (one k)).op :=
  F.obj.map_smul_id_comp_map (arrow k).op r

/-- The scalar-commutation identity for the arrow action of a module over the opposite category.
It is the linearity of `arrowLinearMapOp G`. -/
theorem map_arrow_comp_map_smul_id_of_op (r : k) :
    G.obj.map (arrow k).op.op ≫ G.obj.map (r • 𝟙 (two k)).op.op =
      G.obj.map (r • 𝟙 (one k)).op.op ≫ G.obj.map (arrow k).op.op :=
  (G.obj.map_smul_id_comp_map (arrow k).op.op r).symm

/-! ### Linear maps give modules -/

section Construction

variable {V₁ V₂ : Type v} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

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
private def fstEquiv : valueSubmodule (k := k) V₁ V₂ 0 ≃+ V₁ :=
  ((LinearEquiv.ofEq _ _ (by simp [valueSubmodule])).trans (LinearEquiv.ofLeftInverse
    (f := LinearMap.inl k V₁ V₂) (g := Prod.fst) fun _ ↦ rfl).symm).toAddEquiv

/-- The value at `2`, the copy of `V₂`, is `V₂`. -/
private def sndEquiv : valueSubmodule (k := k) V₁ V₂ 1 ≃+ V₂ :=
  ((LinearEquiv.ofEq _ _ (by simp [valueSubmodule])).trans (LinearEquiv.ofLeftInverse
    (f := LinearMap.inr k V₁ V₂) (g := Prod.snd) fun _ ↦ rfl).symm).toAddEquiv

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
          simp_all [val_eq_zero_of_lt, Fin.pos_iff_ne_zero, smul_smul, mul_comm] }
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
  simp [contraAction_apply]

/-- In the module of `f`, `r • 𝟙` acts on the value at `2` as multiplication by `r`. -/
@[simp]
theorem toArrowQuiverMod_map_smul_two (f : V₂ →ₗ[k] V₁) (r : k) (b : V₂) :
    f.toArrowQuiverModTwoEquiv (((f.toArrowQuiverMod).obj.map (r • 𝟙 (op (two k)))).hom
      (f.toArrowQuiverModTwoEquiv.symm b)) = r • b := by
  -- By construction, a morphism acts on the copies by `contraAction`.
  change (contraAction f 1 (Subtype.val (r • 𝟙 (two k))) (0, b)).2 = r • b
  simp [contraAction_apply]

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

/-! ### Every module is the module of its arrow map -/

section Classification

/- The morphisms `1 ⟶ X` and `2 ⟶ X`, each with coefficient `1` when `X` equals its named vertex
`1` or `2` and `0` otherwise. They give the coordinates of the values of a module. -/
private def fromOne (X : ArrowQuiverCat k) : one k ⟶ X :=
  ⟨if X.vertex = 0 then 1 else 0, mem_homSubmodule_of_le (Fin.zero_le _) _⟩

private def fromTwo (X : ArrowQuiverCat k) : two k ⟶ X :=
  ⟨if X.vertex = 0 then 0 else 1, by
    split_ifs with h
    · exact zero_mem _
    · exact mem_homSubmodule_of_le (Fin.one_le_of_ne_zero h) 1⟩

variable (F : ModCat.{v} (ArrowQuiverCat k))

private theorem map_map {X Y Z : ArrowQuiverCat k} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : F.obj.obj (op Z)) : F.obj.map a.op (F.obj.map b.op x) = F.obj.map (a ≫ b).op x := by
  rw [op_comp, F.obj.map_comp]
  rfl

private theorem map_add_apply {X Y : ArrowQuiverCat k} (a b : X ⟶ Y) (x : F.obj.obj (op Y)) :
    F.obj.map (a + b).op x = F.obj.map a.op x + F.obj.map b.op x := by
  rw [op_add, F.obj.map_add]
  rfl

private theorem map_eq_of_val_eq {X Y : ArrowQuiverCat k} {a b : X ⟶ Y} (h : a.val = b.val)
    (x : F.obj.obj (op Y)) : F.obj.map a.op x = F.obj.map b.op x := by
  rw [Subtype.ext h]

private theorem map_eq_zero_of_val {X Y : ArrowQuiverCat k} {a : X ⟶ Y} (h : a.val = 0)
    (x : F.obj.obj (op Y)) : F.obj.map a.op x = 0 := by
  rw [show a = 0 from Subtype.ext h, op_zero, F.obj.map_zero]
  rfl

private theorem map_eq_self_of_val {X : ArrowQuiverCat k} {a : X ⟶ X} (h : a.val = 1)
    (x : F.obj.obj (op X)) : F.obj.map a.op x = x := by
  rw [show a = 𝟙 X from Subtype.ext h, op_id, F.obj.map_id]
  rfl

private theorem smul_eq_map {X : ArrowQuiverCat k} (r : k)
    (x : (AdditiveFunctor.liftToModuleCat k F).obj (op X)) :
    r • x = F.obj.map (r • 𝟙 X).op x := by
  rw [AdditiveFunctor.liftToModuleCat_smul, Linear.op_smul, op_id]

/-- The value of `F` at `X` is the copy of its value at `1` or `2` in the module of the arrow
map of `F`: the inverse of `toArrowQuiverModOneEquiv` or of `toArrowQuiverModTwoEquiv`. -/
private noncomputable def valueEquiv : (X : ArrowQuiverCat k) →
    F.obj.obj (op X) ≃+ valueSubmodule (k := k) ((AdditiveFunctor.liftToModuleCat k F).obj
      (op (one k))) ((AdditiveFunctor.liftToModuleCat k F).obj (op (two k))) X.vertex
  | ⟨0⟩ => (arrowLinearMap F).hom.toArrowQuiverModOneEquiv.symm
  | ⟨1⟩ => (arrowLinearMap F).hom.toArrowQuiverModTwoEquiv.symm

/- The coordinates of `valueEquiv F X x` are the images of `x` under `fromOne X` and
`fromTwo X`. -/
private theorem val_valueEquiv (X : ArrowQuiverCat k) (x : F.obj.obj (op X)) :
    (valueEquiv F X x).val = (F.obj.map (fromOne X).op x, F.obj.map (fromTwo X).op x) := by
  obtain ⟨i⟩ := X
  fin_cases i
  · exact (Prod.ext (map_eq_self_of_val F (by simp [fromOne]) x)
      (map_eq_zero_of_val F (by simp [fromTwo]) x)).symm
  · exact (Prod.ext (map_eq_zero_of_val F (by simp [fromOne]) x)
      (map_eq_self_of_val F (by simp [fromTwo]) x)).symm

/-- **Every module over the quiver `1 → 2` is the module of its arrow map**: `F` is isomorphic to
`(arrowLinearMap F).hom.toArrowQuiverMod`; its components at `1` and `2` become the identity after
applying the value identifications (`isoToArrowQuiverMod_hom_one`, `isoToArrowQuiverMod_hom_two`).
-/
noncomputable def isoToArrowQuiverMod : F ≅ (arrowLinearMap F).hom.toArrowQuiverMod :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦ (valueEquiv F X.unop).toAddCommGrpIso)
    fun {X Y} g ↦ by
      ext x
      refine Subtype.ext ?_
      -- The components are `valueEquiv`; `toArrowQuiverMod` acts by `contraAction`.
      change (valueEquiv F Y.unop (F.obj.map g.unop.op x)).val =
        contraAction (arrowLinearMap F).hom Y.unop.vertex g.unop.val (valueEquiv F X.unop x).val
      rw [val_valueEquiv, val_valueEquiv]
      -- The coordinates lie in the values of `F`, the carriers of `V₁` and `V₂`.
      change (F.obj.map (fromOne Y.unop).op (F.obj.map g.unop.op x),
          F.obj.map (fromTwo Y.unop).op (F.obj.map g.unop.op x)) =
        contraAction (arrowLinearMap F).hom Y.unop.vertex g.unop.val
          (F.obj.map (fromOne X.unop).op x, F.obj.map (fromTwo X.unop).op x)
      rw [contraAction_apply, map_map, map_map]
      split_ifs with hY
      · refine Prod.ext ?_ (map_eq_zero_of_val F (by simp [val_comp, fromTwo, hY]) x)
        dsimp only
        rw [arrowLinearMap_apply F (F.obj.map (fromTwo X.unop).op x), smul_eq_map F (X := one k)]
        refine (map_eq_of_val_eq F (b := (g.unop.val • 𝟙 (one k)) ≫ fromOne X.unop +
          (g.unop.val • 𝟙 (one k)) ≫ arrow k ≫ fromTwo X.unop) ?_ x).trans ?_
        · simp only [val_add, val_comp, val_arrow, val_smul_id]
          simp only [fromOne, fromTwo, hY]
          split_ifs <;> ring
        · rw [map_add_apply, ← map_map, ← map_map, ← map_map]
          exact (map_add _ _ _).symm
      · refine Prod.ext (map_eq_zero_of_val F (by simp [val_comp, fromOne, hY]) x) ?_
        dsimp only
        rw [smul_eq_map F (X := two k) _ (F.obj.map (fromTwo X.unop).op x), map_map]
        refine map_eq_of_val_eq F ?_ x
        rw [val_comp, val_comp, val_smul_id]
        by_cases hX : X.unop.vertex = 0
        · rw [val_eq_zero_of_lt g.unop (by rw [hX]; exact Fin.pos_iff_ne_zero.mpr hY)]
          simp [fromTwo, hX]
        · simp only [fromTwo, hY, hX, ↓reduceIte, mul_one, one_mul])

/-- The component of `isoToArrowQuiverMod F` at `1`, followed by the identification with `V₁`, is
the identity. -/
@[simp]
theorem isoToArrowQuiverMod_hom_one (x : F.obj.obj (op (one k))) :
    (arrowLinearMap F).hom.toArrowQuiverModOneEquiv
      (((isoToArrowQuiverMod F).hom.hom.app (op (one k))).hom x) = x :=
  (arrowLinearMap F).hom.toArrowQuiverModOneEquiv.apply_symm_apply x

/-- The component of `isoToArrowQuiverMod F` at `2`, followed by the identification with `V₂`, is
the identity. -/
@[simp]
theorem isoToArrowQuiverMod_hom_two (x : F.obj.obj (op (two k))) :
    (arrowLinearMap F).hom.toArrowQuiverModTwoEquiv
      (((isoToArrowQuiverMod F).hom.hom.app (op (two k))).hom x) = x :=
  (arrowLinearMap F).hom.toArrowQuiverModTwoEquiv.apply_symm_apply x

/- The components of the double reversal at `1` and `2` are identities, as their coefficients
are `1`. -/
private theorem revRevIso_inv_app_one :
    (revRevIso k).inv.app (op (op (one k))) = 𝟙 (op (op (one k))) :=
  Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (Subtype.ext (val_revRevIso_inv_app _)))

private theorem revRevIso_inv_app_two :
    (revRevIso k).inv.app (op (op (two k))) = 𝟙 (op (op (two k))) :=
  Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (Subtype.ext (val_revRevIso_inv_app _)))

/-- **Every module over the opposite of the quiver `1 → 2` is the module of its arrow map**: `G`
is isomorphic to `(arrowLinearMapOp G).hom.toArrowQuiverModOp`. It is `isoToArrowQuiverMod`
transported along the vertex reversal. -/
noncomputable def isoToArrowQuiverModOp (G : ModCat.{v} (ArrowQuiverCat k)ᵒᵖ) :
    G ≅ (arrowLinearMapOp G).hom.toArrowQuiverModOp :=
  ObjectProperty.isoMk _ (G.obj.leftUnitor.symm ≪≫
    Functor.isoWhiskerRight (revRevIso k).symm G.obj ≪≫
    Functor.isoWhiskerLeft (unopUnop (ArrowQuiverCat k) ⋙ rev k)
      ((ObjectProperty.ι _).mapIso (isoToArrowQuiverMod (revMod G))))

/-- The component of `isoToArrowQuiverModOp G` at `1`, followed by the identification with `V₁`,
is the identity. -/
@[simp]
theorem isoToArrowQuiverModOp_hom_one (G : ModCat.{v} (ArrowQuiverCat k)ᵒᵖ)
    (x : G.obj.obj (op (op (one k)))) :
    (arrowLinearMapOp G).hom.toArrowQuiverModOpOneEquiv
      (((isoToArrowQuiverModOp G).hom.hom.app (op (op (one k)))).hom x) = x := by
  -- The component is `G` of the double reversal followed by that of `isoToArrowQuiverMod`.
  change (arrowLinearMap (revMod G)).hom.toArrowQuiverModTwoEquiv
    (((isoToArrowQuiverMod (revMod G)).hom.hom.app (op (two k))).hom
      (G.obj.map ((revRevIso k).inv.app (op (op (one k)))) x)) = x
  rw [show G.obj.map ((revRevIso k).inv.app (op (op (one k)))) = 𝟙 _ by
    rw [revRevIso_inv_app_one]; exact G.obj.map_id _]
  exact isoToArrowQuiverMod_hom_two (revMod G) x

/-- The component of `isoToArrowQuiverModOp G` at `2`, followed by the identification with `V₂`,
is the identity. -/
@[simp]
theorem isoToArrowQuiverModOp_hom_two (G : ModCat.{v} (ArrowQuiverCat k)ᵒᵖ)
    (x : G.obj.obj (op (op (two k)))) :
    (arrowLinearMapOp G).hom.toArrowQuiverModOpTwoEquiv
      (((isoToArrowQuiverModOp G).hom.hom.app (op (op (two k)))).hom x) = x := by
  -- The component is `G` of the double reversal followed by that of `isoToArrowQuiverMod`.
  change (arrowLinearMap (revMod G)).hom.toArrowQuiverModOneEquiv
    (((isoToArrowQuiverMod (revMod G)).hom.hom.app (op (one k))).hom
      (G.obj.map ((revRevIso k).inv.app (op (op (two k)))) x)) = x
  rw [show G.obj.map ((revRevIso k).inv.app (op (op (two k)))) = 𝟙 _ by
    rw [revRevIso_inv_app_two]; exact G.obj.map_id _]
  exact isoToArrowQuiverMod_hom_one (revMod G) x

end Classification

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
  have h12 : (one k).vertex ≤ (two k).vertex := Fin.zero_le _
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

/-! ### Finitely generated projective modules over a local or semiperfect ring -/

/-- Over a local ring `k`, every finitely generated projective module over the quiver `1 → 2` is
a finite sum of the representable modules `Hom(-, 1)` and `Hom(-, 2)`. -/
theorem isFiniteFree_of_proj [IsLocalRing k] {F : ModCat.{u} (ArrowQuiverCat k)}
    (hF : ModCat.proj (ArrowQuiverCat k) F) : ModCat.isFiniteFree (ArrowQuiverCat k) F :=
  (ModCat.proj_eq_isFiniteFree (C := ArrowQuiverCat k) fun _ ↦ inferInstance).le F hF

/-- Over a semiperfect ring `k` (for instance a local ring), the finitely generated projective
modules over the quiver `1 → 2` form a Krull-Schmidt category. -/
theorem isKrullSchmidt_proj [IsSemiperfectRing k] :
    IsKrullSchmidt (ModCat.proj (ArrowQuiverCat k)).FullSubcategory :=
  (ModCat.isSemiperfectCategory_iff_isKrullSchmidt_proj (C := ArrowQuiverCat k)).1
    ⟨fun X ↦ (endRingEquiv X).symm.isSemiperfectRing⟩

end TauCeti.ArrowQuiverCat

namespace TauCeti

/-! ### `ℤ²` over `SingleObj ℤᵐᵒᵖ` -/

/-- The free abelian group `ℤ²` as a module over the one-object category `SingleObj ℤᵐᵒᵖ`. -/
noncomputable abbrev intSquare : ModCat.{0} (SingleObj ℤᵐᵒᵖ) :=
  (moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ (Fin 2 → ℤ))

/-- `ℤ²` is finitely presented by finite sums of representable functors. -/
theorem isFinitelyPresentedFunctor_intSquare : IsFinitelyPresentedFunctor intSquare.obj :=
  (ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff _).mpr inferInstance

/-- `ℤ²` is the cokernel of a morphism between finitely generated projective modules. -/
theorem presented_proj_intSquare : (ModCat.proj (SingleObj ℤᵐᵒᵖ)).presented intSquare :=
  ((ModCat.isFinitelyPresentedFunctor_tfae intSquare).out 2 1).1
    isFinitelyPresentedFunctor_intSquare

/-- `ℤ²` is a finitely presentable object of the module category. -/
theorem isFinitelyPresentable_intSquare : IsFinitelyPresentable.{0} intSquare :=
  ((ModCat.isFinitelyPresentedFunctor_tfae intSquare).out 2 3).1
    isFinitelyPresentedFunctor_intSquare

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
