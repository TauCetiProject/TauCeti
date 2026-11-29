/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Linear.Basic
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Modules over the `k`-linear quiver `1 → 2` and over `ℤ`

Two checks on modules over a preadditive category, `TauCeti.ModCat C`.

**The quiver `1 → 2`.** For a commutative ring `k`, the `k`-linear path category
`TauCeti.ArrowQuiverCat k` of the quiver `1 → 2` has two objects `1` and `2`, morphism modules
`Hom(1, 1) = Hom(2, 2) = Hom(1, 2) = k` and `Hom(2, 1) = 0`, and composition given by
multiplication in `k`. A module `F` over it is contravariant, so the arrow `1 → 2` acts as an
additive map `F(2) → F(1)`, compatible with the actions of `k` on `F(1)` and `F(2)` through the
scalar multiples of the identities (`TauCeti.ArrowQuiverCat.map_smul_id_comp_map_arrow`): a module
is a `k`-linear map `V₂ → V₁`. A module over the opposite category is a `k`-linear map `V₁ → V₂`
(`TauCeti.ArrowQuiverCat.map_arrow_comp_map_smul_id_of_op`). The two representable modules, which
are projective, are `Hom(-, 1) = (0 → k)` and `Hom(-, 2) = (k → k)`, the latter with a bijective
map (`TauCeti.ArrowQuiverCat.isZero_yoneda_one_obj_two`,
`TauCeti.ArrowQuiverCat.bijective_yoneda_two_map_arrow`).

**The ring `ℤ`.** Over the one-object category `SingleObj ℤᵐᵒᵖ`, whose modules are the abelian
groups (`TauCeti.moduleCatEquivModCat`), the free module `ℤ²` is finitely presented by finite sums
of representable functors (`TauCeti.isFinitelyPresentedFunctor_intSquare`), but it is not a
quotient of a single representable functor, since `ℤ²` is not cyclic
(`TauCeti.not_exists_epi_preadditiveYoneda_obj_intSquare`). So the single-representable form of
finite presentation needs finite biproducts in `C`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace TauCeti

/-! ### The `k`-linear path category of `1 → 2` -/

/-- The objects `1` and `2` of the `k`-linear path category of the quiver `1 → 2`. The vertex `1`
is `0 : Fin 2` and the vertex `2` is `1 : Fin 2`. -/
structure ArrowQuiverCat (k : Type u) where
  /-- The vertex, as an element of `Fin 2`. -/
  vertex : Fin 2

namespace ArrowQuiverCat

variable (k : Type u) [CommRing k]

/-- The morphisms from the vertex `i` to the vertex `j`, as a submodule of `k`: all of `k` when
`i ≤ j`, and `0` otherwise. -/
def homSubmodule (i j : Fin 2) : Submodule k k := if j < i then ⊥ else ⊤

variable {k}

theorem mem_homSubmodule_of_le {i j : Fin 2} (h : i ≤ j) (x : k) : x ∈ homSubmodule k i j := by
  simp [homSubmodule, not_lt.mpr h]

theorem eq_zero_of_mem_homSubmodule {i j : Fin 2} (h : j < i) {x : k}
    (hx : x ∈ homSubmodule k i j) : x = 0 := by
  simpa [homSubmodule, h] using hx

theorem mul_mem_homSubmodule {i j l : Fin 2} {x y : k} (hx : x ∈ homSubmodule k i j)
    (hy : y ∈ homSubmodule k j l) : y * x ∈ homSubmodule k i l := by
  by_cases hli : l < i
  · by_cases hji : j < i
    · rw [eq_zero_of_mem_homSubmodule hji hx, mul_zero]
      exact zero_mem _
    · rw [eq_zero_of_mem_homSubmodule (lt_of_lt_of_le hli (not_lt.mp hji)) hy, zero_mul]
      exact zero_mem _
  · exact mem_homSubmodule_of_le (not_lt.mp hli) _

variable (k)

/-- The `k`-linear path category of the quiver `1 → 2`: composition is multiplication in `k`. -/
instance category : Category.{u} (ArrowQuiverCat k) where
  Hom X Y := homSubmodule k X.vertex Y.vertex
  id _ := ⟨1, mem_homSubmodule_of_le le_rfl 1⟩
  comp f g := ⟨g.val * f.val, mul_mem_homSubmodule f.property g.property⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

variable {k} in
/-- The underlying element of `k` of a composite is the product. -/
@[simp]
theorem val_comp {X Y Z : ArrowQuiverCat k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subtype.val (f ≫ g) = Subtype.val g * Subtype.val f :=
  (rfl)

instance preadditive : Preadditive (ArrowQuiverCat k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule k X.vertex Y.vertex))
  add_comp _ _ _ f f' g := Subtype.ext (mul_add g.val f.val f'.val)
  comp_add _ _ _ f g g' := Subtype.ext (add_mul g.val g'.val f.val)

instance linear : Linear k (ArrowQuiverCat k) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule k X.vertex Y.vertex))
  smul_comp _ _ _ r f g := Subtype.ext (mul_smul_comm r g.val f.val)
  comp_smul _ _ _ f r g := Subtype.ext (smul_mul_assoc r g.val f.val)

/-- The vertex `1`. -/
abbrev one : ArrowQuiverCat k := ⟨0⟩

/-- The vertex `2`. -/
abbrev two : ArrowQuiverCat k := ⟨1⟩

/-- The arrow `1 → 2`. -/
def arrow : one k ⟶ two k := ⟨1, mem_homSubmodule_of_le (show (0 : Fin 2) ≤ 1 by decide) 1⟩

/-- The arrow is `1 ∈ k`. -/
@[simp]
theorem val_arrow : Subtype.val (arrow k) = 1 :=
  (rfl)

/-- There are no nonzero morphisms from `2` to `1`. -/
instance : Subsingleton (two k ⟶ one k) :=
  have h : (0 : Fin 2) < 1 := by decide
  ⟨fun f g ↦ Subtype.ext ((eq_zero_of_mem_homSubmodule h f.property).trans
    (eq_zero_of_mem_homSubmodule h g.property).symm)⟩

/-- The morphisms between two vertices `X ≤ Y` form the `k`-module `k`. -/
noncomputable def homLinearEquiv {X Y : ArrowQuiverCat k} (h : X.vertex ≤ Y.vertex) :
    (X ⟶ Y) ≃ₗ[k] k :=
  (LinearEquiv.ofEq _ ⊤ (by simp [homSubmodule, not_lt.mpr h])).trans Submodule.topEquiv

/-! ### Modules: `k`-linear maps `V₂ → V₁` -/

/-- **A module over the quiver `1 → 2` is a `k`-linear map `V₂ → V₁`.** The action of the arrow
`1 → 2` is a map `F(2) → F(1)`, and it commutes with the actions of `r ∈ k` through `r • 𝟙`. -/
theorem map_smul_id_comp_map_arrow (F : ModCat.{u} (ArrowQuiverCat k)) (r : k) :
    F.obj.map (r • 𝟙 (two k)).op ≫ F.obj.map (arrow k).op =
      F.obj.map (arrow k).op ≫ F.obj.map (r • 𝟙 (one k)).op := by
  rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- **A module over the opposite of the quiver `1 → 2` is a `k`-linear map `V₁ → V₂`.** The action
of the arrow is a map `G(1) → G(2)`, commuting with the actions of `r ∈ k` through `r • 𝟙`. -/
theorem map_arrow_comp_map_smul_id_of_op (G : ModCat.{u} (ArrowQuiverCat k)ᵒᵖ) (r : k) :
    G.obj.map (arrow k).op.op ≫ G.obj.map (r • 𝟙 (two k)).op.op =
      G.obj.map (r • 𝟙 (one k)).op.op ≫ G.obj.map (arrow k).op.op := by
  rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp, ← op_comp, ← op_comp,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-! ### The two projective representable modules -/

/-- The representable module `Hom(-, 1)` vanishes at `2`, so `Hom(-, 1) = (0 → k)`. -/
theorem isZero_yoneda_one_obj_two :
    IsZero (((ModCat.yoneda (ArrowQuiverCat k)).obj (one k)).obj.obj (op (two k))) :=
  @AddCommGrpCat.isZero_of_subsingleton _ (inferInstanceAs (Subsingleton (two k ⟶ one k)))

/-- The representable module `Hom(-, 2)` is `k → k`: the arrow acts by the bijection
`Hom(2, 2) → Hom(1, 2)`, `x ↦ arrow ≫ x`, between two copies of `k`. -/
theorem bijective_yoneda_two_map_arrow :
    Function.Bijective
      (((ModCat.yoneda (ArrowQuiverCat k)).obj (two k)).obj.map (arrow k).op).hom := by
  have h (x : two k ⟶ two k) :
      (((ModCat.yoneda (ArrowQuiverCat k)).obj (two k)).obj.map (arrow k).op).hom x =
        arrow k ≫ x :=
    (rfl)
  have hb : Function.Bijective fun x : two k ⟶ two k ↦ arrow k ≫ x := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_,
      fun y ↦ ⟨⟨y.val, mem_homSubmodule_of_le le_rfl _⟩, Subtype.ext ?_⟩⟩
    · have e := congrArg Subtype.val hxy
      rwa [val_comp, val_comp, val_arrow, mul_one, mul_one] at e
    · rw [val_comp, val_arrow, mul_one]
  rwa [show ⇑(((ModCat.yoneda (ArrowQuiverCat k)).obj (two k)).obj.map (arrow k).op).hom =
    fun x : two k ⟶ two k ↦ arrow k ≫ x from funext h]

end ArrowQuiverCat

/-! ### `ℤ²` over `SingleObj ℤᵐᵒᵖ` -/

/-- The free abelian group `ℤ²` as a module over the one-object category `SingleObj ℤᵐᵒᵖ`. -/
noncomputable abbrev intSquare : ModCat.{0} (SingleObj ℤᵐᵒᵖ) :=
  (moduleCatEquivModCat ℤ).functor.obj (ModuleCat.of ℤ (Fin 2 → ℤ))

/-- `ℤ²` is finitely presented by finite sums of representable functors. -/
theorem isFinitelyPresentedFunctor_intSquare : IsFinitelyPresentedFunctor intSquare.obj :=
  (ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff _).mpr inferInstance

/-- `ℤ²` is not a quotient of a single representable functor: such a quotient map would make the
group `ℤ²` cyclic. -/
theorem not_exists_epi_preadditiveYoneda_obj_intSquare (Y : SingleObj ℤᵐᵒᵖ) :
    ¬ ∃ p : preadditiveYoneda.obj Y ⟶ intSquare.obj, Epi p := by
  rintro ⟨p, hp⟩
  let h : ℤᵐᵒᵖ →+ (Fin 2 → ℤ) := (p.app (op Y)).hom
  have hs : Function.Surjective h := (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  have hmul (x : ℤᵐᵒᵖ) : h x = MulOpposite.unop x • h 1 := by
    rw [← map_zsmul]
    congr 1
    exact MulOpposite.unop_injective (by simp)
  obtain ⟨x, hx⟩ := hs (Pi.single 0 1)
  obtain ⟨y, hy⟩ := hs (Pi.single 1 1)
  rw [hmul] at hx hy
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hy 1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h0 h2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, one_ne_zero, ite_false] at h1
  have hu : MulOpposite.unop x ≠ 0 := fun hz ↦ by simp [hz] at h0
  have : h 1 1 = 0 := (mul_eq_zero.mp h1).resolve_left hu
  simp [this] at h2

end TauCeti
