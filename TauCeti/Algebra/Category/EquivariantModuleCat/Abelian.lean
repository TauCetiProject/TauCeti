/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# The linear and abelian structure of the category of equivariant modules

Let a monoid `Γ` act on a ring `A`. The category `EquivariantModuleCat A Γ` of `Γ`-equivariant
`A`-modules is abelian, because it is equivalent to the category of modules over the skew monoid
algebra. If `A` is an algebra over a field `k` and `Γ` acts by `k`-linear maps, the category is
`k`-linear. Its simple objects are the nonzero equivariant modules whose only `Γ`-stable submodules
are `⊥` and `⊤`. If `A` is a field, these are the irreducible semilinear representations of `Γ`.

## Main results

* The forgetful functor to `A`-modules preserves all `v`-small limits and colimits.
* `TauCeti.EquivariantModuleCat.simple_iff`: simple objects in terms of stable submodules.
* `TauCeti.EquivariantModuleCat.mono_iff_injective`,
  `TauCeti.EquivariantModuleCat.epi_iff_surjective` and
  `TauCeti.EquivariantModuleCat.isIso_iff_bijective`: categorical properties of an equivariant map
  in terms of elements.
* `TauCeti.EquivariantModuleCat.smul_hom_apply`: the scalars of `k` act on the values of a map.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Section 4.2.
-/

public noncomputable section

open CategoryTheory

universe v u w

namespace TauCeti.EquivariantModuleCat

variable {A : Type u} {Γ : Type w} [Ring A] [Monoid Γ] [MulSemiringAction Γ A]

/-! ### The additive structure -/

section Hom

variable {X Y : EquivariantModuleCat.{v} A Γ}

instance : Zero (X ⟶ Y) := ⟨homMk 0 fun g x ↦ by simp⟩

instance : Add (X ⟶ Y) := ⟨fun f g ↦ homMk (f.hom + g.hom) fun h x ↦ by simp⟩

instance : Neg (X ⟶ Y) := ⟨fun f ↦ homMk (-f.hom) fun h x ↦ by simp⟩

instance : Sub (X ⟶ Y) := ⟨fun f g ↦ homMk (f.hom - g.hom) fun h x ↦ by simp [smul_sub]⟩

instance : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦ homMk (n • f.hom) fun h x ↦ by
  simp [smul_comm h n]⟩

instance : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦ homMk (n • f.hom) fun h x ↦ by
  simp [smul_comm h n]⟩

@[simp]
theorem zero_hom : (0 : X ⟶ Y).hom = 0 := (rfl)

@[simp]
theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := (rfl)

@[simp]
theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := (rfl)

@[simp]
theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := (rfl)

@[simp]
theorem nsmul_hom (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

@[simp]
theorem zsmul_hom (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ hom_ext) zero_hom add_hom neg_hom sub_hom
    (fun f n ↦ nsmul_hom n f) (fun f n ↦ zsmul_hom n f)

/-- The underlying linear map of a finite sum is the sum of the underlying linear maps. -/
@[simp]
theorem sum_hom {ι : Type*} (f : ι → (X ⟶ Y)) (s : Finset ι) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  simpa only [AddMonoidHom.mk'_apply] using
    map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y ↦ g.hom) add_hom) f s

end Hom

instance : Preadditive (EquivariantModuleCat.{v} A Γ) where
  add_comp _ _ _ _ _ _ := hom_ext <| LinearMap.ext fun x ↦ by simp
  comp_add _ _ _ _ _ _ := hom_ext <| LinearMap.ext fun x ↦ by simp

section Linear

/-! The scalars form a field, as in Mathlib's `ModuleCat.linearOverField`. For a general commutative
ring, the case `ℤ` would compete with the `ℤ`-module structure of a preadditive category. -/

variable {k : Type*} [Field k] [Algebra k A] [SMulCommClass Γ k A]

instance (X Y : EquivariantModuleCat.{v} A Γ) : SMul k (X ⟶ Y) :=
  ⟨fun c f ↦ homMk
    { toFun := fun x ↦ algebraMap k A c • f.hom x
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_smul' := fun a x ↦ by
        rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }
    fun g x ↦ by simp [smul_distrib_smul]⟩

/-- A scalar acts on a morphism through its action on the values. -/
@[simp]
theorem smul_hom_apply {X Y : EquivariantModuleCat.{v} A Γ} (c : k) (f : X ⟶ Y) (x : X) :
    (c • f).hom x = algebraMap k A c • f.hom x := (rfl)

/-- If `Γ` acts on `A` by `k`-linear maps, the category of equivariant modules is `k`-linear. -/
instance : Linear k (EquivariantModuleCat.{v} A Γ) where
  homModule X Y :=
    { one_smul := fun f ↦ hom_ext <| LinearMap.ext fun x ↦ by simp
      mul_smul := fun c d f ↦ hom_ext <| LinearMap.ext fun x ↦ by simp [mul_smul]
      smul_zero := fun c ↦ hom_ext <| LinearMap.ext fun x ↦ by simp
      smul_add := fun c f g ↦ hom_ext <| LinearMap.ext fun x ↦ by simp
      add_smul := fun c d f ↦ hom_ext <| LinearMap.ext fun x ↦ by simp [add_smul]
      zero_smul := fun f ↦ hom_ext <| LinearMap.ext fun x ↦ by simp }
  smul_comp _ _ _ _ _ _ := hom_ext <| LinearMap.ext fun x ↦ by simp
  comp_smul _ _ _ _ _ _ := hom_ext <| LinearMap.ext fun x ↦ by simp

end Linear

instance : (forget.{v} A Γ).Additive where

section

open scoped ModuleCat.Algebra

variable {k : Type*} [Field k] [Algebra k A] [SMulCommClass Γ k A]

/-- Forgetting the equivariance condition preserves the base field action on maps. -/
instance : (forget.{v} A Γ).Linear k where
  map_smul {X Y} g c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    -- The base action on a bundled module is restriction along the algebra map.
    exact smul_hom_apply c g x

end

instance : (toModuleSkewMonoidAlgebra.{v} A Γ).Additive where

/-- The category of equivariant modules is abelian. -/
instance : Abelian (EquivariantModuleCat.{v} A Γ) :=
  have : Limits.HasFiniteProducts (EquivariantModuleCat.{v} A Γ) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toModuleSkewMonoidAlgebra.{v} A Γ)⟩
  abelianOfEquivalence (toModuleSkewMonoidAlgebra.{v} A Γ)

/-! ### Limits and colimits under the forgetful functor -/

/-- Forgetting the action preserves all `v`-small limits. -/
instance : Limits.PreservesLimitsOfSize.{v, v} (forget.{v} A Γ) :=
  -- The underlying additive group is the same as for the module over `A ⋊ Γ`.
  have : Limits.PreservesLimitsOfSize.{v, v}
      (forget.{v} A Γ ⋙ forget₂ (ModuleCat A) AddCommGrpCat) :=
    inferInstanceAs (Limits.PreservesLimitsOfSize.{v, v} (toModuleSkewMonoidAlgebra.{v} A Γ ⋙
      forget₂ (ModuleCat (SkewMonoidAlgebra A Γ)) AddCommGrpCat))
  Limits.preservesLimits_of_reflects_of_preserves _ (forget₂ (ModuleCat A) AddCommGrpCat)

/-- Forgetting the action preserves all `v`-small colimits. -/
instance : Limits.PreservesColimitsOfSize.{v, v} (forget.{v} A Γ) where
  preservesColimitsOfShape {J} _ :=
    have : Limits.PreservesColimitsOfShape J
        (forget.{v} A Γ ⋙ forget₂ (ModuleCat A) AddCommGrpCat) :=
      inferInstanceAs (Limits.PreservesColimitsOfShape J (toModuleSkewMonoidAlgebra.{v} A Γ ⋙
        forget₂ (ModuleCat (SkewMonoidAlgebra A Γ)) AddCommGrpCat))
    Limits.preservesColimitsOfShape_of_reflects_of_preserves (forget A Γ)
      (forget₂ (ModuleCat A) AddCommGrpCat)

/-! ### Injective and surjective maps -/

section Maps

variable {X Y : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y)

/-- A morphism of equivariant modules is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective : Mono f ↔ Function.Injective f.hom :=
  ((toModuleSkewMonoidAlgebra A Γ).mono_map_iff_mono f).symm.trans
    (ModuleCat.mono_iff_injective _)

/-- A morphism of equivariant modules is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective : Epi f ↔ Function.Surjective f.hom :=
  ((toModuleSkewMonoidAlgebra A Γ).epi_map_iff_epi f).symm.trans
    (ModuleCat.epi_iff_surjective _)

/-- A morphism of equivariant modules is an isomorphism exactly when it is bijective. -/
theorem isIso_iff_bijective : IsIso f ↔ Function.Bijective f.hom := by
  rw [isIso_iff_mono_and_epi, mono_iff_injective, epi_iff_surjective, Function.Bijective]

end Maps

/-! ### Simple objects -/

/-- An equivariant module is a simple object exactly when it is simple as a module over the skew
monoid algebra. -/
theorem simple_iff_isSimpleModule (X : EquivariantModuleCat.{v} A Γ) :
    Simple X ↔ IsSimpleModule (SkewMonoidAlgebra A Γ) X :=
  (simple_obj_iff (toModuleSkewMonoidAlgebra A Γ) X).symm.trans _root_.simple_iff_isSimpleModule

/-- An equivariant module is a simple object exactly when it is not zero and its only `Γ`-stable
submodules are `⊥` and `⊤`. -/
theorem simple_iff (X : EquivariantModuleCat.{v} A Γ) :
    Simple X ↔ Nontrivial X ∧
      ∀ N : Submodule A X, (∀ (g : Γ), ∀ x ∈ N, g • x ∈ N) → N = ⊥ ∨ N = ⊤ := by
  rw [simple_iff_isSimpleModule]
  refine ⟨fun h ↦ ⟨IsSimpleModule.nontrivial (SkewMonoidAlgebra A Γ) X, fun N hN ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ { toIsSimpleOrder := { eq_bot_or_eq_top := fun N ↦ ?_ } }⟩
  · have h (g : Γ) (x : X) : SkewMonoidAlgebra.of A Γ g • x = g • x := by simp
    let N' := SkewMonoidAlgebra.submoduleOfSmulMem N fun g x hx ↦ (h g x).symm ▸ hN g x hx
    have hN' : N'.restrictScalars A = N := SetLike.coe_injective rfl
    rw [← hN']
    exact (eq_bot_or_eq_top N').imp (Submodule.restrictScalars_eq_bot_iff ..).2
      (Submodule.restrictScalars_eq_top_iff ..).2
  · refine (h (N.restrictScalars A) fun g x hx ↦ ?_).imp
      (Submodule.restrictScalars_eq_bot_iff ..).1 (Submodule.restrictScalars_eq_top_iff ..).1
    simpa using N.smul_mem (.single g 1) hx

end TauCeti.EquivariantModuleCat
