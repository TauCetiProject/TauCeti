/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiadong Han
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensoring an object of a linear category with a finite projective module

Let `R` be a commutative ring and `C` an `R`-linear category with finite biproducts whose
idempotents split. For a finite projective `R`-module `M` and an object `X` of `C` there is an
object `M ⊗ X` with `R`-linear equivalences
`(M ⊗ X ⟶ Y) ≃ₗ[R] (M →ₗ[R] (X ⟶ Y))`, natural in `M`, `X` and `Y`.
It is a direct summand of a finite biproduct of copies of `X`, cut out by the idempotent which
presents `M` as a direct summand of a finite free module.

## Main definitions

* `CategoryTheory.ModuleTensor.obj`: the object `M ⊗ X`.
* `CategoryTheory.ModuleTensor.homEquiv`: the universal property.
* `CategoryTheory.ModuleTensor.functor`: the bifunctor in `M` and `X`.
* `CategoryTheory.ModuleTensor.unitIso`: `R ⊗ X ≅ X`.
* `CategoryTheory.ModuleTensor.assocIso`: `(M ⊗[R] N) ⊗ X ≅ M ⊗ (N ⊗ X)`.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w uM

namespace CategoryTheory.ModuleTensor

variable {R : Type u} [CommRing R] {C : Type v} [Category.{w} C] [Preadditive C] [Linear R C]

variable (R) in
/-- There is an object of `C` which corepresents the linear maps `M →ₗ[R] (X ⟶ -)`. -/
theorem exists_universal [IsIdempotentComplete C] [HasFiniteBiproducts C] (M : Type uM)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] (X : C) :
    ∃ (Z : C) (ι : M →ₗ[R] (X ⟶ Z)),
      (∀ (Y : C) (y : M →ₗ[R] (X ⟶ Y)), ∃ d : Z ⟶ Y, ∀ m, ι m ≫ d = y m) ∧
        ∀ (Y : C) (a b : Z ⟶ Y), (∀ m, ι m ≫ a = ι m ≫ b) → a = b := by
  classical
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let B : C := ⨁ fun _ : Fin n => X
  let e₀ : Fin n → M := fun j => f (Pi.single j 1)
  let u₀ : M →ₗ[R] (X ⟶ B) :=
    ∑ j, ((LinearMap.proj j).comp g).smulRight (biproduct.ι (fun _ : Fin n => X) j)
  let d₀ : ∀ {Y : C}, (M →ₗ[R] (X ⟶ Y)) → (B ⟶ Y) := fun y => biproduct.desc fun j => y (e₀ j)
  have hu : ∀ {Y : C} (y : M →ₗ[R] (X ⟶ Y)) (m : M), u₀ m ≫ d₀ y = y m := by
    intro Y y m
    have hm : ∑ j, g m j • e₀ j = m := by
      have h1 : f (g m) = m := LinearMap.congr_fun hfg m
      conv_rhs => rw [← h1, pi_eq_sum_univ' (g m)]
      simp [e₀, map_sum, map_smul]
    conv_rhs => rw [← hm]
    simp [u₀, d₀, LinearMap.sum_apply, Preadditive.sum_comp, Linear.smul_comp, map_sum,
      map_smul]
  let e : B ⟶ B := d₀ u₀
  have hed : ∀ {Y : C} (y : M →ₗ[R] (X ⟶ Y)), e ≫ d₀ y = d₀ y := by
    intro Y y
    refine biproduct.hom_ext' _ _ fun j => ?_
    simp only [e, d₀, biproduct.ι_desc_assoc, biproduct.ι_desc]
    exact hu y (e₀ j)
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split B e (hed u₀)
  have hep : e ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  refine ⟨Z, (Linear.rightComp R X p).comp u₀, fun Y y => ⟨i ≫ d₀ y, fun m => ?_⟩,
    fun Y a b h => ?_⟩
  · change (u₀ m ≫ p) ≫ i ≫ d₀ y = y m
    rw [Category.assoc, reassoc_of% hpi, hed, hu]
  · have hpab : p ≫ a = p ≫ b := by
      refine biproduct.hom_ext' _ _ fun j => ?_
      have hj : biproduct.ι (fun _ : Fin n => X) j ≫ e = u₀ (e₀ j) := by
        simp only [e, d₀, biproduct.ι_desc]
      have h' : (u₀ (e₀ j) ≫ p) ≫ a = (u₀ (e₀ j) ≫ p) ≫ b := h (e₀ j)
      simp only [← hj, Category.assoc, reassoc_of% hep] at h'
      exact h'
    calc a = i ≫ p ≫ a := by rw [reassoc_of% hip]
      _ = i ≫ p ≫ b := by rw [hpab]
      _ = b := by rw [reassoc_of% hip]

variable [IsIdempotentComplete C] [HasFiniteBiproducts C]
variable (M : Type uM) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable (N : Type uM) [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]

variable (R) in
/-- The tensor product `M ⊗ X` of a finite projective module `M` and an object `X`. -/
def obj (X : C) : C := (exists_universal R M X).choose

variable (R) in
/-- The universal linear map `M →ₗ[R] (X ⟶ M ⊗ X)`. -/
def ι (X : C) : M →ₗ[R] (X ⟶ obj R M X) := (exists_universal R M X).choose_spec.choose

variable {M} in
/-- Morphisms out of `M ⊗ X` agree if they agree after all the maps `ι R M X m`. -/
theorem hom_ext {X Y : C} {a b : obj R M X ⟶ Y}
    (h : ∀ m, ι R M X m ≫ a = ι R M X m ≫ b) : a = b :=
  (exists_universal R M X).choose_spec.choose_spec.2 Y a b h

variable (R) in
/-- The universal property: a morphism `M ⊗ X ⟶ Y` is a linear map `M →ₗ[R] (X ⟶ Y)`. -/
def homEquiv (X Y : C) : (obj R M X ⟶ Y) ≃ₗ[R] (M →ₗ[R] (X ⟶ Y)) :=
  LinearEquiv.ofBijective
    { toFun := fun d => (Linear.rightComp R X d).comp (ι R M X)
      map_add' := fun a b => by ext m; simp
      map_smul' := fun r a => by ext m; simp }
    ⟨fun _ _ h => hom_ext fun m => LinearMap.congr_fun h m, fun y => by
      obtain ⟨d, hd⟩ := (exists_universal R M X).choose_spec.choose_spec.1 Y y
      exact ⟨d, LinearMap.ext hd⟩⟩

variable {M}

@[simp]
theorem homEquiv_apply {X Y : C} (d : obj R M X ⟶ Y) (m : M) :
    homEquiv R M X Y d m = ι R M X m ≫ d := by
  rfl

@[reassoc (attr := simp)]
theorem ι_homEquiv_symm {X Y : C} (y : M →ₗ[R] (X ⟶ Y)) (m : M) :
    ι R M X m ≫ (homEquiv R M X Y).symm y = y m := by
  rw [← homEquiv_apply, LinearEquiv.apply_symm_apply]

variable {N}

/-- The morphism `M ⊗ X ⟶ N ⊗ X'` induced by `φ : M →ₗ[R] N` and `x : X ⟶ X'`. -/
def map (φ : M →ₗ[R] N) {X X' : C} (x : X ⟶ X') : obj R M X ⟶ obj R N X' :=
  (homEquiv R M X _).symm ((Linear.leftComp R _ x).comp ((ι R N X').comp φ))

@[reassoc (attr := simp)]
theorem ι_map (φ : M →ₗ[R] N) {X X' : C} (x : X ⟶ X') (m : M) :
    ι R M X m ≫ map φ x = x ≫ ι R N X' (φ m) := by
  simp [map]

@[simp]
theorem map_id (X : C) : map (LinearMap.id : M →ₗ[R] M) (𝟙 X) = 𝟙 (obj R M X) :=
  hom_ext fun m => by simp

@[reassoc]
theorem map_comp {P : Type uM} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (φ : M →ₗ[R] N) (ψ : N →ₗ[R] P) {X Y Z : C} (x : X ⟶ Y)
    (y : Y ⟶ Z) : map (ψ.comp φ) (x ≫ y) = map φ x ≫ map ψ y :=
  hom_ext fun m => by simp

variable (R C) in
/-- Tensoring as a functor of the finite projective module and of the object. -/
def functor :
    ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{uM} R => Module.Finite R M ∧ Module.Projective R M) ⥤ C ⥤ C where
  obj M :=
    have := M.property.1
    have := M.property.2
    { obj := fun X => ModuleTensor.obj R M.obj X
      map := fun x => ModuleTensor.map LinearMap.id x
      map_id := fun X => ModuleTensor.map_id X
      map_comp := fun x y => ModuleTensor.map_comp LinearMap.id LinearMap.id x y }
  map {M N} φ :=
    have := M.property.1
    have := M.property.2
    have := N.property.1
    have := N.property.2
    { app := fun X => ModuleTensor.map φ.hom.hom (𝟙 X)
      naturality := fun X Y x => hom_ext fun m => by simp }
  map_id M := by
    have := M.property.1
    have := M.property.2
    ext X
    exact hom_ext fun m => by simp
  map_comp {M N P} φ ψ := by
    have := M.property.1
    have := M.property.2
    have := N.property.1
    have := N.property.2
    have := P.property.1
    have := P.property.2
    ext X
    exact hom_ext fun m => by simp

variable (R) in
/-- Tensoring with the free module of rank one does nothing. -/
def unitIso (X : C) : obj R R X ≅ X where
  hom := (homEquiv R R X X).symm (LinearMap.toSpanSingleton R _ (𝟙 X))
  inv := ι R R X 1
  hom_inv_id := hom_ext fun r => by
    have h : ι R R X r = r • ι R R X 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp [h]
  inv_hom_id := by simp

variable (R M N) in
/-- Tensoring with `M ⊗[R] N` is tensoring with `N` and then with `M`. -/
def assocIso (X : C) : obj R (M ⊗[R] N) X ≅ obj R M (obj R N X) where
  hom := (homEquiv R (M ⊗[R] N) X _).symm (TensorProduct.lift
    ((Linear.comp X (obj R N X) (obj R M (obj R N X))).compl₁₂ (ι R N X)
      (ι R M (obj R N X))).flip)
  inv := (homEquiv R M (obj R N X) _).symm ((homEquiv R N X _).symm.toLinearMap.comp
    ((TensorProduct.mk R M N).compr₂ (ι R (M ⊗[R] N) X)))
  hom_inv_id := hom_ext fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul m n => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
  inv_hom_id := hom_ext fun m => hom_ext fun n => by simp

end CategoryTheory.ModuleTensor
