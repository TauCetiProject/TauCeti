/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiadong Han
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Finite

import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Tensoring an object of a linear category with a finite projective module

Let `R` be a commutative semiring and `C` an `R`-linear category with finite biproducts whose
idempotents split. For a finite projective `R`-module `M` and an object `X` of `C` there is an
object `M ⊗ X` with `R`-linear equivalences
`(M ⊗ X ⟶ Y) ≃ₗ[R] (M →ₗ[R] (X ⟶ Y))`, natural in `M`, `X` and `Y`.
For `M = R ^ n` it is the biproduct of `n` copies of `X`. In general it is the direct summand of
such a biproduct which is cut out by the idempotent matrix of a presentation of `M` as a direct
summand of `R ^ n`.

## Main definitions

* `CategoryTheory.ModuleTensor.obj`: the object `M ⊗ X`.
* `CategoryTheory.ModuleTensor.homEquiv`: the universal property.
* `CategoryTheory.ModuleTensor.map`: the action on morphisms, linear in both variables.
* `CategoryTheory.ModuleTensor.functor`: the bifunctor in `M` and `X`, for a commutative ring `R`.
* `CategoryTheory.ModuleTensor.piIso`: `(J → R) ⊗ X ≅ ⨁ fun _ : J => X`.
* `CategoryTheory.ModuleTensor.retractBiproduct`: a presentation of `M` as a direct summand of
  `J → R` presents `M ⊗ X` as a direct summand of `⨁ fun _ : J => X`.
* `CategoryTheory.ModuleTensor.unitIso`: `R ⊗ X ≅ X`.
* `CategoryTheory.ModuleTensor.assocIso`: `(M ⊗[R] N) ⊗ X ≅ M ⊗ (N ⊗ X)`.

## Main results

* `CategoryTheory.ModuleTensor.ι_retractBiproduct_π`: the idempotent matrix which cuts out
  `M ⊗ X`.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w uM uN uP

namespace CategoryTheory.ModuleTensor

section CommSemiring

variable {R : Type u} [CommSemiring R] {C : Type v} [Category.{w} C] [Preadditive C] [Linear R C]

variable (R) in
/-- There is an object of `C` which corepresents the linear maps `M →ₗ[R] (X ⟶ -)`. -/
private theorem exists_universal [IsIdempotentComplete C] [HasFiniteBiproducts C] (M : Type uM)
    [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M] (X : C) :
    ∃ (Z : C) (ι : M →ₗ[R] (X ⟶ Z)),
      (∀ (Y : C) (y : M →ₗ[R] (X ⟶ Y)), ∃ d : Z ⟶ Y, ∀ m, ι m ≫ d = y m) ∧
        ∀ (Y : C) (a b : Z ⟶ Y), (∀ m, ι m ≫ a = ι m ≫ b) → a = b := by
  obtain ⟨n, e₀, φ, hm⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  let B : C := ⨁ fun _ : Fin n => X
  let u₀ : M →ₗ[R] (X ⟶ B) := ∑ j, (φ j).smulRight (biproduct.ι (fun _ : Fin n => X) j)
  let d₀ : ∀ {Y : C}, (M →ₗ[R] (X ⟶ Y)) → (B ⟶ Y) := fun y => biproduct.desc fun j => y (e₀ j)
  have hu : ∀ {Y : C} (y : M →ₗ[R] (X ⟶ Y)) (m : M), u₀ m ≫ d₀ y = y m := by
    intro Y y m
    conv_rhs => rw [← hm m]
    simp [u₀, d₀, LinearMap.sum_apply, Preadditive.sum_comp, Linear.smul_comp, map_sum,
      map_smul]
  let e : B ⟶ B := d₀ u₀
  have hj (j : Fin n) : biproduct.ι (fun _ : Fin n => X) j ≫ e = u₀ (e₀ j) := by
    simp only [e, d₀, biproduct.ι_desc]
  have hed : ∀ {Y : C} (y : M →ₗ[R] (X ⟶ Y)), e ≫ d₀ y = d₀ y := by
    intro Y y
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [reassoc_of% hj, hu, biproduct.ι_desc]
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split B e (hed u₀)
  have hep : e ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  refine ⟨Z, (Linear.rightComp R X p).comp u₀, fun Y y => ⟨i ≫ d₀ y, fun m => ?_⟩,
    fun Y a b h => ?_⟩
  · simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]
    rw [reassoc_of% hpi, hed, hu]
  · have : Epi p := epi_of_epi_fac hip
    refine (cancel_epi p).mp (biproduct.hom_ext' _ _ fun j => ?_)
    have h' := h (e₀ j)
    simpa only [LinearMap.comp_apply, Linear.rightComp_apply, ← hj, Category.assoc,
      reassoc_of% hep] using h'

variable [IsIdempotentComplete C] [HasFiniteBiproducts C]
variable (M : Type uM) [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable (N : Type uN) [AddCommMonoid N] [Module R N] [Module.Finite R N] [Module.Projective R N]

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

/-- Composition with the universal linear map is a bijection. -/
private theorem bijective_comp_ι (X Y : C) :
    Function.Bijective ((Linear.comp (S := R) X (obj R M X) Y).comp (ι R M X)).flip := by
  refine ⟨fun _ _ h => hom_ext fun m => by simpa using LinearMap.congr_fun h m, fun y => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : obj R M X ⟶ Y, ∀ m, ι R M X m ≫ d = y m :=
    (exists_universal R M X).choose_spec.choose_spec.1 Y y
  exact ⟨d, LinearMap.ext fun m => by simpa using hd m⟩

variable (R) in
/-- The universal property: a morphism `M ⊗ X ⟶ Y` is a linear map `M →ₗ[R] (X ⟶ Y)`. -/
def homEquiv (X Y : C) : (obj R M X ⟶ Y) ≃ₗ[R] (M →ₗ[R] (X ⟶ Y)) :=
  LinearEquiv.ofBijective ((Linear.comp (S := R) X (obj R M X) Y).comp (ι R M X)).flip
    (bijective_comp_ι M X Y)

variable {M}

@[simp]
theorem homEquiv_apply {X Y : C} (d : obj R M X ⟶ Y) (m : M) :
    homEquiv R M X Y d m = ι R M X m ≫ d := by
  simp [homEquiv]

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
theorem map_comp {P : Type uP} [AddCommMonoid P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (φ : M →ₗ[R] N) (ψ : N →ₗ[R] P) {X Y Z : C} (x : X ⟶ Y)
    (y : Y ⟶ Z) : map (ψ.comp φ) (x ≫ y) = map φ x ≫ map ψ y :=
  hom_ext fun m => by simp

theorem map_add_left (φ ψ : M →ₗ[R] N) {X X' : C} (x : X ⟶ X') :
    map (φ + ψ) x = map φ x + map ψ x :=
  hom_ext fun m => by simp

theorem map_add_right (φ : M →ₗ[R] N) {X X' : C} (x y : X ⟶ X') :
    map φ (x + y) = map φ x + map φ y :=
  hom_ext fun m => by simp

theorem map_smul_left (r : R) (φ : M →ₗ[R] N) {X X' : C} (x : X ⟶ X') :
    map (r • φ) x = r • map φ x :=
  hom_ext fun m => by simp

theorem map_smul_right (r : R) (φ : M →ₗ[R] N) {X X' : C} (x : X ⟶ X') :
    map φ (r • x) = r • map φ x :=
  hom_ext fun m => by simp

@[simp]
theorem map_zero_left {X X' : C} (x : X ⟶ X') : map (0 : M →ₗ[R] N) x = 0 :=
  hom_ext fun m => by simp

@[simp]
theorem map_zero_right (φ : M →ₗ[R] N) (X X' : C) : map φ (0 : X ⟶ X') = 0 :=
  hom_ext fun m => by simp

section Biproduct

variable {J : Type*} [Fintype J]

variable (R J) in
/-- Tensoring with the free module `J → R` is the biproduct of copies indexed by `J`. -/
def piIso [DecidableEq J] (X : C) : obj R (J → R) X ≅ ⨁ fun _ : J => X where
  hom := (homEquiv R (J → R) X _).symm
    (Fintype.linearCombination R (biproduct.ι fun _ : J => X))
  inv := biproduct.desc fun j => ι R (J → R) X (Pi.single j 1)
  hom_inv_id := (homEquiv R (J → R) X _).injective <| LinearMap.pi_ext' fun j =>
    LinearMap.ext_ring <| by simp
  inv_hom_id := biproduct.hom_ext' _ _ fun j => by
    simp

variable [DecidableEq J]

@[reassoc (attr := simp)]
theorem ι_piIso_hom (X : C) (a : J → R) :
    ι R (J → R) X a ≫ (piIso R J X).hom = ∑ j, a j • biproduct.ι (fun _ : J => X) j := by
  simp [piIso, Fintype.linearCombination_apply]

@[reassoc (attr := simp)]
theorem biproduct_ι_piIso_inv (X : C) (j : J) :
    biproduct.ι (fun _ : J => X) j ≫ (piIso R J X).inv = ι R (J → R) X (Pi.single j 1) := by
  simp [piIso]

/-- A presentation of `M` as a direct summand of the free module `J → R` presents `M ⊗ X` as a
direct summand of the biproduct of copies of `X` indexed by `J`. -/
def retractBiproduct (f : (J → R) →ₗ[R] M) (g : M →ₗ[R] J → R) (h : f ∘ₗ g = .id) (X : C) :
    Retract (obj R M X) (⨁ fun _ : J => X) where
  i := map g (𝟙 X) ≫ (piIso R J X).hom
  r := (piIso R J X).inv ≫ map f (𝟙 X)
  retract := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← map_comp, h, Category.comp_id, map_id]

@[simp]
theorem retractBiproduct_i (f : (J → R) →ₗ[R] M) (g : M →ₗ[R] J → R) (h : f ∘ₗ g = .id) (X : C) :
    (retractBiproduct f g h X).i = map g (𝟙 X) ≫ (piIso R J X).hom := by
  simp [retractBiproduct]

@[simp]
theorem retractBiproduct_r (f : (J → R) →ₗ[R] M) (g : M →ₗ[R] J → R) (h : f ∘ₗ g = .id) (X : C) :
    (retractBiproduct f g h X).r = (piIso R J X).inv ≫ map f (𝟙 X) := by
  simp [retractBiproduct]

/-- The object `M ⊗ X` is cut out of the biproduct of copies of `X` by the matrix of the idempotent
`g ∘ₗ f` of `J → R`, where `f` and `g` present `M` as a direct summand of `J → R`. -/
theorem ι_retractBiproduct_π (f : (J → R) →ₗ[R] M) (g : M →ₗ[R] J → R) (h : f ∘ₗ g = .id) (X : C)
    (j k : J) : biproduct.ι (fun _ : J => X) j ≫ ((retractBiproduct f g h X).r ≫
      (retractBiproduct f g h X).i) ≫ biproduct.π (fun _ : J => X) k =
        g (f (Pi.single j 1)) k • 𝟙 X := by
  simp [Preadditive.sum_comp, biproduct.ι_π]

end Biproduct

variable (R) in
/-- Tensoring with the free module of rank one does nothing. -/
def unitIso (X : C) : obj R R X ≅ X where
  hom := (homEquiv R R X X).symm (LinearMap.toSpanSingleton R _ (𝟙 X))
  inv := ι R R X 1
  hom_inv_id := (homEquiv R R X _).injective <| LinearMap.ext_ring <| by simp
  inv_hom_id := by simp

@[reassoc (attr := simp)]
theorem ι_unitIso_hom (X : C) (r : R) : ι R R X r ≫ (unitIso R X).hom = r • 𝟙 X := by
  simp [unitIso]

@[simp]
theorem unitIso_inv (X : C) : (unitIso R X).inv = ι R R X 1 := by
  simp [unitIso]

@[reassoc]
theorem unitIso_hom_naturality {X Y : C} (x : X ⟶ Y) :
    map (.id : R →ₗ[R] R) x ≫ (unitIso R Y).hom = (unitIso R X).hom ≫ x :=
  hom_ext fun r => by simp

variable (R M N) in
/-- Tensoring with `M ⊗[R] N` is tensoring with `N` and then with `M`. -/
def assocIso (X : C) : obj R (M ⊗[R] N) X ≅ obj R M (obj R N X) where
  hom := (homEquiv R (M ⊗[R] N) X _).symm (TensorProduct.lift
    ((Linear.comp X (obj R N X) (obj R M (obj R N X))).compl₁₂ (ι R N X)
      (ι R M (obj R N X))).flip)
  inv := (homEquiv R M (obj R N X) _).symm ((homEquiv R N X _).symm.toLinearMap.comp
    ((TensorProduct.mk R M N).compr₂ (ι R (M ⊗[R] N) X)))
  hom_inv_id := (homEquiv R (M ⊗[R] N) X _).injective <| TensorProduct.ext' fun m n => by simp
  inv_hom_id := hom_ext fun m => hom_ext fun n => by simp

@[reassoc (attr := simp)]
theorem ι_assocIso_hom (X : C) (m : M) (n : N) :
    ι R (M ⊗[R] N) X (m ⊗ₜ n) ≫ (assocIso R M N X).hom =
      ι R N X n ≫ ι R M (obj R N X) m := by
  simp [assocIso]

@[reassoc (attr := simp)]
theorem ι_ι_assocIso_inv (X : C) (m : M) (n : N) :
    ι R N X n ≫ ι R M (obj R N X) m ≫ (assocIso R M N X).inv =
      ι R (M ⊗[R] N) X (m ⊗ₜ n) := by
  simp [assocIso]

@[reassoc]
theorem assocIso_hom_naturality {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module.Finite R M']
    [Module.Projective R M'] {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module.Finite R N']
    [Module.Projective R N'] (φ : M →ₗ[R] M') (ψ : N →ₗ[R] N') {X Y : C} (x : X ⟶ Y) :
    map (TensorProduct.map φ ψ) x ≫ (assocIso R M' N' Y).hom =
      (assocIso R M N X).hom ≫ map φ (map ψ x) :=
  (homEquiv R (M ⊗[R] N) X _).injective <| TensorProduct.ext' fun m n => by simp

end CommSemiring

section Functor

variable {R : Type u} [CommRing R] {C : Type v} [Category.{w} C] [Preadditive C] [Linear R C]
  [IsIdempotentComplete C] [HasFiniteBiproducts C]

instance (M : ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{uM} R => Module.Finite R M ∧ Module.Projective R M)) :
    Module.Finite R M.obj :=
  M.property.1

instance (M : ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{uM} R => Module.Finite R M ∧ Module.Projective R M)) :
    Module.Projective R M.obj :=
  M.property.2

variable (R C) in
/-- Tensoring as a functor of the finite projective module and of the object. -/
@[expose, simps! obj_obj obj_map map_app]
def functor :
    ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{uM} R => Module.Finite R M ∧ Module.Projective R M) ⥤ C ⥤ C :=
  Functor.curryObj
    { obj := fun p => ModuleTensor.obj R p.1.obj p.2
      map := fun f => ModuleTensor.map f.1.hom.hom f.2
      map_id := fun p => ModuleTensor.map_id p.2
      map_comp := fun f g => ModuleTensor.map_comp f.1.hom.hom g.1.hom.hom f.2 g.2 }

variable (M : ObjectProperty.FullSubcategory
  (fun M : ModuleCat.{uM} R => Module.Finite R M ∧ Module.Projective R M))

instance : ((functor R C).obj M).Additive where
  map_add := map_add_right _ _ _

instance : ((functor R C).obj M).Linear R where
  map_smul _ _ := map_smul_right _ _ _

instance : (functor.{u, v, w, uM} R C).Additive where
  map_add := by
    intros
    ext
    exact map_add_left _ _ _

instance : (functor.{u, v, w, uM} R C).Linear R where
  map_smul _ _ := by
    ext
    exact map_smul_left _ _ _

end Functor

end CategoryTheory.ModuleTensor
