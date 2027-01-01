/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Homology.HomotopyCategory.HomComplex.Basic

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The `R`-linear Hom complex of two cochain complexes

Let `C` be an `R`-linear preadditive category and let `F` and `G` be cochain complexes in `C`.
Mathlib's `CochainComplex.HomComplex.Cochain F G n` is the `R`-module of degree-`n` cochains from
`F` to `G`, and `CochainComplex.HomComplex.δ` is the signed differential
`δ z = d_G ∘ z + (-1)^{n+1} z ∘ d_F`, already known to be `R`-linear and square-zero.  Mathlib
assembles this data into `CochainComplex.linearHomComplex R F G`, a cochain complex of
`R`-modules, and `CochainComplex.HomComplex F G`, its additive-group-valued counterpart.
This file supplies the comparison isomorphism and functoriality of the module-valued complex,
including the action of an `R`-linear functor on it.

That complex is the object a differential graded category is enriched in: a DG category over `R`
is a category enriched in `CochainComplex (ModuleCat R) ℤ`, and `CochainComplex C ℤ` is the
motivating example.  The `AddCommGrpCat`-valued complex retains only the underlying
`ℤ`-linearity, whereas a DG category over `R` requires the `R`-module structure on its Hom
complexes.

## Main definitions

* `TauCeti.cochainPrecomp`: precomposition with a cochain of degree `0`, as a linear map of
  cochain modules.
* `TauCeti.linearHomComplexPrecomp` and `TauCeti.linearHomComplexPostcomp`: precomposition and
  postcomposition by a morphism of cochain complexes, as morphisms of `R`-linear Hom complexes.
* `TauCeti.linearHomComplexFunctor`: the two variances bundled into a bifunctor, contravariant in
  the source and covariant in the target.
* `TauCeti.linearHomComplexMap`: the action of an `R`-linear functor on `R`-linear Hom
  complexes, applying the functor to every component of a cochain.

## Main results

* `TauCeti.isIso_linearHomComplexPrecomp_f`: precomposition by a morphism `φ` of complexes is
  bijective on cochains of degree `n` into `G` as soon as `φ` is an isomorphism in every degree `p`
  with `G.X (p + n)` nonzero.
* `TauCeti.forget₂LinearHomComplexIso`: forgetting the `R`-module structure degreewise recovers
  Mathlib's `CochainComplex.HomComplex`.
* `TauCeti.linearHomComplexPrecomp_linearHomComplexMap` and
  `TauCeti.linearHomComplexPostcomp_linearHomComplexMap`: the action of an `R`-linear functor
  commutes with precomposition and postcomposition.
* `CochainComplex.HomComplex.δ_v_apply_of_d_eq_zero` and
  `CochainComplex.HomComplex.Cochain.v_apply_mem_ker_of_δ_eq_zero`: element-level formulas for the
  differential of a cochain of complexes of modules on an element killed by the source
  differential, and the resulting behaviour of closed degree-zero cochains on kernels.
* `CochainComplex.HomComplex.Cochain.vLinearMap`: for complexes of modules over a commutative
  ring, the component of a cochain on a single term, as a linear map into linear maps.
* `CochainComplex.HomComplex.Cochain.vLinearMap_eq_zero_of_isZero`: that component vanishes on a
  zero term of the source.
* `CochainComplex.HomComplex.Cochain.smul_linearHomComplex_v` and
  `CochainComplex.HomComplex.Cochain.zsmul_linearHomComplex_v`: the components of a scalar multiple
  of an element of the `R`-linear Hom complex.
* `TauCeti.isUnit_algebraMap_linearHomComplex_X`: a scalar acting invertibly on every term of the
  target acts invertibly on the cochains of every degree.
* `CochainComplex.HomComplex.Cochain.ext_linearHomComplex`: a cochain from a complex of modules
  to the Hom complex of two complexes of modules is determined by its values on pairs of elements.
* `TauCeti.linearHomComplex_hom_ext`: likewise, a morphism of complexes into the Hom complex of
  two complexes of modules is determined by its values on pairs of elements.

The cochain modules, the differential `δ`, its `R`-linearity and the Leibniz rule for composition
are supplied by Mathlib.

## Implementation notes

Mathlib's `CochainComplex.linearHomComplex` is implicitly reducible, and
`linearHomComplexFunctor` carries `@[expose]`, so their dependent component types elaborate
against their advertised values.  The element-level API is normalized to
`ModuleCat.of R (Cochain F G n)` and explicit `.hom` application.  Differential applications use
Mathlib's `CochainComplex.linearHomComplex_d_hom_apply`.  The additional operations are sealed
and used through their characteristic lemmas.

## References

* B. Keller, *Deriving DG categories*, Section 1.
* Joël Riou's Mathlib constructions `CochainComplex.linearHomComplex` and
  `CochainComplex.HomComplex`, with their cochain/`δ` API in
  `Mathlib/Algebra/Homology/HomotopyCategory/HomComplex.lean`.
-/

public section

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe v u w

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- Forgetting the `R`-module structure of the `R`-linear Hom complex recovers Mathlib's
`CochainComplex.HomComplex`. -/
def forget₂LinearHomComplexIso (F G : CochainComplex C ℤ) :
    ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex _).obj
        (linearHomComplex R F G) ≅ CochainComplex.HomComplex F G :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => rfl)

/-- The forward component of the comparison isomorphism is the identity. -/
@[simp]
lemma forget₂LinearHomComplexIso_hom_f (F G : CochainComplex C ℤ) (n : ℤ) :
    (forget₂LinearHomComplexIso R F G).hom.f n = 𝟙 _ := by
  ext z
  rfl

/-- The inverse component of the comparison isomorphism is the identity. -/
@[simp]
lemma forget₂LinearHomComplexIso_inv_f (F G : CochainComplex C ℤ) (n : ℤ) :
    (forget₂LinearHomComplexIso R F G).inv.f n = 𝟙 _ := by
  ext z
  rfl

section Functoriality

variable {F₁ F₂ F₃ G₁ G₂ G₃ : CochainComplex C ℤ}

/-- Precomposition with a cochain `z` of degree `0` from `F₁` to `F₂`, as an `R`-linear map from
the cochains of degree `n` out of `F₂` to those out of `F₁`. For `z = Cochain.ofHom φ` it is the
degree-`n` component of `TauCeti.linearHomComplexPrecomp`. -/
def cochainPrecomp (z : Cochain F₁ F₂ 0) (G : CochainComplex C ℤ) (n : ℤ) :
    Cochain F₂ G n →ₗ[R] Cochain F₁ G n where
  toFun γ := z.comp γ (zero_add n)
  map_add' γ γ' := Cochain.comp_add z γ γ' (zero_add n)
  map_smul' r γ := Cochain.comp_smul z r γ (zero_add n)

variable {R} in
@[simp]
lemma cochainPrecomp_apply (z : Cochain F₁ F₂ 0) (G : CochainComplex C ℤ) (n : ℤ)
    (γ : Cochain F₂ G n) : cochainPrecomp R z G n γ = z.comp γ (zero_add n) :=
  (rfl)

variable {R} in
/-- The components of the precomposition of `γ` with a cochain `z` of degree `0` are the
compositions of the components of `z` and `γ`. -/
lemma cochainPrecomp_apply_v (z : Cochain F₁ F₂ 0) (G : CochainComplex C ℤ) (n : ℤ)
    (γ : Cochain F₂ G n) (p q : ℤ) (hpq : p + n = q) :
    (cochainPrecomp R z G n γ).v p q hpq = z.v p p (add_zero p) ≫ γ.v p q hpq :=
  Cochain.zero_cochain_comp_v _ _ _ _ _

private def cochainPostcomp (F : CochainComplex C ℤ) (ψ : G₁ ⟶ G₂) (n : ℤ) :
    Cochain F G₁ n →ₗ[R] Cochain F G₂ n where
  toFun z := z.comp (Cochain.ofHom ψ) (add_zero n)
  map_add' z z' := Cochain.add_comp z z' _ (add_zero n)
  map_smul' r z := Cochain.smul_comp r z _ (add_zero n)

/-- Precomposition by a morphism `φ : F₁ ⟶ F₂` of cochain complexes, as a morphism of `R`-linear
Hom complexes.  It commutes with the differentials because `φ` is a cocycle, so that the second
term of the Leibniz rule for `δ` vanishes. -/
def linearHomComplexPrecomp (φ : F₁ ⟶ F₂) (G : CochainComplex C ℤ) :
    linearHomComplex R F₂ G ⟶ linearHomComplex R F₁ G where
  f n := ModuleCat.ofHom (cochainPrecomp R (Cochain.ofHom φ) G n)
  comm' _ m _ := ModuleCat.hom_ext (LinearMap.ext fun z => δ_ofHom_comp φ z m)

/-- Postcomposition by a morphism `ψ : G₁ ⟶ G₂` of cochain complexes, as a morphism of `R`-linear
Hom complexes. -/
def linearHomComplexPostcomp (F : CochainComplex C ℤ) (ψ : G₁ ⟶ G₂) :
    linearHomComplex R F G₁ ⟶ linearHomComplex R F G₂ where
  f n := ModuleCat.ofHom (cochainPostcomp R F ψ n)
  comm' _ m _ := ModuleCat.hom_ext (LinearMap.ext fun z => δ_comp_ofHom z ψ m)

variable {R}

@[simp]
lemma linearHomComplexPrecomp_f_apply (φ : F₁ ⟶ F₂) (G : CochainComplex C ℤ) (n : ℤ)
    (z : ModuleCat.of R (Cochain F₂ G n)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexPrecomp R φ G).f n) z) =
      ((Cochain.ofHom φ).comp z (zero_add n) : ModuleCat.of R (Cochain F₁ G n)) :=
  (rfl)

@[simp]
lemma linearHomComplexPostcomp_f_apply (F : CochainComplex C ℤ) (ψ : G₁ ⟶ G₂) (n : ℤ)
    (z : ModuleCat.of R (Cochain F G₁ n)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexPostcomp R F ψ).f n) z) =
      (z.comp (Cochain.ofHom ψ) (add_zero n) : ModuleCat.of R (Cochain F G₂ n)) :=
  (rfl)

variable (R)

@[simp]
lemma linearHomComplexPrecomp_id (F G : CochainComplex C ℤ) :
    linearHomComplexPrecomp R (𝟙 F) G = 𝟙 _ := by
  ext n (z : ModuleCat.of R (Cochain F G n))
  exact Cochain.id_comp z

@[simp]
lemma linearHomComplexPrecomp_comp (φ : F₁ ⟶ F₂) (φ' : F₂ ⟶ F₃) (G : CochainComplex C ℤ) :
    linearHomComplexPrecomp R (φ ≫ φ') G =
      linearHomComplexPrecomp R φ' G ≫ linearHomComplexPrecomp R φ G := by
  ext n (z : ModuleCat.of R (Cochain F₃ G n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexPrecomp_f_apply,
    linearHomComplexPrecomp_f_apply, Cochain.ofHom_comp]
  exact Cochain.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega)

@[simp]
lemma linearHomComplexPostcomp_id (F G : CochainComplex C ℤ) :
    linearHomComplexPostcomp R F (𝟙 G) = 𝟙 _ := by
  ext n (z : ModuleCat.of R (Cochain F G n))
  exact Cochain.comp_id z

@[simp]
lemma linearHomComplexPostcomp_comp (F : CochainComplex C ℤ) (ψ : G₁ ⟶ G₂) (ψ' : G₂ ⟶ G₃) :
    linearHomComplexPostcomp R F (ψ ≫ ψ') =
      linearHomComplexPostcomp R F ψ ≫ linearHomComplexPostcomp R F ψ' := by
  ext n (z : ModuleCat.of R (Cochain F G₁ n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, linearHomComplexPostcomp_f_apply,
    linearHomComplexPostcomp_f_apply, Cochain.ofHom_comp]
  exact (Cochain.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega)).symm

/-- Precomposition by the zero morphism is zero. -/
@[simp]
lemma linearHomComplexPrecomp_zero (F G H : CochainComplex C ℤ) :
    linearHomComplexPrecomp R (0 : F ⟶ G) H = 0 := by
  ext n (z : ModuleCat.of R (Cochain G H n))
  simp

/-- Postcomposition by the zero morphism is zero. -/
@[simp]
lemma linearHomComplexPostcomp_zero (F G H : CochainComplex C ℤ) :
    linearHomComplexPostcomp R F (0 : G ⟶ H) = 0 := by
  ext n (z : ModuleCat.of R (Cochain F G n))
  simp

/-- Precomposition and postcomposition commute. -/
lemma linearHomComplexPrecomp_postcomp_comm (φ : F₁ ⟶ F₂) (ψ : G₁ ⟶ G₂) :
    linearHomComplexPrecomp R φ G₁ ≫ linearHomComplexPostcomp R F₁ ψ =
      linearHomComplexPostcomp R F₂ ψ ≫ linearHomComplexPrecomp R φ G₂ := by
  ext n (z : ModuleCat.of R (Cochain F₂ G₁ n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact Cochain.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)

/-- The `R`-linear Hom complex as a bifunctor: contravariant in the source cochain complex and
covariant in the target one. -/
@[expose, simps]
def linearHomComplexFunctor :
    (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ where
  obj F :=
    { obj G := linearHomComplex R F.unop G
      map ψ := linearHomComplexPostcomp R F.unop ψ
      map_id G := linearHomComplexPostcomp_id R F.unop G
      map_comp ψ ψ' := linearHomComplexPostcomp_comp R F.unop ψ ψ' }
  map φ :=
    { app G := linearHomComplexPrecomp R φ.unop G
      naturality _ _ ψ := (linearHomComplexPrecomp_postcomp_comm R φ.unop ψ).symm }
  map_id F := by ext G : 2; exact linearHomComplexPrecomp_id R F.unop G
  map_comp φ φ' := by ext G : 2; exact linearHomComplexPrecomp_comp R φ'.unop φ.unop G

/-- Precomposition by an isomorphism of cochain complexes is an isomorphism of Hom complexes. -/
instance isIso_linearHomComplexPrecomp (φ : F₁ ⟶ F₂) [IsIso φ] (G : CochainComplex C ℤ) :
    IsIso (linearHomComplexPrecomp R φ G) :=
  inferInstanceAs (IsIso (((linearHomComplexFunctor R).map φ.op).app G))

variable {R} in
/-- In degree `n`, precomposition by `φ : F₁ ⟶ F₂` composes each component of a cochain with the
corresponding component of `φ`. -/
lemma linearHomComplexPrecomp_f_apply_v (φ : F₁ ⟶ F₂) (G : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain F₂ G n) (p q : ℤ) (hpq : p + n = q) :
    (((linearHomComplexPrecomp R φ G).f n).hom z : Cochain F₁ G n).v p q hpq =
      φ.f p ≫ z.v p q hpq := by
  rw [linearHomComplexPrecomp, ModuleCat.hom_ofHom, cochainPrecomp_apply_v, Cochain.ofHom_v]

variable {R} in
/-- In degree `n`, postcomposition by `ψ : G₁ ⟶ G₂` composes each component of a cochain with the
corresponding component of `ψ`. -/
lemma linearHomComplexPostcomp_f_apply_v (F : CochainComplex C ℤ) (ψ : G₁ ⟶ G₂) (n : ℤ)
    (z : Cochain F G₁ n) (p q : ℤ) (hpq : p + n = q) :
    (((linearHomComplexPostcomp R F ψ).f n).hom z : Cochain F G₂ n).v p q hpq =
      z.v p q hpq ≫ ψ.f q := by
  rw [linearHomComplexPostcomp, ModuleCat.hom_ofHom]
  exact (Cochain.comp_zero_cochain_v _ _ _ _ _).trans (by rw [Cochain.ofHom_v])

variable {R} in
/-- Transport of cochains along an equality of degrees does not change their components. -/
lemma linearHomComplex_XIsoOfEq_inv_apply_v {F G : CochainComplex C ℤ} {i j : ℤ} (h : i = j)
    (γ : Cochain F G j) (p q : ℤ) (hpq : p + i = q) :
    ((((linearHomComplex R F G).XIsoOfEq h).inv.hom γ : Cochain F G i)).v p q hpq =
      γ.v p q (by omega) := by
  subst h
  rfl

variable {R} in
/-- Transport of cochains along an equality of degrees does not change their components. -/
lemma linearHomComplex_XIsoOfEq_hom_apply_v {F G : CochainComplex C ℤ} {i j : ℤ} (h : i = j)
    (γ : Cochain F G i) (p q : ℤ) (hpq : p + j = q) :
    ((((linearHomComplex R F G).XIsoOfEq h).hom.hom γ : Cochain F G j)).v p q hpq =
      γ.v p q (by omega) := by
  subst h
  rfl

/-- Precomposition by `φ : F₁ ⟶ F₂` is bijective on cochains of degree `n` into `G` as soon as `φ`
is an isomorphism in every degree `p` in which `G` does not vanish in degree `p + n`: the
components of a cochain into a zero term carry no information. -/
theorem isIso_linearHomComplexPrecomp_f (φ : F₁ ⟶ F₂) (G : CochainComplex C ℤ) (n : ℤ)
    (h : ∀ p, ¬ IsZero (G.X (p + n)) → IsIso (φ.f p)) :
    IsIso ((linearHomComplexPrecomp R φ G).f n) := by
  classical
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun z z' hz ↦ Cochain.ext _ _ fun p q hpq ↦ ?_, fun w ↦ ?_⟩
  · by_cases hq : IsZero (G.X q)
    · exact hq.eq_of_tgt _ _
    · have := h p (by rwa [hpq])
      have h' := congrArg (fun y : Cochain F₁ G n ↦ y.v p q hpq) hz
      simp only [linearHomComplexPrecomp_f_apply_v] at h'
      exact (cancel_epi (φ.f p)).1 h'
  · refine ⟨(Cochain.mk fun p q hpq ↦ if hq : IsZero (G.X q) then 0 else
      have := h p (by rwa [hpq]); inv (φ.f p) ≫ (w : Cochain F₁ G n).v p q hpq :
        Cochain F₂ G n), Cochain.ext _ _ fun p q hpq ↦ ?_⟩
    rw [linearHomComplexPrecomp_f_apply_v, Cochain.mk_v]
    split_ifs with hq
    · exact hq.eq_of_tgt _ _
    · have := h p (by rwa [hpq])
      exact IsIso.hom_inv_id_assoc _ _

section Map

variable {D : Type*} [Category.{v} D] [Preadditive D] [Linear R D] (Φ : C ⥤ D) [Φ.Additive]
  [Φ.Linear R]

private def cochainMap (F G : CochainComplex C ℤ) (n : ℤ) :
    Cochain F G n →ₗ[R] Cochain ((Φ.mapHomologicalComplex _).obj F)
      ((Φ.mapHomologicalComplex _).obj G) n where
  toFun z := z.map Φ
  map_add' z z' := Cochain.map_add z z' Φ
  map_smul' r z := by
    ext p q hpq
    simp [Φ.map_smul]

/-- An `R`-linear functor `Φ` acts on `R`-linear Hom complexes: a cochain `z` from `F` to `G` goes
to the cochain `Φ z` from `Φ F` to `Φ G`, applying `Φ` to every component. It commutes with the
differentials by `CochainComplex.HomComplex.δ_map`. -/
def linearHomComplexMap (F G : CochainComplex C ℤ) :
    linearHomComplex R F G ⟶
      linearHomComplex R ((Φ.mapHomologicalComplex _).obj F)
        ((Φ.mapHomologicalComplex _).obj G) where
  f n := ModuleCat.ofHom (cochainMap R Φ F G n)
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun z => δ_map n m z Φ)

variable {R}

@[simp]
lemma linearHomComplexMap_f_apply (F G : CochainComplex C ℤ) (n : ℤ)
    (z : ModuleCat.of R (Cochain F G n)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexMap R Φ F G).f n) z) =
      ((z : Cochain F G n).map Φ : ModuleCat.of R (Cochain _ _ n)) :=
  (rfl)

variable (R)

/-- Applying an `R`-linear functor `Φ` commutes with precomposition: precomposing with `φ` and then
applying `Φ` is applying `Φ` and then precomposing with `Φ φ`. -/
@[reassoc]
lemma linearHomComplexPrecomp_linearHomComplexMap (φ : F₁ ⟶ F₂) (G : CochainComplex C ℤ) :
    linearHomComplexPrecomp R φ G ≫ linearHomComplexMap R Φ F₁ G =
      linearHomComplexMap R Φ F₂ G ≫
        linearHomComplexPrecomp R ((Φ.mapHomologicalComplex _).map φ) _ := by
  ext n (z : ModuleCat.of R (Cochain F₂ G n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, linearHomComplexMap_f_apply, linearHomComplexMap_f_apply,
    linearHomComplexPrecomp_f_apply, Cochain.map_comp, Cochain.map_ofHom]

/-- Applying an `R`-linear functor `Φ` commutes with postcomposition: postcomposing with `ψ` and
then applying `Φ` is applying `Φ` and then postcomposing with `Φ ψ`. -/
@[reassoc]
lemma linearHomComplexPostcomp_linearHomComplexMap (F : CochainComplex C ℤ) (ψ : G₁ ⟶ G₂) :
    linearHomComplexPostcomp R F ψ ≫ linearHomComplexMap R Φ F G₂ =
      linearHomComplexMap R Φ F G₁ ≫
        linearHomComplexPostcomp R _ ((Φ.mapHomologicalComplex _).map ψ) := by
  ext n (z : ModuleCat.of R (Cochain F G₁ n))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, linearHomComplexMap_f_apply, linearHomComplexMap_f_apply,
    linearHomComplexPostcomp_f_apply, Cochain.map_comp, Cochain.map_ofHom]

end Map

end Functoriality

end TauCeti

namespace CochainComplex.HomComplex

/-- On an element killed by the differential of the source, the differential of a cochain of
complexes of modules is the differential of the target applied to the value of the cochain. -/
theorem δ_v_apply_of_d_eq_zero {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}
    {n m : ℤ} (z : Cochain K L n) {p q r : ℤ} (hpq : p + n = q)
    (hpr : p + m = r) {a : K.X p} (ha : (K.d p (p + 1)).hom a = 0) :
    ((δ n m z).v p r hpr).hom a = (L.d q r).hom ((z.v p q hpq).hom a) := by
  by_cases hnm : n + 1 = m
  · rw [δ_v n m hnm z p r hpr q (p + 1) (by omega) rfl]
    simp [ha]
  · rw [δ_shape _ _ hnm, L.shape q r (by simp [ComplexShape.up_Rel]; omega)]
    simp

end CochainComplex.HomComplex

namespace CochainComplex.HomComplex.Cochain

/-- A closed cochain of degree zero between complexes of modules sends elements killed by the
differential to elements killed by the differential. -/
theorem v_apply_mem_ker_of_δ_eq_zero {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}
    (z : Cochain K L 0) (hz : δ 0 1 z = 0) {p q : ℤ} {a : K.X p}
    (ha : (K.d p q).hom a = 0) :
    (z.v p p (add_zero p)).hom a ∈ LinearMap.ker (L.d p q).hom := by
  by_cases hpq : p + 1 = q
  swap
  · rw [L.shape p q (by simpa [ComplexShape.up_Rel] using hpq)]
    simp
  have key := congrArg (fun φ ↦ ModuleCat.Hom.hom φ a) (Cochain.congr_v hz p q hpq)
  simpa only [δ_zero_cochain_v, Cochain.zero_v, ModuleCat.hom_sub, ModuleCat.hom_comp,
    LinearMap.sub_apply, LinearMap.comp_apply, ha, map_zero, sub_zero, ModuleCat.hom_zero,
    LinearMap.zero_apply, LinearMap.mem_ker] using key

/-- The component on `Kⁱ` of a cochain of degree `n` between complexes of modules over a
commutative ring, as a linear map `Cochain K L n →ₗ[R] (Kⁱ →ₗ[R] Lʲ)`. -/
def vLinearMap {R : Type*} [CommRing R] (K L : CochainComplex (ModuleCat R) ℤ) (n i j : ℤ)
    (hij : i + n = j) : Cochain K L n →ₗ[R] (K.X i →ₗ[R] L.X j) where
  toFun z := (z.v i j hij).hom
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp]
lemma vLinearMap_apply {R : Type*} [CommRing R] {K L : CochainComplex (ModuleCat R) ℤ}
    {n i j : ℤ} (hij : i + n = j) (z : Cochain K L n) :
    vLinearMap K L n i j hij z = (z.v i j hij).hom :=
  (rfl)

/-- The component of a cochain of complexes of modules on a zero term of its source vanishes. -/
theorem vLinearMap_eq_zero_of_isZero {R : Type*} [CommRing R]
    {K L : CochainComplex (ModuleCat R) ℤ} {n i j : ℤ} (hij : i + n = j) (hK : IsZero (K.X i))
    (z : Cochain K L n) : vLinearMap K L n i j hij z = 0 := by
  rw [vLinearMap_apply, v_eq_zero_of_isZero hij hK, ModuleCat.hom_zero]

section LinearHomComplexSMul

variable {R : Type w} [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {F G : CochainComplex C ℤ} {q : ℤ}

/- The scalar actions of `R` and `ℤ` on the `ModuleCat` carrier of the Hom complex agree with the
`SMul` instances of `Cochain` only up to unfolding instances, so `Cochain.smul_v` does not fire on
them under `rw` or `simp`.  The next two restatements are proved by `Cochain.smul_v` itself. -/

/-- A scalar multiple of an element of the `R`-linear Hom complex has the scaled components. -/
@[simp]
lemma smul_linearHomComplex_v (r : R) (z : (linearHomComplex R F G).X q) (a b : ℤ)
    (hab : a + q = b) :
    ((r • z : (linearHomComplex R F G).X q) : Cochain F G q).v a b hab =
      r • (z : Cochain F G q).v a b hab :=
  Cochain.smul_v r z a b hab

/-- An integer multiple of an element of the `R`-linear Hom complex has the scaled components. -/
@[simp]
lemma zsmul_linearHomComplex_v (k : ℤ) (z : (linearHomComplex R F G).X q) (a b : ℤ)
    (hab : a + q = b) :
    ((k • z : (linearHomComplex R F G).X q) : Cochain F G q).v a b hab =
      k • (z : Cochain F G q).v a b hab :=
  Cochain.smul_v k z a b hab

end LinearHomComplexSMul

/-- Two cochains from `K` to the `R`-linear Hom complex of `L` and `M`, for complexes of modules,
agree as soon as their values agree on all pairs of elements. -/
theorem ext_linearHomComplex {R : Type v} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    {z z' : Cochain K (linearHomComplex R L M) n}
    (h : ∀ (p q : ℤ) (hpq : p + n = q) (x : K.X p) (a b : ℤ) (hab : a + q = b) (y : L.X a),
      (((z.v p q hpq).hom x : Cochain L M q).v a b hab).hom y =
        (((z'.v p q hpq).hom x : Cochain L M q).v a b hab).hom y) :
    z = z' :=
  Cochain.ext _ _ fun p q hpq => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Cochain.ext _ _ fun a b hab => ModuleCat.hom_ext <| LinearMap.ext fun y => h p q hpq x a b hab y

end CochainComplex.HomComplex.Cochain

namespace TauCeti

/-- If multiplication by `s` is invertible on every term of `K`, then it is invertible on the
cochains from `P` to `K` of every degree. -/
theorem isUnit_algebraMap_linearHomComplex_X {A : Type*} [CommRing A]
    {P K : CochainComplex (ModuleCat A) ℤ} (s : A)
    (hs : ∀ q, IsUnit (algebraMap A (Module.End A (K.X q)) s)) (m : ℤ) :
    IsUnit (algebraMap A (Module.End A ((linearHomComplex A P K).X m)) s) := by
  refine (Module.End.isUnit_iff _).2 ⟨fun z z' hzz' ↦ ?_, fun z ↦ ?_⟩
  · -- Injectivity, degreewise.
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at hzz'
    refine Cochain.ext _ _ fun p q hpq ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ((Module.End.isUnit_iff _).1 (hs q)).1 ?_)
    have := congr((Cochain.v $hzz' p q hpq).hom x)
    rw [Cochain.smul_linearHomComplex_v, Cochain.smul_linearHomComplex_v, ModuleCat.hom_smul,
      ModuleCat.hom_smul] at this
    simpa only [Module.algebraMap_end_apply, LinearMap.smul_apply] using this
  · -- Surjectivity: compose with the inverse of `s` in every degree.
    let inv (q : ℤ) : K.X q ⟶ K.X q := ModuleCat.ofHom (hs q).unit.inv
    refine ⟨Cochain.mk fun p q hpq ↦ z.v p q hpq ≫ inv q, ?_⟩
    rw [Module.algebraMap_end_apply]
    refine Cochain.ext _ _ fun p q hpq ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    rw [Cochain.smul_linearHomComplex_v, Cochain.mk_v]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      inv, ModuleCat.hom_ofHom]
    exact Module.End.isUnit_apply_inv_apply_of_isUnit (hs q) _

/-- Two morphisms from a complex of modules to the `R`-linear Hom complex of two complexes of
modules agree as soon as their values agree on all pairs of elements. -/
theorem linearHomComplex_hom_ext {R : Type v} [CommRing R]
    {N L M : CochainComplex (ModuleCat.{v} R) ℤ} {φ ψ : N ⟶ linearHomComplex R L M}
    (h : ∀ (p a b : ℤ) (hab : a + p = b) (x : N.X p) (f : L.X a),
      (((φ.f p).hom x : Cochain L M p).v a b hab).hom f =
        (((ψ.f p).hom x : Cochain L M p).v a b hab).hom f) :
    φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Cochain.ext _ _ fun a b hab => ModuleCat.hom_ext <| LinearMap.ext fun f => h p a b hab x f

end TauCeti
