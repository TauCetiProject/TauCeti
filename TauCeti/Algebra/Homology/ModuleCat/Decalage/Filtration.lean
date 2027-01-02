/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Décalage along a descending filtration

For a descending sequence of subcomplexes, the diagonal décalage consists of the
elements of filtration degree at least `n` whose differential lies in filtration
degree at least `n + 1`. We work directly with injective transition maps so the
levels need not be embedded in a fixed ambient complex. In particular this allows
positive and negative tensor powers of an invertible ideal in the same construction.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex

/-- A descending filtration presented by termwise injections of complexes. -/
structure DecalageFiltration (R : Type u) [CommRing R] where
  /-- The complex in filtration degree `n`. -/
  level : ℤ → CochainComplex (ModuleCat.{v} R) ℤ
  /-- Inclusion of consecutive filtration levels. -/
  step (n : ℤ) : level (n + 1) ⟶ level n
  /-- Each inclusion is injective in every cohomological degree. -/
  injective (n i : ℤ) : Function.Injective ((step n).f i)

namespace DecalageFiltration

variable {R : Type u} [CommRing R] (F : DecalageFiltration.{v} R)

/-- The degree-`n` submodule of the diagonal décalage. -/
def term (n : ℤ) : Submodule R ((F.level n).X n) :=
  (LinearMap.range ((F.step n).f (n + 1)).hom).comap ((F.level n).d n (n + 1)).hom

lemma mem_term_iff {n : ℤ} {x : (F.level n).X n} :
    x ∈ F.term n ↔ ∃ y, (F.step n).f (n + 1) y = (F.level n).d n (n + 1) x :=
  Iff.rfl

lemma mem_term_of_d_eq_zero {n : ℤ} {x : (F.level n).X n}
    (hx : (F.level n).d n (n + 1) x = 0) : x ∈ F.term n :=
  (F.mem_term_iff).mpr ⟨0, (map_zero _).trans hx.symm⟩

private noncomputable def liftD (n : ℤ) : F.term n →ₗ[R] (F.level (n + 1)).X (n + 1) :=
  (LinearEquiv.ofInjective ((F.step n).f (n + 1)).hom
    (F.injective n (n + 1))).symm.toLinearMap ∘ₗ
    (((F.level n).d n (n + 1)).hom ∘ₗ (F.term n).subtype).codRestrict _ fun x ↦ x.property

private lemma step_liftD (n : ℤ) (x : F.term n) :
    (F.step n).f (n + 1) (F.liftD n x) = (F.level n).d n (n + 1) x :=
  LinearEquiv.ofInjective_symm_apply (f := ((F.step n).f (n + 1)).hom)
    (h := F.injective n (n + 1)) _

private lemma d_liftD (n : ℤ) (x : F.term n) :
    (F.level (n + 1)).d (n + 1) (n + 1 + 1) (F.liftD n x) = 0 := by
  apply F.injective n (n + 1 + 1)
  rw [map_zero, ← Hom.comm_apply, step_liftD, d_comp_d_apply]

/-- Differential factored through the next level. -/
noncomputable def delta (n : ℤ) : F.term n →ₗ[R] F.term (n + 1) :=
  (F.liftD n).codRestrict _ fun x ↦ F.mem_term_of_d_eq_zero (F.d_liftD n x)

lemma step_delta (n : ℤ) (x : F.term n) :
    (F.step n).f (n + 1) (F.delta n x) = (F.level n).d n (n + 1) x :=
  F.step_liftD n x

lemma delta_eq_zero_iff (n : ℤ) (x : F.term n) :
    F.delta n x = 0 ↔ (F.level n).d n (n + 1) x = 0 := by
  rw [← Submodule.coe_eq_zero, ← (F.injective n (n + 1)).eq_iff, step_delta, map_zero]

lemma delta_comp_delta (n : ℤ) : F.delta (n + 1) ∘ₗ F.delta n = 0 := by
  ext1 x
  exact (F.delta_eq_zero_iff (n + 1) (F.delta n x)).mpr (F.d_liftD n x)

/-- The diagonal décalage complex of the filtration. -/
noncomputable abbrev decalage : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (F.term n))
    (fun n ↦ ModuleCat.ofHom (F.delta n)) (fun n ↦ by ext1; exact F.delta_comp_delta n)

lemma step_d (n : ℤ) (x : F.term n) :
    (F.step n).f (n + 1) (F.decalage.d n (n + 1) x).val = (F.level n).d n (n + 1) x := by
  simpa only [decalage, CochainComplex.of_d, ModuleCat.hom_ofHom] using F.step_delta n x

variable {F} {G H : DecalageFiltration.{v} R}
  (φ : ∀ n, F.level n ⟶ G.level n) (hφ : ∀ n, φ (n + 1) ≫ G.step n = F.step n ≫ φ n)

include hφ in
lemma map_mem_term {n : ℤ} {x : (F.level n).X n} (hx : x ∈ F.term n) :
    (φ n).f n x ∈ G.term n := by
  obtain ⟨y, hy⟩ := F.mem_term_iff.mp hx
  refine G.mem_term_iff.mpr ⟨(φ (n + 1)).f (n + 1) y, ?_⟩
  rw [Hom.comm_apply, ← hy]
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.f (n + 1)) (hφ n)) y

private noncomputable def mapF (n : ℤ) : F.decalage.X n ⟶ G.decalage.X n :=
  ModuleCat.ofHom ((((φ n).f n).hom ∘ₗ (F.term n).subtype).codRestrict _
    fun x ↦ map_mem_term φ hφ x.property)

private lemma mapF_apply (n : ℤ) (x : F.decalage.X n) :
    (mapF φ hφ n x).val = (φ n).f n x.val := rfl

/-- A compatible family of cochain maps induces a map on the diagonal décalage. -/
noncomputable def map : F.decalage ⟶ G.decalage :=
  CochainComplex.ofHom (mapF φ hφ) fun n ↦ by
    ext x
    apply G.injective n (n + 1)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, step_d, mapF_apply, mapF_apply,
      Hom.comm_apply, ← step_d]
    exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.f (n + 1)) (hφ n)) _

lemma map_f_apply (n : ℤ) (x : F.term n) :
    ((map φ hφ).f n x).val = (φ n).f n x.val := by rfl

@[simp]
lemma map_id (F : DecalageFiltration.{v} R) :
    map (F := F) (G := F) (fun _ ↦ 𝟙 _) (by simp) = 𝟙 F.decalage := by
  ext n x
  rfl

lemma map_comp (ψ : ∀ n, G.level n ⟶ H.level n)
    (hψ : ∀ n, ψ (n + 1) ≫ H.step n = G.step n ≫ ψ n) :
    map φ hφ ≫ map ψ hψ =
      map (F := F) (G := H) (fun n ↦ φ n ≫ ψ n) (by
        intro n
        rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc]) := by
  ext n x
  rfl

end DecalageFiltration

end CochainComplex
