/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.Canonical
import TauCeti.CategoryTheory.Sites.Canonical

/-!
# Homomorphisms of group objects from locally total relations

Let `A`, `W` be groups and `B` a monoid in a cartesian monoidal category with subcanonical topology,
and `f : W ⟶ B` a homomorphism. A relation `R` between the points of `W` and of `A`, stable under
pull-back and quotients, whose only points related to `1` are killed by `f`, defines a homomorphism
`F : A ⟶ B` with `y ≫ F = x ≫ f` whenever `R x y`, as soon as every member of a covering sieve of
`A` is related to some point of `W`
(`CategoryTheory.GrothendieckTopology.exists_isMonHom_of_rel`): the representable presheaf of `B` is
a sheaf, so the values `x ≫ f` glue.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean` (`New.Variety.exists_hom_of_rel`), there for
additive group schemes and the fpqc topology.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

universe v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C}
  [J.Subcanonical] {A B W : C} [GrpObj A] [MonObj B] [GrpObj W]

/-- **Homomorphisms from a locally total relation.** Let `f : W ⟶ B` be a monoid homomorphism,
and `R` a relation between the points of `W` and of `A` with values in the same object,
stable under pull-back and under quotients, such that `x ≫ f = 1` whenever `x` is related to `1`. If
every member of a covering sieve of `A`, for a subcanonical topology, is related to some point of
`W`, then there is a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f` whenever `x` is related to
`y`. -/
theorem exists_isMonHom_of_rel (f : W ⟶ B) [IsMonHom f]
    (R : ∀ {T : C}, (T ⟶ W) → (T ⟶ A) → Prop)
    (h_nat : ∀ {T' T : C} {x : T ⟶ W} {y : T ⟶ A} (a : T' ⟶ T), R x y → R (a ≫ x) (a ≫ y))
    (h_div : ∀ {T : C} {x x' : T ⟶ W} {y y' : T ⟶ A},
      R x y → R x' y' → R (x / x') (y / y'))
    (h_ker : ∀ {T : C} (x : T ⟶ W), R x 1 → x ≫ f = 1) {E : Sieve A} (hE : E ∈ J A)
    (h_total : ∀ ⦃T : C⦄ (y : T ⟶ A), E y → ∃ x : T ⟶ W, R x y) :
    ∃ F : A ⟶ B, IsMonHom F ∧ ∀ (T : C) (x : T ⟶ W) (y : T ⟶ A), R x y → y ≫ F = x ≫ f := by
  -- The points of `A` related to some point of `W` form a covering sieve `D`. The presheaf of
  -- points of `B` is a sheaf, so the values of `f` glue to `F`.
  let D : Sieve A :=
    { arrows _ y := ∃ x, R x y, downward_closed := fun ⟨x, hx⟩ a ↦ ⟨a ≫ x, h_nat a hx⟩ }
  have hD : D ∈ J A := J.superset_covering (fun _ y hy ↦ h_total y hy) hE
  have hB : Presieve.IsSheaf J (CategoryTheory.yoneda.obj B) :=
    Subcanonical.isSheaf_of_isRepresentable _
  -- Two points related to the same `y` differ by a point related to `1`.
  have same_value {T : C} (x x' : T ⟶ W) (y : T ⟶ A) (hx : R x y) (hx' : R x' y) :
      x ≫ f = x' ≫ f := by
    have h_one : R (x / x') 1 := by simpa using h_div hx hx'
    calc x ≫ f
      _ = (x / x' * x') ≫ f := by rw [div_mul_cancel]
      _ = x' ≫ f := by rw [mul_comp, h_ker _ h_one, _root_.one_mul]
  -- The values `hy.choose ≫ f` form a compatible family on `D`.
  let values : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj B) D.arrows :=
    fun _ _ hy ↦ hy.choose ≫ f
  have h_compatible : values.Compatible := fun T₁ T₂ U a₁ a₂ y₁ y₂ hy₁ hy₂ h_eq ↦ by
    have h_rel : R (a₂ ≫ hy₂.choose) (a₁ ≫ y₁) := by
      simpa only [h_eq] using h_nat a₂ hy₂.choose_spec
    simpa [values, ← Category.assoc] using same_value _ _ _ (h_nat a₁ hy₁.choose_spec) h_rel
  obtain ⟨F, hF⟩ :
      ∃ F : A ⟶ B, ∀ (T : C) (y : T ⟶ A) (hy : ∃ x, R x y), y ≫ F = hy.choose ≫ f :=
    (hB D hD values h_compatible).exists
  have hF_spec (T : C) (x : T ⟶ W) (y : T ⟶ A) (hxy : R x y) : y ≫ F = x ≫ f := by
    have hy : ∃ x, R x y := ⟨x, hxy⟩
    exact (hF T y hy).trans (same_value _ x y hy.choose_spec hxy)
  have hunit : η[A] ≫ F = η[B] := by
    apply hom_ext_of_mem (J.pullback_stable η[A] hD)
    rintro T a ⟨x, hx⟩
    rw [← Category.assoc, hF_spec T x _ hx, MonObj.one_eq_one B, comp_one]
    exact h_ker x (by simpa only [MonObj.one_eq_one A, comp_one] using hx)
  refine ⟨F, ⟨hunit, ?_⟩, hF_spec⟩
  rw [MonObj.mul_eq_mul, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
  -- Multiplicativity on the projections `p`, `q` is local on `A ⊗ A`: test it on the points at
  -- which `p * q` is related to some `x` and `q` to some `x'`; there `p` is related to `x / x'`.
  have h_cover : D.pullback (fst A A * snd A A) ⊓ D.pullback (snd A A) ∈ J _ :=
    J.intersection_covering (J.pullback_stable _ hD) (J.pullback_stable _ hD)
  refine hom_ext_of_mem h_cover fun T a ⟨⟨x, hx⟩, x', hx'⟩ ↦ ?_
  have h_quot : R (x / x') (a ≫ fst A A) := by simpa [comp_mul] using h_div hx hx'
  calc a ≫ (fst A A * snd A A) ≫ F
    _ = x ≫ f := by rw [← Category.assoc, hF_spec T x _ hx]
    _ = (x / x') ≫ f * x' ≫ f := by rw [← MonObj.mul_comp, div_mul_cancel]
    _ = a ≫ (fst A A ≫ F * snd A A ≫ F) := by
      rw [← hF_spec T _ _ h_quot, ← hF_spec T _ _ hx', comp_mul, Category.assoc, Category.assoc]

end CategoryTheory.GrothendieckTopology
