/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Homomorphisms of group schemes from relations total on an fpqc cover

Let `A`, `B`, `W` be group objects over a scheme `S` and `f : W ⟶ B` a homomorphism. A
relation `R` between the points of `W` and of `A`, stable under pull-back and quotients, whose only
points related to `1` are killed by `f`, defines a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f`
whenever `R x y`, as soon as every member of an fpqc cover of `A` is related to some point of `W`
(`TauCeti.GroupScheme.exists_isMonHom_of_rel`). This is descent for representable functors, which
are fpqc sheaves.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean` (`New.Variety.exists_hom_of_rel`), with
multiplicative group objects in place of additive ones.
-/

public section

open CategoryTheory GrothendieckTopology Limits MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {A B W : Over S} [GrpObj A] [GrpObj B] [GrpObj W]

/-- A morphism of group objects that is multiplicative on the two projections of `A ⊗ A` is a
homomorphism. -/
theorem isMonHom_of_mul_comp {F : A ⟶ B}
    (hF : (fst A A * snd A A) ≫ F = fst A A ≫ F * snd A A ≫ F) : IsMonHom F := by
  have h_mul : μ[A] ≫ F = (F ⊗ₘ F) ≫ μ[B] := by
    rw [MonObj.mul_eq_mul, hF, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
  have h_pt (a b : 𝟙_ (Over S) ⟶ A) : (a * b) ≫ F = a ≫ F * b ≫ F := by
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, h_mul, ← Category.assoc, lift_map]
  -- `1 ≫ F` is idempotent in the group of points `𝟙_ ⟶ B`, so it is `1`.
  have h_one : (1 : 𝟙_ (Over S) ⟶ A) ≫ F = 1 := by
    have h := h_pt 1 1
    rw [_root_.mul_one] at h
    exact left_eq_mul.mp h
  exact ⟨by simpa [Hom.one_def] using h_one, h_mul⟩

/-- **Homomorphisms from a relation total on an fpqc cover.** Let `f : W ⟶ B` be a homomorphism of
group objects over `S`, and `R` a relation between the points of `W`
and of `A` with values in the same `S`-scheme, stable under pull-back and under quotients, such that
`x ≫ f = 1` whenever `x` is related to `1`. If every member of an fpqc cover of `A` is related to
some point of `W`, then there is a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f` whenever `x` is
related to `y`. -/
theorem exists_isMonHom_of_rel (f : W ⟶ B) [IsMonHom f]
    (R : ∀ {T : Over S}, (T ⟶ W) → (T ⟶ A) → Prop)
    (h_nat : ∀ {T' T : Over S} {x : T ⟶ W} {y : T ⟶ A} (a : T' ⟶ T),
      R x y → R (a ≫ x) (a ≫ y))
    (h_div : ∀ {T : Over S} {x x' : T ⟶ W} {y y' : T ⟶ A},
      R x y → R x' y' → R (x / x') (y / y'))
    (h_ker : ∀ {T : Over S} (x : T ⟶ W), R x 1 → x ≫ f = 1) (P : Presieve A.left)
    (hP : P ∈ AlgebraicGeometry.Scheme.fpqcPrecoverage A.left)
    (h_total : ∀ (Z : AlgebraicGeometry.Scheme.{u}) (g : Z ⟶ A.left),
      P g → ∃ x : Over.mk (g ≫ A.hom) ⟶ W, R x (Over.homMk g)) :
    ∃ F : A ⟶ B, IsMonHom F ∧
      ∀ (T : Over S) (x : T ⟶ W) (y : T ⟶ A), R x y → y ≫ F = x ≫ f := by
  -- The points of `A` related to some point of `W` form a sieve `D`. It contains the fpqc cover, so
  -- it covers for the canonical topology, for which `B` is a sheaf: the values of `f` glue to `F`.
  let D : Sieve A :=
    { arrows _ y := ∃ x, R x y, downward_closed := fun ⟨x, hx⟩ a ↦ ⟨a ≫ x, h_nat a hx⟩ }
  have hD_fpqc : Sieve.overEquiv A D ∈ AlgebraicGeometry.Scheme.fpqcTopology A.left :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.2
      ⟨P, hP, fun Z g hg ↦ ⟨_, _, 𝟙 _, h_total Z g hg, rfl⟩⟩
  have hD : D ∈ Sheaf.canonicalTopology (Over S) A :=
    le_canonical _ _ ((mem_over_iff _ D).2 hD_fpqc)
  -- Two points related to the same `y` differ by a point related to `1`.
  have same_value {T : Over S} (x x' : T ⟶ W) (y : T ⟶ A) (hx : R x y) (hx' : R x' y) :
      x ≫ f = x' ≫ f := by
    have h_one : R (x / x') 1 := by simpa using h_div hx hx'
    rw [← div_eq_one, ← GrpObj.div_comp, h_ker _ h_one]
  -- The values `hy.choose ≫ f` form a compatible family on `D`.
  let values : Presieve.FamilyOfElements (yoneda.obj B) D.arrows := fun _ _ hy ↦ hy.choose ≫ f
  have h_compatible : values.Compatible := fun T₁ T₂ U a₁ a₂ y₁ y₂ hy₁ hy₂ h_eq ↦ by
    have h_rel : R (a₂ ≫ hy₂.choose) (a₁ ≫ y₁) := by
      simpa only [h_eq] using h_nat a₂ hy₂.choose_spec
    simpa [values, ← Category.assoc] using same_value _ _ _ (h_nat a₁ hy₁.choose_spec) h_rel
  obtain ⟨F, hF⟩ :
      ∃ F : A ⟶ B, ∀ (T : Over S) (y : T ⟶ A) (hy : ∃ x, R x y), y ≫ F = hy.choose ≫ f :=
    (Sheaf.isSheaf_yoneda_obj B D hD values h_compatible).exists
  have hF_spec (T : Over S) (x : T ⟶ W) (y : T ⟶ A) (hxy : R x y) : y ≫ F = x ≫ f := by
    have hy : ∃ x, R x y := ⟨x, hxy⟩
    exact (hF T y hy).trans (same_value _ x y hy.choose_spec hxy)
  refine ⟨F, isMonHom_of_mul_comp ?_, hF_spec⟩
  -- Multiplicativity on the projections `p`, `q` is local on `A ⊗ A`: test it on the points at
  -- which `p * q` is related to some `x` and `q` to some `x'`; there `p` is related to `x / x'`.
  have h_cover : D.pullback (fst A A * snd A A) ⊓ D.pullback (snd A A) ∈
      Sheaf.canonicalTopology (Over S) _ :=
    intersection_covering _ (pullback_stable _ _ hD) (pullback_stable _ _ hD)
  refine ((Sheaf.isSheaf_yoneda_obj B).isSeparated _ h_cover).ext fun T a ⟨⟨x, hx⟩, x', hx'⟩ ↦ ?_
  have h_quot : R (x / x') (a ≫ fst A A) := by simpa [comp_mul] using h_div hx hx'
  -- the values of `yoneda.obj B` on `a` are the composites with `a`
  change a ≫ (fst A A * snd A A) ≫ F = a ≫ (fst A A ≫ F * snd A A ≫ F)
  calc a ≫ (fst A A * snd A A) ≫ F
    _ = x ≫ f := by rw [← Category.assoc, hF_spec T x _ hx]
    _ = (x / x') ≫ f * x' ≫ f := by rw [GrpObj.div_comp, div_mul_cancel]
    _ = a ≫ (fst A A ≫ F * snd A A ≫ F) := by
      rw [← hF_spec T _ _ h_quot, ← hF_spec T _ _ hx', comp_mul, Category.assoc, Category.assoc]

end TauCeti.GroupScheme
