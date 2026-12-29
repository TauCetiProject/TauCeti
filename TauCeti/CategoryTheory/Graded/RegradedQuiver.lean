/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.CategoryTheory.Graded.TotalHom

/-!
# Objectwise regrading of a graded linear quiver

An integer shift at each object translates the grading by the target shift minus the
source shift. The raw hom modules and their direct sum stay the same. The endomorphism
`RegradedQuiver.targetSign` records the sign of moving the target shift past an operation
of a given parity.
-/

public section

namespace TauCeti.GradedLinearQuiver

universe u v w

variable {C : Type u}

/-- The objects of `C` with their hom gradings translated by differences of shifts. -/
@[expose]
def RegradedQuiver (_σ : C → ℤ) := C

namespace RegradedQuiver

variable (σ : C → ℤ) {R : Type w} [Ring R] [GradedLinearQuiver.{u, v, w} R C]

instance : GradedLinearQuiver.{u, v, w} R (RegradedQuiver σ) where
  homModule X Y := homModule (R := R) (C := C) X Y
  grading X Y := (grading (R := R) (C := C) X Y).shift (σ Y - σ X)

/-- Regrading changes only the grading of each hom module. -/
theorem homModule_eq (X Y : RegradedQuiver σ) :
    homModule (R := R) X Y = homModule (R := R) (C := C) X Y := rfl

/-- Degree `p` on raw maps from `X` to `Y` corresponds to degree `p + σ Y - σ X`. -/
@[simp]
theorem grading_piece (X Y : RegradedQuiver σ) (p : ℤ) :
    (grading (R := R) X Y).piece p =
      (grading (R := R) (C := C) X Y).piece (p + (σ Y - σ X)) :=
  InternalGrading.shift_piece _ _ _

variable (R) in
/-- The linear equivalence between homogeneous maps before and after the degree translation. -/
def grHomEquiv (X Y : RegradedQuiver σ) (p : ℤ) :
    grHom R X Y p ≃ₗ[R] grHom (C := C) R X Y (p + (σ Y - σ X)) :=
  LinearEquiv.ofEq _ _ (grading_piece (R := R) σ X Y p)

@[simp]
theorem val_grHomEquiv_apply (X Y : RegradedQuiver σ) (p : ℤ) (f : grHom R X Y p) :
    (grHomEquiv σ R X Y p f).val = f.val := by
  simp [grHomEquiv]

@[simp]
theorem val_grHomEquiv_symm_apply (X Y : RegradedQuiver σ) (p : ℤ)
    (f : grHom (C := C) R X Y (p + (σ Y - σ X))) :
    ((grHomEquiv σ R X Y p).symm f).val = f.val := by
  simp [grHomEquiv]

variable (R) in
/-- Forget the regrading on the total module. The direct sum has the same summands
at the same object pairs, so this is the identity on the underlying module. -/
def totalHomEquiv : TotalHom R (RegradedQuiver σ) ≃ₗ[R] TotalHom R C :=
  LinearEquiv.refl R _

/-- Forgetting the regrading commutes with inclusion of a morphism. -/
@[simp]
theorem totalHomEquiv_homInclusion (X Y : RegradedQuiver σ) (f : homModule (R := R) X Y) :
    totalHomEquiv σ R (homInclusion X Y f) = homInclusion (R := R) (C := C) X Y f := by
  classical
  -- The direct-sum inclusions use the same summand after unfolding the object synonym.
  rw [homInclusion_eq_lof]
  exact LinearMap.congr_fun (homInclusion_eq_lof (R := R) (C := C) X Y).symm f

/-- Regrading an included morphism includes the same raw map in the regraded quiver. -/
@[simp]
theorem totalHomEquiv_symm_homInclusion (X Y : RegradedQuiver σ)
    (f : homModule (R := R) (C := C) X Y) :
    (totalHomEquiv σ R).symm (homInclusion (C := C) X Y f) =
      homInclusion (R := R) X Y f := by
  rw [LinearEquiv.symm_apply_eq, totalHomEquiv_homInclusion]

/-- Forgetting the regrading commutes with projection onto each hom module. -/
@[simp]
theorem homProjection_totalHomEquiv (X Y : RegradedQuiver σ) (x : TotalHom R (RegradedQuiver σ)) :
    homProjection (C := C) X Y (totalHomEquiv σ R x) = homProjection X Y x := by
  -- After unfolding the object synonym both components evaluate at the same pair.
  exact (homProjection_apply (C := C) X Y (totalHomEquiv σ R x)).trans
    (homProjection_apply X Y x).symm

/-- Regrading does not change any component of a total morphism. -/
@[simp]
theorem homProjection_totalHomEquiv_symm (X Y : RegradedQuiver σ) (x : TotalHom R C) :
    homProjection X Y ((totalHomEquiv σ R).symm x) = homProjection (C := C) X Y x := by
  rw [← homProjection_totalHomEquiv, LinearEquiv.apply_symm_apply]

/-- A total morphism is supported on `(X, Y)` exactly when its image before regrading is. -/
@[simp high]
theorem totalHomEquiv_mem_range_homInclusion_iff (X Y : RegradedQuiver σ)
    (x : TotalHom R (RegradedQuiver σ)) :
    totalHomEquiv σ R x ∈ LinearMap.range (homInclusion (R := R) (C := C) X Y) ↔
      x ∈ LinearMap.range (homInclusion (R := R) X Y) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, (totalHomEquiv σ R).injective ?_⟩
    rw [totalHomEquiv_homInclusion, hf]
  · rintro ⟨f, rfl⟩
    rw [totalHomEquiv_homInclusion]
    exact LinearMap.mem_range_self _ _

/-- On a single hom summand, the total degree translates by the target shift minus
the source shift. -/
theorem mem_totalGrading_piece_iff {X Y : RegradedQuiver σ}
    {x : TotalHom R (RegradedQuiver σ)} {p : ℤ}
    (hx : x ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    x ∈ (totalGrading R (RegradedQuiver σ)).piece p ↔
      totalHomEquiv σ R x ∈ (totalGrading R C).piece (p + (σ Y - σ X)) := by
  obtain ⟨f, rfl⟩ := hx
  rw [totalHomEquiv_homInclusion, homInclusion_mem_totalGrading_piece_iff]
  -- The raw morphism belongs to both quivers. Specify the original instance
  -- before applying the inclusion criterion to its translated degree.
  let g : homModule (R := R) (C := C) X Y := f
  have hg := homInclusion_mem_totalGrading_piece_iff (p + (σ Y - σ X)) g
  exact (SetLike.ext_iff.mp (grading_piece (R := R) σ X Y p) f).trans hg.symm

variable (R) in
/-- Multiply each hom summand with target `Y` by `(-1)^(n * σ Y)`. Integer signs act
linearly even when the coefficient ring is noncommutative. -/
noncomputable def targetSign (n : ℕ) : Module.End R (TotalHom R C) :=
  DirectSum.lmap fun p ↦ (n * σ p.2).negOnePow • LinearMap.id

/-- The sign on an included morphism depends only on the target shift. -/
@[simp]
theorem targetSign_homInclusion (n : ℕ) (X Y : C) (f : homModule (R := R) X Y) :
    targetSign σ R n (homInclusion X Y f) =
      negOnePowCast R (n * σ Y) • homInclusion X Y f := by
  classical
  rw [targetSign, homInclusion_eq_lof, DirectSum.lmap_lof, LinearMap.smul_apply,
    LinearMap.id_apply, negOnePow_smul_eq_negOnePowCast_smul (R := R), map_smul]

/-- On any element supported in one hom summand the target sign acts by a scalar. -/
theorem targetSign_apply (n : ℕ) {X Y : C} {x : TotalHom R C}
    (hx : x ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    targetSign σ R n x = negOnePowCast R (n * σ Y) • x := by
  obtain ⟨f, rfl⟩ := hx
  exact targetSign_homInclusion σ n X Y f

/-- Projection onto a hom summand extracts its target sign. -/
@[simp]
theorem homProjection_targetSign (n : ℕ) (X Y : C) (x : TotalHom R C) :
    homProjection X Y (targetSign σ R n x) =
      negOnePowCast R (n * σ Y) • homProjection X Y x := by
  rw [homProjection_apply, targetSign, DirectSum.lmap_apply, LinearMap.smul_apply,
    LinearMap.id_apply, negOnePow_smul_eq_negOnePowCast_smul (R := R), homProjection_apply]

end RegradedQuiver

end TauCeti.GradedLinearQuiver
