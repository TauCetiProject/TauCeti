/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Values of regular functions at ring-valued points

Let `x : Spec R ⟶ X` be a point of a scheme `X` with values in a ring `R`. If `x` factors through an
open `U` of `X`, that is `x ⁻¹ᵁ U = ⊤`, a regular function `s` on `U` has a value at `x`, an element
of `R`: the pull-back of `s` along `x`, read in `Γ(Spec R, ⊤) ≅ R`. This file names that value as a
function of the point, `x.sectionValue s`, with the value `0` when `x` does not factor through `U`,
so that `z ↦ (φ z).sectionValue s` makes sense for a family `φ` of points that need not all lie in
`U`.

When `R` is a local ring, `x` factors through `U` as soon as it maps the closed point into `U`, and
the value is the image of the germ of `s` under Mathlib's
`AlgebraicGeometry.Scheme.stalkClosedPointTo`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.sectionValue`: the value at `x : Spec R ⟶ X` of a regular function
  on an open of `X`, or `0` when `x` does not factor through that open.

## Main results

* `AlgebraicGeometry.Scheme.Hom.sectionValue_add`, `sectionValue_mul`, `sectionValue_one`: the
  value is additive and multiplicative in the function, and the value of `1` is `1` at a point
  that factors through the open.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_res`: the value does not change under restriction to
  a smaller open through which the point factors.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_comp`: the value of `s` at `x ≫ g` is the value at `x`
  of the pull-back of `s` along `g`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_comp_ι`: at a point `w` of the open subscheme `U`,
  the value of a regular function on `U` is the pull-back along `w` of the corresponding global
  function of `U`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_specMap`: on `Spec A`, the value at the point of a
  ring homomorphism `φ : A ⟶ R` of the function of `a : A` is `φ a`.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_specMap_comp`: for a ring homomorphism `φ : R ⟶ S`,
  the value at the image point `Spec.map φ ≫ x` is the image under `φ` of the value at `x`, when
  `x` factors through the open.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_of_apply_closedPoint_mem`: for a local ring `R` and a
  point mapping the closed point into `U`, the value is the image of the germ.
* `AlgebraicGeometry.Scheme.Hom.apply_closedPoint_mem_basicOpen_iff`: for a local ring `R`, the
  point `x` maps the closed point into the basic open of `s` exactly when it maps it into the
  domain of `s` and the value of `s` is a unit.
* `AlgebraicGeometry.Scheme.Hom.sectionValue_eq_descResidueField_evaluation`: at a point with
  values in a field `K`, the value is the image in `K` of Mathlib's value in the residue field.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {R : CommRingCat.{u}} (x : Spec R ⟶ X) {U : X.Opens}

open Classical in
/-- **The value of a regular function at a ring-valued point.** For a point `x : Spec R ⟶ X` and a
regular function `s` on an open `U` of `X`, the element of `R` corresponding to the pull-back of `s`
along `x`, when `x` factors through `U` (that is, `x ⁻¹ᵁ U = ⊤`), and `0` otherwise. -/
noncomputable def sectionValue (s : Γ(X, U)) : R :=
  if h : x ⁻¹ᵁ U = ⊤ then (x.appLE U ⊤ h.ge ≫ (ΓSpecIso R).hom).hom s else 0

/-- At a point that factors through `U`, the value of a regular function on `U` is its pull-back
to `Spec R`, read in `R`. -/
theorem sectionValue_of_preimage_eq_top (h : x ⁻¹ᵁ U = ⊤) (s : Γ(X, U)) :
    x.sectionValue s = (x.appLE U ⊤ h.ge ≫ (ΓSpecIso R).hom).hom s := by
  simp [sectionValue, h]

/-- At a point that does not factor through `U`, the value of a regular function on `U` is `0` by
convention. -/
theorem sectionValue_of_preimage_ne_top (h : x ⁻¹ᵁ U ≠ ⊤) (s : Γ(X, U)) :
    x.sectionValue s = 0 := by
  simp [sectionValue, h]

/-- The value of the zero function is `0`. -/
@[simp]
theorem sectionValue_zero : x.sectionValue (0 : Γ(X, U)) = 0 := by
  by_cases h : x ⁻¹ᵁ U = ⊤
  · rw [sectionValue_of_preimage_eq_top x h, map_zero]
  · exact sectionValue_of_preimage_ne_top x h 0

/-- The value of the function `1` at a point that factors through its domain is `1`. -/
theorem sectionValue_one (h : x ⁻¹ᵁ U = ⊤) : x.sectionValue (1 : Γ(X, U)) = 1 := by
  rw [sectionValue_of_preimage_eq_top x h, map_one]

/-- The value at a point is additive in the function. -/
@[simp]
theorem sectionValue_add (s t : Γ(X, U)) :
    x.sectionValue (s + t) = x.sectionValue s + x.sectionValue t := by
  by_cases h : x ⁻¹ᵁ U = ⊤
  · simp only [sectionValue_of_preimage_eq_top x h, map_add]
  · simp only [sectionValue_of_preimage_ne_top x h, add_zero]

/-- The value at a point commutes with negation of the function. -/
@[simp]
theorem sectionValue_neg (s : Γ(X, U)) : x.sectionValue (-s) = -x.sectionValue s := by
  by_cases h : x ⁻¹ᵁ U = ⊤
  · simp only [sectionValue_of_preimage_eq_top x h, map_neg]
  · simp only [sectionValue_of_preimage_ne_top x h, neg_zero]

/-- The value at a point commutes with subtraction of functions. -/
@[simp]
theorem sectionValue_sub (s t : Γ(X, U)) :
    x.sectionValue (s - t) = x.sectionValue s - x.sectionValue t := by
  rw [sub_eq_add_neg, sectionValue_add, sectionValue_neg, sub_eq_add_neg]

/-- The value at a point is multiplicative in the function. -/
@[simp]
theorem sectionValue_mul (s t : Γ(X, U)) :
    x.sectionValue (s * t) = x.sectionValue s * x.sectionValue t := by
  by_cases h : x ⁻¹ᵁ U = ⊤
  · simp only [sectionValue_of_preimage_eq_top x h, map_mul]
  · simp only [sectionValue_of_preimage_ne_top x h, mul_zero]

/-- The value at a point of a power of a function is the power of the value, at a point that
factors through the domain. -/
theorem sectionValue_pow (h : x ⁻¹ᵁ U = ⊤) (s : Γ(X, U)) (n : ℕ) :
    x.sectionValue (s ^ n) = x.sectionValue s ^ n := by
  simp only [sectionValue_of_preimage_eq_top x h, map_pow]

/-- The value of a regular function does not change when the function is restricted to a smaller
open through which the point still factors. -/
theorem sectionValue_res {V : X.Opens} (i : V ⟶ U) (h : x ⁻¹ᵁ V = ⊤) (s : Γ(X, U)) :
    x.sectionValue (X.presheaf.map i.op s) = x.sectionValue s := by
  have hU : x ⁻¹ᵁ U = ⊤ := top_le_iff.mp (h.ge.trans (x.preimage_mono i.le))
  rw [sectionValue_of_preimage_eq_top x h, sectionValue_of_preimage_eq_top x hU]
  exact congrArg (fun ψ ↦ (ψ ≫ (ΓSpecIso R).hom).hom s) (x.map_appLE h.ge i.op)

/-- The value of a regular function `s` on `Y` at the image `x ≫ g` of a point is the value at `x`
of the pull-back of `s` along `g`. -/
@[simp]
theorem sectionValue_comp (g : X ⟶ Y) {V : Y.Opens} (s : Γ(Y, V)) :
    (x ≫ g).sectionValue s = x.sectionValue (g.app V s) := by
  by_cases h : x ⁻¹ᵁ g ⁻¹ᵁ V = ⊤
  · rw [sectionValue_of_preimage_eq_top x h, sectionValue_of_preimage_eq_top (x ≫ g) h]
    exact congrArg (fun ψ ↦ (ψ ≫ (ΓSpecIso R).hom).hom s) (Scheme.Hom.comp_appLE x g V ⊤ h.ge)
  · rw [sectionValue_of_preimage_ne_top x h, sectionValue_of_preimage_ne_top (x ≫ g) h]

/-- The value of a global function is its pull-back to `Γ(Spec R, ⊤) ≅ R`. -/
theorem sectionValue_top (s : Γ(X, ⊤)) : x.sectionValue s = (ΓSpecIso R).hom (x.appTop s) := by
  simp [sectionValue_of_preimage_eq_top x x.preimage_top, Hom.app_eq_appLE]

/-- The value of a regular function on `U` at a point of the open subscheme `U` is the pull-back
of the corresponding global function of `U`. -/
theorem sectionValue_comp_ι (w : Spec R ⟶ U.toScheme) (s : Γ(X, U)) :
    (w ≫ U.ι).sectionValue s = (ΓSpecIso R).hom (w.appTop (U.topIso.inv s)) := by
  have e : U.toScheme.presheaf.map (homOfLE U.ι_preimage_self.ge).op (U.ι.app U s) =
      U.topIso.inv s := by
    rw [← CommRingCat.comp_apply, ← Hom.appLE, Opens.ι_appLE, Opens.topIso_inv]
    -- Both sides restrict along a morphism `U.ι ''ᵁ ⊤ ⟶ U` of opens, and such morphisms are unique.
    congr 3
  rw [sectionValue_comp, ← sectionValue_res w (homOfLE U.ι_preimage_self.ge) w.preimage_top, e,
    sectionValue_top]

/-- On `Spec A`, the value at the point of a ring homomorphism `φ : A ⟶ R` of a global function is
the image under `φ` of the corresponding element of `A`. -/
@[simp]
theorem sectionValue_specMap {A : CommRingCat.{u}} (φ : A ⟶ R) (s : Γ(Spec A, ⊤)) :
    (Spec.map φ).sectionValue s = φ ((ΓSpecIso A).hom s) := by
  rw [sectionValue_of_preimage_eq_top _ rfl]
  exact congrArg (fun ψ ↦ ψ.hom s) (ΓSpecIso_naturality φ)

/-- **Change of ring.** For a ring homomorphism `φ : R ⟶ S` and a point `x` with values in `R`
that factors through `U`, the value of a regular function on `U` at the point `Spec.map φ ≫ x`
with values in `S` is the image under `φ` of its value at `x`. -/
theorem sectionValue_specMap_comp {S : CommRingCat.{u}} (φ : R ⟶ S) (h : x ⁻¹ᵁ U = ⊤)
    (s : Γ(X, U)) : (Spec.map φ ≫ x).sectionValue s = φ (x.sectionValue s) := by
  have h' : (Spec.map φ ≫ x) ⁻¹ᵁ U = ⊤ := by rw [Scheme.Hom.comp_preimage, h, preimage_top]
  rw [sectionValue_of_preimage_eq_top _ h', sectionValue_of_preimage_eq_top x h,
    x.appLE_ΓSpecIso_hom_naturality φ rfl h.ge h'.ge, CommRingCat.comp_apply]

/-! ### Points with values in a local ring -/

section IsLocalRing

variable [IsLocalRing R]

/-- For a local ring `R`, at a point that maps the closed point into `U`, the value of a regular
function on `U` is the image of its germ under `AlgebraicGeometry.Scheme.stalkClosedPointTo`. -/
theorem sectionValue_of_apply_closedPoint_mem (h : x (closedPoint R) ∈ U) (s : Γ(X, U)) :
    x.sectionValue s = (X.presheaf.germ U _ h ≫ stalkClosedPointTo x).hom s := by
  rw [sectionValue_of_preimage_eq_top x (preimage_eq_top_of_closedPoint_mem x h),
    germ_stalkClosedPointTo]
  simp [Scheme.Hom.app_eq_appLE]

/-- For a local ring `R`, at a point that does not map the closed point into `U`, the value of a
regular function on `U` is `0`. -/
theorem sectionValue_of_apply_closedPoint_notMem (h : x (closedPoint R) ∉ U) (s : Γ(X, U)) :
    x.sectionValue s = 0 :=
  sectionValue_of_preimage_ne_top x (mt closed_point_mem_iff.mpr h) s

/-- For a local ring `R`, a point at which a regular function on `U` has a nonzero value maps the
closed point into `U`. -/
theorem apply_closedPoint_mem_of_sectionValue_ne_zero {s : Γ(X, U)} (h : x.sectionValue s ≠ 0) :
    x (closedPoint R) ∈ U := by
  by_contra hU
  exact h (sectionValue_of_apply_closedPoint_notMem x hU s)

/-- For a local ring `R`, a point maps the closed point into the basic open of a regular function
`s` exactly when it maps it into the domain of `s` and the value of `s` there is a unit. -/
theorem apply_closedPoint_mem_basicOpen_iff (s : Γ(X, U)) :
    x (closedPoint R) ∈ X.basicOpen s ↔ x (closedPoint R) ∈ U ∧ IsUnit (x.sectionValue s) := by
  rw [Scheme.mem_basicOpen'']
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hs⟩ ↦ ⟨h, ?_⟩⟩
  · rw [sectionValue_of_apply_closedPoint_mem x h]
    exact hs.map (stalkClosedPointTo x).hom
  · rw [sectionValue_of_apply_closedPoint_mem x h] at hs
    exact (isUnit_map_iff (stalkClosedPointTo x).hom _).mp hs

end IsLocalRing

/-- For a point with values in a field `K`, the value of a regular function is the image of its
value in the residue field of the underlying point (`AlgebraicGeometry.Scheme.evaluation`) under
the embedding of that residue field in `K`. -/
theorem sectionValue_eq_descResidueField_evaluation {K : Type u} [Field K] (x : Spec (.of K) ⟶ X)
    (h : x (closedPoint K) ∈ U) (s : Γ(X, U)) :
    x.sectionValue s = X.descResidueField (stalkClosedPointTo x) (X.evaluation U _ h s) :=
  (sectionValue_of_apply_closedPoint_mem x h s).trans
    (congrArg (fun ψ ↦ ψ.hom (X.presheaf.germ U _ h s))
      (X.residue_descResidueField (stalkClosedPointTo x)).symm)

end AlgebraicGeometry.Scheme.Hom
